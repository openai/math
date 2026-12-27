module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Lex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
public import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HSystem.Direct

/-!
# The saturation tableau

An explicit small syntax whose Skolem selections will give the Bouquet.
Besides closure under operations, we force closedness by countable
requests (against an input sequence with prescribed error radii).
The only multi-output operation is splitting. Optimization requests
specialize to literal prox because we can raise the output radius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

namespace Sat

variable {P : Places} {G H K : Rig} {σ : Scale}
variable {A B : Label σ} {j : Option P}
variable {X : Anchored P G σ} {Y : Anchored P H σ} {Z : Anchored P K σ}

abbrev Site (P : Places) (σ : Scale) := Option P × Label σ

abbrev Point (X : Anchored P G σ) (s : Site P σ) :=
  { x : X.st s.1 s.2 // Centered x }

/-- A continuation of X. -/
structure Model (o : Ornament P) (X : Anchored P G σ) where
  rig : Rig
  world : Anchored P rig σ
  mark : o.On world.toHSystem
  first : Step X world

variable {o : Ornament P}

abbrev Model.more (M : Model o X) (f : Step M.world Y) (h : o.On Y.toHSystem) :
    Model o X :=
  ⟨_, _, h, M.first.trans f⟩

/-! ### Deterministic requests -/

inductive Build (X : Anchored P G σ)
  | copy (s : Site P σ) (x : Point X s)
  | move (j : Option P) {A B : Label σ} (e : A ≅ B)
  | tensor (j : Option P) (A B : Label σ)
  | specialize (v : P) (A : Label σ)
  | blend (s : Site P σ) (t : ℝ)
  | dilate (A : Label σ) (t : ℝ)

namespace Shape
variable {S : Type}
abbrev one (s : S) : Shape S := ⟨Unit,fun _ => s⟩
abbrev two (s t : S) : Shape S := ⟨Bool, Bool.rec s t⟩
end Shape

abbrev Packet (X : Anchored P G σ) (a : Shape (Site P σ)) :=
  ∀ i, Point X (a.sort i)

def send (f : Step X Y) {s : Site P σ} (x : Point X s) : Point Y s :=
  ⟨f.map _ x.1, f.centered x.2⟩

namespace Build

abbrev args : Build X → Shape (Site P σ)
  | .copy _ _ => ⟨Empty, Empty.elim⟩
  | @move _ _ _ _ j A _ _ => .one (j,A)
  | .tensor j A B => .two (j,A) (j,B)
  | .specialize _ A => .one (none,A)
  | .blend s _ => .two s s
  | .dilate A _ => .one (none,A)

abbrev dest : Build X → Site P σ
  | .copy s _ => s
  | @move _ _ _ _ j _ B _ => (j,B)
  | .tensor j A B => (j,A ⊗ B)
  | .specialize v A => (some v,A)
  | .blend s _ => s
  | .dilate A _ => (none,A)

def run (M : Model o X) :
    (t : Build X) → Packet M.world t.args → Point M.world t.dest
  | .copy _ x, _ => send M.first x
  | .move _ e, a => ⟨_, (a ()).2.as_act e⟩
  | .tensor .., a => ⟨_, (a false).2.as_ten (a true).2⟩
  | .specialize v _, a => ⟨_, (M.world.centered_R v _).mpr (a ()).2⟩
  | .blend _ t, a => ⟨_, (a false).2.mix (a true).2 t⟩
  | .dilate _ t, a => ⟨_, (a ()).2.scale t⟩

lemma run_send (M : Model o X) (f : Step M.world Y) (h : o.On Y.toHSystem)
    (t : Build X) (a : Packet M.world t.args) :
    t.run (M.more f h) (fun i => send f (a i)) = send f (t.run M a) := by
  apply Subtype.ext
  symm
  cases t with
  | copy => rfl
  | move _ e => exact f.map_act e (a ()).2
  | tensor => exact f.map_ten (a false).2 (a true).2
  | specialize v => exact f.map_R v (a ()).2
  | blend _ r => exact f.map_mix r (a false).2 (a true).2
  | dilate _ r => exact f.map_scale r (a ()).2

end Build

/-! ### Optimization requests -/

inductive Request (X : Anchored P G σ)
  | build (t : Build X)
  | close (s : Site P σ) (r : ℕ → ℝ)
  | split (j : Option P) (A B : Label σ)
  | opt (A : Label σ) (t : Finset P)

namespace Request

abbrev args : Request X → Shape (Site P σ)
  | .build t => t.args
  | .close s _ => ⟨ℕ, fun _ => s⟩
  | .split j A B => .one (j,A ⊗ B)
  | .opt A _ => ⟨Option P, fun j => (j,A)⟩

abbrev outs : Request X → Shape (Site P σ)
  | .build t => .one t.dest
  | .close s _ => .one s
  | .split j A B => .two (j,A) (j,B)
  | .opt A _ => .one (none,A)

end Request

def ext (c : WithTop ℝ) : EReal := WithBot.some c

@[simp] lemma ext_le_ext (c d : WithTop ℝ) : ext c ≤ ext d ↔ c ≤ d :=
  WithBot.coe_le_coe

lemma continuous_ext : Continuous ext := WithBot.continuous_coe

def score (M : Model o X) :
    (t : Request X) → Packet M.world t.args → Packet M.world t.outs → EReal
  | .build t, a, b => dist (b ()).1 (t.run M a).1
  | .close _ r, a, b => ⨆ n, ((dist (b ()).1 (a n).1 - r n : ℝ) : EReal)
  | .split .., a, b => dist (a ()).1 (M.world.ten (b false).1 (b true).1)
  | .opt _ t, a, b => ext (phi M.world t (fun j => (a j).1) (b ()).1)

lemma score_send (M : Model o X) (f : Step M.world Y) (h : o.On Y.toHSystem)
    (t : Request X) (a : Packet M.world t.args) (b : Packet M.world t.outs) :
    score (M.more f h) t (fun i => send f (a i)) (fun i => send f (b i)) ≤ score M t a b := by
  cases t <;> rw [score, score]
  case build t =>
    rw [Build.run_send]
    exact EReal.coe_le_coe (f.dist_map (b ()).2 (t.run M a).2).le
  case close =>
    exact iSup_mono fun i => EReal.coe_le_coe (sub_le_sub_right
      (f.dist_map (b ()).2 (a i).2).le _)
  case split =>
    have hd := f.dist_map (a ()).2 ((b false).2.as_ten (b true).2)
    rw [f.map_ten (b false).2 (b true).2] at hd
    exact EReal.coe_le_coe hd.le
  case opt =>
    exact (ext_le_ext ..).mpr (f.phi_le _ (fun j => (a j).2) (b ()).2)

abbrev profile (X : Anchored P G σ) : Profile :=
  ⟨_, Request X, Request.args, Request.outs⟩

abbrev tableau (o : Ornament P) (X : Anchored P G σ) :
    Game (profile X) (Model o X) where
  X M := Point M.world
  small x n := dist 0 x.1 ≤ n
  seed _ _ _ := ⟨⟨0,centered_zero⟩, (dist_self _).trans_le (Nat.cast_nonneg _)⟩
  cost {M} := score M

def advance (M : Model o X) (f : Step M.world Y) (h : o.On Y.toHSystem) :
    (tableau o X).Map M (M.more f h) where
  send := send f
  small {_ _ x} hx := (f.norm_map x.2).trans_le hx
  cost_le := score_send M f h

/-- Robust selection on the tableau. -/
structure Harvest (M : Model o X) where
  pick (s : Site P σ) : Set (Point M.world s)
  good : (tableau o X).Robust (m := M) pick

namespace Harvest

variable {M : Model o X} (D : Harvest M)

def field (j : Option P) (A : Label σ) : Set (M.world.st j A) :=
  Subtype.val '' D.pick (j,A)

lemma centered {x : M.world.st j A} (hx : x ∈ D.field j A) : Centered x := by
  obtain ⟨x,-,rfl⟩ := hx
  exact x.2

lemma beats (t : Request X) (a : Packet M.world t.args)
    (ha : ∀ i, a i ∈ D.pick _)
    (N : Model o X) (g : (tableau o X).Map M N) (b : Packet N.world t.outs) :
    ∃ w : Packet M.world t.outs, (∀ i, w i ∈ D.pick _) ∧
      score M t a w ≤ score N t (fun i => g.send (a i)) b := by
  have : Finite t.outs.I := by cases t <;> infer_instance
  obtain ⟨r,hr⟩ := (Set.finite_range fun i => dist 0 (b i).1).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge r
  obtain ⟨w,hw,k⟩ := D.good t a ha n
  exact ⟨w,fun i => (hw i).1, k N g b (fun i => (hr ⟨i,rfl⟩).trans hn)⟩

lemma competes (t : Request X) (a : Packet M.world t.args)
    (ha : ∀ i, a i ∈ D.pick _) (b : Packet M.world t.outs) :
    ∃ w : Packet M.world t.outs, (∀ i, w i ∈ D.pick _) ∧ score M t a w ≤ score M t a b :=
  D.beats t a ha M (Game.Map.id _ _) b

lemma build (t : Build X) (a : Packet M.world t.args) (ha : ∀ i, a i ∈ D.pick _) :
    (t.run M a).1 ∈ D.field _ _ := by
  obtain ⟨w,hw,k⟩ := D.competes (.build t) a ha (fun _ => t.run M a)
  refine ⟨w (),hw (),?_⟩
  rw [score, score, dist_self, EReal.coe_le_coe_iff] at k
  exact dist_eq_zero.mp (le_antisymm k dist_nonneg)

lemma first {x : X.st j A} (hx : Centered x) : M.first.map j x ∈ D.field j A :=
  D.build (.copy (j,A) ⟨x,hx⟩) (fun i => i.elim) (fun i => i.elim)

lemma anchor (j) (t : ℝ) (A : Label σ) : M.world.c j t A ∈ D.field j A := by
  rw [← M.first.map_c]
  exact D.first (X.centered_c j (Set.mem_univ t) A)

lemma act (e : A ≅ B) {x : M.world.st j A} (hx : x ∈ D.field j A) :
    M.world.act e x ∈ D.field j B := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact D.build (.move j e) (fun _ => x) (fun _ => hx)

lemma tensor {x : M.world.st j A} {y : M.world.st j B}
    (hx : x ∈ D.field j A) (hy : y ∈ D.field j B) :
    M.world.ten x y ∈ D.field j _ := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact D.build (.tensor j A B) (Bool.rec x y) (Bool.rec hx hy)

lemma spec (v : P) {x} (hx : x ∈ D.field none A) :
    M.world.R v x ∈ D.field (some v) A := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact D.build (.specialize v A) (fun _ => x) (fun _ => hx)

lemma blend (t : ℝ) {x y} (hx : x ∈ D.field j A) (hy : y ∈ D.field j A) :
    mix t x y ∈ D.field j A := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact D.build (.blend (j,A) t) (Bool.rec x y) (Bool.rec hx hy)

lemma dilate (t : ℝ) {x} (hx : x ∈ D.field none A) :
    scale t x ∈ D.field none A := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact D.build (.dilate A t) (fun _ => x) (fun _ => hx)

lemma closed (j) (A : Label σ) : IsClosed (D.field j A) := by
  apply IsSeqClosed.isClosed
  intro u x hu hl
  choose a ha e using hu
  obtain rfl : u = fun n => (a n).1 := (funext e).symm
  have hx : Centered x :=
    (isClosed_centered ..).mem_of_tendsto hl (.of_forall fun n => (a n).2)
  obtain ⟨w,hw,k⟩ := D.competes (.close (j,A) (fun n => dist x (a n).1)) a ha
    (fun _ => ⟨x,hx⟩)
  rw [score, score] at k
  simp only [sub_self, ciSup_const] at k
  have : dist (w ()).1 x ≤ dist x x :=
    le_of_tendsto_of_tendsto' (Filter.Tendsto.dist tendsto_const_nhds hl)
      (Filter.Tendsto.dist tendsto_const_nhds hl)
      (fun n => sub_nonpos.mp (EReal.coe_le_coe_iff.mp ((le_iSup _ n).trans k)))
  rw [dist_self] at this
  exact ⟨w (), hw (), dist_eq_zero.mp (le_antisymm this dist_nonneg)⟩

lemma descend_split (f : Step M.world Y) (h : o.On Y.toHSystem)
    {x} (hx : x ∈ D.field j (A ⊗ B)) {u : Y.st j A} {v : Y.st j B}
    (hu : Centered u) (hv : Centered v)
    (he : f.map j x = Y.ten u v) :
    ∃ a ∈ D.field j A, ∃ b ∈ D.field j B, x = M.world.ten a b := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨w,hw,k⟩ := D.beats (.split j A B) (fun _ => x) (fun _ => hx)
    (M.more f h) (advance M f h) (Bool.rec ⟨u,hu⟩ ⟨v,hv⟩)
  rw [score, score, EReal.coe_le_coe_iff] at k
  change _ ≤ dist (f.map j x.1) (Y.ten u v) at k
  rw [he, dist_self] at k
  exact ⟨_,⟨w false,hw false,rfl⟩, _, ⟨w true,hw true,rfl⟩,
    dist_eq_zero.mp (le_antisymm k dist_nonneg)⟩

def further (f : Step M.world Y) (h : o.On Y.toHSystem) : Harvest (M.more f h) where
  pick s := send f '' D.pick s
  good := D.good.image (advance M f h)

lemma further_subset (f : Step M.world Y) (h : o.On Y.toHSystem) :
    (D.further f h).field j A ⊆
      {y | ∃ x, Centered x ∧ f.map j x = y} := by
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact ⟨x.1,x.2,rfl⟩

end Harvest

/-! ### Optima -/
section
variable (X : Anchored P G σ) (t : Finset P)
variable (z : ∀ j, X.st j A)

lemma opt_le (x : X.st none A) :
    phi X t z (X.optimum t z) ≤ phi X t z x :=
  ((X.isAR _).isExpense_expense ..).cone.prox_le _

lemma eq_opt {x : X.st none A}
    (h : phi X t z x ≤ phi X t z (X.optimum t z)) : x = X.optimum t z :=
  ((X.isAR _).isExpense_expense ..).cone.eq_prox_of_le (fun y => h.trans (opt_le X t z y))

lemma centered_opt (hz : ∀ j, Centered (z j)) : Centered (X.optimum t z) := by
  rw [centered_iff]
  refine (((X.isAR _).isExpense_expense t (fun v => z (some v)) (z none)).vol_prox).trans ?_
  simp only [fun j => (hz j).vol_eq_zero, mul_zero, Finset.sum_const_zero,
    neg_zero, sub_self]

variable (w : ∀ j, X.st j B)

lemma phi_ten {x : X.st none A} {y : X.st none B}
    (hx : Centered x) (hy : Centered y) :
    phi X t (fun j => X.ten (z j) (w j)) (X.ten x y) =
      phi X t z x + phi X t w y := by
  have h := X.objective_act t (Functor.Monoidal.μIso X.F A B)
    (fun v => z (some v) ⊗ₛ w (some v))
    (fun _ : Unit => z none ⊗ₛ w none) (x ⊗ₛ y)
  replace h := h.trans (X.objective_ten t _ _ (fun _ : Unit => z none)
    (fun _ => w none) _ _)
  rw [hx.vol_eq_zero, hy.vol_eq_zero, zero_sub, zero_sub, neg_mul_neg,
    sub_self, WithTop.coe_zero, add_zero, expenses_single, expenses_single,
    expenses_single] at h
  exact h

lemma opt_split (hz : ∀ j, Centered (z j)) (hw : ∀ j, Centered (w j))
    {x : X.st none A} {y : X.st none B}
    (hx : Centered x) (hy : Centered y)
    (he : X.optimum t (fun j => X.ten (z j) (w j)) = X.ten x y) :
    X.optimum t (fun j => X.ten (z j) (w j)) = X.ten (X.optimum t z) (X.optimum t w) := by
  symm
  apply eq_opt
  rw [he, phi_ten X t z w (centered_opt X t _ hz) (centered_opt X t _ hw),
    phi_ten X t z w hx hy]
  exact add_le_add (opt_le ..) (opt_le ..)

end

namespace Harvest

variable {M : Model o X} (D : Harvest M) (t : Finset P)
variable {z : ∀ j, M.world.st j A}

lemma opt (hz : ∀ j, z j ∈ D.field j A) :
    M.world.optimum t z ∈ D.field none A := by
  choose a ha e using hz
  obtain rfl : z = fun j => (a j).1 := (funext e).symm
  obtain ⟨w,hw,k⟩ := D.competes (.opt A t) a ha
    (fun _ => ⟨_,centered_opt M.world t _ (fun j => (a j).2)⟩)
  rw [score, score, ext_le_ext] at k
  exact ⟨w (),hw (),eq_opt _ _ _ k⟩

lemma opt_persists (f : Step M.world Y) (h : o.On Y.toHSystem)
    (hz : ∀ j, z j ∈ D.field j A) :
    Y.optimum t (fun j => f.map j (z j)) = f.map none (M.world.optimum t z) := by
  choose a ha e using hz
  obtain rfl : z = fun j => (a j).1 := (funext e).symm
  obtain ⟨w,_,k⟩ := D.beats (.opt A t) a ha (M.more f h) (advance M f h)
    (fun _ => ⟨_,centered_opt Y t _ (fun j => f.centered (a j).2)⟩)
  rw [score, score, ext_le_ext] at k
  symm
  apply eq_opt
  exact (f.phi_le t (fun j => (a j).2) (centered_opt _ _ _ (fun j => (a j).2))).trans
    ((opt_le ..).trans k)

end Harvest

/-! ### Dispatch as Bouquet -/

/-- Criterion on an ornament: after taking a step if necessary, any
state passing the swap test splits into two. -/
def HasSplits (o : Ornament P) (σ : Scale) : Prop :=
  ∀ {G} (X : Anchored P G σ), o.On X.toHSystem →
    ∀ (j : Option P) (A B : Label σ) (x : X.st j (A ⊗ B)), Centered x →
    X.act (flipSnd A B) (X.ten x x) = X.ten x x →
    ∃ (H : Rig) (Y : Anchored P H σ), o.On Y.toHSystem ∧
      ∃ (f : Step X Y) (a : Y.st j A) (b : Y.st j B),
        Centered a ∧ Centered b ∧ f.map j x = Y.ten a b

def HasTurns (o : Ornament P) (σ : Scale) : Prop :=
  ∀ {G} (X : Anchored P G σ), o.On X.toHSystem →
    ∃ (H : Rig) (Y : Anchored P H σ), o.On Y.toHSystem ∧
      ∃ f : Step X Y, Turns f

namespace Harvest
variable {M : Model o X} (D : Harvest M) (sp : HasSplits o σ)
include sp

lemma split {x : M.world.st j (A ⊗ B)} (hx : x ∈ D.field j _)
    (k : M.world.act (flipSnd A B) (M.world.ten x x) = M.world.ten x x) :
    ∃ a ∈ D.field j A, ∃ b ∈ D.field j B, x = M.world.ten a b := by
  obtain ⟨_,_,h,f,_,_,ha,hb,e⟩ := sp M.world M.mark j A B x (D.centered hx) k
  exact D.descend_split f h hx ha hb e

lemma pair_opt (t : Finset P)
    {z : ∀ j, M.world.st j A} {w : ∀ j, M.world.st j B}
    (hz : ∀ j, z j ∈ D.field j A) (hw : ∀ j, w j ∈ D.field j B) :
    M.world.optimum t (fun j => M.world.ten (z j) (w j)) =
      M.world.ten (M.world.optimum t z) (M.world.optimum t w) := by
  obtain ⟨Y,h,⟨d⟩⟩ := double M.world o M.mark
  have hr := fun j => D.tensor (hz j) (hw j)
  obtain ⟨x,hx,y,hy,e⟩ := D.split sp (D.opt t hr)
    (d.swap z w _ t (D.opt_persists t d.toStep h hr))
  exact opt_split M.world t z w (fun j => D.centered (hz j)) (fun j => D.centered (hw j))
    (D.centered hx) (D.centered hy) e

def bouquet : Bouquet M.world where
  set := D.field
  closed := D.closed
  centered := D.centered
  anchor := D.anchor
  mix t := D.blend t
  act e := D.act e
  ten := D.tensor
  scale t := D.dilate t
  spec v := D.spec v
  swap := D.split sp
  opt t := D.opt t
  opt_split t := D.pair_opt sp t

end Harvest

def Compact (o : Ornament P) (X : Anchored P G σ) : Prop :=
  ∀ (I : Type) [Nonempty I] (l : Ultrafilter I) (ms : I → Model o X),
    Nonempty ((tableau o X).Limit l ms)

theorem dispatch (h : o.On X.toHSystem) (sp : HasSplits o σ)
    (turn : HasTurns o σ) (c : Compact o X) :
    ∃ (H : Rig) (Y : Anchored P H σ), o.On Y.toHSystem ∧
      ∃ q : Bouquet Y, (∀ A, HasDyadic (q.set none A)) ∧
      ∃ f : Step X Y, ∀ j A (x : X.st j A), Centered x → f.map j x ∈ q.set j A := by
  have : Nonempty (Model o X) := ⟨⟨G,X,h,.id _⟩⟩
  obtain ⟨M,sets,k⟩ := (tableau o X).exists_robust (fun I l _ ms => by
    have : Nonempty I := l.toFilter.nonempty_of_neBot
    exact c I l ms)
  let D : Harvest M := ⟨sets,k⟩
  obtain ⟨L,U,hu,f,hf⟩ := turn M.world M.mark
  exact ⟨L,U,hu,(D.further f hu).bouquet sp,
    (fun A => (hf A).restrict (D.further_subset f hu)),
    (M.more f hu).first, fun _ _ _ => (D.further f hu).first⟩

end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
