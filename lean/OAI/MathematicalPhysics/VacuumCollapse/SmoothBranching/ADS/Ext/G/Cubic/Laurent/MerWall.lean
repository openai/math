module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.MerTheory

/-!
# Laurent: continuation methods; wall and optics

Interaction orders, then method of propagation from samples,
then collar and optical solutions in appropriate geometries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

/-!
# Laurent: Interaction bookkeeping

A pointwise operator family gets three estimates (`Lyre`):
those for the first three variations. They combine as the
forcing terms of our word equations, with the correct combined
phases and meromorphic orders. Here we abstract over all the
operators; even 'credit', what is required of an input field
for it to have a certain order and phase, is left open (so
it could e.g. involve only restrictions of that field).
-/

section
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

open Probe

variable [Zoom]

variable {X X₀ A U B V : Type} [Reps X X₀]

/-- Credit m for phase φ. -/
abbrev Credit (X A : Type) := ℤ → (K → X → K) → (K → A) → Prop

variable [Add U] [SMul K U] [Tint A U] [Hue U A] [Neg U]
  [AddCommGroup V] [SMul K V] [Prices V] [Tint B V] [Hue V B]
  {B₀ : Type} [Reps B B₀] [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Module KC B]

structure Lyre (S : Samples) (P : Pad X) (C : Credit X A)
    (c : U) (op : X → U → V) : Prop where
  one {φ m f} : C m φ f →
    Sings S P m φ (fun j x => var1 (op x) c (f j))
  two {φ m f ψ n g} : C m φ f → C n ψ g →
    Sings S P (m+n) (φ+ψ) (fun j x => var2 (op x) c (f j) (g j))
  three {φ m f ψ n g χ q h} : C m φ f → C n ψ g → C q χ h →
    Sings S P (m+n+q) (φ+ψ+χ) (fun j x => var3 (op x) c (f j) (g j) (h j))

variable {d : Day}

/-- Contribution of lower interactions to a word. -/
def rest (p : Packet d) (c : U) (op : X → U → V) (pr : Reply KC → A)
    (w : Word) (j : K) (x : X) : B :=
  (w.feed (p.r j)).coeff (p.reply w j) pr (op x) c -
  var1 (op x) c (pr (p.reply w j))

/-- Earlier words, in the nonlinear forcing. -/
def Word.Before (v w : Word) := v.len < w.len ∧ (w = .soft → v.Pure)

namespace Lyre

/-- Credit sought on earlier words. -/
def lower (m n : ℤ) : Word → ℤ
  | .leg .. => m
  | _ => n

/-- Force order obtained from lower credit. -/
def upper (m n : ℤ) : Word → ℤ
  | .leg .. => 0
  | .pair .. => m+m
  | _ => m+n

variable [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable {p : Packet d} {P : Pad X} {C : Credit X A} {c : U} {op : X → U → V}
  (l : Lyre p.S P C c op)

include l

omit [Neg U] in
theorem triple (π : X → KV 4) (pr : Reply KC → A)
    (s : Fin 3 → Bool) {m n} (hn : n ≤ m+m)
    (hu : ∀ i, C m (fun j x => p.phase (.leg i (s i)) j (π x))
      (fun j => pr ((p.r j).leg i (s i))))
    (hv : ∀ i, C n (fun j x => p.phase (.pair i (s (i+1)) (s (i+2))) j (π x))
      (fun j => pr ((p.r j).pair i (s (i+1)) (s (i+2))))) :
    Sings p.S P (m+n) (fun j x => ∑ i, p.legPhase i (s i) j (π x))
      (fun j x => Feed.triple (op x) c
        (pr ∘ fun i => (p.r j).leg i (s i))
        (pr ∘ fun i => (p.r j).pair i (s (i+1)) (s (i+2)))) := by
  refine Sings.add (((l.three (hu 0) (hu 1) (hu 2)).mono (by omega)).phase ?_) ?_
  · intro j _ x _
    rw [Fin.sum_univ_three]
    rfl
  · refine Sings.sum fun i _ => (l.two (hu i) (hv i)).phase fun j _ x _ => ?_
    exact (Word.cyc (fun k => p.legPhase k (s k) j (π x)) i).symm

variable [IsScalarTower K KC B] [SMulCommClass K KC B] [PriceSMul KC B]
variable [Catalyst.Theory]

/-- Force estimate using only earlier credit. -/
theorem rest_order (π : X → KV 4) (pr : Reply KC → A)
    (t : ∀ s, Order p.S P 0 (fun _ x => KC.wave (p.total s (π x))))
    {m n} (hn : n ≤ m+m)
    (w : Word) (h : ∀ v : Word, v.Before w →
      C (lower m n v) (fun j x => p.phase v j (π x)) (fun j => pr (p.reply v j))) :
    Sings p.S P (upper m n w) (fun j x => p.phase w j (π x)) (rest p c op pr w) := by
  cases w with
  | leg i s =>
    exact Sings.zero.congr fun _ _ _ _ => (sub_self _).symm
  | pair i s s' =>
    exact (l.two
      (h (.leg (i+1) s) ⟨by simp [Word.len], fun _ => trivial⟩)
      (h (.leg (i+2) s') ⟨by simp [Word.len], fun _ => trivial⟩)).congr
        fun _ _ _ _ => (add_sub_cancel_left ..).symm
  | mixed i s =>
    let r := Triad.split i s
    have a := l.triple π pr r hn
      (fun j => h (.leg j (r j)) ⟨by simp [Word.len], fun _ => trivial⟩)
      (fun j => h (.pair j (r (j+1)) (r (j+2))) ⟨by simp [Word.len], by simp⟩)
    refine (a.phase ?_).congr fun _ _ _ _ => (add_sub_cancel_left ..).symm
    intro j _ x _
    exact (Word.phase_mixed (fun k b => p.legPhase k b j (π x)) i s).symm
  | soft =>
    let g j x s := Feed.triple (op x) c
      (pr ∘ fun i => (p.r j).leg i s)
      (pr ∘ fun i => (p.r j).pair i s s)
    refine (Sings.sum (s := Finset.univ) (v := g) (fun s _ => ?_)).congr
      fun _ _ _ _ => (add_sub_cancel_left ..).symm
    refine (l.triple π pr (fun _ => s) hn
      (fun j => h (.leg j s) ⟨by simp [Word.len], fun _ => trivial⟩)
      (fun j => h (.pair j s s) ⟨by simp [Word.len], fun _ => show s = s from rfl⟩)).retune ?_
    refine (t s).congr fun j _ x _ => ?_
    change _ = KC.wave ((∑ i, p.legPhase i s j (π x)) - 0)
    rw [sub_zero, p.sum_legPhase]

end Lyre
end

section
open ZoomCalc Letter
open scoped FastInstances FastAdd

variable [Zoom]

/-! ## Through nonlinear tubes -/

variable {X X₀ : Type} {S : Samples}

private def cost (S : Samples) (φ : K → X → K) (m : ℤ) (j : K) (x : X) : KC :=
  KC.wave (φ j x) * KC.ofK (S.a j ^ m)

private theorem cost_add {j} (hj : j ∈ S.set) (φ ψ : K → X → K) (m n x) :
    cost S (φ+ψ) (m+n) j x = cost S φ m j x * cost S ψ n j x := by
  simp only [cost, Pi.add_apply, KC.wave_add, zpow_add₀ (S.ne hj), KC.ofK_mul]
  exact mul_mul_mul_comm ..

variable [Reps X X₀] {P : Pad X}

private theorem sings_iff {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]
    [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
    {m} {φ} {f : K → X → A} :
    Sings S P m φ f ↔ ∃ (q : ℝ) (g : K × X → A), Fringe (disk.prod P) q g ∧
      ∀ j ∈ S.set, ∀ x ∈ P.s, f j x = cost S φ m j x • g (S.t j,x) := by
  have e (c : K) (a : A) : KC.ofK c • a = c • a := algebraMap_smul KC c a
  constructor
  · intro h
    obtain ⟨_,_,u⟩ := h.order.extend
    refine ⟨_,_,u.fringe, fun j hj x hx => ?_⟩
    rw [cost, ← wave_amp φ f, u.sample hj hx, mul_smul, e]
    rfl
  · rintro ⟨_,g,F,h⟩
    refine Extends.order (F := Function.curry g) ⟨F,fun {j} hj x hx => ?_⟩
    rw [amp, h j hj x hx, smul_smul, cost, ← mul_assoc, ← KC.wave_add,
      neg_add_cancel, KC.wave_zero, one_mul, e]
    rfl

variable {V V₀ : Type} [Reps V V₀] [Prices V] [Arcs V] [AddCommGroup V] [Module K V]
  [Cart V] [AddCommGroup V₀] [Module ℝ V₀] [RepsCart V V₀]
  {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [AddCommGroup B] [Module K B]
  [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [Module KC B] [IsScalarTower K KC B]
  [Hue V B] [Tint B V] [Tint.Plus B V] [Tint.Via K B V] [Tint.Priced B V] [Tint.Turns B V]
variable [ArcTheory]

section

variable {U U₀ : Type} [Reps U U₀] [Prices U] [Arcs U] [AddCommGroup U] [Module K U]
  [Cart U] [AddCommGroup U₀] [Module ℝ U₀] [RepsCart U U₀]
  {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [Module KC A] [IsScalarTower K KC A]
  [Hue U A] [Tint A U] [Tint.Plus A U] [Tint.Via K A U] [Tint.Priced A U] [Tint.Turns A U]

variable {y : X → U} {op : X → U → V} {f g h : K → X → A}
variable {m n q : ℤ} {φ ψ χ : K → X → K}

theorem Sings.var1 (t : Tube P y op) (a : Sings S P m φ f) :
    Sings S P m φ (fun j x => G.var1 (op x) (y x) (f j x)) := by
  obtain ⟨_,_,fa,ea⟩ := sings_iff.mp a
  refine sings_iff.mpr ⟨_,_,(t.comp (Q := disk.prod P) .right).fringe.var1
    (f := fun a => op a.2) (y := fun a => y a.2) fa, ?_⟩
  intro j hj x hx
  dsimp only
  rw [ea j hj x hx, (t.sleeve hx).holAt.var1_linear.map_smul]

theorem Sings.var2 (t : Tube P y op) (a : Sings S P m φ f) (b : Sings S P n ψ g) :
    Sings S P (m+n) (φ+ψ) (fun j x => G.var2 (op x) (y x) (f j x) (g j x)) := by
  obtain ⟨_,_,fa,ea⟩ := sings_iff.mp a
  obtain ⟨_,_,fb,eb⟩ := sings_iff.mp b
  refine sings_iff.mpr ⟨_,_,(t.comp (Q := disk.prod P) .right).fringe.var2
    (f := fun a => op a.2) (y := fun a => y a.2) fa fb, ?_⟩
  intro j hj x hx
  have t' := (t.sleeve hx).holAt
  dsimp only
  rw [ea j hj x hx, eb j hj x hx, cost_add hj,
    (t'.var2_left _).map_smul, (t'.var2_right _).map_smul, smul_smul]

theorem Sings.var3 (t : Tube P y op) (a : Sings S P m φ f) (b : Sings S P n ψ g)
    (c : Sings S P q χ h) :
    Sings S P (m+n+q) (φ+ψ+χ)
      (fun j x => G.var3 (op x) (y x) (f j x) (g j x) (h j x)) := by
  obtain ⟨_,_,fa,ea⟩ := sings_iff.mp a
  obtain ⟨_,_,fb,eb⟩ := sings_iff.mp b
  obtain ⟨_,_,fc,ec⟩ := sings_iff.mp c
  refine sings_iff.mpr ⟨_,_,(t.comp (Q := disk.prod P) .right).fringe.var3
    (f := fun a => op a.2) (y := fun a => y a.2) fa fb fc, ?_⟩
  intro j hj x hx
  have t' := (t.sleeve hx).holAt
  dsimp only
  rw [ea j hj x hx, eb j hj x hx, ec j hj x hx, cost_add hj, cost_add hj,
    (t'.var3_left _ _).map_smul, (t'.var3_middle _ _).map_smul,
    (t'.var3_right _ _).map_smul, smul_smul, smul_smul]

variable {R D : Type} [Add R] [SMul K R] [Tint D R] [Hue R D]

/-- Check credit via a family of input jets. -/
theorem Lyre.of_tube (t : Tube P y op)
    {c : R} {F : X → R → V} {C : Credit X D}
    (J : X → D → A) (Ready : X → D → Prop)
    (feed : ∀ {m φ u}, C m φ u → Sings S P m φ (fun j x => J x (u j)))
    (reg : ∀ {m φ u}, C m φ u → ∀ {j}, j ∈ S.set → ∀ {x}, x ∈ P.s → Ready x (u j))
    (first : ∀ {x u}, x ∈ P.s → Ready x u →
      var1 (F x) c u = var1 (op x) (y x) (J x u))
    (second : ∀ {x u v}, x ∈ P.s → Ready x u → Ready x v →
      var2 (F x) c u v = var2 (op x) (y x) (J x u) (J x v))
    (third : ∀ {x u v w}, x ∈ P.s → Ready x u → Ready x v → Ready x w →
      var3 (F x) c u v w = var3 (op x) (y x) (J x u) (J x v) (J x w)) :
    Lyre S P C c F where
  one a := (Sings.var1 t (feed a)).congr fun _ hj _ hx => (first hx (reg a hj hx)).symm
  two a b := (Sings.var2 t (feed a) (feed b)).congr fun _ hj _ hx =>
    (second hx (reg a hj hx) (reg b hj hx)).symm
  three a b d := (Sings.var3 t (feed a) (feed b) (feed d)).congr fun _ hj _ hx =>
    (third hx (reg a hj hx) (reg b hj hx) (reg d hj hx)).symm

end

/-! ### Paying for derivatives -/

variable [ElemTheory]

section
variable {M : Mesh (KV 4)}
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A] [PriceSMul KC A]

structure Bond (S : Samples) (M : Mesh (KV 4)) (m : ℤ) (φ : K → KV 4 → K)
    (f : K → KV 4 → A) : Prop where
  phase : Order S M.pad (-2) φ
  value : Sings S M.pad (m+4) φ f

variable {m : ℤ} {φ : K → KV 4 → K} {f : K → KV 4 → A}

theorem Bond.bundle (h : Bond S M m φ f) (c : M.Cozy) :
    Sings S M.pad m φ (fun j x => Letter.bundle x (f j)) :=
  (h.value.mono (by omega)).pair (.pair
    (.pi fun _ => (h.value.diff c h.phase _).mono (by omega))
    (.pi fun _ => .pi fun _ => ((h.value.diff c h.phase _).diff c h.phase _).mono (by omega)))

omit [PriceSMul KC A] in
theorem Bond.reg (h : Bond S M m φ f) (c : M.Cozy)
    {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) :
    HolAt (f j) x := h.value.holAt c h.phase hj hx

end

structure Ticket (S : Samples) (M : Mesh (TS K)) (s : Stage) (m : ℤ)
    (φ : K → TS K → K) (f : K → OptFields KC) : Prop where
  phase : Order S M.pad (-2) φ
  metric : Sings S M.pad m φ (fun j x => (f j).1 (s.booth.seat x))
  optic : Sings S M.pad (m+2) φ (fun j => (f j).2)

variable {M : Mesh (TS K)} {s : Stage} {m : ℤ} {φ : K → TS K → K} {f : K → OptFields KC}

theorem Ticket.bundle (h : Ticket S M s m φ f) (c : M.Cozy) :
    Sings S M.pad m φ (fun j x => bundleOpt s x (f j)) :=
  have D v := (h.optic.diff c h.phase v).mono (show m ≤ _ by omega)
  h.metric.pair ((D _).pair (.pair (.pi fun _ => D _) (.pi fun _ => D _)))

theorem Ticket.reg (h : Ticket S M s m φ f) (c : M.Cozy)
    {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) :
    HolAt (f j).2 x := h.optic.holAt c h.phase hj hx

end

section
open ZoomCalc Letter Probe
open scoped FastInstances FastAdd

variable [Zoom]

/-! ### The lyres used in propagation -/

namespace Tune

abbrev yy (d : Day) (x : KV 4) (u : KV 4 → Paint K) := d.seed.drum.wave d.seed.ink u x

abbrev fabric (d : Day) (x : KV 4) (u : KV 4 → Paint K) := d.seed.drum.fabric u x

abbrev ein (x : KV 4) (g : KV 4 → Sq 4 K) := WAction.B omega g x

abbrev opt (d : Day) (x : TS K) (u : OptFields K) :=
  d.booth.kl u.1 u.2 d.seed.hi x

end Tune

variable {d : Day}

structure Studio (p : Packet d) : Prop where
  yy : Lyre p.S p.yard.pad (Bond p.S p.yard) d.y (Tune.yy d)
  fabric : Lyre p.S p.yard.pad (Bond p.S p.yard) d.y (Tune.fabric d)
  ein : Lyre p.S p.ice.pad (Bond p.S p.ice) d.g Tune.ein
  opt : Lyre p.S p.reel.pad (Ticket p.S p.reel d.toStage) (d.g, d.seed.a) (Tune.opt d)

end

/-!
# Laurent: Lifting through single-mode equations

Use two widths: broad disks `M` for existence
in the family, smaller `N` where we know regularity at the
samples. The uniqueness in `N` transfers a solution in `M` to
agreements at samples, proving the meromorphic order.

Auxiliaries permit each mode to operate in its own support.
The locality argument uses that the operator vanishes where
the input does, plus some stability of supports, e.g. under
wall retraction.
-/

section
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

namespace Lift

open Mono Filter

variable {X X₀ Y Y₀ Z Z₀ : Type}
variable {S : Samples}

/-- Spacetime support W; work through disk, regularly at least for t ≠ 0. -/
abbrev desk (M : Mesh X) (W : Set X) : Desk K X :=
  ⟨disk, M, Prod.snd ⁻¹' W, {t | dilate t ≠ 0}⟩

variable {M N : Mesh X} {W : Set X}

theorem reg {j} (hj : j ∈ S.set) : S.t j ∈ (desk M W).Reg :=
  ⟨S.mem hj, show dilate (S.t j) ≠ 0 from S.dilate_t j ▸ S.ne hj⟩

variable [Prices X] [Sub X]

structure Lane (M N : Mesh X) (W : Set X) : Prop where
  sub : N ≤ M
  cover : M.s ⊆ N.s
  cozy : M.Cozy
  sat : M.Sat W

variable [Reps X X₀] [Arcs X]
  [Reps Y Y₀] [Prices Y] [Arcs Y] [AddCommGroup Y] [Module K Y] [Module KC Y]
  [Reps Z Z₀] [Prices Z] [Arcs Z] [AddCommGroup Z] [Module K Z] [Module KC Z]

structure Dual (M N : Mesh X) (W : Set X)
    (E : K → (X → Y) → (X → Z) → Prop) : Prop extends Lane M N W where
  wide : Key (desk M W) E
  narrow : Key (desk N W) E

/-- At samples: some regularity in N; support W. -/
def Thin (S : Samples) (N : Mesh X) (W : Set X) (h : K → X → Z) : Prop :=
  ∀ j ∈ S.set, ∃ q, Hem N.pad W q (h j)

variable {m : ℤ}
variable [IsScalarTower K KC Y] [IsScalarTower K KC Z]
  [Cart Y] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

section
variable [ArcTheory] [Catalyst.Theory]

theorem Dual.order {E : K → (X → Y) → (X → Z) → Prop}
    (d : Dual M N W E)
    {f : K → X → Y} {h : K → X → Z}
    (src : Order S M.pad m f)
    (supp : ∀ j ∈ S.set, ∀ x ∈ M.s, x ∉ W → f j x = 0)
    (old : Thin S N W h)
    (eqn : ∀ j ∈ S.set, E (S.t j) (f j) (h j)) :
    Order S M.pad m h := by
  obtain ⟨p,F,r⟩ := src.extend
  obtain ⟨H,t,w⟩ := d.wide.solve (f := F) (r.hem supp)
  refine Extends.order (F := H) ⟨t.toFringe, fun {j} hj x hx => ?_⟩
  rw [← algebraMap_smul KC (S.a j ^ m)]
  obtain ⟨_,u⟩ := old j hj
  refine d.narrow.scaled (reg hj) (q := p-10) ?_ u (w _ (reg hj)) (eqn _ hj)
    (algebraMap K KC (S.a j ^ m)) ?_ (d.cover hx)
  · exact (t.fixLeft (S.mem hj)).restrict (Mesh.pad_mono d.sub)
  · intro y hy
    rw [Pi.smul_apply, algebraMap_smul]
    exact r.sample hj (d.sub.1 hy)
end

def Silent (L : (X → Z) → X → Y) : Prop :=
  ∀ ⦃h x⦄, (∀ᶠ y in nhdsZ x, h y = 0) → L h x = 0

section
variable {Φ φ : K → X → K} {L : (X → Z) → X → Y} {u : K → X → Z}

omit [Module K Z] [IsScalarTower K KC Z] in
theorem Lane.hush (d : Lane M N W) (o : Thin S N W (amp φ u))
    {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) (hn : x ∉ W) :
    ∀ᶠ y in nhdsZ x, u j y = 0 := by
  obtain ⟨_,v⟩ := o j hj
  filter_upwards [d.cozy.nhds hx] with y hy
  rw [← wave_amp φ u, v.vanish (d.cover (d.cozy.sub hx hy)) (mt (d.sat hx hy).mp hn), smul_zero]

theorem Dual.solve [ArcTheory] [Catalyst.Theory]
    (d : Dual M N W (fun t => Phased M.s (Φ t) L))
    (e : ∀ j, Φ (S.t j) = φ j)
    (s : Silent L)
    (old : Thin S N W (amp φ u))
    (src : Sings S M.pad m φ (fun j => L (u j))) :
    Sings S M.pad m φ u := by
  refine d.order src.order (fun _ hj _ hx hn => ?_) old fun j _ x _ => ?_
  · rw [amp, s (d.hush old hj hx hn), smul_zero]
  · simp only [e, wave_amp]

end

omit [Prices Z] [Arcs Z] [Module K Z] [IsScalarTower K KC Z] in
theorem yy [Bins Z] [Binned Z] (l : Coeff Z) : Silent l.yy :=
  fun _ _ => (Waves.cooks_YY (o := Oven.max Unit _) (A := Z)
    (g := fun _ => colorM l.g) (j := fun _ => l.j) (k := fun _ => l.k)
    (p := 0) (q := 0) (r := 0)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)).of_eventually_zero ()

theorem opt (V) : Silent (Opt V) :=
  fun _ _ => (cooks_opt (o := Oven.max Unit _) (V := fun _ => V) (p := 0)
    trivial (fun _ => trivial) (fun _ => trivial)).of_eventually_zero ()

theorem aug (g T) : Silent (Waves.Aug g T) := by
  have f : Waves.Fetch (Oven.max Unit _) 0 (fun _ => g) :=
    ⟨le_rfl, le_rfl, fun _ => trivial, fun _ => trivial⟩
  exact fun _ _ => (f.aug (T := fun _ => T) (fun _ => trivial)).of_eventually_zero ()

end Lift

namespace Lift
open Mono Filter Cache

/-! ### Cauchy operators -/

variable {S : Samples} {M N : Mesh (KV 4)} {W : Set (KV 4)} {m : ℤ}
variable {Y Y₀ : Type} [Reps Y Y₀] [Prices Y] [Arcs Y] [AddCommGroup Y]
  [Module K Y] [Cart Y]

theorem trace : Silent (traceZ (B := Y)) := by
  intro h x e
  unfold traceZ
  change h =ᶠ[nhdsZ x] fun _ => 0 at e
  rw [difZ_congr e, eq_of_eventuallyEq_nhdsZ e, difZ_const]
  rfl

variable [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [Bins Y] {l : Coeff Y}
variable [ArcTheory] [Catalyst.Theory]

theorem Dual.soft (d : Dual M N Set.univ (fun _ => SoftWall M.s l))
    {u : K → KV 4 → Y}
    (old : ∀ j ∈ S.set, ∃ q, Fringe N.pad q (u j))
    (src : Order S M.pad m (fun j => l.yy (u j)))
    (data : Order S M.pad m (fun j x => traceZ (u j) (atWall x))) :
    Order S M.pad m u := by
  refine d.order (src.pair data) (fun _ _ _ _ h => (h trivial).elim) ?_
    (fun _ _ => ⟨fun _ _ => rfl, fun _ _ hz => by simp only [wall_fixed hz]⟩)
  intro j hj
  obtain ⟨_,v⟩ := old j hj
  exact ⟨_,v,fun _ h => (h trivial).elim⟩

theorem Dual.pure [Binned Y]
    {Φ φ : Bool → K → KV 4 → K}
    (d : Dual M N W (fun t => PureWall M.s l (fun s => Φ s t)))
    (r : ∀ ⦃x⦄, x ∈ M.s → x ∉ W → atWall x ∈ M.s ∧ atWall x ∉ W)
    (e : ∀ s j, Φ s (S.t j) = φ s j)
    {u : Bool → K → KV 4 → Y}
    (old : ∀ s, Thin S N W (amp (φ s) (u s)))
    (src : ∀ s, Sings S M.pad m (φ s) (fun j => l.yy (u s j)))
    (data : Sings S M.pad m (fun j x => φ true j (atWall x)) (fun j x =>
      traceZ (u true j) (atWall x) + traceZ (u false j) (atWall x)))
    (s' : Bool) :
    Sings S M.pad m (φ s') (u s') := by
  have a : Order S M.pad m (fun j x s => amp (φ s) (fun i => l.yy (u s i)) j x) :=
    .pi fun s => (src s).order
  refine (d.order (h := fun j x s => amp (φ s) (u s) j x) (a.pair data.order) ?_ ?_ ?_).apply s'
  · intro j hj x hx hn
    obtain ⟨hy,hi⟩ := r hx hn
    refine Prod.ext (funext fun s => ?_) ?_
    · simp only [amp, yy l (d.hush (old s) hj hx hn), smul_zero]
      rfl
    · simp only [amp, Lift.trace (d.hush (old true) hj hy hi),
        Lift.trace (d.hush (old false) hj hy hi), add_zero, smul_zero]
      rfl
  · intro j hj
    obtain ⟨p,v⟩ := old false j hj
    obtain ⟨q,w⟩ := old true j hj
    exact ⟨min p q, .pi (fun | false => v.mono (min_le_left ..) | true => w.mono (min_le_right ..))⟩
  · intro j _
    refine ⟨fun s x _ => ?_, fun x _ hz => ?_⟩
    · simp only [e, wave_amp]
    · simp only [e, amp, wall_fixed hz, smul_smul, ← KC.wave_add, add_neg_cancel,
        KC.wave_zero, one_smul]

end Lift

namespace Lift

/-! ### Optical gain

For a transport solution at noncharacteristic symbol we
gain *two* orders after removing the oscillation.
-/

open Mono

variable [ArcTheory] [ElemTheory] [Catalyst.Theory]
variable {S : Samples} {M N : Mesh (TS K)} {W : Set (TS K)}
variable {Φ φ : K → TS K → K} {V : TS K → TS K}
  {μ : K → K} {d : K → TS K → K}
  {u : K → TS K → KC}

theorem Dual.optical (r : Dual M N W (fun t => Phased M.s (Φ t) (Opt V)))
    (cert : Optical (desk M W) (fun _ => V) Φ μ d)
    (e : ∀ j, Φ (S.t j) = φ j)
    (phase : Order S M.pad (-2) φ)
    (scale : PointOrder S 2 (fun j => μ (S.t j)))
    (old : Thin S N W (amp φ u))
    (src : Sings S M.pad 0 φ (fun j => Opt V (u j))) :
    Sings S M.pad 2 φ u := by
  have lo := r.solve e (opt V) old src
  refine lo.order.of_point fun x hx => ?_
  by_cases hw : x ∈ W
  swap
  · refine Order.zero.congr fun j hj _ _ => ?_
    exact ((old j hj).choose_spec.vanish (r.cover hx) hw).symm
  have inv : PointOrder S 0 (fun j => (d (S.t j) x)⁻¹) := by
    refine Extends.order (p := -0.005) (F := fun t _ => (d t x)⁻¹) ⟨?_,fun _ _ _ => by
      simp only [zpow_zero, one_smul]⟩
    exact cert.inverse.has.comp ((Pad.Map.left.pair (.const hx)).cut (fun _ _ => hw))
  have seek := (src.order.point hx).sub ((lo.order.diff r.cozy (V x)).point hx)
  refine (inv.ofK.mul ((Order.const (-KC.I)).mul (scale.ofK.mul seek))).congr fun j hj _ _ => ?_
  dsimp only
  rw [amp, opt_eq (lo.holAt r.cozy phase hj hx), lo.diff_eq r.cozy phase hj hx,
    add_sub_cancel_right, smul_eq_mul]
  have ds := cert.exact_symbol _ (reg hj) x hx hw
  simp only [e] at ds
  have nz := cert.inverse.nonzero (S.t j) (S.mem hj) x hx hw
  calc
    _ = KC.ofK ((d (S.t j) x)⁻¹) * (-(KC.I * KC.I) * KC.ofK (d (S.t j) x) * amp φ u j x) := by
      congr 1
      rw [ds]
      simp only [KC.ofK_mul, KC.ofK_ofNat]
      ring
    _ = _ := by
      rw [KC.I_mul_I, neg_neg, one_mul, ← mul_assoc, ← KC.ofK_mul, inv_mul_cancel₀ nz,
        KC.ofK_one, one_mul]

end Lift
end

/-!
# Laurent: Continuation at the wall

We propagate meromorphic order through the collar color wave.
The characteristic words (`Pure`: pure, nonempty legs) need a wall pair system.
Mixed-phase words use a simpler inhomogeneous solo
solver. The mixed wall traces are needed to restore
pure Cauchy data. We proceed leaf first; for
each length we find mixed orders before pure ones. Soft
is the final combined Cauchy system.

All keys use *folded* phases (null or non-null
carrier); nonlinear order and trace computations use
the unfolded phases, which differ at worst by
a slowly modulated total.
-/

section
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

namespace WallMer
open Probe Lift Mono Cache

/-! ## Signed letters -/

/-- Proper pure word given the phase direction: letter (+) or opposite pair (-). -/
def tag (i : Fin 3) (b s : Bool) : Word :=
  if b then .leg i s else .pair i s s

theorem tagged (i b s) : (tag i b s).Pure := by
  cases b
  · exact Eq.refl s
  · exact trivial

theorem tags {w : Word} (hw : w.Pure) : ∃ i b s, w = tag i b s := by
  cases w with
  | leg i s => exact ⟨i,true,s,rfl⟩
  | pair i s t =>
    change s = t at hw
    subst t
    exact ⟨i,false,s,rfl⟩
  | _ => exact False.elim hw

variable [Zoom] {d : Day} (p : Packet d)

def tone (w : Word) (t : K) (x : KV 4) :=
  w.fold fun i s => p.note i s (dilate t) x

theorem sample (w j) : tone p w (p.S.t j) = p.fold w j := by
  funext x
  rw [tone,p.S.dilate_t]
  rfl

theorem tone_yes (i s t) : tone p (tag i true s) t = p.note i s (dilate t) := rfl

theorem tone_no (i s t) : tone p (tag i false s) t = -p.note i s (dilate t) := by
  funext x
  exact ite_eq_left (rfl : s = s)

def lamp (s : Bool) : Set (KV 4) := {x | d.playing s p.m.chord x}

theorem lamp_tag {i b s x} (h : p.lit (tag i b s) x) : x ∈ lamp p s := by
  cases b
  · exact h _ (.inl rfl)
  · exact h _ rfl

/-! ## Wave solving environment -/

abbrev H := Coeff (Paint KC)
abbrev narrow := Band.solo.space Yard

structure Keys (l : H) : Prop where
  soft : Dual p.yard narrow Set.univ (fun _ => SoftWall Yard l)
  pair (i b) : Dual p.yard narrow (lamp p true)
    (fun t => PureWall Yard l (fun s => tone p (tag i b s) t))
  mixed (w : Word) (hw : ¬ w.Pure) (hn : w ≠ .soft) : Dual p.yard narrow (lamp p true)
    (fun t => Phased Yard (tone p w t) l.yy)
  lamp_eq {x} (hx : x ∈ Yard) (s) : x ∈ lamp p s ↔ x ∈ lamp p true
  lamp_wall {x} (hx : x ∈ Yard) : atWall x ∈ lamp p true → x ∈ lamp p true

abbrev yp (w : Word) (j : K) := (p.reply w j).y

structure Kit (l : H) : Prop extends Studio p, Keys p l where
  linear {j} (hj : j ∈ p.S.set) (w) {x} (hx : x ∈ Yard) :
    var1 (Tune.yy d x) d.y (yp p w j) = l.yy (yp p w j) x
  initial (i) : Sings p.S p.yard.pad (-4) (fun j x => p.legPhase i true j (atWall x))
    (fun j x => tint (fun f => d.seed.drum.initial 0 f (atWall x)) (p.pot i j))

/-! ## Stripped regularity and continuation steps -/

omit [Zoom] in
theorem any_leg (w : Word) (hw : w ≠ .soft) : w.legs.Nonempty := by
  cases w with
  | leg _ s => exact ⟨s,rfl⟩
  | pair _ s _ => exact ⟨s, .inl rfl⟩
  | mixed => exact ⟨true,trivial⟩
  | soft => exact (hw rfl).elim

abbrev Song (w : Word) (m : ℤ) := Sings p.S p.yard.pad m (p.phase w) (yp p w)

abbrev Force (l : H) (w : Word) (m : ℤ) :=
  Sings p.S p.yard.pad m (p.phase w) (fun j => l.yy (yp p w j))

abbrev cue (w : Word) (j : K) (x : KV 4) :=
  traceZ (yp p w j) (atWall x)

variable {p} {m : ℤ} {l : H}
variable [Catalyst.Theory] [Clef]

namespace Kit
variable (k : Kit p l)
include k

theorem thin (w : Word) (hw : w ≠ .soft) :
    Thin p.S narrow (lamp p true) (amp (p.fold w) (yp p w)) := by
  intro j hj
  obtain ⟨s,hs⟩ := any_leg w hw
  refine ⟨_,(p.strip_fold hj w).wall.fst, fun {x} hx hn => ?_⟩
  have e : yp p w j x = 0 := congrArg Prod.fst (p.dark_wall hj hx
    (fun a => hn ((k.lamp_eq hx s).mp (a s hs))))
  rw [amp,e,smul_zero]

variable [ArcTheory]

theorem together [SpoolTheory]
    (i b) (src : ∀ s, Force p l (tag i b s) m)
    (data : Sings p.S p.yard.pad m (fun j x => p.phase (tag i b true) j (atWall x))
      (fun j x => cue p (tag i b true) j x + cue p (tag i b false) j x))
    (s) :
    Song p (tag i b s) m := by
  have r := Mesh.pad_mono p.yard_le
  have a := (k.pair i b).pure
    (fun _ hx hn => ⟨p.map_wall.maps hx, mt (k.lamp_wall hx) hn⟩)
    (fun s => sample p _)
    (fun s => k.thin (tag i b s) (by cases b <;> simp [tag]))
    (fun s => (src s).retune ((p.phase_vs_fold _).restrict r))
    (data.retune (((p.phase_vs_fold _).restrict r).comp p.map_wall))
    s
  exact a.retune ((p.fold_vs_phase _).restrict r)

theorem alone (w : Word) (hw : ¬ w.Pure) (hn : w ≠ .soft)
    (src : Force p l w m) : Song p w m := by
  have r := Mesh.pad_mono p.yard_le
  exact ((k.mixed w hw hn).solve (sample p w) (Lift.yy l) (k.thin w hn)
    (src.retune ((p.phase_vs_fold w).restrict r))).retune ((p.fold_vs_phase w).restrict r)

omit [Clef] in
theorem soft_case (src : Force p l .soft m)
    (data : Sings p.S p.yard.pad m (fun _ _ => 0) (cue p .soft)) :
    Song p .soft m :=
  Sings.zero_phase.mpr (k.soft.soft (fun _ hj => ⟨_, (p.book _ hj).soft.regular.wall.fst⟩)
    (Sings.zero_phase.mp src) (Sings.zero_phase.mp data))

end Kit

/-! ## Forcing and trace order -/

/-- Metric credit reached. -/
def gain : Word → ℤ
  | .leg .. => -14
  | .pair .. => -34
  | _ => -54

abbrev Paid (p : Packet d) (w) := Song p w (gain w + 4)
abbrev Earlier (p : Packet d) (w : Word) := ∀ v : Word, v.len < w.len → Paid p v

theorem Paid.bond {w} (a : Paid p w) :
    Bond p.S p.yard (gain w) (p.phase w) (yp p w) :=
  ⟨(p.phase_tempo_yard w).order,a⟩

theorem Earlier.lower {w} (a : Earlier p w) (v : Word) (hv : v.Before w) :
    Bond p.S p.yard (Lyre.lower (-14) (-34) v) (p.phase v) (yp p v) := by
  have e : Lyre.lower (-14) (-34) v = gain v := by
    cases v <;> try rfl
    all_goals cases w <;> simp [Word.Before,Word.len] at hv
  exact e.symm ▸ (a v hv.1).bond

omit [Catalyst.Theory] in
theorem total (p : Packet d) (s) :
    Order p.S p.yard.pad 0 (fun _ x => KC.wave (p.total s x)) :=
  .fixed ((p.pitch.total s).restrict (Mesh.pad_mono p.yard_le))

theorem Kit.force (k : Kit p l) {w} (a : Earlier p w) :
    Force p l w (Lyre.upper (-14) (-34) w) := by
  refine (k.yy.rest_order id Reply.y (total p) (by decide) w a.lower).neg.congr
    fun _ hj _ hx => ?_
  rw [← k.linear hj w hx, rest, neg_sub]
  exact sub_eq_self.mpr ((p.rows hj w).wave _ hx)

variable [SpoolTheory] [ArcTheory] [ElemTheory]

theorem Song.wall {w} (a : Song p w m) :
    Sings p.S p.yard.pad (m-2) (fun j x => p.phase w j (atWall x)) (cue p w) := by
  refine ((a.mono (show m-2 ≤ m by omega)).pair
    (g := fun j x => difZ (yp p w j) x (-AxK.dr x)) ?_).comp p.map_wall
  have b := p.beltYard
  have c := (p.phase_tempo_yard w).order
  let e := Pi.basisFun K (Fin 4)
  have v (i) : Sings p.S p.yard.pad (m-2) (p.phase w)
      (fun j x => (-AxK.dr x) i • difZ (yp p w j) x (e i)) :=
    ((a.diff b.cozy c _).real_smul (.fixed (b.fringe_dr.neg.apply i))).mono (zero_add _).ge
  refine (Sings.sum (s := Finset.univ) (fun i _ => v i)).congr fun _ hj x hx => ?_
  have h := a.holAt b.cozy c hj hx
  have r : ∑ i, (-AxK.dr x) i • e i = -AxK.dr x := by
    simpa [e] using e.sum_equivFun (-AxK.dr x)
  simp only [← h.difZ_dir_smul, ← h.difZ_dir_sum, r]

/-! ## Solving word-by-word -/

namespace Kit
variable (k : Kit p l)
include k

section
omit [ElemTheory]

theorem leg (i s) : Paid p (.leg i s) := by
  refine k.together i true (m := -10) (fun t => ?_) ?_ s
  · have a : Earlier p (.leg i t) := fun v h => by cases v <;> simp [Word.len] at h
    exact (k.force a).mono (show -10 ≤ (0 : ℤ) by decide)
  · exact ((Sings.zero.pair (k.initial i)).mono (by decide)).congr fun _ hj _ hx =>
      (((p.book _ hj).first i).collapse _ (wall_land hx)).symm

theorem pair_force (i s t) : Force p l (.pair i s t) (-28) := by
  refine k.force (w := .pair i s t) ?_
  intro v h
  cases v with
  | leg => exact k.leg _ _
  | _ => simp [Word.len] at h

theorem pair_mixed (i) {s t} (h : s ≠ t) : Song p (.pair i s t) (-28) :=
  k.alone _ h (by simp) (k.pair_force i s t)

end

theorem pair_paid (i s t) : Paid p (.pair i s t) := by
  by_cases h : s = t
  swap
  · exact (k.pair_mixed i h).mono (show -30 ≤ (-28 : ℤ) by decide)
  subst t
  refine k.together i false (m := -30) (fun t => (k.pair_force i t t).mono (by decide)) ?_ s
  have v (t u) (h : t ≠ u) : Sings p.S p.yard.pad (-30)
      (fun j x => p.phase (.pair i true true) j (atWall x)) (cue p (.pair i t u)) :=
    (k.pair_mixed i h).wall.phase fun _ hj _ hx => p.wall_pair hj (wall_land hx) ..
  refine ((v true false (by decide)).add (v false true (by decide))).neg.congr
    fun j hj x hx => neg_eq_iff_add_eq_zero.mpr ?_
  have e : ∑ t, ∑ u, cue p (.pair i t u) j x = 0 :=
    (p.book _ hj).collapsePair i _ (wall_land hx)
  simp only [Fintype.sum_bool] at e
  simp only [tag, Bool.false_eq_true, ↓reduceIte, ← e]
  abel

theorem earlier (w : Word) : Earlier p w := by
  intro v h
  cases v with
  | leg => exact k.leg ..
  | pair => exact k.pair_paid ..
  | _ => cases w <;> simp [Word.len] at h

theorem mixed_cubic (i s) : Song p (.mixed i s) (-48) :=
  k.alone _ (fun h => h) (by simp) (k.force (k.earlier _))

theorem soft_paid : Paid p .soft := by
  have v (i s) : Sings p.S p.yard.pad (-50) (fun _ _ => 0) (cue p (.mixed i s)) := by
    refine (k.mixed_cubic i s).wall.retune (((total p s).comp p.map_wall).congr
      fun _ hj _ hx => ?_)
    rw [sub_zero,p.wall_mixed hj (wall_land hx) i s s]
  refine k.soft_case ((k.force (k.earlier _)).mono (by decide)) ?_
  exact (Sings.sum (s := Finset.univ) (fun i _ =>
    Sings.sum (s := Finset.univ) (fun s _ => v i s))).neg.congr fun _ hj _ hx =>
      neg_eq_iff_add_eq_zero.mpr ((add_comm ..).trans ((p.book _ hj).collapse _ (wall_land hx)))

theorem paid (w) : Paid p w := by
  cases w with
  | leg => exact k.leg ..
  | pair => exact k.pair_paid ..
  | mixed => exact (k.mixed_cubic ..).mono (show -50 ≤ (-48 : ℤ) by decide)
  | soft => exact k.soft_paid

theorem sings_y (w) : Song p w (-100) :=
  (k.paid w).mono (by cases w <;> simp [gain])

theorem metric (w) : Sings p.S p.yard.pad (gain w) (p.phase w) (fun j => (p.reply w j).m) := by
  have r := k.fabric.rest_order id Reply.y (total p) (by decide) w (k.earlier w).lower
  refine ((r.mono ?_).add (k.fabric.one (k.paid w).bond)).congr fun _ hj _ hx => ?_
  · cases w <;> simp [Lyre.upper,gain]
  · exact (sub_add_cancel ..).trans ((p.rows hj w).fabric _ hx)

theorem sings_m (w) : Sings p.S p.yard.pad (-100) (p.phase w) (fun j => (p.reply w j).m) :=
  (k.metric w).mono (by cases w <;> simp [gain])

end Kit
end WallMer
end

open ZoomCalc Probe Mono Lift
open scoped FastInstances FastAdd

/-!
## Optical continuation and soft optical cancellation

Even though this requests regularity of the *input*
metric, the cube vanishes without needing exact knowledge of
*any* of its regular terms. The optical operators give a
two-order gain: this pays for their own input derivatives at
the next step. That closes the estimates to cubic order.
-/

namespace OptMer
open WallMer (lamp tag tagged tags tone sample lamp_tag)

variable [Zoom] {d : Day} (p : Packet d)

abbrev light (s : Bool) : Set (TS K) := d.booth.seat ⁻¹' lamp p s
abbrev Φ (w t x) := tone p w t (d.booth.seat x)
abbrev φ (w j x) := p.fold w j (d.booth.seat x)
abbrev phase (w j x) := p.phase w j (d.booth.seat x)
abbrev small := Mesh.disc Band.solo.rate p.reel.s

abbrev line (d : Day) (x : TS K) (h : Letter.OptFields KC) :=
  var1 (Tune.opt d x) (d.g,d.seed.a) h

abbrev a (w j) := (p.reply w j).a

structure Kit (V : TS K → TS K) : Prop extends Studio p where
  dual (i b s) : Dual p.reel (small p) (light p s)
    (fun t => Phased p.reel.s (Φ p (tag i b s) t) (Opt V))
  cert (i b s) : ∃ μ g, Optical (desk p.reel (light p s))
    (fun _ => V) (Φ p (tag i b s)) μ g ∧ PointOrder p.S 2 (fun j => μ (p.S.t j))
  linear {j} (hj : j ∈ p.S.set) (w) {x} (hx : x ∈ p.reel.s) :
    line d x (p.reply w j).pair = Opt V (a p w j) x + line d x ((p.reply w j).g,0)
  away {x} (hx : x ∈ p.reel.s) : d.booth.seat x ∉ Yard

abbrev Paid (w) :=
  Ticket p.S p.reel d.toStage 0 (phase p w) (fun j => (p.reply w j).pair)

variable [Clef] [Catalyst.Theory]

theorem thin (i b s) : Thin p.S (small p) (light p s)
    (amp (φ p (tag i b s)) (a p (tag i b s))) := by
  intro j hj
  refine ⟨_,(p.strip_fold hj _).reel.fst, fun {x} hx hn => ?_⟩
  have e : a p (tag i b s) j x = 0 :=
    congrArg Prod.fst (p.dark_reel hj hx (fun h => hn (lamp_tag p h)))
  rw [amp,e,smul_zero]

namespace Kit

variable {p} {V : TS K → TS K} (k : Kit p V)
include k

theorem less (w : Word) (h : ∀ v : Word, v.Before w → Paid p v) :
    Sings p.S p.reel.pad 0 (phase p w) (rest p (d.g,d.seed.a) (Tune.opt d) Reply.pair w) := by
  rw [show (0 : ℤ) = Lyre.upper 0 0 w by cases w <;> rfl]
  refine k.opt.rest_order d.booth.seat Reply.pair
    (fun s => .fixed ((p.pitch.total s).comp p.map_seat)) (by decide) w ?_
  intro v hv
  rw [show (Lyre.lower 0 0 v) = 0 by cases v <;> rfl]
  exact h v hv

theorem force (r : p.RegularSeats) (w : Word) (hw : w.Pure)
    (h : ∀ v : Word, v.Before w → Paid p v) :
    Sings p.S p.reel.pad 0 (phase p w) (fun j => Opt V (a p w j)) := by
  have good : Ticket p.S p.reel d.toStage 0 (phase p w) (fun j => ((p.reply w j).g,0)) :=
    ⟨(p.phase_order w).comp p.map_seat, r w hw, .zero⟩
  refine ((k.less w h).neg.sub (k.opt.one good)).congr fun _ hj _ hx => ?_
  rw [rest, neg_sub, sub_eq_iff_eq_add]
  exact (sub_eq_self.mpr (((p.rows hj w).opt _ hx).trans
    ((p.single hj w hw).opt _ hx))).trans (k.linear hj w hx)

theorem soft_paid : Paid p .soft := by
  refine ⟨(p.phase_order _).comp p.map_seat,
    Sings.zero.congr fun _ hj _ hx => ?_, Sings.zero.congr fun _ hj _ hx =>
      ((p.book _ hj).calm.opt _ hx).symm⟩
  have hy := p.map_seat.maps hx
  symm
  refine ((p.book _ hj).calm.stencil _ hy).trans ?_
  rw [p.coat.zero _ hy (k.away hx), zero_smul]

variable [ArcTheory] [ElemTheory]

theorem step (r : p.RegularSeats) (w : Word) (hw : w.Pure)
    (h : ∀ v : Word, v.Before w → Paid p v) : Paid p w := by
  refine ⟨(p.phase_order w).comp p.map_seat, r w hw, ?_⟩
  have src := (k.force r w hw h).retune ((p.phase_vs_fold w).comp p.map_seat)
  obtain ⟨i,b,s,rfl⟩ := tags hw
  obtain ⟨_,_,c,g⟩ := k.cert i b s
  exact ((k.dual i b s).optical c (φ := φ p _) (fun j => by
    unfold Φ; rw [sample])
    ((p.fold_order _).comp p.map_seat) g (thin p i b s) src).retune
      ((p.fold_vs_phase _).comp p.map_seat)

theorem leg_paid (r : p.RegularSeats) (i s) : Paid p (.leg i s) := by
  refine k.step r _ trivial ?_
  intro v h
  cases v <;> simp [Word.Before,Word.len] at h

theorem paid (r : p.RegularSeats) (w : Word) (hw : w.Pure) : Paid p w := by
  refine k.step r w hw ?_
  intro v h
  have t : v.len < 2 := h.1.trans_le (by cases w <;> simp [Word.Pure,Word.len] at hw ⊢)
  cases v with
  | leg => exact k.leg_paid r ..
  | _ => simp [Word.len] at t

theorem residue_order (r : p.RegularSeats) : Order p.S p.reel.pad 0 (fun j => (p.r j).soft.O) :=
  Sings.zero_phase.mp (((k.less .soft fun v h => k.paid r v (h.2 rfl)).add
    (k.opt.one k.soft_paid)).congr fun _ hj _ hx =>
      (sub_add_cancel ..).trans ((p.rows hj .soft).opt _ hx))

theorem optical (r : p.RegularSeats) {x} (hx : x ∈ p.reel.s) :
    peek p.S (-2) (fun j => (p.r j).soft.O x) = 0 :=
  ((k.residue_order r).lower (by decide)).peek_eq hx

end Kit
end OptMer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
