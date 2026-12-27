module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Durable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Garage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persist

/-!
# Sheltering anchors through growth and realizing splits

From durability hypotheses with respect to all allowed spectators,
anchors persist under growth in each geometry. Hence we get a new
anchored system and a Step, solving the splitting problem on old
points. We reach these hypotheses by ultrapower (also gives parking).
This completes the saturation argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

open Device Stab Sat
open Functor.Monoidal

variable {P : Places} {G : Rig} {σ : Scale} {A B C : Label σ} {S : Allows G}

namespace Stab.Growth

variable {U V : Raw G} (g : Growth S U V) (F : Assignment G σ)
variable {Z : G}

lemma drift_map (x : U.pt (Z ⊗ F.F.obj A)) (f : Label.Map A B) (y : F.point U B) :
    drift F (g.map x) f (g.map y) = drift F x f y := by
  unfold drift frame
  rw [← map_ten, ← map_act, ← map_act, ← map_act, dist_map]

lemma label_ten (x : F.point U A) (y : F.point U B) :
    g.map (F.ten x y) = F.ten (g.map x) (g.map y) := by
  simp only [Assignment.ten, map_act, map_ten]

variable [U.Geo] [V.Geo]

lemma map_mix (t : ℝ) (x y : U.pt Z) :
    g.map (mix t x y) = mix t (g.map x) (g.map y) :=
  g.base.map_mix ..

lemma echo_map (q t : ℝ) (a : ℝ → U.pt Z) (x : U.pt Z) :
    echo q t (fun s => g.map (a s)) (g.map x) = echo q t a x := by
  unfold echo
  rw [← g.dist_map (arc _ _ a x)]
  simp only [arc, map_mix, map_zero]

variable {c : ℝ → ∀ A, F.point U A}
variable (h : ∀ Z, S.ok Z → Durable F U c Z)
include h

lemma bounces (A : Label σ) :
    Bounces (fun s => g.map (c s A)) := by
  intro q hq t x
  obtain ⟨Z,r,y,e⟩ := g.owns x
  have hy : Sat.gap y = 0 := by
    rw [Sat.gap, dist_eq_zero]
    apply (g.agree_map ..).mp
    rw [← e]
    exact slots_cyl ..
  refine le_antisymm ?_ dist_nonneg
  rw [← echo_cyl _ _ _ _ Z, e]
  have hm (s) : g.map (c s A) ⊗ₛ (0 : V.pt Z) = g.map (c s A ⊗ₛ 0) := by simp
  simp only [hm]
  rw [echo_map]
  exact ((h Z r).echo_le hq t y).trans (by rw [hy, mul_zero])

omit [V.Geo] in
lemma ea (t : ℝ) : EA (X := F.dev V) (fun A => g.map (c t A)) := by
  intro A B C f k x
  obtain ⟨Z,r,y,e⟩ := g.owns (show V.pt (F.F.obj A) from x)
  have e' : (0 : V.pt Z) ⊗ₛ (show V.pt (F.F.obj A) from x) = g.map (β_ _ _ ◃ y) := by
    rw [map_act, ← e, act_braid]
  rw [← drift_cyl _ _ _ _ Z, ← drift_cyl _ _ f _ Z, e', drift_map, drift_map]
  exact (h Z r).ea _ _ _ _

omit [V.Geo] in
lemma coil (hc : Coil (X := F.dev U) Set.univ c) :
    Coil (X := F.dev V) Set.univ (fun t A => g.map (c t A)) where
  coherent t ht := by
    constructor
    · intro A B e
      exact (g.map_act (F.F.mapIso e) _).symm.trans (congrArg g.map ((hc.coherent t ht).act e))
    · intro A B
      exact (congrArg g.map ((hc.coherent t ht).tensor A B)).trans (g.label_ten F _ _)
  control hs ht he := by
    intro A B e
    rename_i s t
    change F.F.mapIso _ ◃ F.ten (g.map (c s A)) (g.map (c t B)) =
      F.ten (g.map (c s A)) (g.map (c t B))
    rw [← g.label_ten, ← g.map_act]
    exact congrArg g.map (hc.control hs ht he e)
  ea t _ := g.ea F h t

omit h

/-- Splitting in terms of labels. -/
lemma label_split (ample : Ample S U) (p : ∀ A, S.ok (F.F.obj A))
    {x : F.point U (A ⊗ B)} (cx : Centered x)
    (k : F.act (flipSnd A B) (F.ten x x) = F.ten x x) :
    ∃ (u : F.point V A) (v : F.point V B), Centered u ∧ Centered v ∧ g.map x = F.ten u v := by
  let e := μIso F.F A B
  have w : Swap (e.symm ◃ x) := by
    apply (pull_swap F.F _).mp
    change Swap (X := F.dev U) (U.act e (e.symm ◃ x))
    rw [act_symm_act]
    exact k

  obtain ⟨u,v,hu,hv,d⟩ := g.split ample (p A) (p B) (cx.act _) w
  refine ⟨u,v,hu,hv,?_⟩
  change _ = e ◃ _
  rw [← d, g.map_act, act_symm_act]

end Stab.Growth

/-! ### After growth -/

namespace Sat

structure Shell (X : Anchored P G σ) where
  allows : Allows G
  ok (A : Label σ) : allows.ok (X.F.obj A)
  hard (j Z) : allows.ok Z → Hard X j Z
  room : Room allows X.toSystem

namespace Shell

variable {X : Anchored P G σ} (s : Shell X)

lemma ample (j : Option P) : Ample s.allows (X.site j) := by
  cases j
  · exact s.room.gen
  · exact s.room.loc _

variable {V : HSystem P G} (g : Crown s.allows X.toHSystem V)

def growAt : (j : Option P) → Growth s.allows (X.site j) (V.site j)
  | none => g.gen
  | some v => g.loc v

def c' (j : Option P) (t : ℝ) (A : Label σ) :=
  (s.growAt g j).map (X.c j t A)

lemma c'_zero (j A) : s.c' g j 0 A = 0 := by
  simp [c']

lemma c'_dist (j A t u) :
    dist (s.c' g j t A) (s.c' g j u A) = |t-u| * √A.rate := by
  simp only [c', Growth.dist_map]
  exact X.dist_c ..

lemma spin (j A) :
    ∃ d : Splitter ((V.site j).pt (X.F.obj A)), ∀ t, d.shift t 0 = s.c' g j t A :=
  ((s.growAt g j).bounces X.toAssignment (s.hard j) A).split
    (s.c'_zero g j A) (s.c'_dist g j A)

abbrev after : Anchored P G σ where
  toHSystem := V
  toAssignment := X.toAssignment
  c := s.c' g
  c_zero := s.c'_zero g
  coil j := (s.growAt g j).coil X.toAssignment (s.hard j) (X.coil j)
  ray_c j A := by
    intro t u _ _
    exact s.c'_dist g j A t u
  centered_c j {_} ht A := ((s.growAt g j).centered_map _).mpr (X.centered_c j ht A)
  h_c ht A := (g.h_map _).trans (X.h_c ht A)
  R_c v t A := (g.map_R ..).symm.trans (congrArg (g.loc v).map (X.R_c ..))
  spin j A := (s.spin g j A).choose
  spin_zero j A := (s.spin g j A).choose_spec

def step : Step X (s.after g) where
  map j := (s.growAt g j).map
  centered {j _ x} := ((s.growAt g j).centered_map x).mpr
  dist_map {j _ x y} _ _ := (s.growAt g j).dist_map x y
  map_c _ _ _ := rfl
  map_act {j _ _} e := fun _ => (s.growAt g j).map_act (X.F.mapIso e) _
  map_ten {j _ _} := fun _ _ => (s.growAt g j).label_ten X.toAssignment _ _
  map_R v := fun _ => g.map_R v _
  h_le _ := g.h_le _

lemma mark {o : Ornament P} (h : o.On X.toHSystem) : o.On (s.after g).toHSystem :=
  ⟨o.embed g.embed h.1, fun L a => g.law L (h.2 L a)⟩

end Shell

lemma hasSplits_of_shell (o : Ornament P) (σ : Scale)
    (hy : ∀ {G} (X : Anchored P G σ), o.On X.toHSystem →
      ∃ (H : Rig) (Y : Anchored P H σ), o.On Y.toHSystem ∧ Nonempty (Step X Y) ∧ Nonempty (Shell Y)) :
    HasSplits o σ := by
  intro G X h j A B x hx k
  obtain ⟨_,Y,hy,⟨f⟩,⟨s⟩⟩ := hy X h
  obtain ⟨V,⟨g⟩⟩ := crown s.room
  refine ⟨_, s.after g, s.mark g hy, f.trans (s.step g), ?_⟩
  apply (s.growAt g j).label_split Y.toAssignment (s.ample j) s.ok (f.centered hx)
  rw [← f.map_ten hx hx, ← f.map_act _ (hx.as_ten hx), k]

/-! ### Durability in ultralimits -/

open Raw _root_.Filter Filter Topology

variable {I : Type} [Nonempty I] {R : I → Rig} {l : Ultrafilter I}

abbrev fan (F : ∀ i, Assignment (R i) σ) : Assignment (piRig R) σ where
  F := piLabel (fun i => (F i).F) (fun i => (F i).count)
  count A := (F _).count A

section

variable {U : ∀ i, Raw (R i)} {p : (piAmbient l U).Region} {D Z : piRig R}

lemma gap_lim {a : p.raw.pt (D ⊗ Z)} {x} (h : Sits a x) :
    Tendsto (fun i => gap (x i)) l (𝓝 (gap a)) :=
  ((h.ten sits_zero).act (slots D (β_ Z Z))).dist_lim (h.ten sits_zero)

variable (F : ∀ i, Assignment (R i) σ)

lemma drift_lim {a : p.raw.pt (Z ⊗ (fan F).F.obj A)}
    {b : (fan F).point p.raw B} {x y} (h : Sits a x) (k : Sits b y)
    (f : Label.Map A B) :
    Tendsto (fun i => drift (F i) (x i) f (y i)) l (𝓝 (drift (fan F) a f b)) := by
  have w : Sits (frame (fan F) a b) (fun i => frame (F i) (x i) (y i)) :=
    ((h.ten k).act (α_ _ _ _)).act (Z ◁ᵢ μIso (fan F).F A B)
  exact (w.act (Z ◁ᵢ (fan F).F.mapIso (Label.S f))).dist_lim w

variable [∀ i, (U i).Geo] [p.raw.Geo]

lemma echo_lim (q t : ℝ) {c : ℝ → p.raw.pt D} {cc : ∀ i, ℝ → (U i).pt (D i)}
    {a : p.raw.pt D} {x} (hc : ∀ s, Sits (c s) (fun i => cc i s)) (h : Sits a x) :
    Tendsto (fun i => echo q t (cc i) (x i)) l (𝓝 (echo q t c a)) :=
  ((h.mix (hc _) _).mix (hc _) _).dist_lim ((h.mix sits_zero _).mix sits_zero _)

lemma durable_lim
    {c : ℝ → ∀ A, (fan F).point p.raw A}
    {cc : ∀ i, ℝ → ∀ A, (F i).point (U i) A}
    (hc : ∀ s A, Sits (c s A) (fun i => cc i s A))
    (h : ∀ i, Durable (F i) (U i) (cc i) (Z i)) :
    Durable (fan F) p.raw c Z where
  echo_le {A q} hq t x := by
    exact le_of_tendsto_of_tendsto'
      (echo_lim q t (D := (fan F).F.obj A ⊗ Z) (c := fun s => c s A ⊗ₛ 0)
        (cc := fun i s => cc i s A ⊗ₛ 0)
        (fun s => (hc s A).ten sits_zero) (sits x))
      ((gap_lim (sits x)).const_mul 2)
      (fun i => (h i).echo_le (A := A) hq t (piRow x i))
  ea {A B C} t f g x := by
    exact le_of_tendsto_of_tendsto'
      (drift_lim F (A := A) (Z := Z) (sits x) (hc t C) (fun n => g n ∘ f n))
      ((drift_lim F (sits x) (hc t B) f).const_mul 4)
      (fun i => (h i).ea t f g (piRow x i))

end

open Anchored

lemma hard_ul {M : ∀ i, Anchored P (R i) σ} (g : Tuned l M)
    {j : Option P} {Z : piRig R} (h : ∀ i, Hard (M i) j (Z i)) :
    Hard (ul l M g) j Z := by
  cases j with
  | none =>
    exact durable_lim (fun i => (M i).toAssignment) (cc := fun i => (M i).c none)
      (fun t A => (slot_c g none t A).gen) h
  | some v =>
    exact durable_lim (fun i => (M i).toAssignment) (cc := fun i => (M i).c (some v))
      (fun t A => (slot_c g (some v) t A).loc) h

/-- Assigned spectators up to isomorphism. -/
def tagged (X : Anchored P G σ) : Allows G where
  ok Z := ∃ A, Nonempty (Z ≅ X.F.obj A)
  unit := ⟨_,⟨εIso _⟩⟩
  ten := by
    rintro _ _ ⟨A,⟨e⟩⟩ ⟨B,⟨f⟩⟩
    exact ⟨A ⊗ B, ⟨(e ⊗ᵢ f) ≪≫ μIso ..⟩⟩

/-- Use assigned spectators stagewise. -/
def shell {R : ℕ → Rig} {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {M : ∀ i, Anchored P (R i) σ} (g : Tuned l M) :
    Shell (ul l M g) where
  allows := .pi (fun i => tagged (M i))
  ok A i := ⟨A, ⟨Iso.refl _⟩⟩
  hard j Z k := hard_ul g (fun i => by
    obtain ⟨_,⟨e⟩⟩ := k i
    exact hard (M i) j e)
  room := room_ul (S := fun i => tagged (M i)) hl (by
    rintro i _ ⟨_,⟨e⟩⟩
    exact (cnt_iso e).trans ((M i).count _)) (fun i => (M i).toSystem)

lemma splits (o : Ornament P) (σ : Scale) : HasSplits o σ := by
  apply hasSplits_of_shell
  intro G X h
  obtain ⟨l,hl⟩ : ∃ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop := ⟨_,Ultrafilter.of_le _⟩
  let g := clear_const X l
  exact ⟨_, ul l _ g.tuned, Ornament.On.ul l (fun _ => h), ⟨g.step⟩, ⟨shell hl g.tuned⟩⟩

end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
