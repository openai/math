module
public import OAI.NumberTheory.BSD.C02.Sync.Result

/-!
# Rendering a ray family in any plate

The uniform tightness assumption on quotes means the ray points at
time one are uniformly close to bounded order intervals. It gives
both bounded speed and tightness of the rendering. We need no
size equality hypothesis.

Also, each rendering is centered up to scalar; here we need the
longitude equality hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync

open HeckeWeil.AR HeckeWeil.G Filter
open scoped Topology BigOperators

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v : P} {s : ℕ → ℝ}
  {F : Frame} [Copies F] {D : Persona M F} {A B : F}

omit [Copies F] in
lemma size_le_cap {Y : Web F} [Lat Y] {K : ℝ} {x : Y A} (h : InCap (-K) K x) :
    size x ≤ |K| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  have b := cross_nonneg h.1 h.2
  simp [cross_eq, Lat.rate_one] at b
  rw [sq_abs]
  linarith

lemma Persona.Valid.bound [Fintype P] (h : D.Valid) {x : D.Family A} {a}
    (hx : D.Quote x a) : ∃ C, ∀ ω, size (x ω 1) ≤ C := by
  obtain ⟨K,hK⟩ := h.approx hx zero_lt_one
  refine ⟨1 + |K|, fun ω => ?_⟩
  obtain ⟨z,lo,hi,d⟩ := hK ω
  exact (dist_triangle _ z _).trans (add_le_add d (size_le_cap ⟨lo,hi⟩))

namespace View
variable (V : View M v s)


lemma dist_along (x : D.Family A) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (i j) :
    dist (V.along x t i j) (V.along x u i j) / V.unit i =
      |t-u| * size (x (V.obs i j) 1) := by
  unfold along
  rw [Tits.dist_apply _ (mul_nonneg (V.pos i).le ht) (mul_nonneg (V.pos i).le hu),
    ← mul_sub, abs_mul, abs_of_pos (V.pos i), mul_assoc, mul_div_cancel_left₀ _ (V.pos i).ne']

lemma size_along (x : D.Family A) {t : ℝ} (ht : 0 ≤ t) (i j) :
    size (V.along x t i j) / V.unit i = t * size (x (V.obs i j) 1) := by
  unfold along
  rw [Tits.size_apply _ (mul_nonneg (V.pos i).le ht), mul_assoc, mul_div_cancel_left₀ _ (V.pos i).ne']

lemma len_along (x : D.Family A) (i j) :
    len (V.along x 1 i j) = V.unit i * len (x (V.obs i j) 1) := by
  rw [along, mul_one, Tits.len_apply _ (V.pos i).le]

end View

namespace Plate
variable {V : View M v s} {Y : Web F} [Lat Y] [Blocks Y] (p : Plate D V Y)

lemma test (m : Test A) (t : ℝ) : p.Lim (V.along (D.ray m) t) (m.eval Y.sky t) := by
  unfold View.along Persona.ray
  induction m with
  | anchor A a =>
    simp only [Test.eval]
    rcases le_total t 0 with ht|ht
    · rw [Tits.nonpos _ ht]
      exact p.congr (p.zero _) (.of_forall fun i _ =>
        (Tits.nonpos _ (mul_nonpos_of_nonneg_of_nonpos (V.pos i).le ht)).symm)
    rw [Sky.anchor_apply _ ht]
    exact p.congr (p.anchor _ _) (.of_forall fun i _ => by
      rw [Sky.anchor_apply _ (mul_nonneg (V.pos i).le ht), mul_assoc])
  | act g _ ih => simp only [Test.eval]; exact p.act g ih
  | ten _ _ ih j => simp only [Test.eval]; exact p.ten ih j
  | stack I _ ih => simp only [Test.eval]; exact p.stack I ih
  | mix I g _ ih => simp only [Test.eval]; exact p.mix I g ih

lemma center {f : V.Row D A} {y} (h : p.Lim f y)
    (c : ∀ᶠ i in V.uf, ∀ j, Center (f i j)) : Center y := by
  apply tendsto_nhds_unique_of_eventuallyEq (p.size_sq (p.ten h h))
    ((p.size_sq h).const_mul 2)
  filter_upwards [c] with i hi
  unfold Center at hi
  simp [div_pow, hi, Finset.mul_expect, mul_div_assoc]

/-- Render a ray family, or zero if no limit exists as a ray. -/
def render (x : D.Family A) : Y.sky A :=
  open Classical in if h : ∃ y : Y.sky A, ∀ t, p.Lim (V.along x t) (y t) then
    h.choose else 0

lemma render_eq {x : D.Family A} {y : Y.sky A} (h : ∀ t, p.Lim (V.along x t) (y t)) :
    p.render x = y := by
  have e : ∃ y : Y.sky A, ∀ t, p.Lim (V.along x t) (y t) := ⟨_,h⟩
  rw [render, dite_eq_left e]
  exact Sky.ext fun t => p.unique (e.choose_spec t) (h t)

lemma render_test (m : Test A) : p.render (D.ray m) = m.eval Y.sky :=
  p.render_eq (p.test m)

lemma lim_along_nonpos (x : D.Family A) {t : ℝ} (ht : t ≤ 0) : p.Lim (V.along x t) 0 :=
  p.congr (p.zero _) (.of_forall fun i _ =>
    (Tits.nonpos _ (mul_nonpos_of_nonneg_of_nonpos (V.pos i).le ht)).symm)

lemma lim_render_of_bound {x : D.Family A} {C} (hc : ∀ ω, size (x ω 1) ≤ C) (t : ℝ) :
    p.Lim (V.along x t) (p.render x t) := by
  have l (s : ℝ) : ∃ y, p.Lim (V.along x s) y := by
    rcases le_total s 0 with hs|hs
    · exact ⟨_, p.lim_along_nonpos x hs⟩
    exact p.lift_uniform (c := s*C) _ (.of_forall fun i j =>
      (V.size_along x hs i j).trans_le (mul_le_mul_of_nonneg_left (hc _) hs))
  choose y hy using l
  have r : IsRay y := by
    intro s u hs hu
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow]
    apply tendsto_nhds_unique_of_eventuallyEq (p.dist_sq (hy s) (hy u))
      ((p.dist_sq (hy 0) (hy 1)).const_mul _)
    exact .of_forall fun i => by
      simp [V.dist_along x hs hu, V.dist_along x le_rfl zero_le_one,
        mul_pow, Finset.mul_expect]
  let z : Y.sky A := ⟨y, r, fun {_} hs => p.unique (hy _) (p.lim_along_nonpos x hs)⟩
  rw [p.render_eq (y := z) hy]
  exact hy t

variable [Fintype P] (h : D.Valid) {x : D.Family A} {a : ℝ}
include h

lemma lim_render (hx : D.Quote x a) (t : ℝ) :
    p.Lim (V.along x t) (p.render x t) := by
  obtain ⟨_,hc⟩ := h.bound hx
  exact p.lim_render_of_bound hc t

lemma render_len (hx : D.Quote x a) (ω : M.Ω) : len (p.render x) = len (x ω 1) := by
  apply p.len_eq (p.lim_render h hx 1)
  exact .of_forall fun i j => by
    rw [V.len_along, mul_div_cancel_left₀ _ (V.pos i).ne']
    exact h.len_eq hx _ _

lemma render_center (hx : D.Quote x a) : Center (dev (p.render x)) := by
  rw [Sky.center_iff, dev, Sky.shift_apply _ _ zero_le_one, one_mul]
  apply p.center (p.shift (p.lim_render h hx 1) _)
  exact .of_forall fun i j => by
    rw [p.render_len h hx (V.obs i j), mul_neg, ← V.len_along]
    exact center_dev _

lemma render_ten (hx : D.Quote x a) {y : D.Family B} {b} (hy : D.Quote y b) :
    p.render (fun ω => x ω ⊗ᵍ y ω) = p.render x ⊗ᵍ p.render y :=
  p.render_eq fun t => p.ten (p.lim_render h hx t) (p.lim_render h hy t)

lemma render_dil (hx : D.Quote x a) {t : ℝ} (ht : 0 ≤ t) :
    p.render (fun ω => dil t (x ω)) = dil t (p.render x) := by
  apply p.render_eq
  intro s
  rw [Sky.dil_apply ht]
  exact p.congr (p.lim_render h hx _) (.of_forall fun _ _ => by
    rw [View.along, View.along, Sky.dil_apply ht, mul_left_comm])

omit h [Fintype P] in
lemma scale_cap {Z : Type*} [WBT Z] {z : Z} {a b t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : InCap a b z) :
    InCap (t*a) (t*b) (chord 0 z (fraction t 1)) := by
  constructor
  · have k := chord_mono (anchor_zero (X := Z)).le h.1 (fraction t 1)
    rwa [chord_anchor, fraction_eq ht ht1, div_one, mul_zero, zero_add] at k
  · have k := chord_mono (anchor_zero (X := Z)).ge h.2 (fraction t 1)
    rwa [chord_anchor, fraction_eq ht ht1, div_one, mul_zero, zero_add] at k

lemma render_tight (hx : D.Quote x a) : Tight (p.render x) := by
  rw [Sky.tight_iff]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨K,b⟩ := h.approx hx (half_pos hε)
  choose z lo hi d using b
  let f : V.Row D A := fun i j => chord 0 (z (V.obs i j)) (fraction (V.unit i) 1)
  have c : ∀ᶠ i in V.uf, ∀ j,
      InCap (V.unit i * -K) (V.unit i * K) (f i j) := by
    filter_upwards [V.small.eventually (gt_mem_nhds zero_lt_one)] with i h1
    exact fun _ => scale_cap (V.pos i).le h1.le ⟨lo _, hi _⟩
  obtain ⟨y,hy⟩ := p.lift_uniform (c := |K|) f (c.mono fun i ci j => by
    rw [div_le_iff₀' (V.pos i)]
    have g := ci j
    rw [mul_neg] at g
    simpa [abs_mul, abs_of_pos (V.pos i)] using size_le_cap g)
  refine ⟨y, ⟨-K, K, ?_, ?_⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  · exact p.le_of_le (p.anchor _ _) hy (c.mono fun _ hc j => (hc j).1)
  · exact p.le_of_le hy (p.anchor _ _) (c.mono fun _ hc j => (hc j).2)
  apply p.dist_le (p.lim_render h hx 1) hy
  filter_upwards [V.small.eventually (gt_mem_nhds zero_lt_one)] with i h1
  intro j
  rw [div_le_iff₀' (V.pos i), View.along, mul_one,
    ← Tits.chord_fraction _ (V.pos i).le h1.le]
  refine (dist_chord_tip ..).trans ?_
  rw [fraction_eq (V.pos i).le h1.le, div_one]
  exact mul_le_mul_of_nonneg_left (d _) (V.pos i).le

end Plate

/-! ### The finitely many runs we synchronize -/

def Mesh.root (M : Mesh ν) (n : ℕ) := √(M.scale n)

/-- Aggregate plates and one auxiliary plate with trivial center. -/
structure Shots (D : Persona M F) (v₀ : P) where
  view (o : Option P) : View M (o.getD v₀) (o.elim M.root (fun _ => M.scale))
  Y : Option P → Web F
  [lat : ∀ o, Lat (Y o)]
  [blocks : ∀ o, Blocks (Y o)]
  [aux_tc : TrivialCenter (Y none)]
  plate (o) : Plate D (view o) (Y o)

attribute [instance] Shots.lat Shots.blocks Shots.aux_tc

namespace Shots
variable [Fintype P] {v₀ : P} (S : Shots D v₀)

/-- Rendering-pair agreement, and bound on the sum of rendering fees. -/
def Ready : Prop :=
  ∀ {A} {x : D.Family A} {a : ℝ}, D.Quote x a → ∀ m : Test A, ∃ c : ℝ,
    (∀ o, pair ((S.plate o).render x) (m.eval (S.Y o).sky) = c) ∧
    ∑ v, ν v * (rayPair ((S.plate (some v)).render x) (m.eval (S.Y (some v))) - c) ≤ a

end Shots

end OAI.NumberTheory.BSD.C02.Sync
