module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import Mathlib.Analysis.Normed.Operator.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Square-free probe jets by tiny cubes

We work at a single large frequency scale `K`. This choice is unrelated to
any calendar or detuning parameter. `poly` budget means powers of K;
"tiny" means smaller than all inverse powers. `step` is a common positive
tiny side length for cubes (see `Ultra.CubeCore`). With two probes use
axes 0, 1; the optional slow axis is 2.

For an ordinary finite axes set `s`, `Regular s x` says each normalized mixed
difference (`coef`) has polynomial size; `Match s x y` if those are tiny-close.
Then `delta i`, axis difference divided by step, obeys the usual Leibniz rule
up to tiny errors as cubes on the remaining axes. Also all vertices of
a regular cube are tiny-close. We give algebra and growth lemmas here;
smooth calculus later.

**Type all hyper and cube binders explicitly.** See CubeCore.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

open Finset
open Ultra

noncomputable section
open scoped Ultra.Grow

def K : Hy ℝ := max 2 ↑(fresh 0)

theorem huge_K : Huge 0 K := huge_fresh.mono (.of_forall (le_max_right _ _))

def poly : Budget := Budget.poly 0 K

theorem K_poly : K ≲[poly] 1 := by
  refine poly.bound_one.mpr ⟨1, .const _, .of_forall ?_⟩
  intro i
  change |K| ≤ (max 2 K) ^ (1 : ℝ)
  rw [Real.rpow_one, abs_of_nonneg (show 0 ≤ K from le_max_of_le_left (by norm_num))]
  exact le_max_right _ _

theorem exists_step :
    ∃ h : Hy ℝ, (∀ [UIdx], 0 < h ∧ h ≤ 1) ∧ h ≺[poly] 1 := by
  obtain ⟨x, hp, hx⟩ := poly.proper'
  refine ⟨(max 1 x)⁻¹, ?_, ?_⟩
  · intro i
    exact ⟨inv_pos.mpr (lt_max_of_lt_left one_pos), inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  · have big : 1 ≺[poly] max 1 x :=
      fun h => hx (poly.bound_one.mp ((Budget.Bound.of_le (hp.mono fun h => h.le) (.of_forall (le_max_right _ _))).trans h))
    change (max 1 x)⁻¹ ≺[poly] 1
    ugrow [big]

-- chosen uniformly, no computational content

def step : Hy ℝ := exists_step.choose

theorem step_pos [UIdx] : 0 < step := exists_step.choose_spec.1.1
theorem step_le [UIdx] : step ≤ 1 := exists_step.choose_spec.1.2
theorem step_tiny : step ≺[poly] 1 := exists_step.choose_spec.2

def box [UIdx] (s : Finset ℕ) : Box :=
  ⟨s, fun _ => step, fun _ => step_pos, fun _ => step_le⟩

section Algebra
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable [UIdx] {s t : Finset ℕ} {i : ℕ}

def coef (s : Finset ℕ) (x : Cu E) : E := (box s).coeff s x

theorem coef_eq (s : Finset ℕ) (x : Cu E) : coef s x = (step^s.card)⁻¹ • cdif s x := by
  simp [coef, Box.coeff, Box.step, box]

theorem coef_congr {x y : Cu E} (h : OnCube s (x = y)) : coef s x = coef s y :=
  (box s).coeff_congr h

@[simp] theorem coef_empty (x : Cu E) : coef ∅ x = vertex ∅ x := by simp [coef_eq]
theorem coef_const (hs : s.Nonempty) (x : E) : coef s x = 0 := by simp [coef_eq, cdif_const hs]

variable (s)
theorem coef_zero : coef s 0 = (0 : E) := by simp [coef_eq]
theorem coef_add (x y : Cu E) : coef s (x + y) = coef s x + coef s y := by
  simp [coef_eq, cdif_add, smul_add]
theorem coef_sub (x y : Cu E) : coef s (x - y) = coef s x - coef s y := by
  simp [coef_eq, cdif_sub, smul_sub]

theorem coef_smul (c : ℝ) (x : Cu E) : coef s (c • x) = c • coef s x := by
  rw [coef_eq, coef_eq, cdif_const_smul, smul_comm]
theorem coef_map {G : Type*} [FunLike G E F] [LinearMapClass G ℝ E F] (f : G) (x : Cu E) :
    coef s (f x) = f (coef s x) := by
  rw [coef_eq, coef_eq, map_smul, map_cdif]
theorem coef_pair (x : Cu E) (y : Cu F) :
    coef s (x, y) = (coef s x, coef s y) :=
  Prod.ext (coef_map s (LinearMap.fst ℝ E F) _).symm (coef_map s (LinearMap.snd ℝ E F) _).symm

variable {s}

def delta (i : ℕ) (x : Cu E) [CIdx] : E := step⁻¹ • (cshift {i} x - x)

theorem shift_delta (i : ℕ) (x : Cu E) [CIdx] : cshift {i} x = x + step • delta i x := by
  rw [delta, smul_inv_smul₀ step_pos.ne', add_sub_cancel]

theorem coef_insert (hi : i ∉ s) (x : Cu E) :
    coef (insert i s) x = coef s (delta i x) := by
  rw [coef_eq, coef_eq, cdif_insert' hi]
  unfold delta
  rw [cdif_const_smul, card_insert_of_notMem hi, pow_succ, mul_inv, mul_smul]
theorem delta_bilin {G : Type*} [AddCommGroup G] [Module ℝ G] (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (i : ℕ) (x : Cu E) (y : Cu F) [CIdx] :
    delta i (B x y) = B x (delta i y) + B (delta i x) (cshift {i} y) := by
  change step⁻¹ • (B (cshift {i} x) (cshift {i} y) - B x y) = _
  rw [shift_delta i x, shift_delta i y, map_add B, LinearMap.add_apply]
  rw [map_smul B, LinearMap.smul_apply, map_add (B x), map_smul (B x), add_assoc,
    add_sub_cancel_left, ← smul_add, inv_smul_smul₀ step_pos.ne']

end Algebra

section Norm
variable {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable {x x' y y' z : Hy E}

def Modest (x : Hy E) : Prop := ‖x‖ ≲[poly] 1
def Close (x y : Hy E) : Prop := ‖x - y‖ ≺[poly] 1

theorem Modest.const (x : E) : Modest x := Budget.Bound.const _
theorem Modest.add (hx : Modest x) (hy : Modest y) : Modest (x + y) :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _))).trans
    (Budget.Bound.add hx hy)
theorem Modest.sub (hx : Modest x) (hy : Modest y) : Modest (x - y) :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le _ _))).trans
    (Budget.Bound.add hx hy)

@[refl] theorem Close.refl (x : Hy E) : Close x x := by
  unfold Close
  simp only [sub_self, norm_zero]
  ugrow []
theorem Close.rfl : Close x x := .refl x

@[symm] theorem Close.symm (h : Close x y) : Close y x := by
  unfold Close at *
  simpa only [norm_sub_rev] using h

private theorem close_of_sum (hx : Close x x') (hy : Close y y') {a a' : Hy E}
    (he : ∀ [UIdx], a - a' = (x - x') + (y - y')) : Close a a' := by
  have b : Ev (‖a - a'‖ ≤ ‖x - x'‖ + ‖y - y'‖) := .of_forall (he ▸ norm_add_le _ _)
  unfold Close at *
  ugrow [hx, hy, b]

theorem Close.add (hx : Close x x') (hy : Close y y') : Close (x + y) (x' + y') :=
  close_of_sum hx hy (by intro; abel)
theorem Close.sub (hx : Close x x') (hy : Close y y') : Close (x - y) (x' - y') :=
  close_of_sum hx hy.symm (by intro; abel)
theorem Close.trans (h : Close x y) (g : Close y z) : Close x z :=
  close_of_sum h g (by intro; abel)

theorem Close.of_ev (h : Ev (x = y)) : Close x y := by
  have : Ev (‖x - y‖ = 0) := h.mono fun h => by simp [h]
  unfold Close
  ugrow [this]

theorem close_zero : Close x 0 ↔ ‖x‖ ≺[poly] 1 := by simp only [Close, sub_zero]

theorem Close.modest (h : Close x y) (hy : Modest y) : Modest x := by
  have hx : Modest (x - y) := Budget.StrictBound.bound h
  simpa only [sub_add_cancel] using hx.add hy

theorem Modest.of_bound {C : Hy ℝ} (hC : C ≲[poly] 1) (h : Ev (‖x‖ ≤ C)) : Modest x :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans hC

theorem Close.of_bound {C : Hy ℝ} (hC : C ≺[poly] 1) (h : Ev (‖x - y‖ ≤ C)) : Close x y :=
  fun g => hC (g.trans (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h))

theorem Modest.pair {y : Hy F} (hx : Modest x) (hy : Modest y) : Modest (x, y) :=
  Budget.Bound.max hx hy
theorem Close.pair {y y' : Hy F} (hx : Close x x') (hy : Close y y') :
    Close (x, y) (x', y') := by
  -- via norm sum
  unfold Close at hx hy
  have b : ‖x-x'‖ + ‖y-y'‖ ≺[poly] 1 := by ugrow [hx, hy]
  exact Close.of_bound b (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {f g : Hy (E →L[ℝ] F)}

theorem Modest.app (hf : Modest f) (hx : Modest x) : Modest (f x) :=
  .of_bound (Budget.Bound.mul_left hf hx) (.of_forall (f.le_opNorm x))

private theorem tiny_mul {a b : Hy ℝ} (ha : a ≲[poly] 1) (hb : b ≺[poly] 1) :
    a * b ≺[poly] 1 :=
  fun h => hb (h.trans (Budget.Bound.mul_left ha .rfl))
private theorem mul_tiny {a b : Hy ℝ} (ha : a ≺[poly] 1) (hb : b ≲[poly] 1) :
    a * b ≺[poly] 1 :=
  fun h => ha (h.trans (Budget.Bound.mul_right .rfl hb))

theorem Close.app_left (hf : Close f g) (hx : Modest x) : Close (f x) (g x) :=
  Close.of_bound (mul_tiny hf hx) (.of_forall ((f-g).le_opNorm x))

theorem Close.app_right (hf : Modest f) (hx : Close x y) : Close (f x) (f y) :=
  Close.of_bound (tiny_mul hf hx) (.of_forall (by intro; rw [← map_sub]; apply ContinuousLinearMap.le_opNorm))

theorem Close.app (hf : Close f g) (hx : Close x y) (hg : Modest g) (hy : Modest y) :
    Close (f x) (g y) := (hf.app_left (hx.modest hy)).trans (Close.app_right hg hx)

theorem Modest.smul {a : Hy ℝ} (ha : Modest a) (hx : Modest x) : Modest (a • x) :=
  .of_bound (Budget.Bound.mul_left ha hx) (.of_forall (norm_smul_le _ _))

theorem Modest.step_smul (hx : Modest x) : Close (step • x) 0 := by
  refine Close.of_bound (mul_tiny step_tiny hx) (.of_forall ?_)
  intro
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos step_pos]

end Norm

section Cubes
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def Regular (s : Finset ℕ) (x : HC E) : Prop :=
  ∀ t ⊆ s, Modest (coef t x)

def Match (s : Finset ℕ) (x y : HC E) : Prop :=
  ∀ t ⊆ s, Close (coef t x) (coef t y)

variable {s t : Finset ℕ} {i : ℕ} {x x' y y' z : HC E}

theorem Regular.subset (h : Regular s x) (hs : t ⊆ s) : Regular t x :=
  fun _ hu => h _ (hu.trans hs)
theorem Match.subset (h : Match s x y) (hs : t ⊆ s) : Match t x y :=
  fun _ hu => h _ (hu.trans hs)

@[refl] theorem Match.refl (x : HC E) : Match s x x := fun _ _ => .rfl
theorem Match.rfl : Match s x x := .refl x
@[symm] theorem Match.symm (h : Match s x y) : Match s y x :=
  fun t ht => (h t ht).symm
theorem Match.trans (h : Match s x y) (g : Match s y z) : Match s x z :=
  fun t ht => (h t ht).trans (g t ht)

theorem Match.regular (h : Match s x y) (g : Regular s y) : Regular s x :=
  fun t ht => (h t ht).modest (g t ht)

theorem Match.of_ev (h : Ev (OnCube s (x = y))) : Match s x y :=
  fun _ ht => .of_ev (h.mono fun h => coef_congr (h.subset ht))

theorem Regular.congr (hx : Regular s x) (h : Ev (OnCube s (x = y))) : Regular s y :=
  (Match.of_ev h).symm.regular hx

theorem Regular.of_modest {a : Hy E} (h : Modest a) : Regular s a := by
  intro t _
  rcases eq_empty_or_nonempty t with rfl|ht
  · simpa using h
  · simp only [coef_const, ht]; exact .const _
theorem Regular.const (a : E) : Regular s a := .of_modest (.const _)
theorem Match.of_close {a b : Hy E} (h : Close a b) : Match s a b := by
  intro t _
  rcases eq_empty_or_nonempty t with rfl|ht
  · simpa using h
  · simp only [coef_const, ht]; exact .rfl

theorem Regular.add (hx : Regular s x) (hy : Regular s y) : Regular s (x + y) := by
  intro t ht
  simp only [coef_add]
  exact (hx t ht).add (hy t ht)

theorem Regular.sub (hx : Regular s x) (hy : Regular s y) : Regular s (x - y) := by
  intro t ht
  simp only [coef_sub]
  exact (hx t ht).sub (hy t ht)

theorem Match.add (hx : Match s x x') (hy : Match s y y') : Match s (x + y) (x' + y') := by
  intro t ht
  simp only [coef_add]
  exact (hx t ht).add (hy t ht)

theorem Match.sub (hx : Match s x x') (hy : Match s y y') : Match s (x - y) (x' - y') := by
  intro t ht
  simp only [coef_sub]
  exact (hx t ht).sub (hy t ht)

theorem Regular.base (h : Regular s x) : Modest (vertex ∅ x) := by
  simpa using h ∅ (empty_subset s)
theorem regular_empty : Regular ∅ x ↔ Modest (vertex ∅ x) := by
  refine ⟨Regular.base, fun h t ht => ?_⟩
  rw [subset_empty.mp ht]
  simpa using h

theorem regular_insert (hi : i ∉ s) :
    Regular (insert i s) x ↔ Regular s x ∧ Regular s (delta i x) := by
  constructor
  · intro h
    refine ⟨h.subset (subset_insert ..), fun t ht => ?_⟩
    have nit : i ∉ t := fun a => hi (ht a)
    simpa only [coef_insert, nit, not_false_eq_true] using h _ (insert_subset_insert i ht)
  · rintro ⟨h, g⟩ t ht
    by_cases he : i ∈ t
    · rw [← insert_erase he]
      simp only [coef_insert, notMem_erase, not_false_eq_true]
      exact g _ ((erase_subset_erase i ht).trans (by rw [erase_insert hi]))
    · exact h t (fun a ha => (mem_insert.mp (ht ha)).resolve_left (by rintro rfl; contradiction))

theorem Regular.diff (h : Regular (insert i s) x) (hi : i ∉ s) :
    Regular s (delta i x) := ((regular_insert hi).mp h).2

theorem Match.base (h : Match s x y) : Close (vertex ∅ x) (vertex ∅ y) := by
  simpa using h ∅ (empty_subset s)
theorem match_empty : Match ∅ x y ↔ Close (vertex ∅ x) (vertex ∅ y) := by
  refine ⟨Match.base, fun h t ht => ?_⟩
  rw [subset_empty.mp ht]
  simpa using h

theorem match_insert (hi : i ∉ s) :
    Match (insert i s) x y ↔ Match s x y ∧ Match s (delta i x) (delta i y) := by
  constructor
  · intro h
    refine ⟨h.subset (subset_insert ..), fun t ht => ?_⟩
    have nit : i ∉ t := fun a => hi (ht a)
    simpa only [coef_insert, nit, not_false_eq_true] using h _ (insert_subset_insert i ht)
  · rintro ⟨h, g⟩ t ht
    by_cases he : i ∈ t
    · rw [← insert_erase he]
      simp only [coef_insert, notMem_erase, not_false_eq_true]
      exact g _ ((erase_subset_erase i ht).trans (by rw [erase_insert hi]))
    · exact h t (fun a ha => (mem_insert.mp (ht ha)).resolve_left (by rintro rfl; contradiction))

theorem Match.diff (h : Match (insert i s) x y) (hi : i ∉ s) :
    Match s (delta i x) (delta i y) := ((match_insert hi).mp h).2

theorem Regular.pair {y : HC F} (hx : Regular s x) (hy : Regular s y) :
    Regular s (x, y) := by
  intro t ht
  simp only [coef_pair]
  exact (hx t ht).pair (hy t ht)
theorem Match.pair {y y' : HC F} (hx : Match s x x') (hy : Match s y y') :
    Match s (x,y) (x',y') := by
  intro t ht
  simp only [coef_pair]
  exact (hx t ht).pair (hy t ht)

theorem Regular.const_smul {a : Hy ℝ} (ha : Modest a) (hx : Regular s x) :
    Regular s (a • x) := by
  intro t ht
  simp only [coef_smul]
  exact ha.smul (hx t ht)

theorem Regular.step_smul (h : Regular s x) : Match s (step • x) 0 := by
  intro t ht
  simp only [coef_smul, coef_zero]
  exact (h t ht).step_smul

theorem Regular.match_shift (h : Regular (insert i s) x) (hi : i ∉ s) :
    Match s (cshift {i} x) x := by
  simpa only [add_zero, ← shift_delta] using (Match.refl x).add ((h.diff hi).step_smul)
theorem Regular.shift (h : Regular (insert i s) x) (hi : i ∉ s) :
    Regular s (cshift {i} x) :=
  (h.match_shift hi).regular (h.subset (subset_insert ..))

theorem Regular.close_vertex (h : Regular s x) (ht : t ⊆ s) :
    Close (vertex t x) (vertex ∅ x) := by
  replace h := h.subset ht
  clear ht
  induction t using Finset.induction_on generalizing x with
  | empty => exact .rfl
  | @insert i t hi ih =>
    simpa only [vertex_cshift, union_comm t {i}, singleton_union] using
      (ih (h.shift hi)).trans (h.match_shift hi).base

theorem delta_app [UIdx] (i : ℕ) (f : Cu (E →L[ℝ] F)) (x : Cu E) [CIdx] :
    delta i (f x) = f (delta i x) + (delta i f) (cshift {i} x) := by
  change step⁻¹ • ((cshift {i} f) (cshift {i} x) - f x) = _
  unfold delta
  rw [map_smul, map_sub, smul_apply, sub_apply, ← smul_add]
  congr 1
  abel

variable {f g : HC (E →L[ℝ] F)}

theorem Regular.app (hf : Regular s f) (hx : Regular s x) : Regular s (f x) := by
  induction s using Finset.induction_on generalizing f x with
  | empty => exact regular_empty.mpr (hf.base.app hx.base)
  | @insert i s hi ih =>
    obtain ⟨f0, f1⟩ := (regular_insert hi).mp hf
    obtain ⟨x0, x1⟩ := (regular_insert hi).mp hx
    refine (regular_insert hi).mpr ⟨ih f0 x0, ?_⟩
    simp only [delta_app]
    exact (ih f0 x1).add (ih f1 (hx.shift hi))

theorem Match.app (hf : Match s f g) (hx : Match s x y) (hg : Regular s g) (hy : Regular s y) :
    Match s (f x) (g y) := by
  induction s using Finset.induction_on generalizing f g x y with
  | empty => exact match_empty.mpr (hf.base.app hx.base hg.base hy.base)
  | @insert i s hi ih =>
    obtain ⟨f0, f1⟩ := (match_insert hi).mp hf
    obtain ⟨x0, x1⟩ := (match_insert hi).mp hx
    obtain ⟨g0, g1⟩ := (regular_insert hi).mp hg
    obtain ⟨y0, y1⟩ := (regular_insert hi).mp hy
    have m := ((hx.regular hy).match_shift hi).trans (x0.trans (hy.match_shift hi).symm)
    refine (match_insert hi).mpr ⟨ih f0 x0 g0 y0, ?_⟩
    simp only [delta_app]
    exact (ih f0 x1 g0 y1).add (ih f1 m g1 (hy.shift hi))

theorem Regular.delta_app (hf : Regular (insert i s) f) (hx : Regular (insert i s) x)
    (hi : i ∉ s) :
    Match s (delta i (f x)) (f (delta i x) + (delta i f) x) := by
  simp only [Generic.delta_app]
  exact .add .rfl (.app .rfl (hx.match_shift hi) (hf.diff hi) (hx.subset (subset_insert ..)))

theorem Regular.map (f : E →L[ℝ] F) (hx : Regular s x) : Regular s (f x) :=
  (Regular.const f).app hx

theorem Match.map (f : E →L[ℝ] F) (hx : Match s x y) : Match s (f x) (f y) := by
  intro t ht
  simp only [coef_map]
  exact Close.app_right (.const _) (hx t ht)

theorem Regular.fst {z : HC (E × F)} (h : Regular s z) : Regular s z.1 :=
  h.map (ContinuousLinearMap.fst ℝ E F)
theorem Regular.snd {z : HC (E × F)} (h : Regular s z) : Regular s z.2 :=
  h.map (ContinuousLinearMap.snd ℝ E F)
theorem Match.fst {z w : HC (E × F)} (h : Match s z w) : Match s z.1 w.1 :=
  h.map (ContinuousLinearMap.fst ℝ E F)
theorem Match.snd {z w : HC (E × F)} (h : Match s z w) : Match s z.2 w.2 :=
  h.map (ContinuousLinearMap.snd ℝ E F)

theorem Regular.smul {a : HC ℝ} (ha : Regular s a) (hx : Regular s x) :
    Regular s (a • x) := by
  let f : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  change Regular s ((f a) x)
  exact (ha.map f).app hx

end Cubes

section Bridge

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Finset ℕ} {x y : HC E}

theorem ev_cube {s : Finset ℕ} {p : HC Prop} :
    Ev (OnCube s p) ↔ ∀ t ⊆ s, Ev (vertex t p) := by
  simp only [onCube_iff, ← mem_powerset]
  exact Filter.eventually_all_finset _

theorem box_N [UIdx] (s : Finset ℕ) (x : Cu E) :
    (box s).N x = ∑ t ∈ s.powerset, ‖coef t x‖ :=
  (box s).N_eq_sum _

private theorem tiny_add {a b : Hy ℝ} (ha : a ≺[poly] 1) (hb : b ≺[poly] 1) :
    a + b ≺[poly] 1 := by ugrow [ha,hb]

private theorem sum_prop {ι : Type*} (P : Hy ℝ → Prop)
    (zero : P 0) (add : ∀ x y : Hy ℝ, P x → P y → P (x+y))
    (s : Finset ι) (f : Hy (ι → ℝ)) (h : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add _ _ (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem regular_iff_N :
    Regular s x ↔ (box s).N x ≲[poly] 1 := by
  constructor
  · intro h
    simp only [box_N]
    exact sum_prop (fun z => z ≲[poly] 1) Budget.Bound.zero
      (fun _ _ => Budget.Bound.add) _ (fun t => ‖coef t x‖)
      (fun t ht => h t (mem_powerset.mp ht))
  · intro h t ht
    exact Modest.of_bound h (.of_forall ((box s).coeff_le ht _))

theorem match_iff_N :
    Match s x y ↔ (box s).N (x-y) ≺[poly] 1 := by
  constructor
  · intro h
    simp only [box_N, coef_sub]
    exact sum_prop (fun z => z ≺[poly] 1) (show 0 ≺[poly] 1 by ugrow [])
      (fun _ _ => tiny_add) _ (fun t => ‖coef t x - coef t y‖)
      (fun t ht => h t (mem_powerset.mp ht))
  · intro h t ht
    refine Close.of_bound h (.of_forall ?_)
    intro
    rw [← coef_sub]
    exact (box s).coeff_le ht _

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
