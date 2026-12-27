module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Roots

/-!
# Compact: detecting the root span and controlling the root lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

lemma char_conj {A : Type*} [Group A] [TopologicalSpace A]
    (χ : A →ₜ* ℂ) (k t : A) : χ (k * t * k⁻¹) = χ t := by
  rw [map_mul, map_mul, mul_comm (χ k), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

namespace Model

variable {E : Submodule ℝ (V n)} (m : Model E)

/-- Exponentials in the compact group. -/
def tk {a : V n} (ha : a ∈ E) : m.K := ⟨tor a, m.T_le (tor_mem ha)⟩

lemma tk_add {a b : V n} (ha : a ∈ E) (hb : b ∈ E) :
    m.tk (E.add_mem ha hb) = m.tk ha * m.tk hb :=
  Subtype.ext (tor_add ..)

lemma tk_neg {a : V n} (ha : a ∈ E) : m.tk (E.neg_mem ha) = (m.tk ha)⁻¹ :=
  Subtype.ext (tor_neg ..)

lemma tk_congr {a b : V n} {ha : a ∈ E} {hb : b ∈ E} (h : a = b) :
    m.tk ha = m.tk hb := by cases h; rfl

variable {m} {a α : V n}

lemma tk_mirror (χ : m.K →ₜ* ℂ) (hr : α ∈ m.roots) (ha : a ∈ E) :
    χ (m.tk (mirror_mem (root_mem hr) ha)) = χ (m.tk ha) := by
  let w : m.K := ⟨_, wK hr⟩
  convert char_conj χ w (m.tk ha) using 2
  exact Subtype.ext (w_tor hr ha).symm

lemma tk_root (χ : m.K →ₜ* ℂ) (hr : α ∈ m.roots) (s : ℝ) :
    χ (m.tk (E.smul_mem s (root_mem hr))) = 1 := by
  have h := E.smul_mem (s / 2) (root_mem hr)
  have e : s • α = (s / 2) • α + (s / 2) • α := by module
  have r : m.tk (mirror_mem (root_mem hr) h) = (m.tk h)⁻¹ := by
    rw [← m.tk_neg]
    exact m.tk_congr (by rw [map_smul, mirror_self, smul_neg])
  rw [m.tk_congr (hb := E.add_mem h h) e, m.tk_add h h, map_mul]
  nth_rw 2 [← tk_mirror χ hr h]
  rw [r, ← map_mul, mul_inv_cancel, map_one]

def spanR (m : Model E) : Submodule ℝ (V n) :=
  Submodule.span ℝ (m.roots : Set (V n))

lemma spanR_le (m : Model E) : m.spanR ≤ E :=
  Submodule.span_le.mpr (fun _ => root_mem)

lemma tk_span (χ : m.K →ₜ* ℂ) (h : a ∈ m.spanR) (s : ℝ) :
    χ (m.tk (E.smul_mem s (m.spanR_le h))) = 1 := by
  induction h using Submodule.span_induction generalizing s with
  | mem _ hx => exact tk_root χ hx s
  | zero =>
    convert map_one χ using 2
    exact Subtype.ext (show tor (s • (0 : V n)) = 1 by simp)
  | add a b ha hb ih jh =>
    rw [m.tk_congr (hb := E.add_mem (E.smul_mem s (m.spanR_le ha))
      (E.smul_mem s (m.spanR_le hb))) (smul_add ..),
      m.tk_add (E.smul_mem s (m.spanR_le ha)) (E.smul_mem s (m.spanR_le hb)), map_mul, ih, jh, mul_one]
  | smul c a ha ih =>
    rw [m.tk_congr (hb := E.smul_mem (s * c) (m.spanR_le ha)) (smul_smul ..), ih]

/-- Integral root span. -/
def spanZ (m : Model E) : AddSubgroup (V n) :=
  AddSubgroup.closure (m.roots : Set (V n))

lemma spanZ_le (m : Model E) : m.spanZ ≤ m.spanR.toAddSubgroup :=
  (AddSubgroup.closure_le _).mpr (fun _ ha => Submodule.subset_span ha)

lemma gap_of_entry {x : M n} (hx : x ∈ m.L) {i j : n} (hne : x i j ≠ 0) :
    gap E i j ∈ m.spanZ := by
  by_cases h : gap E i j = 0
  · rw [h]; exact m.spanZ.zero_mem
  apply AddSubgroup.subset_closure
  apply (m.part_block hx _).root h
  intro e
  exact hne (by simpa [part_apply] using Matrix.ext_iff.mpr e i j)

open scoped Classical
variable (m)

private def pick (i j : n) : ℂ := if gap E i j ∈ m.spanZ then 1 else 0

private def proj (i : n) : M n := Matrix.diagonal (pick m i)

private lemma proj_idem (i : n) : proj m i * proj m i = proj m i := by
  rw [proj, Matrix.diagonal_mul_diagonal]
  congr 1; funext j
  rw [pick]; split <;> simp

private lemma pick_self (i : n) : pick m i i = 1 := by simp [pick, gap]

private lemma proj_commute (i : n) (k : G n) (hk : k ∈ m.K) :
    Commute (proj m i) k.val := by
  apply m.K_ind (p := fun u => Commute (proj m i) u.val) hk
  · exact isClosed_eq (continuous_const.mul Units.continuous_val)
      (Units.continuous_val.mul continuous_const)
  · exact Commute.one_right _
  intro x hx _ _ _ ih
  refine Commute.mul_right (Commute.exp_right ?_) ih
  rw [Commute, SemiconjBy, proj]
  ext j l : 2
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : x j l = 0
  · simp [e]
  have w := gap_of_entry hx e
  have s : gap E i j ∈ m.spanZ ↔ gap E i l ∈ m.spanZ := by
    constructor
    · intro h
      rw [show gap E i l = gap E i j + gap E j l by unfold gap; abel]
      exact m.spanZ.add_mem h w
    · intro h
      rw [show gap E i j = gap E i l - gap E j l by unfold gap; abel]
      exact m.spanZ.sub_mem h w
  rw [mul_comm (pick ..)]
  simp only [pick, s]

lemma gap_of_scalar (his : ScalarOnly m.K) (i j : n) : gap E i j ∈ m.spanZ := by
  obtain ⟨c, eq⟩ := his _ (proj_commute m i)
  have e (l : n) : pick m i l = c := by simpa [proj] using Matrix.ext_iff.mpr eq l l
  by_contra hn
  exact zero_ne_one (calc
    0 = pick m i j := by rw [pick, _root_.ite_eq_right hn]
    _ = 1 := by rw [e, ← e i, pick_self])

private def detect (i : n) : m.K →ₜ* ℂ where
  toFun k := Matrix.det (1 + (k.val.val - 1) * proj m i)
  continuous_toFun := by fun_prop
  map_one' := by simp
  map_mul' k l := by
    rw [← Matrix.det_mul, Subgroup.coe_mul, Units.val_mul]
    congr 1
    let x := k.val.val - 1
    let y := l.val.val - 1
    have hc : Commute (proj m i) y :=
      (proj_commute m i l l.property).sub_right (Commute.one_right _)
    have e : k.val.val * l.val.val - 1 = y + (x + x * y) := by
      dsimp only [x, y]
      rw [mul_sub, sub_mul, one_mul, mul_one]
      abel
    change _ = (1 + x * _) * (1 + y * _)
    rw [e, add_mul, add_mul, add_mul, one_mul, mul_add, mul_one,
      mul_assoc x (proj m i), ← mul_assoc (proj m i), hc.eq, mul_assoc y,
      proj_idem, mul_assoc]
    abel

private def cell (i : n) : Finset n :=
  Finset.univ.filter (fun j => gap E i j ∈ m.spanZ)

omit [Fintype n] in
private lemma cis_sum (s : Finset n) (b : n → ℝ) :
    cis (∑ j ∈ s, b j) = ∏ j ∈ s, cis (b j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih => rw [Finset.sum_insert h, cis_add, ih, Finset.prod_insert h]

private lemma reading (i : n) (ha : a ∈ E) :
    detect m i (m.tk ha) = cis (∑ j ∈ cell m i, a j) := by
  change Matrix.det (1 + ((tor a).val - 1) * proj m i) = _
  rw [tor_eq, proj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, Matrix.det_diagonal, cis_sum, cell, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  rw [pick]
  split
  · ring
  · rw [mul_zero, add_zero]

private lemma cell_sum (ha : a ∈ E)
    (h : ∀ (χ : m.K →ₜ* ℂ) (s : ℝ), χ (m.tk (E.smul_mem s ha)) = 1) (i : n) :
    ∑ j ∈ cell m i, a j = 0 := by
  by_contra ne
  have e := h (detect m i) (Real.pi / ∑ j ∈ cell m i, a j)
  rw [reading] at e
  change cis (∑ j ∈ cell m i, _ * a j) = 1 at e
  rw [← Finset.mul_sum, div_mul_cancel₀ _ ne, cis_pi] at e
  norm_num at e

/-- The real root span is detected by continuous characters. -/
lemma spanR_iff (ha : a ∈ E) :
    a ∈ m.spanR ↔ ∀ (χ : m.K →ₜ* ℂ) (s : ℝ), χ (m.tk (E.smul_mem s ha)) = 1 := by
  refine ⟨fun h χ s => tk_span χ h s, fun h => ?_⟩
  let b := m.spanR.starProjection a
  have hb : b ∈ m.spanR := m.spanR.starProjection_apply_mem _
  have hb' := m.spanR_le hb
  suffices a - b = 0 by rwa [sub_eq_zero.mp this]
  ext i
  have sum : ∑ j ∈ cell m i, (a - b) j = 0 := by
    simp [Finset.sum_sub_distrib, cell_sum m ha h, cell_sum m hb' (fun χ s => tk_span χ hb s)]
  have orth : a - b ∈ m.spanRᗮ := Submodule.sub_starProjection_mem_orthogonal a
  have const (j) (hj : j ∈ cell m i) : (a - b) j = (a - b) i := by
    have hgap := m.spanZ_le (Finset.mem_filter.mp hj).2
    have := orth _ hgap
    rw [gap_inner E i j (E.sub_mem ha hb')] at this
    exact (sub_eq_zero.mp this).symm
  have ne : 0 < (cell m i).card := Finset.card_pos.mpr ⟨i, by simp [cell, gap]⟩
  rw [Finset.sum_congr rfl const, Finset.sum_const, nsmul_eq_mul] at sum
  exact (mul_eq_zero.mp sum).resolve_left (by positivity)

def diffLat (E : Submodule ℝ (V n)) : AddSubgroup (V n) :=
  AddSubgroup.closure {a | ∃ i j, gap E i j = a}

lemma spanZ_eq (hs : ScalarOnly m.K) : m.spanZ = diffLat E := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr fun _ h => AddSubgroup.subset_closure (root_gap h)
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, j, rfl⟩
    exact m.gap_of_scalar hs i j

section
variable (f : V n ≃ₗᵢ[ℝ] V n) (p : Equiv.Perm n)
  (he : ∀ a, f a ∈ E ↔ a ∈ E) (hp : ∀ a ∈ E, f a = pv p a)
include he hp

lemma perm_wt (i : n) : f (wt E i) = wt E (p i) := by
  apply same ((he _).mpr (wt_mem _ _)) (wt_mem _ _)
  intro a ha
  obtain ⟨a, rfl⟩ := f.surjective a
  have ae := (he a).mp ha
  rw [f.inner_map_map, wt_inner i ae, wt_inner _ ha, hp a ae, pv_apply]
  simp

lemma perm_lat {x} (hx : x ∈ lattice E) : f x ∈ lattice E := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [perm_wt f p he hp]
    exact wt_lat _ _
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add]; exact (lattice E).add_mem ih jh
  | neg _ _ ih => rw [map_neg]; exact (lattice E).neg_mem ih

lemma perm_diff {x} (hx : x ∈ diffLat E) : f x ∈ diffLat E := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hw =>
    obtain ⟨i, j, rfl⟩ := hw
    rw [gap, map_sub, perm_wt f p he hp, perm_wt f p he hp]
    exact AddSubgroup.subset_closure ⟨p i, p j, rfl⟩
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add]; exact (diffLat E).add_mem ih jh
  | neg _ _ ih => rw [map_neg]; exact (diffLat E).neg_mem ih

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Model
