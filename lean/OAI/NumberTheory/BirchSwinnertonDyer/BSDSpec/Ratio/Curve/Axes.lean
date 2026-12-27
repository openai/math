module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Scaled

/-!
# Axes and area

Our periods/horizontal-vertical lengths/areas don't have to be normalized.
For instance any positive period on an axis gives the same number up to
a rational factor. We get such a pair for any real curve. We can check the
factors uniformly by area: any non-collinear pair of lattice vectors spans
a parallelogram of the same area up to rational, computable as determinant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve

open BSD.Common Module ComplexConjugate

variable (X : Curve ℂ) (R : Curve ℝ)

/-- Oriented area. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - b.re * a.im

lemma cross_conj (a b : ℂ) : cross (conj a) (conj b) = -cross a b := by
  simp [cross]
  ring

lemma cross_complex (a b : ℂ) :
    (cross a b : ℂ) = (conj a * b - a * conj b) / (2 * Complex.I) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  apply Complex.ext <;> simp [cross]
  ring

lemma cross_mul (k a b : ℂ) :
    cross (k * a) (k * b) = ‖k‖ ^ 2 * cross a b := by
  simp [cross, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Any integral period basis. -/
def pair : Basis (Fin 2) ℤ X.grid :=
  finBasisOfFinrankEq _ _ (by rw [ZLattice.rank ℝ, Complex.finrank_real_complex])

lemma cross_basis_ne (b : Basis (Fin 2) ℝ ℂ) : cross (b 0) (b 1) ≠ 0 := by
  let e := Complex.basisOneI
  have h := (e.isUnit_det b).ne_zero
  rw [Basis.det_apply, Matrix.det_fin_two] at h
  simpa [cross, e, Basis.toMatrix_apply] using h

lemma cross_pair_ne : cross (X.pair 0) (X.pair 1) ≠ 0 := by
  simpa using cross_basis_ne (X.pair.ofZLatticeBasis ℝ X.grid)

def area : ℝ := |cross (X.pair 0) (X.pair 1)|

lemma area_pos : 0 < X.area := abs_pos.mpr X.cross_pair_ne

lemma cross_pair_scaled : Scaled ℚ (cross (X.pair 0) (X.pair 1)) X.area :=
  (Scaled.abs_self _).symm

lemma decompose {z} (hz : z ∈ X.grid) :
    ∃ a b : ℤ, z = a * (X.pair 0 : ℂ) + b * (X.pair 1 : ℂ) := by
  let v : X.grid := ⟨z, hz⟩
  refine ⟨X.pair.repr v 0, X.pair.repr v 1, ?_⟩
  change v.val = _
  simpa [-Basis.sum_repr, Fin.sum_univ_two, zsmul_eq_mul] using congrArg Subtype.val (X.pair.sum_repr v).symm

lemma cross_scaled {z w} (hz : z ∈ X.grid) (hw : w ∈ X.grid) (h : cross z w ≠ 0) :
    Scaled ℚ (cross z w) X.area := by
  obtain ⟨a, b, hz⟩ := X.decompose hz
  obtain ⟨c, d, hw⟩ := X.decompose hw
  let m : ℤ := a * d - b * c
  have he : cross z w = m * cross (X.pair 0) (X.pair 1) := by
    simp [cross, m, hz, hw]
    ring
  apply Scaled.trans _ X.cross_pair_scaled
  have hm : m ≠ 0 := by
    intro hm
    simp [hm, h] at he
  exact Scaled.rat_iff.mpr ⟨m, by exact_mod_cast hm, by rw [Rat.cast_intCast, he]⟩

lemma area_conj (Y : Curve ℂ) (h : ∀ z ∈ X.grid, conj z ∈ Y.grid) :
    Scaled ℚ X.area Y.area := by
  apply X.cross_pair_scaled.symm.trans
  have h' := Y.cross_scaled (h _ (X.pair 0).property) (h _ (X.pair 1).property)
  rw [cross_conj] at h'
  exact (Scaled.neg_self _).symm.trans (h' (neg_ne_zero.mpr X.cross_pair_ne))

lemma area_mul (Y : Curve ℂ) (k : ℂ) (hk : k ≠ 0) (h : ∀ z ∈ X.grid, k * z ∈ Y.grid) :
    Scaled ℚ (‖k‖ ^ 2 * X.area) Y.area := by
  have h' := Y.cross_scaled (h _ (X.pair 0).property) (h _ (X.pair 1).property)
  rw [cross_mul] at h'
  exact (X.cross_pair_scaled.symm.mul_left _).trans (h'
    (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)) X.cross_pair_ne))

/-! ## Axes -/

def horizontalBasis : Basis (Fin 1) ℤ R.grid :=
  finBasisOfFinrankEq _ _ (by rw [ZLattice.rank ℝ, finrank_self])

def width : ℝ := |(R.horizontalBasis 0 : ℝ)|

lemma width_pos : 0 < R.width :=
  abs_pos.mpr (fun h => R.horizontalBasis.ne_zero 0 (Subtype.ext h))

lemma width_mem : R.width ∈ R.grid := by
  unfold width
  rcases abs_choice (R.horizontalBasis 0 : ℝ) with h | h <;> rw [h]
  · exact (R.horizontalBasis 0).property
  · exact R.grid.neg_mem (R.horizontalBasis 0).property

lemma width_complex : (R.width : ℂ) ∈ R.c.grid :=
  (R.mem_grid_ofReal _).mpr R.width_mem

lemma width_multiple {z} (hz : z ∈ R.grid) : ∃ a : ℤ, z = a * R.width := by
  let v : R.grid := ⟨z, hz⟩
  have e : z = R.horizontalBasis.repr v 0 * (R.horizontalBasis 0 : ℝ) := by
    simpa [-Basis.sum_repr, zsmul_eq_mul] using
      congrArg Subtype.val (R.horizontalBasis.sum_repr v).symm
  unfold width
  rcases abs_choice (R.horizontalBasis 0 : ℝ) with h | h <;> rw [h]
  · exact ⟨_, e⟩
  · exact ⟨-(R.horizontalBasis.repr v 0), by rw [Int.cast_neg, neg_mul_neg]; exact e⟩

lemma width_scaled {z : ℝ} (hz : (z : ℂ) ∈ R.c.grid) (hne : z ≠ 0) : Scaled ℚ z R.width := by
  obtain ⟨a, rfl⟩ := R.width_multiple ((R.mem_grid_ofReal _).mp hz)
  have ha : (a : ℝ) ≠ 0 := left_ne_zero_of_mul hne
  exact Scaled.rat_iff.mpr ⟨a, by exact_mod_cast ha, by rw [Rat.cast_intCast]⟩

lemma im_pair_mem {z : ℂ} (hz : z ∈ R.c.grid) :
    ((2 * z.im : ℝ) : ℂ) * Complex.I ∈ R.c.grid := by
  have e : ((2 * z.im : ℝ) : ℂ) * Complex.I = z - conj z := by
    apply Complex.ext <;> simp
    ring
  rw [e]
  exact R.c.grid.sub_mem hz ((R.mem_grid_conj z).mpr hz)

lemma height_exists : ∃ h : ℝ, 0 < h ∧ (h : ℂ) * Complex.I ∈ R.c.grid := by
  obtain ⟨z, hz, him⟩ : ∃ z ∈ R.c.grid, z.im ≠ 0 := by
    by_contra! hf
    apply R.c.cross_pair_ne
    simp [cross, hf _ (R.c.pair 0).property, hf _ (R.c.pair 1).property]
  rcases lt_or_gt_of_ne him with him | him
  · exact ⟨2 * (-z).im, by rw [Complex.neg_im]; linarith, R.im_pair_mem (R.c.grid.neg_mem hz)⟩
  · exact ⟨2 * z.im, by positivity, R.im_pair_mem hz⟩

/-- A positive imaginary-axis period (unlike width, needn't be primitive). -/
def rise : ℝ := R.height_exists.choose

lemma rise_pos : 0 < R.rise := R.height_exists.choose_spec.1

lemma rise_mem : (R.rise : ℂ) * Complex.I ∈ R.c.grid :=
  R.height_exists.choose_spec.2

def slope : ℝ := R.rise / R.width

lemma slope_pos : 0 < R.slope := div_pos R.rise_pos R.width_pos

lemma width_slope : R.width * R.slope = R.rise := by
  rw [slope, mul_div_cancel₀ _ R.width_pos.ne']

lemma axes_aux (h : ℝ) (hm : (h : ℂ) * Complex.I ∈ R.c.grid) (hp : h ≠ 0) :
    Scaled ℚ (R.width * h) R.c.area := by
  have key := R.c.cross_scaled R.width_complex hm
  have e : cross R.width (h * Complex.I) = R.width * h := by simp [cross]
  rw [e] at key
  exact key (mul_ne_zero R.width_pos.ne' hp)

lemma axes_area : Scaled ℚ (R.width ^ 2 * R.slope) R.c.area := by
  rw [sq, mul_assoc, width_slope]
  exact R.axes_aux _ R.rise_mem R.rise_pos.ne'

lemma rise_scaled (h : ℝ) (hm : (h : ℂ) * Complex.I ∈ R.c.grid) (hp : h ≠ 0) :
    Scaled ℚ h R.rise := by
  refine Scaled.mul_cancel ?_ (Scaled.refl R.width) R.width_pos.ne'
  rw [mul_comm h, mul_comm R.rise]
  exact (R.axes_aux h hm hp).trans (R.axes_aux _ R.rise_mem R.rise_pos.ne').symm

/-! ## Rational span and denominator clearing -/

def hull (D : Submodule ℤ ℂ) := Submodule.span ℚ (D : Set ℂ)

lemma mem_hull {D : Submodule ℤ ℂ} {z} :
    z ∈ hull D ↔ ∃ n : ℕ, 0 < n ∧ n * z ∈ D := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem z hz => exact ⟨1, by decide, by simpa⟩
    | zero => exact ⟨1, by decide, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm, ha⟩ := ha
      obtain ⟨n, hn, hb⟩ := hb
      refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
      rw [show ((m*n:ℕ) : ℂ) * (a+b) = n • (m*a) + m • (n*b) by
        push_cast; simp only [nsmul_eq_mul]; ring]
      exact D.add_mem (D.smul_of_tower_mem n ha) (D.smul_of_tower_mem m hb)
    | smul q z _ hz =>
      obtain ⟨n, hn, hz⟩ := hz
      refine ⟨q.den*n, Nat.mul_pos q.den_pos hn, ?_⟩
      have eq : (q:ℂ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
      rw [show ((q.den*n:ℕ) : ℂ) * (q • z) = q.num • (n * z) by
        rw [zsmul_eq_mul, ← eq, Rat.smul_def]; push_cast; ring]
      exact D.smul_mem _ hz
  · rintro ⟨n, hn, hz⟩
    have := (hull D).smul_mem (n : ℚ)⁻¹ (Submodule.subset_span hz)
    simpa [Rat.smul_def, hn.ne'] using this

/-- Clear a common denominator on a source grid. -/
lemma clear (D : Submodule ℤ ℂ) (k : ℂ)
    (h : ∀ z ∈ X.grid, k * z ∈ hull D) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ X.grid, (n * k) * z ∈ D := by
  obtain ⟨m, hm, ha⟩ := mem_hull.mp (h _ (X.pair 0).property)
  obtain ⟨n, hn, hb⟩ := mem_hull.mp (h _ (X.pair 1).property)
  refine ⟨m*n, Nat.mul_pos hm hn, fun z hz => ?_⟩
  obtain ⟨a,b,e⟩ := X.decompose hz
  rw [show ((m*n:ℕ) : ℂ) * k * z =
    (a*n) • (m * (k * (X.pair 0 : ℂ))) + (b*m) • (n * (k * (X.pair 1 : ℂ))) by
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring]
  exact D.add_mem (D.smul_mem _ ha) (D.smul_mem _ hb)

lemma hull_grid_eq :
    hull X.grid = Submodule.span ℚ (Set.range fun i => (X.pair i : ℂ)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · intro z hz
    obtain ⟨a,b,rfl⟩ := X.decompose hz
    let D := Submodule.span ℚ (Set.range fun i => (X.pair i : ℂ))
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact D.add_mem (D.smul_of_tower_mem a (Submodule.subset_span ⟨0,rfl⟩))
      (D.smul_of_tower_mem b (Submodule.subset_span ⟨1,rfl⟩))
  · rintro _ ⟨i,rfl⟩; exact (X.pair i).property

instance : FiniteDimensional ℚ (hull X.grid) := by
  rw [hull_grid_eq]
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range _)

lemma hull_rank : finrank ℚ (hull X.grid) = 2 := by
  have hr : LinearIndependent ℝ (fun i => (X.pair i : ℂ)) := by
    have he : ⇑(X.pair.ofZLatticeBasis ℝ X.grid) = fun i => (X.pair i : ℂ) := by
      funext i; simp
    rw [← he]; exact Basis.linearIndependent _
  rw [hull_grid_eq, finrank_span_eq_card (hr.restrict_scalars' ℚ), Fintype.card_fin]

/-! ## Calibration -/

/-- In the current basis the lattice spans ℚ + ℚ it. -/
structure Calibrated (t : ℝ) : Prop where
  pos : 0 < t
  one : 1 ∈ hull X.grid
  imag : Complex.I * t ∈ hull X.grid

variable {X} {t : ℝ}

lemma Calibrated.eq (h : X.Calibrated t) :
    hull X.grid = Submodule.span ℚ {1, Complex.I * t} := by
  symm
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (by simpa [Set.insert_subset_iff] using And.intro h.one h.imag)) ?_
  have hli : LinearIndependent ℚ ![1, Complex.I * t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp [Fin.sum_univ_two, Rat.smul_def] at hg
    fin_cases i
    · simpa using congrArg Complex.re hg
    · simpa [h.pos.ne'] using congrArg Complex.im hg
  rw [hull_rank, ← Matrix.range_cons_cons_empty _ _ ![], finrank_span_eq_card hli,
    Fintype.card_fin]

lemma Calibrated.mem (h : X.Calibrated t) (z : ℂ) :
    z ∈ hull X.grid ↔ ∃ x y : ℚ, z = x + y * Complex.I * t := by
  simp_rw [h.eq, Submodule.mem_span_pair, Rat.smul_def, mul_one, mul_assoc]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

lemma Calibrated.of_scaled (h : X.Calibrated t) {s : ℝ} (hp : 0 < s) (hs : Scaled ℚ s t) :
    X.Calibrated s := by
  refine ⟨hp, h.one, (h.mem _).mpr ?_⟩
  obtain ⟨q, _, rfl⟩ := Scaled.rat_iff.mp hs
  exact ⟨0,q,by push_cast; ring⟩

/-- Calibrate using the real width. -/
abbrev normal := R.scale R.width_pos.ne'

lemma normal_mem_grid (z : ℂ) :
    z ∈ R.normal.c.grid ↔ z * R.width ∈ R.c.grid := by
  rw [normal, c, bc_scale, mem_grid_scale]
  rfl

lemma calibrated_normal : R.normal.c.Calibrated R.slope := by
  refine ⟨R.slope_pos, Submodule.subset_span ?_, Submodule.subset_span ?_⟩
  · simpa [normal_mem_grid] using R.width_complex
  · change Complex.I * R.slope ∈ R.normal.c.grid
    rw [normal_mem_grid, mul_assoc, mul_comm (R.slope : ℂ),
      ← Complex.ofReal_mul, width_slope, mul_comm]
    exact R.rise_mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve
