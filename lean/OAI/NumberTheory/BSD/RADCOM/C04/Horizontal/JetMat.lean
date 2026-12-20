module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Local.V

set_option maxHeartbeats 80000

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.JetProof

open Filter Topology Budget

variable {w b : ℝ}

theorem size_le (h : b ≤ w) (D : ℕ) : usize b D ≤ usize w D := by
  unfold usize
  gcongr

theorem size_lt (h : b < w) (hw : 0 < w) : ∀ᶠ D in divFilter, usize b D < usize w D := by
  have ht := (tendsto_usize b).eventually_lt (tendsto_usize w)
    (by rw [max_eq_left hw.le]; exact max_lt h hw)
  filter_upwards [ht, divFilter.eventually_pos] with D hD hd
  rw [div_lt_div_iff_of_pos_right (by positivity)] at hD
  exact_mod_cast hD

theorem size_limit (hw : 0 ≤ w) :
    Tendsto (fun D => (usize w D : ℝ) / dsq D) divFilter (𝓝 w) := by
  simpa only [max_eq_left hw, dsq] using tendsto_usize w

private theorem eventually_pos : ∀ᶠ D in divFilter, 0 < dsq D :=
  divFilter.eventually_pos.mono fun _ => dsq_pos

theorem size_root_limit (w : ℝ) :
    Tendsto (fun D => √(usize w D) / dsq D) divFilter (𝓝 0) := by
  rw [← Real.sqrt_zero]
  have h : Tendsto (fun D => (usize w D : ℝ) / dsq D) divFilter (𝓝 (max w 0)) :=
    tendsto_usize w
  refine (h.div_atTop tendsto_dsq).sqrt.congr (fun D => ?_)
  rw [div_div, ← sq, Real.sqrt_div (by positivity), Real.sqrt_sq (dsq_nonneg D)]

private theorem size_err_limit (hb : 0 < b) (hw : 0 < w) :
    Tendsto (fun D => jetErr (usize w D) (usize b D) / dsq D)
      divFilter (𝓝 (jetErr w b)) :=
  (jetErr_tendsto (size_limit hw.le) (size_limit hb.le) hw.ne').congr (fun _ => by
    rw [div_eq_inv_mul, div_eq_inv_mul, jetErr_scale, div_eq_inv_mul])

variable {E : Curve} {F : NF} {S : Finset Nat.Primes} {P : E.Point KB}

private theorem cost_margin (hb : 0 < b) (hw : b ≤ w) :
    w * E.height P + E.jetC * jetErr w b < E.jetCost w P b := by
  unfold Curve.jetCost
  have hl : 1 + Real.log (w/b) ≤ 2 * Real.log (2*w/b) := by
    have hk := Real.log_nonneg ((one_le_div hb).mpr hw)
    rw [mul_div_assoc, Real.log_mul (by norm_num)
      (div_pos (hb.trans_le hw) hb).ne']
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn : 0 < Real.log (2*w/b) := Real.log_pos ((one_lt_div hb).mpr (by linarith))
  unfold Curve.jetCostC jetErr
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hb.le) E.jetC_nonneg
  linarith only [h, mul_pos hb hn]

/-- Scale-up of the jet row estimate; the slack in the cost
constant absorbs lower-order terms. -/
theorem eventually_cost (F : NF) (S : Finset Nat.Primes) (P : E.Point KB)
    (hb : 0 < b) (hw : b ≤ w) (c : ℝ) :
    ∀ᶠ D in divFilter, ∀ i : ℕ, i < usize b D →
      (usize w D : ℝ) * E.height P + E.jetC * jetErr (usize w D) i +
        E.jetD F S * √(usize w D) + c ≤ dsq D * E.jetCost w P b := by
  have hw0 := hb.trans_le hw
  have h :=
    ((((size_limit hw0.le).mul_const (E.height P)).add
      ((size_err_limit hb hw0).const_mul E.jetC)).add
      ((size_root_limit w).const_mul (E.jetD F S))).add (tendsto_dsq.const_div_atTop c)
  rw [mul_zero, add_zero, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (cost_margin hb hw)), eventually_pos] with D hD hd i hi
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
    ← add_div, div_lt_iff₀' hd] at hD
  apply le_trans _ hD.le
  have := jetErr_mono (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_le.mpr hi.le)
    (Nat.cast_le.mpr (size_le hw D))
  gcongr
  exact E.jetC_nonneg

/-! ## Global budgets -/

theorem good {A : (Mold.unary w).Mat (.unary b)} {g : Ground}
    (h : Based g (entries A)) : A.Good g :=
  ⟨Mold.good_unary .., Mold.good_unary .., rfl, h, by simp, by simp⟩

theorem field_mat (D i j) : E.jetMat F S w P b D i j ∈ F := by
  unfold Curve.jetMat
  rw [cutRows_apply]
  split
  · exact E.jetRows_field ..
  · exact zero_mem _

theorem based_mat : Based F (entries (E.jetMat F S w P b)) :=
  based_nf.mpr (Eventually.of_forall fun _ => entries_subset.mpr (field_mat _))

theorem integral_mat (D i j) : IsIntegral ℤ (E.jetMat F S w P b D i j) := by
  unfold Curve.jetMat
  rw [cutRows_apply]
  split
  · exact E.jetRows_integral ..
  · exact isIntegral_zero

section
variable [JetRowThm]

private theorem eventually_arch (S : Finset Nat.Primes) (hP : P ∈ E.rational F) (w b : ℝ) :
    ∀ᶠ D in divFilter, ∀ i j (v : Abs none), v.abs (E.jetMat F S w P b D i j) ≤
      Real.exp (dsq D * E.jetCost w P (min w b)) := by
  rcases le_or_gt w 0 with hw|hw
  · filter_upwards with D i j
    exact ((usize_of_nonpos hw D) ▸ j : Fin 0).elim0
  rcases le_or_gt b 0 with hb|hb
  · filter_upwards with D i
    exact ((usize_of_nonpos hb D) ▸ i : Fin 0).elim0
  filter_upwards [eventually_cost F S P (lt_min hw hb) (min_le_left ..) 0] with D h i j v
  change Fin (usize b D) at i
  unfold Curve.jetMat
  rw [cutRows_apply]
  split
  next hi =>
    have hi' : i.val < usize (min w b) D := by
      rcases le_total w b with h|h
      · rw [min_eq_left h]; exact hi
      rw [min_eq_right h]; exact i.isLt
    specialize h _ hi'
    rw [add_zero] at h
    exact ((E.jetRows_arch S _ hP).bound v _ j).trans (Real.exp_le_exp.mpr h)
  next => rw [map_zero]; exact Real.exp_nonneg _

private theorem pays_mat' (hP : P ∈ E.rational F) :
    Pays (E.jetCost w P (min w b) • Bill.atRP none) (entries (E.jetMat F S w P b)) := by
  apply pays_of_covers
  filter_upwards [eventually_arch S hP w b] with D h
  rw [forall_mem_entries]
  rintro i j (_|p) v
  · simpa using h i j v
  · simpa [Bill.atRP_apply] using v.integral_le_one (integral_mat (S := S) (P := P)
      (F := F) (w := w) (b := b) D i j)

theorem pays_mat (hP : P ∈ E.rational F) (hb : b ≤ w) :
    Pays (E.jetCost w P b • Bill.atRP none) (entries (E.jetMat F S w P b)) :=
  by simpa only [min_eq_right hb] using pays_mat' (w := w) (b := b) (S := S) hP

theorem global_mat (hP : P ∈ E.rational F) (S : Finset Nat.Primes) (w b : ℝ) :
    (E.jetMat F S w P b).Global ⊤ :=
  ⟨good (based_mat.mono le_top), _, pays_mat' hP⟩

end

/-! ## Matrix splittings -/

/-- A square matrix over a subring of KB has inverse entries there
provided the reciprocal determinant is also in the subring. -/
theorem inv_over {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι KB} {R : Type*} [SetLike R KB] [SubringClass R KB] {T : R}
    (h : ∀ i j, A i j ∈ T) (hd : A.det ∈ T → A.det⁻¹ ∈ T)
    (i j) : A⁻¹ i j ∈ T := by
  let M : Matrix ι ι T := Matrix.of fun i j => ⟨_, h i j⟩
  let f := SubringClass.subtype T
  have eq : f.mapMatrix M = A := rfl
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  apply mul_mem
  · apply hd
    rw [← eq, ← f.map_det]
    exact M.det.property
  · rw [← eq, ← f.map_adjugate]
    exact (M.adjugate i j).property

private theorem cut_inv {m n : ℕ} (h : m ≤ n)
    (J : Matrix (Fin n) (Fin n) KB) (hu : IsUnit J.det) :
    cutRows m J * (J⁻¹).submatrix id (Fin.castLE h) = 1 := by
  have hc : cutRows m J = J.submatrix (Fin.castLE h) id := by
    ext
    exact cutRows_apply_le J h _ _
  rw [hc, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, J.mul_nonsing_inv hu]
  exact Matrix.submatrix_one _ (Fin.castLE_injective h)

variable (F S P) (hb : b ≤ w)

/-- Desired right inverse for local splitting (no global budget). -/
def back (hb : b ≤ w) : (Mold.unary b).Mat (.unary w) :=
  fun D => (E.jetRows F P S _)⁻¹.submatrix id (Fin.castLE (size_le hb D))

theorem cancel (D) : E.jetMat F S w P b D * back F S P hb D = 1 :=
  cut_inv (size_le hb D) _ (E.jetRows_unit_det ..)

include hb in
theorem rate : Tendsto (E.jetMat F S w P b).rate divFilter (𝓝 (max b 0)) := by
  refine (Mold.rate_unary b).congr fun D => ?_
  have h := Matrix.rank_mul_le_left (E.jetMat F S w P b D) (back F S P hb D)
  rw [cancel, Matrix.rank_one] at h
  rw [Mold.Mat.rate, Mold.Mat.rate, Mold.id_unary, Matrix.rank_one,
    h.antisymm (Matrix.rank_le_card_height _), Mold.grade_unary, Mold.grade_unary]

theorem back_good : (back F S P hb).Good ⊤ := by
  apply good
  refine ⟨F, le_top, Eventually.of_forall fun D => entries_subset.mpr fun i j => ?_⟩
  exact inv_over (E.jetRows_field F P S _) (fun h => inv_mem h) _ _

theorem low_of_one {X Y : Mold} {A : X.Mat Y} {r : RP} {v : Abs r}
    (h : ∀ᶠ D in divFilter, ∀ i j, v.abs (A D i j) ≤ 1) : Low v 0 (entries A) := by
  intro ε he
  filter_upwards [h] with D h
  rw [forall_mem_entries]
  intro i j
  apply (h i j).trans
  rw [zero_add]
  exact Real.one_le_exp (mul_nonneg (dsq_nonneg D) he.le)

variable {p : Nat.Primes}

theorem low_mat (v : Abs (some p)) : Low v 0 (entries (E.jetMat F S w P b)) :=
  low_of_one (Eventually.of_forall fun _ _ _ => v.integral_le_one (integral_mat ..))

theorem low_back (hp : E.Good p) (hs : p ∈ S) (v : Abs (some p)) :
    Low v 0 (entries (back F S P hb)) := by
  apply low_of_one
  filter_upwards with D i j
  rw [← v.mem_V]
  unfold back
  rw [Matrix.submatrix_apply]
  apply inv_over
  · intro _ _
    exact v.mem_V.mpr (v.integral_le_one (E.jetRows_integral ..))
  · intro _
    rw [v.mem_V, map_inv₀, E.jetRows_det_abs F P S _ hp hs v, inv_one]

end OAI.NumberTheory.BSD.RADCOM.JetProof
