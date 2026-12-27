module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs

/-! Basic operations and bounds on profiles. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Real Set Filter
open scoped Topology

namespace BSD.P2.Profile

variable (p q : Profile) (z w : TimeAxis) (F K : Level)

/-- Balanced signal at level F. Respects restriction assuming p.AtLevel F. -/
def balDown (x : F.Time) : ℝ := exp (x.t/2) * p.down F x

lemma balDown_eq (x) : p.balDown F x = p.bal (F.liftTime x) := rfl

@[fun_prop] lemma measurable_balDown : Measurable (p.balDown F) :=
  p.measurable_bal.comp F.continuous_liftTime.measurable

def balEval : Profile →ₗ[ℝ] ℝ :=
  exp (z.t/2) • eval z

@[simp] lemma balEval_apply : balEval z p = p.bal z := rfl

lemma bal_le_bal : p.bal z ≤ q.bal z ↔ p z ≤ q z :=
  mul_le_mul_iff_right₀ (exp_pos _)

@[simp] lemma bal_eq_bal : p.bal z = q.bal z ↔ p z = q z :=
  mul_right_inj' (exp_ne_zero _)

lemma bal_nonneg : 0 ≤ p.bal z ↔ 0 ≤ p z := mul_nonneg_iff_of_pos_left (exp_pos _)

@[simp] lemma bal_eq_zero : p.bal z = 0 ↔ p z = 0 := by simp [bal]

@[simp] lemma down_zero (x) :
    (0 : Profile).down F x = 0 := rfl

@[simp] lemma down_add (x) :
    (p + q).down F x = p.down F x + q.down F x := rfl

@[simp] lemma down_neg (x) :
    (-p).down F x = -p.down F x := rfl

@[simp] lemma down_sub (x) :
    (p - q).down F x = p.down F x - q.down F x := rfl

@[simp] lemma down_smul (r : ℝ) (x) :
    (r • p).down F x = r * p.down F x := rfl

@[simp] lemma down_nsmul (n : ℕ) (x) :
    (n • p).down F x = n • p.down F x := rfl

@[simp] lemma down_zsmul (n : ℤ) (x) :
    (n • p).down F x = n • p.down F x := rfl

@[simp] lemma down_sup (x) :
    (p ⊔ q).down F x = max (p.down F x) (q.down F x) := rfl

@[simp] lemma down_inf (x) :
    (p ⊓ q).down F x = min (p.down F x) (q.down F x) := rfl

@[simp] lemma down_abs (x) :
    (|p|).down F x = |p.down F x| := rfl

@[simp] lemma down_posPart (x) :
    (p⁺).down F x = (p.down F x)⁺ := rfl

@[simp] lemma down_negPart (x) :
    (p⁻).down F x = (p.down F x)⁻ := rfl

@[simp] lemma bal_zero :
    (0 : Profile).bal z = 0 := map_zero (balEval z)

@[simp] lemma bal_add :
    (p + q).bal z = p.bal z + q.bal z := map_add (balEval z) _ _

@[simp] lemma bal_neg :
    (-p).bal z = -p.bal z := map_neg (balEval z) p

@[simp] lemma bal_sub :
    (p - q).bal z = p.bal z - q.bal z := map_sub (balEval z) _ _

@[simp] lemma bal_smul (r : ℝ) :
    (r • p).bal z = r * p.bal z := map_smul (balEval z) _ _

@[simp] lemma bal_nsmul (n : ℕ) :
    (n • p).bal z = n • p.bal z := map_nsmul (balEval z) _ _

@[simp] lemma bal_zsmul (n : ℤ) :
    (n • p).bal z = n • p.bal z := map_zsmul (balEval z) _ _

@[simp] lemma bal_sup :
    (p ⊔ q).bal z = max (p.bal z) (q.bal z) := mul_max_of_nonneg _ _ (exp_pos _).le

@[simp] lemma bal_inf :
    (p ⊓ q).bal z = min (p.bal z) (q.bal z) := mul_min_of_nonneg _ _ (exp_pos _).le

@[simp] lemma bal_abs :
    (|p|).bal z = |p.bal z| := by simp [bal]

@[simp] lemma bal_posPart :
    (p⁺).bal z = (p.bal z)⁺ := by simp [posPart_def]

@[simp] lemma bal_negPart :
    (p⁻).bal z = (p.bal z)⁻ := by simp [negPart_def]

@[simp] lemma balDown_zero (x) :
    (0 : Profile).balDown F x = 0 := by simp only [balDown_eq, bal_zero]

@[simp] lemma balDown_add (x) :
    (p + q).balDown F x = p.balDown F x + q.balDown F x := by simp only [balDown_eq, bal_add]

@[simp] lemma balDown_neg (x) :
    (-p).balDown F x = -p.balDown F x := by simp only [balDown_eq, bal_neg]

@[simp] lemma balDown_sub (x) :
    (p - q).balDown F x = p.balDown F x - q.balDown F x := by simp only [balDown_eq, bal_sub]

@[simp] lemma balDown_smul (r : ℝ) (x) :
    (r • p).balDown F x = r * p.balDown F x := by simp only [balDown_eq, bal_smul]

@[simp] lemma balDown_nsmul (n : ℕ) (x) :
    (n • p).balDown F x = n • p.balDown F x := by simp only [balDown_eq, bal_nsmul]

@[simp] lemma balDown_zsmul (n : ℤ) (x) :
    (n • p).balDown F x = n • p.balDown F x := by simp only [balDown_eq, bal_zsmul]

@[simp] lemma balDown_sup (x) :
    (p ⊔ q).balDown F x = max (p.balDown F x) (q.balDown F x) := by simp only [balDown_eq, bal_sup]

@[simp] lemma balDown_inf (x) :
    (p ⊓ q).balDown F x = min (p.balDown F x) (q.balDown F x) := by simp only [balDown_eq, bal_inf]

@[simp] lemma balDown_abs (x) :
    (|p|).balDown F x = |p.balDown F x| := by simp only [balDown_eq, bal_abs]

@[simp] lemma balDown_posPart (x) :
    (p⁺).balDown F x = (p.balDown F x)⁺ := by simp only [balDown_eq, bal_posPart]

@[simp] lemma balDown_negPart (x) :
    (p⁻).balDown F x = (p.balDown F x)⁻ := by simp only [balDown_eq, bal_negPart]


lemma le_iff_bal : p ≤ q ↔ ∀ z, p.bal z ≤ q.bal z := by
  simp only [bal_le_bal]
  rfl

lemma ext_bal {p q : Profile} (h : ∀ z, p.bal z = q.bal z) : p = q :=
  ext fun z => (bal_eq_bal ..).mp (h z)
@[simp] lemma transpose_zero :
    (0 : Profile).transpose = 0 := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_zero]

@[simp] lemma transpose_add :
    (p + q).transpose = p.transpose + q.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_add]

@[simp] lemma transpose_neg :
    (-p).transpose = -p.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_neg]

@[simp] lemma transpose_sub :
    (p - q).transpose = p.transpose - q.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_sub]

@[simp] lemma transpose_smul (r : ℝ) :
    (r • p).transpose = r • p.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_smul]

@[simp] lemma transpose_nsmul (n : ℕ) :
    (n • p).transpose = n • p.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_nsmul]

@[simp] lemma transpose_zsmul (n : ℤ) :
    (n • p).transpose = n • p.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_zsmul]

@[simp] lemma transpose_sup :
    (p ⊔ q).transpose = p.transpose ⊔ q.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_sup]

@[simp] lemma transpose_inf :
    (p ⊓ q).transpose = p.transpose ⊓ q.transpose := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_inf]

@[simp] lemma transpose_abs :
    (|p|).transpose = |p.transpose| := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_abs]

@[simp] lemma transpose_posPart :
    (p⁺).transpose = p.transpose⁺ := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_posPart]

@[simp] lemma transpose_negPart :
    (p⁻).transpose = p.transpose⁻ := by
  exact ext_bal fun _ => by simp only [bal_transpose, bal_negPart]
@[simp] lemma left_zero :
    (0 : Profile).left z = 0 := rfl

@[simp] lemma left_add :
    (p + q).left z = p.left z + q.left z := rfl

@[simp] lemma left_neg :
    (-p).left z = -p.left z := rfl

@[simp] lemma left_sub :
    (p - q).left z = p.left z - q.left z := rfl

@[simp] lemma left_smul (r : ℝ) :
    (r • p).left z = r • p.left z := rfl

@[simp] lemma left_nsmul (n : ℕ) :
    (n • p).left z = n • p.left z := rfl

@[simp] lemma left_zsmul (n : ℤ) :
    (n • p).left z = n • p.left z := rfl

@[simp] lemma left_sup :
    (p ⊔ q).left z = (p.left z) ⊔ (q.left z) := rfl

@[simp] lemma left_inf :
    (p ⊓ q).left z = (p.left z) ⊓ (q.left z) := rfl

@[simp] lemma left_abs :
    (|p|).left z = |p.left z| := rfl

@[simp] lemma left_posPart :
    (p⁺).left z = (p.left z)⁺ := rfl

@[simp] lemma left_negPart :
    (p⁻).left z = (p.left z)⁻ := rfl

@[simp] lemma right_zero :
    (0 : Profile).right z = 0 := rfl

@[simp] lemma right_add :
    (p + q).right z = p.right z + q.right z := rfl

@[simp] lemma right_neg :
    (-p).right z = -p.right z := rfl

@[simp] lemma right_sub :
    (p - q).right z = p.right z - q.right z := rfl

@[simp] lemma right_smul (r : ℝ) :
    (r • p).right z = r • p.right z := rfl

@[simp] lemma right_nsmul (n : ℕ) :
    (n • p).right z = n • p.right z := rfl

@[simp] lemma right_zsmul (n : ℤ) :
    (n • p).right z = n • p.right z := rfl

@[simp] lemma right_sup :
    (p ⊔ q).right z = (p.right z) ⊔ (q.right z) := rfl

@[simp] lemma right_inf :
    (p ⊓ q).right z = (p.right z) ⊓ (q.right z) := rfl

@[simp] lemma right_abs :
    (|p|).right z = |p.right z| := rfl

@[simp] lemma right_posPart :
    (p⁺).right z = (p.right z)⁺ := rfl

@[simp] lemma right_negPart :
    (p⁻).right z = (p.right z)⁻ := rfl

@[simp] lemma U_zero :
    (0 : Profile).U z = 0 := by
  exact ext_bal fun _ => by simp only [bal_U, bal_zero]

@[simp] lemma U_add :
    (p + q).U z = p.U z + q.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_add]

@[simp] lemma U_neg :
    (-p).U z = -p.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_neg]

@[simp] lemma U_sub :
    (p - q).U z = p.U z - q.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_sub]

@[simp] lemma U_smul (r : ℝ) :
    (r • p).U z = r • p.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_smul]

@[simp] lemma U_nsmul (n : ℕ) :
    (n • p).U z = n • p.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_nsmul]

@[simp] lemma U_zsmul (n : ℤ) :
    (n • p).U z = n • p.U z := by
  exact ext_bal fun _ => by simp only [bal_U, bal_zsmul]

@[simp] lemma U_sup :
    (p ⊔ q).U z = (p.U z) ⊔ (q.U z) := by
  exact ext_bal fun _ => by simp only [bal_U, bal_sup]

@[simp] lemma U_inf :
    (p ⊓ q).U z = (p.U z) ⊓ (q.U z) := by
  exact ext_bal fun _ => by simp only [bal_U, bal_inf]

@[simp] lemma U_abs :
    (|p|).U z = |p.U z| := by
  exact ext_bal fun _ => by simp only [bal_U, bal_abs]

@[simp] lemma U_posPart :
    (p⁺).U z = (p.U z)⁺ := by
  exact ext_bal fun _ => by simp only [bal_U, bal_posPart]

@[simp] lemma U_negPart :
    (p⁻).U z = (p.U z)⁻ := by
  exact ext_bal fun _ => by simp only [bal_U, bal_negPart]


@[simp] lemma left_one : p.left 1 = p := by ext; simp
@[simp] lemma right_one : p.right 1 = p := by ext; simp
@[simp] lemma U_one : p.U 1 = p := by ext; simp

lemma left_left : (p.left z).left w = p.left (w*z) := by ext; simp [mul_assoc]
lemma right_right : (p.right z).right w = p.right (z*w) := by ext; simp [mul_assoc]
lemma U_U : (p.U z).U w = p.U (z*w) :=
  ext_bal fun _ => by simp [mul_assoc]

lemma left_right : (p.left z).right w = (p.right w).left z := by ext; simp [mul_assoc]

@[simp] lemma transpose_le_transpose : p.transpose ≤ q.transpose ↔ p ≤ q := by
  rw [le_iff_bal, le_iff_bal]
  simp only [bal_transpose]
  symm
  exact inv_surjective.forall

@[simp] lemma left_le_left : p.left z ≤ q.left z ↔ p ≤ q := by
  symm
  rw [le_def]
  exact (mul_left_surjective z⁻¹).forall

@[simp] lemma right_le_right : p.right z ≤ q.right z ↔ p ≤ q := by
  symm
  rw [le_def]
  exact (mul_right_surjective z⁻¹).forall

@[simp] lemma U_le_U : p.U z ≤ q.U z ↔ p ≤ q := by
  rw [le_iff_bal, le_iff_bal]
  simp only [bal_U]
  symm
  exact (mul_right_surjective z⁻¹).forall


variable {ι : Type*}

@[simp] lemma down_sum (s : Finset ι) (f : ι → Profile) (x) :
    (∑ i ∈ s, f i).down F x = ∑ i ∈ s, (f i).down F x := sum_apply ..

@[simp] lemma bal_sum (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).bal z = ∑ i ∈ s, (f i).bal z := map_sum (balEval z) _ _

@[simp] lemma balDown_sum (s : Finset ι) (f : ι → Profile) (x) :
    (∑ i ∈ s, f i).balDown F x = ∑ i ∈ s, (f i).balDown F x :=
  bal_sum (F.liftTime x) s f

def transposeEquiv : Profile ≃+o Profile where
  toFun p := p.transpose
  invFun p := p.transpose
  left_inv _ := by simp [transpose_transpose]
  right_inv _ := by simp [transpose_transpose]
  map_add' _ _ := transpose_add ..
  map_le_map_iff' := transpose_le_transpose ..

@[simp] lemma transposeEquiv_apply : transposeEquiv p = p.transpose := rfl

@[simp] lemma transpose_nonneg : 0 ≤ p.transpose ↔ 0 ≤ p := by
  simpa only [transpose_zero] using transpose_le_transpose 0 p

@[simp] lemma transpose_sum (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).transpose = ∑ i ∈ s, (f i).transpose := map_sum (transposeEquiv) _ _

def leftEquiv : Profile ≃+o Profile where
  toFun p := p.left z
  invFun p := p.left z⁻¹
  left_inv _ := by simp [left_left]
  right_inv _ := by simp [left_left]
  map_add' _ _ := left_add ..
  map_le_map_iff' := left_le_left ..

@[simp] lemma leftEquiv_apply : leftEquiv z p = p.left z := rfl

@[simp] lemma left_nonneg : 0 ≤ p.left z ↔ 0 ≤ p := by
  simpa only [left_zero] using left_le_left 0 p z

@[simp] lemma left_sum (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).left z = ∑ i ∈ s, (f i).left z := map_sum (leftEquiv z) _ _

def rightEquiv : Profile ≃+o Profile where
  toFun p := p.right z
  invFun p := p.right z⁻¹
  left_inv _ := by simp [right_right]
  right_inv _ := by simp [right_right]
  map_add' _ _ := right_add ..
  map_le_map_iff' := right_le_right ..

@[simp] lemma rightEquiv_apply : rightEquiv z p = p.right z := rfl

@[simp] lemma right_nonneg : 0 ≤ p.right z ↔ 0 ≤ p := by
  simpa only [right_zero] using right_le_right 0 p z

@[simp] lemma right_sum (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).right z = ∑ i ∈ s, (f i).right z := map_sum (rightEquiv z) _ _

def UEquiv : Profile ≃+o Profile where
  toFun p := p.U z
  invFun p := p.U z⁻¹
  left_inv _ := by simp [U_U]
  right_inv _ := by simp [U_U]
  map_add' _ _ := U_add ..
  map_le_map_iff' := U_le_U ..

@[simp] lemma UEquiv_apply : UEquiv z p = p.U z := rfl

@[simp] lemma U_nonneg : 0 ≤ p.U z ↔ 0 ≤ p := by
  simpa only [U_zero] using U_le_U 0 p z

@[simp] lemma U_sum (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).U z = ∑ i ∈ s, (f i).U z := map_sum (UEquiv z) _ _


def transposeLinearEquiv : Profile ≃ₗ[ℝ] Profile :=
  { transposeEquiv with map_smul' := fun _ _ => transpose_smul .. }

lemma transpose_right : (p.right z).transpose = z.R • (p.transpose.left z⁻¹) := by
  ext x
  rw [transpose_apply, right_apply, smul_apply, left_apply, inv_inv, transpose_apply,
    TimeType.mul_R, mul_inv, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ z.R_ne_zero]

lemma transpose_left : (p.left z).transpose = z.R • (p.transpose.right z⁻¹) := by
  ext x
  rw [transpose_apply, left_apply, smul_apply, right_apply, inv_inv, transpose_apply,
    TimeType.mul_R, mul_inv_rev, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ z.R_ne_zero]

lemma bal_left : (p.left z).bal w = exp (z.t/2) * p.bal (z⁻¹ * w) := by
  rw [bal, left_apply, bal, TimeType.mul_t, TimeType.inv_t, ← mul_assoc, ← exp_add,
    show z.t/2 + (-z.t+w.t)/2 = w.t/2 by ring]

lemma bal_right : (p.right z).bal w = exp (z.t/2) * p.bal (w * z⁻¹) := by
  rw [bal, right_apply, bal, TimeType.mul_t, TimeType.inv_t, ← mul_assoc, ← exp_add,
    show z.t/2 + (w.t+ -z.t)/2 = w.t/2 by ring]


lemma down_mono {p q : Profile} (h : p ≤ q) : p.down F ≤ q.down F :=
  fun _ => h _

variable {p q F K}
namespace AtLevel

lemma balDown_resTime (hp : p.AtLevel F) (x) : p.balDown F (F.resTime x) = p.bal x := by
  simp only [balDown, hp.down_resTime, bal, Level.resTime_t]

lemma balDown_restrTime (hp : p.AtLevel F) (h : F ≤ K) (x) :
    p.balDown F (Level.restrTime h x) = p.balDown K x := by
  simp only [balDown, hp.down_restrTime, Level.restrTime_t]

lemma le_iff_down (hp : p.AtLevel F) (hq : q.AtLevel F) :
    p ≤ q ↔ p.down F ≤ q.down F :=
  ⟨down_mono F, fun h z => by
    rw [← hp.down_resTime z, ← hq.down_resTime z]; exact h _⟩

lemma ext (hp : p.AtLevel F) (hq : q.AtLevel F) (he : p.down F = q.down F) :
    p = q := le_antisymm ((hp.le_iff_down hq).mpr he.le) ((hq.le_iff_down hp).mpr he.ge)

lemma down_transpose (hp : p.AtLevel F) (x) :
    p.transpose.down F x = x.R⁻¹ * p.down F x⁻¹ := by
  obtain ⟨z,rfl⟩ := F.surjective_resTime x
  rw [hp.transpose.down_resTime, ← map_inv, hp.down_resTime, transpose_apply,
    Level.resTime_R]

lemma balDown_transpose (hp : p.AtLevel F) (x) :
    p.transpose.balDown F x = p.balDown F x⁻¹ := by
  obtain ⟨z,rfl⟩ := F.surjective_resTime x
  rw [hp.transpose.balDown_resTime, ← map_inv, hp.balDown_resTime, bal_transpose]


lemma down_left (hp : p.AtLevel F) (z x) :
    (p.left z).down F x = p.down F ((F.resTime z)⁻¹ * x) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.left z).down_resTime, ← map_inv, ← map_mul, hp.down_resTime, left_apply]

lemma balDown_left (hp : p.AtLevel F) (z x) :
    (p.left z).balDown F x = exp (z.t/2) * p.balDown F ((F.resTime z)⁻¹ * x) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.left z).balDown_resTime, ← map_inv, ← map_mul, hp.balDown_resTime, bal_left]

lemma down_right (hp : p.AtLevel F) (z x) :
    (p.right z).down F x = p.down F (x * (F.resTime z)⁻¹) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.right z).down_resTime, ← map_inv, ← map_mul, hp.down_resTime, right_apply]

lemma balDown_right (hp : p.AtLevel F) (z x) :
    (p.right z).balDown F x = exp (z.t/2) * p.balDown F (x * (F.resTime z)⁻¹) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.right z).balDown_resTime, ← map_inv, ← map_mul, hp.balDown_resTime, bal_right]

lemma down_U (hp : p.AtLevel F) (z x) :
    (p.U z).down F x = exp (-z.t/2) * p.down F (x * (F.resTime z)⁻¹) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.U z).down_resTime, ← map_inv, ← map_mul, hp.down_resTime, U_apply]

lemma balDown_U (hp : p.AtLevel F) (z x) :
    (p.U z).balDown F x = p.balDown F (x * (F.resTime z)⁻¹) := by
  obtain ⟨w,rfl⟩ := F.surjective_resTime x
  rw [(hp.U z).balDown_resTime, ← map_inv, ← map_mul, hp.balDown_resTime, bal_U]

end AtLevel

lemma eventually_atLevel (p : Profile) : ∀ᶠ F in atTop, p.AtLevel F :=
  let ⟨F,hF⟩ := p.level
  eventually_atTop.mpr ⟨F,fun _ => hF.mono⟩

lemma eventually_atLevel_finset (s : Finset Profile) :
    ∀ᶠ F in atTop, ∀ p ∈ s, p.AtLevel F := by
  rw [eventually_all_finset]
  exact fun p _ => p.eventually_atLevel

lemma exists_atLevel_finset (s : Finset Profile) : ∃ F, ∀ p ∈ s, p.AtLevel F :=
  (eventually_atLevel_finset s).exists


end BSD.P2.Profile

namespace BSD.P2.TimeType

variable {G : Type*} [TopologicalSpace G]

lemma continuous_iff [DiscreteTopology G] {E : Type*} [TopologicalSpace E]
    {f : TimeType G → E} :
    Continuous f ↔ ∀ g, Continuous fun t => f ⟨t,g⟩ := by
  constructor
  · exact fun h g => h.comp (continuous_mk continuous_id continuous_const)
  · intro h
    have hc : Continuous fun x : ℝ × G => f ⟨x.1,x.2⟩ :=
      continuous_prod_of_discrete_right.mpr h
    exact hc.comp homeo.continuous

variable [CompactSpace G]

lemma isCompact_preimage_t {s : Set ℝ} (h : IsCompact s) :
    IsCompact ((@t G) ⁻¹' s) := by
  have he : (@t G) ⁻¹' s = homeo ⁻¹' (s ×ˢ univ) := by ext z; exact (and_iff_left trivial).symm
  rw [he]
  exact homeo.isCompact_preimage.mpr (h.prod isCompact_univ)

lemma hasCompactSupport_iff [T2Space G] {E : Type*} [Zero E] {f : TimeType G → E} :
    HasCompactSupport f ↔ ∃ L, ∀ z, f z ≠ 0 → |z.t| ≤ L := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := h.bddAbove_image continuous_t.abs.continuousOn
    exact ⟨L,fun z hz => hL ⟨z,subset_closure hz,rfl⟩⟩
  · rintro ⟨L,h⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_preimage_t (s := Icc (-L) L) isCompact_Icc)
      (fun z hz => abs_le.mp (h z hz))

end BSD.P2.TimeType


namespace BSD.P2.Profile

variable {p q : Profile} {F K : Level}

lemma AtLevel.continuous_iff (hp : p.AtLevel F) :
    Continuous p ↔ Continuous (p.down F) := by
  constructor
  · exact fun h => h.comp F.continuous_liftTime
  · intro h
    rw [← show p.down F ∘ F.resTime = p from funext hp.down_resTime]
    exact h.comp F.continuous_resTime

lemma continuous_iff : Continuous p ↔ ∀ g, Continuous fun t => p ⟨t,g⟩ := by
  constructor
  · exact fun h g => h.comp (TimeType.continuous_mk continuous_id continuous_const)
  · intro h
    obtain ⟨F,hp⟩ := p.level
    rw [hp.continuous_iff, TimeType.continuous_iff]
    exact fun g => h (F.surjective_res g).choose

lemma unbal (p : Profile) (z) : exp (-z.t/2) * p.bal z = p z := by
  rw [bal, ←mul_assoc, ←exp_add, neg_div, neg_add_cancel, exp_zero, one_mul]

lemma unbalDown (p : Profile) (F : Level) (x : F.Time) :
    exp (-x.t/2) * p.balDown F x = p.down F x := unbal p (F.liftTime x)

lemma continuous_bal_iff : Continuous p.bal ↔ Continuous p := by
  constructor
  · intro h
    rw [← (funext (p.unbal))]
    fun_prop
  · intro h
    unfold bal
    fun_prop


lemma hasCompactSupport_iff : HasCompactSupport p ↔ p.Compact :=
  TimeType.hasCompactSupport_iff

lemma hasCompactSupport_bal_iff : HasCompactSupport p.bal ↔ p.Compact := by
  simp only [TimeType.hasCompactSupport_iff, ne_eq, bal_eq_zero, Compact]

namespace Compact

lemma hasCompactSupport (hp : p.Compact) : HasCompactSupport p := hasCompactSupport_iff.mpr hp

lemma hasCompactSupport_down (hp : p.Compact) (F : Level) :
    HasCompactSupport (p.down F) :=
  TimeType.hasCompactSupport_iff.mpr (hp.imp fun _ h x => h (F.liftTime x))

lemma mono (hp : p.Compact) (h : ∀ z, p z = 0 → q z = 0) : q.Compact :=
  hp.imp fun _ h' z hz => h' z (mt (h z) hz)

lemma mono₂ (hp : p.Compact) (hq : q.Compact) {r : Profile}
    (h : ∀ z, p z = 0 → q z = 0 → r z = 0) : r.Compact := by
  obtain ⟨L,hL⟩ := hp
  obtain ⟨M,hM⟩ := hq
  refine ⟨max L M,fun z hz => ?_⟩
  by_cases hpz : p z = 0
  · exact le_max_of_le_right (hM z (mt (h z hpz) hz))
  · exact le_max_of_le_left (hL z hpz)

@[simp] lemma zero : (0:Profile).Compact := ⟨0, by simp⟩

lemma add (hp : p.Compact) (hq : q.Compact) : (p + q).Compact :=
  hp.mono₂ hq fun z h k => by simp [h,k]

lemma neg (hp : p.Compact) : (-p).Compact :=
  hp.mono fun z h => by simp [h]

lemma sub (hp : p.Compact) (hq : q.Compact) : (p - q).Compact :=
  hp.mono₂ hq fun z h k => by simp [h,k]

lemma smul (hp : p.Compact) (r : ℝ) : (r • p).Compact :=
  hp.mono fun z h => by simp [h]

lemma nsmul (hp : p.Compact) (n : ℕ) : (n • p).Compact :=
  hp.mono fun z h => by simp [h]

lemma zsmul (hp : p.Compact) (n : ℤ) : (n • p).Compact :=
  hp.mono fun z h => by simp [h]

lemma sup (hp : p.Compact) (hq : q.Compact) : (p ⊔ q).Compact :=
  hp.mono₂ hq fun z h k => by simp [h,k]

lemma inf (hp : p.Compact) (hq : q.Compact) : (p ⊓ q).Compact :=
  hp.mono₂ hq fun z h k => by simp [h,k]

lemma abs (hp : p.Compact) : (|p|).Compact :=
  hp.mono fun z h => by simp [h]

lemma posPart (hp : p.Compact) : (p⁺).Compact :=
  hp.mono fun z h => by simp [h]

lemma negPart (hp : p.Compact) : (p⁻).Compact :=
  hp.mono fun z h => by simp [h]

lemma left (hp : p.Compact) (z) : (p.left z).Compact :=
  hasCompactSupport_iff.mp (hp.hasCompactSupport.comp_homeomorph (.mulLeft z⁻¹))

lemma right (hp : p.Compact) (z) : (p.right z).Compact :=
  hasCompactSupport_iff.mp (hp.hasCompactSupport.comp_homeomorph (.mulRight z⁻¹))

lemma U (hp : p.Compact) (z) : (p.U z).Compact := (hp.right z).smul _

lemma transpose (hp : p.Compact) : p.transpose.Compact := by
  obtain ⟨L,h⟩ := hp
  refine ⟨L, fun z hz => ?_⟩
  simp at hz
  simpa using h z⁻¹ hz

end Compact

def compactModule : Submodule ℝ Profile where
  carrier := {p | p.Compact}
  zero_mem' := Compact.zero
  add_mem' := Compact.add
  smul_mem' _ _ hp := Compact.smul hp _

lemma Compact.sum {ι : Type*} {s : Finset ι} {f : ι → Profile}
    (h : ∀ i ∈ s, (f i).Compact) :
    (∑ i ∈ s, f i).Compact := compactModule.sum_mem h

lemma Compact.hasCompactSupport_slice (hp : p.Compact) (g : GQ) :
    HasCompactSupport (fun t => p ⟨t,g⟩) :=
  let ⟨L,h⟩ := hp
  .of_support_subset_isCompact (K := Icc (-L) L) isCompact_Icc
    fun t ht => abs_le.mp (h ⟨t,g⟩ ht)


variable {a C : ℝ}

lemma Bound.down (h : Bound a C p) (F) : Bound a C (p.down F) :=
  fun x => h (F.liftTime x)

lemma tail_down (p : Profile) (F) : Tail (p.down F) :=
  let ⟨a,ha,C,h⟩ := p.tail
  ⟨a,ha,C,h.down F⟩

lemma Bound.nonneg (h : Bound a C p) : 0 ≤ C :=
  le_trans (by positivity) (h 1)

lemma Bound.abs_bal_le (h : Bound a C p) (z) :
    |p.bal z| ≤ C * exp (-a * |z.t|) := by
  rw [neg_mul, exp_neg, mul_comm C]
  exact (le_inv_mul_iff₀ (exp_pos _)).mpr (h z)

lemma Bound.abs_le (h : Bound a C p) (z) :
    |p z| ≤ C * exp (-(a-1/2) * |z.t|) := by
  rw [neg_mul, exp_neg, mul_comm C]
  apply (le_inv_mul_iff₀ (exp_pos _)).mpr
  refine le_trans ?_ (Bound.iff'.mp h z)
  gcongr
  linarith [neg_le_abs z.t]

lemma Bound.abs_R_le (h : Bound a C p) (z) :
    |z.R * p z| ≤ C * exp (-(a-1/2) * |z.t|) := by
  have ht : Bound a C p.transpose := h.transpose
  simpa only [transpose_inv, TimeType.inv_t, abs_neg] using ht.abs_le z⁻¹


variable (p)
variable {G : Type*}

def ExpBounded (f : TimeType G → ℝ) : Prop :=
  ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ z, |f z| ≤ C * exp (-a * |z.t|)

lemma ExpBounded.bounded {f : TimeType G → ℝ} (h : ExpBounded f) :
    ∃ C, ∀ z, |f z| ≤ C := by
  obtain ⟨a,ha,C,hC,h⟩ := h
  exact ⟨C,fun z => (h z).trans (mul_le_of_le_one_right hC
    (exp_le_one_iff.mpr (by rw [neg_mul, neg_nonpos]; positivity)))⟩

lemma ExpBounded.liftTime {f : TimeAxis → ℝ} (h : ExpBounded f) (F : Level) :
    ExpBounded (f ∘ F.liftTime) :=
  let ⟨a,ha,C,hC,h⟩ := h
  ⟨a,ha,C,hC,fun x => h (F.liftTime x)⟩

lemma expBounded : ExpBounded p :=
  let ⟨a,ha,C,h⟩ := p.tail
  ⟨a-1/2, sub_pos.mpr ha, C, h.nonneg, h.abs_le⟩

lemma expBounded_bal : ExpBounded p.bal :=
  let ⟨a,ha,C,h⟩ := p.tail
  ⟨a, (by norm_num : (0:ℝ) < 1/2).trans ha, C, h.nonneg, h.abs_bal_le⟩

lemma expBounded_R : ExpBounded (fun z => z.R * p z) :=
  let ⟨a,ha,C,h⟩ := p.tail
  ⟨a-1/2, sub_pos.mpr ha, C, h.nonneg, h.abs_R_le⟩

lemma bounded : ∃ C, ∀ z, |p z| ≤ C := p.expBounded.bounded


lemma bounded_bal : ∃ C, ∀ z, |p.bal z| ≤ C := p.expBounded_bal.bounded

lemma bounded_R : ∃ C, ∀ z : TimeAxis, |z.R * p z| ≤ C := p.expBounded_R.bounded

lemma expBounded_down (F) : ExpBounded (p.down F) := p.expBounded.liftTime F
lemma expBounded_balDown (F) : ExpBounded (p.balDown F) := p.expBounded_bal.liftTime F
lemma expBounded_R_down (F) : ExpBounded (fun x => x.R * p.down F x) :=
  p.expBounded_R.liftTime F

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
