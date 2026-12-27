module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Froth
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Completed boundary field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Rift

private lemma geom {K : Type*} [NormedField K]
    (A : Subring K) (ha : IsClosed (A : Set K))
    {x : K} (hx : x ∈ A) (hn : ‖x‖ < 1) : (1-x)⁻¹ ∈ A := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).sub_const 1).div_const (x-1)
  have he : (1-x)⁻¹ = (0 - 1) / (x - 1) := by rw [← neg_div_neg_eq]; simp
  have h : x ≠ 1 := by rintro rfl; simp at hn
  rw [he]
  refine ha.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [← geom_sum_eq h]
  exact A.sum_mem fun _ _ => A.pow_mem hx _

local notation "ι" => algebraMap (Disk p) (DiskFrac p)

theorem dense_toFrac : DenseRange (toFrac (p := p)) := by
  let A := (toFrac (p := p)).toRingHom.range.topologicalClosure
  have h (x) : toFrac x ∈ A := subset_closure ⟨_, rfl⟩
  have hd (x) : ι x ∈ A := by rw [← toFrac.commutes]; exact h _
  have hu (x : (Rift p)ˣ) : (toFrac ↑x)⁻¹ ∈ A := by
    have he : toFrac x.val * toFrac (x⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [inv_eq_of_mul_eq_one_right he]; exact h _
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (Disk p) x
  rw [div_eq_mul_inv]
  refine A.mul_mem (hd _) ?_
  refine Disk.induct (P := fun b => (ι b)⁻¹ ∈ A) ?_ ?_ b (nonZeroDivisors.ne_zero hb)
  · intro a ha
    rw [← toFrac.commutes]
    exact hu (ha.map _).unit
  intro c hc _ _ ih
  rw [map_mul, mul_inv]
  refine A.mul_mem ?_ ih
  let z := ι (algebraMap (Cp p) (Disk p) c)
  have en : ‖ι Disk.X‖ = 1 := by simp [DiskFrac.norm_disk]
  have hi : (ι Disk.X)⁻¹ ∈ A := by rw [← toFrac.commutes]; exact hu XUnit
  have he : ι (Disk.linear c) = ι Disk.X * (1 - (ι Disk.X)⁻¹ * z) := by
    rw [Disk.linear, map_sub, mul_sub, mul_one, mul_inv_cancel_left₀]
    exact norm_ne_zero_iff.mp (by rw [en]; exact one_ne_zero)
  rw [he, mul_inv]
  refine A.mul_mem hi (geom A (Subring.isClosed_topologicalClosure _) (A.mul_mem hi (hd _)) ?_)
  rw [norm_mul, norm_inv, en, inv_one, one_mul, DiskFrac.norm_disk, norm_algebraMap']
  exact hc

end Rift

namespace BrinePkg
open UniformSpace

structure Package (p : Nat.Primes) where
  K : Type
  [field : NormedField K]
  [complete : CompleteSpace K]
  [alg : Algebra (Rift p) K]
  norm (x : Rift p) : ‖algebraMap _ K x‖ = ‖x‖
  dense : DenseRange (algebraMap (Rift p) K)

opaque pkg (p : Nat.Primes) : Package p :=
  let f := algebraMap (DiskFrac p) (Completion (DiskFrac p))
  { K := Completion (DiskFrac p)
    alg := (f.comp Rift.toFrac.toRingHom).toAlgebra
    norm := fun x => (norm_algebraMap' _ _).trans (Rift.norm_toFrac x)
    dense := Completion.denseRange_coe.comp Rift.dense_toFrac (Completion.continuous_coe _) }

end BrinePkg
open BrinePkg

/-- Completion of the punctured disk ring for the boundary norm. -/
def Brine (p : Nat.Primes) := (pkg p).K

namespace Brine

instance : NormedField (Brine p) := (pkg p).field
instance : CompleteSpace (Brine p) := (pkg p).complete
instance : Algebra (Rift p) (Brine p) := (pkg p).alg

local notation "ι" => algebraMap (Rift p) (Brine p)

@[simp] lemma norm_rift (x : Rift p) : ‖ι x‖ = ‖x‖ := (pkg p).norm x

theorem dense : DenseRange ι := (pkg p).dense

theorem iso : Isometry ι := AddMonoidHomClass.isometry_of_norm _ norm_rift

instance : IsUltrametricDist (Brine p) := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
  intro n
  rw [← map_natCast ι, norm_rift]
  exact IsUltrametricDist.norm_natCast_le_one _ _

instance : CharZero (Brine p) := charZero_of_injective_ringHom iso.injective

instance : Algebra (Cp p) (Brine p) := ((ι).comp (algebraMap _ _)).toAlgebra
instance : IsScalarTower (Cp p) (Rift p) (Brine p) := IsScalarTower.of_algebraMap_eq' rfl

instance : NormedAlgebra (Cp p) (Brine p) where
  norm_smul_le _ _ := by
    rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply _ (Rift p), norm_rift,
      norm_algebraMap']

instance : NontriviallyNormedField (Brine p) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm (Cp p)
    exact ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩

instance : NormedAlgebra ℚ_[p] (Brine p) := .restrictScalars _ (Cp p) _
instance : IsScalarTower ℚ_[p] (Cp p) (Brine p) := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower ℚ_[p] (Rift p) (Brine p) := IsScalarTower.of_algebraMap_eq' rfl

def S (p : Nat.Primes) : Brine p := algebraMap (Rift p) (Brine p) Rift.X

@[simp] lemma rift_X : ι Rift.X = S p := rfl
@[simp] lemma norm_S : ‖S p‖ = 1 := by rw [S, norm_rift, Rift.norm_X]
@[simp] lemma S_ne_zero : S p ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-! ### Extending along the dense inclusion -/

lemma di : IsDenseInducing ι := iso.isUniformInducing.isDenseInducing dense

lemma continuous_extend {T : Type*} [UniformSpace T] [CompleteSpace T]
    {f : Rift p → T} (hf : UniformContinuous f) : Continuous (di.extend f) :=
  (uniformContinuous_uniformly_extend iso.isUniformInducing dense hf).continuous

section
variable (f : Rift p →+* Rift p) (hf : ∀ x, ‖f x‖ = ‖x‖)

include hf in
private lemma uc : UniformContinuous ((ι).comp f) :=
  iso.uniformContinuous.comp (AddMonoidHomClass.isometry_of_norm _ hf).uniformContinuous

private def extendEnd : Brine p →+* Brine p :=
  IsDenseInducing.extendRingHom iso.isUniformInducing dense (uc f hf)

@[fun_prop] private lemma cont_end : Continuous (extendEnd f hf) := continuous_extend (uc f hf)

private lemma extend_eq (x : Rift p) : extendEnd f hf (ι x) = ι (f x) :=
  di.extend_eq (uc f hf).continuous x

private lemma norm_extend (x : Brine p) : ‖extendEnd f hf x‖ = ‖x‖ := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y; rw [extend_eq, norm_rift, norm_rift, hf]
end

/-! ### Galois action -/

private def act (g : Gp p) : Brine p →+* Brine p :=
  extendEnd (MulSemiringAction.toRingHom _ _ g) (Rift.norm_gq g)

@[fun_prop] private lemma cont_act (g : Gp p) : Continuous (act g) := cont_end ..

private lemma act_rift (g : Gp p) (x : Rift p) : act g (ι x) = ι (g • x) := extend_eq ..

@[no_expose] instance : MulSemiringAction (Gp p) (Brine p) where
  smul g := act g
  smul_zero _ := map_zero _
  smul_one _ := map_one _
  smul_add _ := map_add _
  smul_mul _ := map_mul _
  one_smul x := by
    change act 1 x = x
    refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y; rw [act_rift, one_smul]
  mul_smul g h x := by
    change act (g*h) x = act g (act h x)
    refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y; rw [act_rift, act_rift, act_rift, mul_smul]

instance : ContinuousConstSMul (Gp p) (Brine p) := ⟨cont_act⟩

lemma smul_rift (g : Gp p) (x : Rift p) : g • ι x = ι (g • x) := act_rift ..

lemma smul_algebraMap (g : Gp p) (x : Cp p) :
    g • algebraMap _ (Brine p) x = algebraMap _ _ (g • x) := by
  simp only [IsScalarTower.algebraMap_apply (Cp p) (Rift p) (Brine p),
    smul_rift, Rift.smul_algebraMap]

@[simp] lemma smul_S (g : Gp p) : g • S p = S p := by rw [S, smul_rift, Rift.smul_X]

lemma norm_gq (g : Gp p) (x : Brine p) : ‖g • x‖ = ‖x‖ := norm_extend ..

/-! ### Pullback -/

section
variable {n : ℕ} (hn : 0 < n)

/-- Pull back along S ↦ Sⁿ. -/
@[no_expose] def pull : Brine p →ₐ[Cp p] Brine p where
  toRingHom := extendEnd (Rift.pull hn).toRingHom (Rift.norm_pull hn)
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply _ (Rift p)]
    exact (extend_eq (Rift.pull hn).toRingHom (Rift.norm_pull hn) _).trans
      (congrArg ι ((Rift.pull hn).commutes _))

lemma norm_pull (x : Brine p) : ‖pull hn x‖ = ‖x‖ :=
  norm_extend (Rift.pull hn).toRingHom (Rift.norm_pull hn) _

@[fun_prop] lemma continuous_pull : Continuous (pull (p := p) hn) :=
  cont_end (Rift.pull hn).toRingHom (Rift.norm_pull hn)

lemma pull_rift (x : Rift p) : pull hn (ι x) = ι (Rift.pull hn x) :=
  extend_eq (Rift.pull hn).toRingHom (Rift.norm_pull hn) _

lemma pull_S : pull hn (S p) = S p ^ n := by rw [S, pull_rift, Rift.pull_X, map_pow]

lemma pull_smul (g : Gp p) (x : Brine p) : pull hn (g • x) = g • pull hn x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y; rw [smul_rift, pull_rift, pull_rift, smul_rift, Rift.pull_smul]

end

lemma pull_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Brine p) :
    pull (Nat.mul_pos hm hn) x = pull hm (pull hn x) := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y; rw [pull_rift, pull_rift, pull_rift, Rift.pull_mul]

lemma pull_one (x : Brine p) : pull (Nat.zero_lt_succ 0) x = x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y; rw [pull_rift, Rift.pull_one]

theorem frost (x : Brine p) (hx : ‖x‖ ≤ 1) :
    ∃ y, ‖y‖ ≤ 1 ∧ ‖pull p.2.pos x - y ^ p.val‖ ≤ ‖(p.val : Cp p)‖ := by
  obtain ⟨a, ha⟩ := dense.exists_dist_lt x
    (show 0 < ‖(p.val : Cp p)‖ from norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero))
  rw [dist_eq_norm] at ha
  obtain ⟨y, hy, h⟩ := Rift.frost a (by
    rw [← norm_rift]
    refine NA.le ?_ hx
    rw [norm_sub_rev]; exact ha.le.trans (norm_char_lt p).le)
  refine ⟨ι y, (norm_rift _).trans_le hy, NA.trans (y := pull p.2.pos (ι a)) ?_ ?_⟩
  · rw [← map_sub, norm_pull]; exact ha.le
  · rw [pull_rift, ← map_pow, ← map_sub, norm_rift]; exact h

/-! ### Coefficients -/

private lemma coeff_uc (i : ℤ) : UniformContinuous (Rift.coeff (p := p) i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm]
    exact Rift.norm_coeff_le ..).uniformContinuous

/-- Coefficient in the boundary expansion. -/
def coeff (i : ℤ) : Brine p → Cp p := di.extend (Rift.coeff i)

@[fun_prop] lemma continuous_coeff (i : ℤ) : Continuous (coeff (p := p) i) :=
  continuous_extend (coeff_uc i)

lemma coeff_rift (i : ℤ) (x : Rift p) : coeff i (ι x) = Rift.coeff i x :=
  di.extend_eq (coeff_uc i).continuous x

lemma coeff_sub (i : ℤ) (x y : Brine p) :
    coeff i (x-y) = coeff i x - coeff i y := by
  refine dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
  intro a b; rw [← map_sub, coeff_rift, coeff_rift, coeff_rift, map_sub]

lemma coeff_smul (g : Gp p) (x : Brine p) (i : ℤ) :
    coeff i (g • x) = g • coeff i x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [smul_rift, coeff_rift, coeff_rift, Rift.coeff_smul]

lemma norm_coeff_le (x : Brine p) (i : ℤ) : ‖coeff i x‖ ≤ ‖x‖ := by
  refine dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a; rw [coeff_rift, norm_rift]; exact Rift.norm_coeff_le ..

lemma coeff_zero_constant (x : Cp p) : coeff 0 (algebraMap _ (Brine p) x) = x := by
  rw [IsScalarTower.algebraMap_apply _ (Rift p), coeff_rift,
    IsScalarTower.algebraMap_apply _ (Disk p), Rift.coeff_disk, Disk.coeff_algebraMap]
  simp

lemma exists_norm_coeff (x : Brine p) : ∃ i, ‖coeff i x‖ = ‖x‖ := by
  rcases le_or_gt ‖x‖ 0 with h|h
  · exact ⟨0, le_antisymm (x.norm_coeff_le _) (h.trans (norm_nonneg _))⟩
  obtain ⟨a, ha⟩ := dense.exists_dist_lt x h
  rw [dist_eq_norm] at ha
  have he : ‖a‖ = ‖x‖ := by
    rw [← norm_rift]; apply NA.eq; rwa [norm_sub_rev]
  obtain ⟨i, hi⟩ := a.exists_norm_coeff
  refine ⟨i, ?_⟩
  rw [← he, ← hi, ← coeff_rift]
  apply NA.eq
  rw [← coeff_sub, coeff_rift, hi, he]
  exact (norm_coeff_le ..).trans_lt ha

lemma ext {x y : Brine p} (h : ∀ i, coeff i x = coeff i y) : x = y := by
  obtain ⟨i, hi⟩ := exists_norm_coeff (x-y)
  rwa [coeff_sub, h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hi

end Brine
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
