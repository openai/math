module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain
public import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
public import OAI.NumberTheory.Transcendence.Shared.MatrixUltra
import OAI.NumberTheory.Transcendence.Groups.NeatLevels
import Mathlib.Analysis.Normed.Algebra.Spectrum
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common

/-!
# A neat level for pure dyadic arithmetic

We use the level combining standard (integral) and dyadic mod 4,
so its arithmetic subgroup is also characterized by integrality
and this dyadic condition. Needed for the weightCondition argument. Uses and
adapts `Groups.Arith.LevelNeat`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Groups Modularity Pink
open Matrix Set _root_.Topology IsUltrametricDist
open scoped Matrix.Norms.Elementwise OAI.NumberTheory.Transcendence.MatrixUltra

section

variable {R : Type*} [NormedRing R] [IsUltrametricDist R]

/-- Quarter neighborhood, e.g. dyadic level 4. -/
def quarter (R : Type*) [NormedRing R] [IsUltrametricDist R] : Subgroup Rˣ where
  carrier := {x | ‖x.val - 1‖ ≤ 1/4}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change ‖x.val * y.val - 1‖ ≤ _
    rw [show x.val * y.val - 1 =
      (x.val - 1)*(y.val - 1) + ((x.val - 1) + (y.val - 1)) by
        rw [mul_sub, sub_mul, one_mul, mul_one]; abel]
    refine (norm_add_le_max ..).trans (max_le ?_
      ((norm_add_le_max ..).trans (max_le hx hy)))
    exact (norm_mul_le ..).trans ((mul_le_mul hx hy (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  inv_mem' := by
    intro x hx
    have h : ‖1 - x.val‖ ≤ 1/4 := by rw [norm_sub_rev]; exact hx
    set y := x⁻¹
    have b : ‖y.val - 1‖ ≤ max (1/4 * ‖y.val - 1‖) (1/4) := by
      calc
        _ = ‖(1 - x.val)*(y.val - 1) + (1 - x.val)‖ := by
          rw [mul_sub, mul_one, sub_add_cancel, sub_mul, one_mul]
          rw [show x.val * y.val = 1 from Units.mul_inv x]
        _ ≤ _ := (norm_add_le_max ..).trans
          (max_le_max ((norm_mul_le ..).trans
            (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h)
    rcases le_max_iff.mp b with hb|hb
    · change ‖y.val - 1‖ ≤ _
      linarith
    exact hb

lemma mem_quarter (x : Rˣ) : x ∈ quarter R ↔ ‖x.val - 1‖ ≤ 1/4 := Iff.rfl

lemma open_quarter : IsOpen (quarter R : Set Rˣ) := by
  have : (quarter R : Set Rˣ) = Units.val ⁻¹' Metric.closedBall 1 (1/4) :=
    Set.ext fun x => by rw [SetLike.mem_coe, mem_quarter, mem_preimage,
      Metric.mem_closedBall, dist_eq_norm]
  rw [this]
  exact (isOpen_closedBall _ (by norm_num)).preimage Units.continuous_val

end

variable (m : PointedDomain)

abbrev atTwo : m.P.af →* GL m.P.n ℚ_[2] :=
  (GeneralLinearGroup.map (Af.eval ⟨2, Nat.prime_two⟩)).comp m.P.rational.afGroup.subtype

lemma continuous_atTwo : Continuous (atTwo m) :=
  (OAI.NumberTheory.Transcendence.MumfordTate.J.continuous_GLmap _ (Af.continuous_eval _)).comp continuous_subtype_val

/-- Blue level at the PointedDomain. -/
def blue : m.Level :=
  ⟨m.P.rational.standardLevel ⊓ (quarter _).comap (atTwo m), by
    have k := m.P.rational.isLevel_standard
    have h : IsOpen (((quarter _).comap (atTwo m)) : Set m.P.af) :=
      open_quarter.preimage (continuous_atTwo m)
    exact ⟨k.1.inter_right (Subgroup.isClosed_of_isOpen _ h), k.2.inter h⟩⟩

abbrev diag2 : m.P.pts ℚ →* GL m.P.n ℚ_[2] :=
  (atTwo m).comp m.P.diag

lemma gamma_blue_iff (x : m.P.pts ℚ) :
    x.val ∈ m.Gamma (blue m) ↔
      x.val ∈ m.moves ∧ x.val ∈ m.P.pts ℤ ∧ diag2 m x ∈ quarter _ := by
  rw [PointedDomain.Gamma, Subgroup.mem_inf]
  refine and_congr Iff.rfl ?_
  have : x.val ∈ m.P.pts ℤ ↔ m.P.diag x ∈ m.P.rational.standardLevel :=
    (m.P.rational.diagonal_mem_standardLevel x).symm
  rw [this]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← Subtype.ext (a1 := y) e]
  · exact fun hx => ⟨x,hx,rfl⟩

lemma blue_neat : DefinedOver.LevelNeat (blue m).val := by
  apply DefinedOver.IsStronglyNeatAt.levelNeat (p := ⟨2, Nat.prime_two⟩)
  intro x hx ht
  refine eq_one_of_isOfFinOrder_of_norm_sub_one_lt ⟨2, Nat.prime_two⟩
    (lt_of_le_of_lt (b := 1/4) ?_ (by change (1:ℝ)/4 < ((2 : ℕ) : ℝ)⁻¹; norm_num)) ht
  refine (Subgroup.closure_le (quarter ℂ_[2])).mpr ?_ hx
  rintro y ⟨g,hg,hy⟩
  let v := m.P.rational.atPrime ⟨2, Nat.prime_two⟩ g
  change ‖y.val - 1‖ ≤ 1/4
  have : ‖v.val - 1‖ ≤ 1/4 := by
    let f := algebraMap ℚ_[2] ℂ_[2]
    have hm : v = GeneralLinearGroup.map f (atTwo m g) := rfl
    have he : v.val - 1 = ((atTwo m g).val - 1).map f := by
      rw [hm, Matrix.map_sub, Matrix.map_one]
      rfl
      exact map_zero _
      exact _root_.map_one _
      exact map_sub _
    rw [he, Matrix.norm_le_iff (by norm_num)]
    intro i j
    rw [Matrix.map_apply, norm_algebraMap']
    exact (Matrix.norm_le_iff (by norm_num)).mp ((mem_quarter _).mp hg.2) i j
  have hu : ‖(1 : Matrix m.P.n m.P.n ℂ_[2])‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine le_trans (@spectrum.norm_le_norm_mul_of_mem _ _ _ _ _
    (inferInstanceAs (CompleteSpace (m.P.n → m.P.n → ℂ_[2]))) (v.val - 1) _ ?_)
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans this)
  rw [← map_one (algebraMap ℂ_[2] (Matrix m.P.n m.P.n ℂ_[2])),
    ← spectrum.sub_singleton_eq]
  exact Set.sub_mem_sub hy rfl

lemma crisp_blue (hc : m.P.Centerless) : m.IntegralNeat (blue m) where
  centerless := hc
  neat := by
    intro x hx
    obtain ⟨_,y,hy,rfl⟩ := hx
    apply blue_neat m 1
    refine DefinedOver.mem_levelAt.mpr ⟨y.property,?_⟩
    rw [inv_one,one_mul,mul_one]
    exact hy
  integral := by
    rintro x ⟨hx,y,hy,rfl⟩
    exact ((gamma_blue_iff m y).mp ⟨hx,y,hy,rfl⟩).2.1

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
