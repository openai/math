module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Eigenframe
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.PeriodMatrix
import OAI.NumberTheory.Langlands.PeriodDescent
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Criterion from a period eigenframe
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC.Eigenframe

open NumberTheory.Langlands

open FF _root_.Matrix Filter Topology

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime] {d : Type}
    [Fintype d] [DecidableEq d] {ρ : Gp p →* Matrix d d ℚ_[p]} (F : Eigenframe ρ)

local notation "ι" => algebraMap (BdRPlus p) (BdR p)
local notation "t" => BdR.t p

def M : Matrix d d (BdR p) :=
  (ι).mapMatrix F.A * diagonal (fun i ↦ t ^ (-F.k i))

def mat (ρ : Gp p →* Matrix d d ℚ_[p]) (g : Gp p) :=
  (ρ g).map (algebraMap _ (BdR p))

local notation "χ" => cycloQ ℚ_[p] p

def Ainv := Ring.inverse F.A
def N := diagonal (fun i ↦ t ^ F.k i) * (ι).mapMatrix F.Ainv

lemma NM : F.N * F.M = 1 := by
  rw [N, M, mul_assoc, ← mul_assoc ((ι).mapMatrix _), ← map_mul, Ainv,
    Ring.inverse_mul_cancel _ F.unit, map_one, one_mul, diagonal_mul_diagonal]
  simp [zpow_neg, zpow_ne_zero _ (BdR.t_ne_zero p)]

lemma MN : F.M * F.N = 1 := mul_eq_one_comm.mp F.NM

lemma unitM : IsUnit F.M := ⟨⟨_, _, F.MN, F.NM⟩, rfl⟩

omit [PeriodRingFacts] in
lemma colM (i) : F.M.col i = t ^ (-F.k i) • (ι ∘ F.A.col i) := by
  funext j
  simp [M, mul_comm]

lemma stable :
    ∀ᶠ g in 𝓝 1, mat ρ g * (g • F.M) = F.M := by
  filter_upwards [F.transforms] with g hg
  ext j i
  have he : mat ρ g *ᵥ (g • (ι ∘ F.A.col i)) =
      χ g ^ F.k i • (ι ∘ F.A.col i) := by
    have e : mat ρ g =
        (ι).mapMatrix ((ρ g).map (algebraMap _ (BdRPlus p))) :=
      Matrix.ext fun _ _ ↦ IsScalarTower.algebraMap_apply _ (BdRPlus p) _ _
    have e' : g • (ι ∘ F.A.col i) = ι ∘ (g • F.A.col i) :=
      funext fun _ ↦ BdR.smul_plus ..
    rw [e, e']
    refine (funext ((ι).map_mulVec _ _)).symm.trans ?_
    rw [hg i]
    exact funext fun _ ↦ map_smul (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)) ..
  change (mat ρ g *ᵥ (g • F.M.col i)) j = F.M.col i j
  have hs (a : BdR p) (x : d → BdR p) : g • (a • x) = (g • a) • (g • x) :=
    funext fun _ ↦ smul_mul' ..
  rw [colM, hs, mulVec_smul, he, smul_comm _ (χ g ^ _), ← smul_assoc,
    show g • t ^ (-F.k i) = (g • t) ^ (-F.k i) from
      map_zpow₀ (MulSemiringAction.toRingHom _ (BdR p) g) _ _, BdR.smul_t, Algebra.smul_def (χ g) _, mul_zpow,
    Algebra.smul_def (χ g ^ _), map_zpow₀, ← mul_assoc]
  have hne : algebraMap ℚ_[p] (BdR p) (χ g) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact cycloQ_ne_zero _ _
  rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]

include F in
lemma admissible : (rep ρ).DRAdmissible (.id _) := by
  obtain ⟨U, _, hU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp F.stable
  let H := U.fixingSubgroup
  refine FRep.dRAdmissible_of_comp (f := H.subtype) Function.injective_id ?_ ?_
  · have e : Set.range ((MonoidHom.id _).comp H.subtype) = H :=
      Subtype.range_val
    rw [e]
    exact U.fixingSubgroup_isOpen
  · let X := (rep ρ).comp H.subtype
    let b : Module.Basis d ℚ_[p] X := Pi.basisFun _ d
    exact X.admissible_of_matrix' (BdR.rep H.subtype) b F.unitM (fun g ↦ by
      have e : X.toMatrix b g = ρ g := by
        change LinearMap.toMatrix (Pi.basisFun _ d) _ (Matrix.toLin' (ρ g)) = _
        rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
      rw [e]; exact hU g.property)

omit [PeriodRingFacts] in
lemma integral_N (hk : ∀ i, 0 ≤ F.k i) : ∃ X, (ι).mapMatrix X = F.N := by
  refine ⟨diagonal (fun i ↦ BdRPlus.t p ^ (F.k i).toNat) * F.Ainv, ?_⟩
  rw [map_mul, N]
  congr 1
  ext i j
  change ι (diagonal _ i j) = _
  by_cases e : i = j
  · subst j
    rw [diagonal_apply_eq, diagonal_apply_eq, map_pow]
    exact (zpow_natCast t _).symm.trans (by rw [Int.toNat_of_nonneg (hk i)])
  · rw [diagonal_apply_ne _ e, diagonal_apply_ne _ e, map_zero]

def coords :
    PT ℚ_[p] ℚ_[p] (d → ℚ_[p]) (BdR p) ≃ₗ[ℚ_[p]] (d → BdR p) :=
  PT.equivTensor _ _ (d → ℚ_[p]) _ ≪≫ₗ TensorProduct.comm _ _ _ ≪≫ₗ
    TensorProduct.piScalarRight ..

omit [PeriodRingFacts] in
lemma tmul (x : d → ℚ_[p]) (a : BdR p) :
    coords (PT.tmul _ _ x a) = fun i ↦ x i • a := by
  simp [coords, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

omit [PeriodRingFacts] in
lemma fil_coord {x : PT ℚ_[p] ℚ_[p] (d → ℚ_[p]) (BdR p)}
    (hx : x ∈ PT.fil p ℚ_[p] (d → ℚ_[p]) 1) (i : d) :
    coords x i ∈ BdR.fil p 1 := by
  obtain ⟨x, rfl⟩ := hx
  induction x using PT.induction_on with
  | zero =>
    rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add _ _ ha hb =>
    rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul x a =>
    rw [PT.map_tmul, tmul]
    exact Submodule.smul_mem _ _ a.property

omit [PeriodRingFacts] in
lemma coord_action (ρ : Gp p →* Matrix d d ℚ_[p]) (g : Gp p)
    (x : PT ℚ_[p] ℚ_[p] (d → ℚ_[p]) (BdR p)) :
    coords ((rep ρ).diag (BdR.rep (.id _)) g x) =
      mat ρ g *ᵥ (g • coords x) := by
  change coords (PT.map (Matrix.toLin' (ρ g)) (BdR.rep (.id _) g) x) = _
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, smul_add, mulVec_add, ha, hb]
  | tmul x a =>
    rw [PT.map_tmul, tmul, tmul]
    funext i
    change (∑ j, ρ g i j * x j) • (g • a) = ∑ j,
      algebraMap _ (BdR p) (ρ g i j) * (g • (x j • a))
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_comm g, mul_smul, Algebra.smul_def]

omit [PeriodRingFacts] in
lemma fil_mul (c : BdRPlus p) {x} (hx : x ∈ BdR.fil p 1) : ι c * x ∈ BdR.fil p 1 := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨c*z, ?_⟩
  change t ^ (1 : ℤ) * ι (c*z) = ι c * (_ * ι z)
  rw [map_mul, mul_left_comm]

lemma smooth_zero {x : BdR p} (hx : x ∈ BdR.fil p 1)
    (hs : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) : x = 0 := by
  obtain ⟨c, rfl⟩ := BdR.smooth _ hs
  obtain ⟨y, hy⟩ := hx
  have e : BdRPlus.t p * y = algebraMap (QpBar p) (BdRPlus p) c := by
    apply BdRPlus.injective p
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    change t ^ (1 : ℤ) * ι y = _ at hy
    rwa [zpow_one] at hy
  have h := congrArg (BdRPlus.theta p) e
  rw [map_mul, BdRPlus.theta_t, zero_mul, BdRPlus.theta_bar] at h
  rw [map_eq_zero]
  exact (map_eq_zero _).mp h.symm

lemma fil (hk : ∀ i, 0 ≤ F.k i) : (rep ρ).DdRFil (.id _) 1 = ⊥ := by
  apply bot_unique
  rintro x ⟨hx, hf⟩
  change PT ℚ_[p] ℚ_[p] (d → ℚ_[p]) (BdR p) at x
  suffices e : F.N *ᵥ coords x = 0 by
    have h := congrArg (F.M.mulVec) e
    rw [mulVec_mulVec, F.MN, one_mulVec, mulVec_zero] at h
    exact coords.injective (h.trans (map_zero _).symm)
  let y := F.N *ᵥ coords x
  have xy : F.M *ᵥ y = coords x := by
    unfold y
    rw [mulVec_mulVec, F.MN, one_mulVec]
  funext i
  refine smooth_zero ?_ ?_
  · obtain ⟨T, hT⟩ := F.integral_N hk
    rw [← hT]
    exact Submodule.sum_mem _ (fun _ _ ↦ fil_mul _ (fil_coord hf _))
  · filter_upwards [F.stable] with g hg
    have e := coord_action ρ g x
    change (g • y) i = y i
    generalize y = z at xy ⊢
    rw [hx g, ← xy, smul_mulVec', mulVec_mulVec, hg] at e
    have h := congrArg F.N.mulVec e.symm
    rw [mulVec_mulVec, mulVec_mulVec, F.NM, one_mulVec, one_mulVec] at h
    exact congrFun h i

public lemma criterion [Theory] [Theta] [TLaws] [Estimates] [PeriodRealization]
    {b : Band p} {v : Rep p d} (m : Model b v) :
    Criterion v.ρ m.dynamics where
  dr h :=
    let ⟨F, _⟩ := m.eigenframe h
    F.admissible
  fil h hn :=
    let ⟨F, hF⟩ := m.eigenframe h
    F.fil (hF hn)

end OAI.ArithmeticGeometry.Langlands.Sen.CC.Eigenframe
