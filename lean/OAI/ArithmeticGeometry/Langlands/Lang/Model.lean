module

public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import OAI.ArithmeticGeometry.Langlands.Lang.Integral
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.PeriodRings
public import OAI.NumberTheory.Langlands.ZHatBasic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Lang periods with matrices
-/

/-!
## Dense sets cutting out nonnegative degree
-/

open OAI.NumberTheory.Langlands

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.Lang

open Multiplicative

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (d : G →ₜ* Multiplicative ZHat)

/-- Power Frobenius values are dense up to inertia. -/
theorem dense_degree (s : G) (h : d s = ofAdd 1) :
    Dense {g | ∃ n : ℕ, d g = d s ^ n} := by
  let S := {g | ∃ n : ℕ, d g = d s ^ n}
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  intro x
  have hx : d x ∈ d '' closure S := by
    have hd : DenseRange (fun n : ℕ => ofAdd (n : ZHat)) := ZHat.denseRange_natCast
    refine closure_minimal ?_ (d.continuous.isClosedMap _ isClosed_closure) (hd (d x))
    rintro _ ⟨n, rfl⟩
    refine ⟨s^n, subset_closure ⟨n, map_pow ..⟩, ?_⟩
    change d (s^n) = _
    rw [map_pow, h, ← ofAdd_nsmul, nsmul_one]
  obtain ⟨y, hy, e⟩ := hx
  have : Set.MapsTo (fun z => x * y⁻¹ * z) S S := by
    rintro z ⟨n, hn⟩
    exact ⟨n, by rw [map_mul, map_mul, map_inv, e, mul_inv_cancel, one_mul, hn]⟩
  simpa using this.closure (continuous_const.mul continuous_id') hy

open Filter in
theorem dense_degree_subgroup (s : G) (h : d s = ofAdd 1)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    ∃ (f : ℕ) (t : H), f ≠ 0 ∧ d t = d s ^ f ∧
      Dense {x : H | ∃ n : ℕ, d x = d t ^ n} := by
  classical
  have he : ∃ f : ℕ, f ≠ 0 ∧ ∃ t : H, d t = d s ^ f := by
    obtain ⟨f, hf, hne⟩ := (((mapClusterPt_one_atTop_pow s).frequently
      (ho.mem_nhds H.one_mem)).and_eventually (eventually_gt_atTop 0)).exists
    exact ⟨f, hne.ne', ⟨s^f,hf⟩, map_pow d s f⟩
  let f := Nat.find he
  obtain ⟨hf,t,ht⟩ := Nat.find_spec he
  refine ⟨f,t,hf,ht, Dense.mono ?_ ((dense_degree d s h).preimage ho.isOpenMap_subtype_val)⟩
  rintro x ⟨n, hn⟩
  have hr : d x = d s ^ (n % f) * d t ^ (n/f) := by
    rw [ht, ← pow_mul, ← pow_add]
    simpa only [← show f = Nat.find he from rfl, Nat.mod_add_div] using hn
  have hz : n % f = 0 := by
    by_contra hz
    apply Nat.find_min he (Nat.mod_lt n (show 0 < f from Nat.pos_of_ne_zero hf))
    exact ⟨hz, x / t^(n/f), by rw [SubgroupClass.coe_div, SubgroupClass.coe_pow, map_div, map_pow, hr, mul_div_cancel_right]⟩
  exact ⟨n/f, by rw [hr,hz,pow_zero,one_mul]⟩

end OAI.ArithmeticGeometry.Langlands.Lang
end

/-!
## Lang with matrices
-/

set_option autoImplicit false
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lang
open TensorProduct

variable {k E U G ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι E
local notation "R" => E ⊗[k] U
local notation "B" => Matrix ι ι R
local notation "L" => (Algebra.TensorProduct.includeLeft : E →ₐ[k] R)

section
variable [Field k] [Field E] [Algebra k E] [Field U] [Algebra k U]

private def liftMat : M ⊗[k] U →ₐ[k] B :=
  Algebra.TensorProduct.lift (L).mapMatrix
    ((IsScalarTower.toAlgHom k R B).comp Algebra.TensorProduct.includeRight)
    fun a x => (Algebra.commutes (1 ⊗ₜ[k] x : R) (a.map L)).symm

private theorem liftMat_tmul (a : M) (x : U) (i j) :
    liftMat (a ⊗ₜ[k] x) i j = a i j ⊗ₜ[k] x := by
  erw [liftMat, Algebra.TensorProduct.lift_tmul]
  change (a.map L * algebraMap R B (1 ⊗ₜ[k] x)) i j = _
  rw [← Algebra.commutes, ← Algebra.smul_def, Matrix.smul_apply, Matrix.map_apply]
  change (1 ⊗ₜ[k] x) * (a i j ⊗ₜ[k] 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem liftMat_include (a : M) :
    liftMat (a ⊗ₜ[k] 1) = a.map L := by
  ext i j
  exact liftMat_tmul ..

variable [Monoid G] [MulSemiringAction G U] [SMulCommClass G k U]

private theorem liftMat_act (g : G) (x : M ⊗[k] U) :
    liftMat (act k M U g x) = (liftMat x).map (act k E U g) := by
  ext i j
  rw [Matrix.map_apply]
  induction x with
  | tmul => rw [liftMat_tmul, act_tmul, act_tmul, liftMat_tmul]
  | add _ _ hx hy =>
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, map_add, hx, hy]

end

variable [NontriviallyNormedField k] [CompleteSpace k]
  [NormedField E] [NormedAlgebra k E] [Algebra.IsAlgebraic k E]
  [NormedField U] [NormedAlgebra k U] [IsUltrametricDist U] [CompleteSpace U]
  [Monoid G] [TopologicalSpace G] [MulSemiringAction G U] [SMulCommClass G k U]
  [IsIsometricSMul G U] [ContinuousSMul G U]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

open Filter Topology

public theorem exists_power_near {A : Type} [NormedRing A]
    (ρ : H →* A) (hc : Continuous ρ) (h : H) :
    ∃ n : ℕ, n ≠ 0 ∧ ‖ρ h ^ n - 1‖ < 1 := by
  have hnear : ∀ᶠ x in 𝓝 (1:H), ‖ρ x - 1‖ < 1 :=
    ((hc.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simp)))
  obtain ⟨n, hn, hn'⟩ := (((mapClusterPt_one_atTop_pow h).frequently hnear).and_eventually
    (eventually_gt_atTop 0)).exists
  exact ⟨n, hn'.ne', map_pow ρ h n ▸ hn⟩

open scoped Matrix.Norms.Operator in
private theorem matrix_lang {g : G} (hg : Good U g) (ρ : H →* M)
    (hc : Continuous ρ) (h : H) :
    ∃ x : M ⊗[k] U, IsUnit x ∧
      ∀ g' b, (g',b) ∈ graph U g (ρ h) →
        act k M U g' x = (b ⊗ₜ[k] 1) * x ∧ act k M U g' x = x * (b ⊗ₜ[k] 1) := by
  obtain ⟨n, hn, hb⟩ := exists_power_near ρ hc h
  have hi : IsIntegral k (ρ h) :=
    ((show IsAlgebraic E (ρ h) from Algebra.IsAlgebraic.isAlgebraic _).restrictScalars k).isIntegral
  exact hg.lang _ hi hn hb

set_option backward.isDefEq.respectTransparency.types false in
/-- Matrix Lang. Solve the period equation, simultaneously for the compact group
and for Frobenius itself. The hypothesis `hd` expresses compatibility between
actions at powers of Frobenius on a dense subset. -/
public theorem Good.matrix {g : G} (hg : Good U g)
    (ρ : H →* M) (hc : Continuous ρ) (i : H → G) (hi : Continuous i) (s : H)
    (hd : Dense {h | ∃ n : ℕ, ρ h⁻¹ = ρ s⁻¹ ^ n ∧ ∀ x : U, i h • x = g^n • x}) :
    ∃ X : B, IsUnit X ∧
      (∀ h, X.map (act k E U (i h)) = (ρ h⁻¹).map L * X) ∧
      X.map (act k E U g) = X * (ρ s⁻¹).map L := by
  obtain ⟨x, hx, hact⟩ := matrix_lang (k := k) hg ρ hc s⁻¹
  refine ⟨liftMat x, hx.map liftMat.toMonoidHom, fun h => ?_, ?_⟩
  · have hm : (i h, ρ h⁻¹) ∈ graph U g (ρ s⁻¹) := by
      have hm : h ∈ (fun z => (i z, ρ z⁻¹)) ⁻¹' graph U g (ρ s⁻¹) := by
        refine closure_minimal ?_ (isClosed_closure.preimage (hi.prodMk (hc.comp continuous_inv))) (hd h)
        intro z hz; exact subset_closure hz
      exact hm
    rw [← liftMat_act, (hact _ _ hm).1, map_mul, liftMat_include]
  · have hm : (g, ρ s⁻¹) ∈ graph U g (ρ s⁻¹) :=
      subset_closure ⟨1, by simp, by simp⟩
    rw [← liftMat_act, (hact _ _ hm).2, map_mul, liftMat_include]

end OAI.ArithmeticGeometry.Langlands.Lang
end

/-!
## An unramified field mapping to crystalline periods
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lang
open TensorProduct AbsGal

variable [PeriodRings]

structure Model (p : ℕ) [Fact p.Prime] where
  K : Type
  [field : NormedField K]
  [alg : NormedAlgebra ℚ_[p] K]
  [na : IsUltrametricDist K]
  [complete : CompleteSpace K]
  [action : MulSemiringAction (Gp p) K]
  [comm : SMulCommClass (Gp p) ℚ_[p] K]
  [iso : IsIsometricSMul (Gp p) K]
  [cont : ContinuousSMul (Gp p) K]
  smul_eq {g h} (e : degree ℚ_[p] g = degree ℚ_[p] h) (x : K) : g • x = h • x
  good (f : ℕ) : f ≠ 0 → Good K ((aFrob ℚ_[p])^f)
  map : K →ₐ[ℚ_[p]] BCris p
  equivariant (g : Gp p) (x) : map (g • x) = g • map x
  phi (x) : BCris.phi p (map x) = map (aFrob ℚ_[p] • x)
  integral (x) : algebraMap _ (BdR p) (map x) ∈ (algebraMap (BdRPlus p) _).range

namespace Model

attribute [instance] field alg na complete action comm iso cont

variable {p : ℕ} [Fact p.Prime] (U : Model p)

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {E : Type} [NormedField E] [NormedAlgebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "L" => (Algebra.TensorProduct.includeLeft : E →ₐ[ℚ_[p]] E ⊗[ℚ_[p]] U.K)

theorem matrix (d : H →* Multiplicative ZHat) (s : H)
    (hd : Dense {x : H | ∃ n : ℕ, d x = d s ^ n})
    (i : H →* Gp p) (hi : Continuous i)
    (deqi : ∀ x y, d x = d y → degree ℚ_[p] (i x) = degree ℚ_[p] (i y))
    {f : ℕ} (hf : f ≠ 0) (hs : degree ℚ_[p] (i s) = degree ℚ_[p] (aFrob ℚ_[p]) ^ f)
    (ρ : H →* Matrix ι ι E) (hc : Continuous ρ)
    (hu : ∀ x, d x = 1 → ρ x = 1) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] U.K), IsUnit X ∧
      (∀ h, X.map (act ℚ_[p] E U.K (i h)) = (ρ h⁻¹).map L * X) ∧
      X.map (act ℚ_[p] E U.K (aFrob ℚ_[p] ^ f)) = X * (ρ s⁻¹).map L := by
  refine (U.good f hf).matrix ρ hc i hi s (Dense.mono ?_ hd)
  rintro x ⟨n, hn⟩
  refine ⟨n, ?_, U.smul_eq ?_⟩
  · have Hρ : ρ (x⁻¹ * s ^ n) = 1 := hu _ (by simp [hn])
    rw [← map_pow, inv_pow]
    nth_rw 1 [← mul_inv_cancel_right x⁻¹ (s ^ n)]
    rw [map_mul, Hρ, one_mul]
  · rw [deqi x (s ^ n) (by rw [map_pow, hn]), map_pow, map_pow, map_pow, map_pow, hs]

end

theorem subgroup
    {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℚ_[p]) (hc : Continuous ρ)
    (hi : ∀ g : H, g.val ∈ inertia ℚ_[p] → ρ g = 1)
    (U : Model p) :
    ∃ P : Matrix ι ι (BCris p), IsUnit P ∧
      ∀ g : H, (ρ g).map (algebraMap _ _) * P.map (g.val • ·) = P := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (H.isClosed_of_isOpen ho).isCompact
  obtain ⟨f,s,hf,hs,hd⟩ := dense_degree_subgroup (degree ℚ_[p]) (aFrob ℚ_[p]) (degree_aFrob _) H ho
  obtain ⟨X,hX,had,-⟩ := U.matrix ((degree ℚ_[p]).toMonoidHom.comp H.subtype) s hd
    H.subtype continuous_subtype_val (fun _ _ => id) hf hs ρ hc hi
  let lid := (Algebra.TensorProduct.lid ℚ_[p] U.K).toAlgHom
  let j := U.map.comp lid
  have jact (g : H) (x) :
      j (act ℚ_[p] ℚ_[p] U.K g.val x) = g.val • j x := by
    change U.map (lid _) = _ • U.map (lid _)
    rw [← U.equivariant]
    congr 1
    induction x with
    | tmul a b =>
      change a • (g.val • b) = g.val • a • b
      exact (smul_comm _ _ _).symm
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  refine ⟨X.map j, hX.map j.mapMatrix.toMonoidHom, fun g => ?_⟩
  have je : (X.map j).map (g.val • ·) =
      (X.map (act ℚ_[p] ℚ_[p] U.K (H.subtype g))).map j :=
    Matrix.ext fun _ _ => (jact g _).symm
  rw [je, had, Matrix.map_mul, ← Matrix.mul_assoc]
  have je' (Y : Matrix ι ι ℚ_[p]) :
      (Y.map (Algebra.TensorProduct.includeLeft (S := ℚ_[p]))).map j =
        Y.map (algebraMap _ _) :=
    Matrix.ext fun k l => j.commutes (Y k l)
  rw [je', ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.map_one, one_mul] <;> simp


omit [PeriodRings] in
private theorem near (a : QpBar p) (ha : ‖a‖ = 1) :
    ∃ n : ℕ, n ≠ 0 ∧ ‖a^n - 1‖ < 1 := by
  let L := IntermediateField.adjoin ℚ_[p] {a}
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let b : L := ⟨a, IntermediateField.subset_adjoin _ _ rfl⟩
  have hb : b ∈ Metric.sphere (0 : L) 1 :=
    mem_sphere_zero_iff_norm.mpr ha
  let φ : Metric.sphere (0 : L) 1 →* L := (Submonoid.unitSphere L).subtype
  have hc : Continuous φ := continuous_subtype_val
  let ψ : Metric.sphere (0 : L) 1 →* QpBar p := L.val.toMonoidHom.comp φ
  have hc' : Continuous ψ := continuous_subtype_val.comp hc
  exact exists_power_near (H := Metric.sphere (0 : L) 1) ψ hc' ⟨b,hb⟩

theorem scalar (a : QpBar p) (ha : ‖a‖ = 1) :
    ∃ y : QpBar p ⊗[ℚ_[p]] U.K, IsUnit y ∧
      act ℚ_[p] (QpBar p) U.K (aFrob ℚ_[p]) y = (a ⊗ₜ[ℚ_[p]] 1) * y := by
  obtain ⟨n,hn,he⟩ := near a ha
  have hg : Good U.K (aFrob ℚ_[p]) := by simpa using U.good 1 one_ne_zero
  obtain ⟨y,hy,h⟩ := hg.lang a (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) _) hn he
  exact ⟨y,hy,(h _ _ (subset_closure ⟨1, by simp, by simp⟩)).1⟩

end Model

class HasModels : Prop where
  exists_model (p : ℕ) [Fact p.Prime] : Nonempty (Model p)

end OAI.ArithmeticGeometry.Langlands.Lang
end
end
