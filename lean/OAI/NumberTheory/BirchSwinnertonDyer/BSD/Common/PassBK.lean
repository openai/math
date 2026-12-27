module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Moor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PassKeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

/-!
# Reading Pass by Bloch–Kato dual exponential.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function
namespace BSD.Common

open Hodge Function Filter
open scoped LocalNorm

namespace Port

variable {p : Nat.Primes}
abbrev cove (K : Port p) : Base p :=
  (Embedded.ofField K.toIntermediateField).toBase K.prolong

lemma cove_mono : Monotone (@cove p) := by
  rintro K L h x ⟨y,rfl⟩
  exact ⟨⟨y.val,h y.property⟩, rfl⟩

lemma gate_eq (K : Port p) : EC.gate K.cove = K.res := rfl

variable (K : Port p) {α : Type}

/-- Local function factors through this finite Galois field. -/
def Sees (ν : GalAbs ℚ → α) : Prop :=
  ∀ g h : GalAbs ℚ_[p], (∀ x : K, g x = h x) → ν ((ratPlace p).loc g) = ν ((ratPlace p).loc h)

variable {K}

lemma Sees.mono {ν : GalAbs ℚ → α} (h : K.Sees ν) {M : Port p} (le : K ≤ M) :
    M.Sees ν :=
  fun g g' e => h g g' (fun x => e ⟨x, le x.property⟩)

lemma sees_of_res [Monoid α] (ν : GalAbs ℚ →* α)
    (t : ∀ σ, ν (K.res σ) = 1) : K.Sees ν := by
  intro g h e
  have fix : g⁻¹ * h ∈ K.cove.iota.toMonoidHom.range := by
    rw [K.cove.iota_range, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x,rfl⟩
    exact (congrArg g.symm (e x).symm).trans (g.symm_apply_apply _)
  obtain ⟨σ, hσ⟩ := fix
  rw [show h = g * K.cove.iota.toMonoidHom σ from by rw [hσ, mul_inv_cancel_left],
    map_mul, map_mul]
  change _ = _ * ν ((ratPlace p).loc (GalAbs.restrict K.enter σ))
  rw [← K.res_eq, t, mul_one]

end Port

namespace EC

variable (E : EC ℚ) {p : Nat.Primes} (j : Warp p)
variable (K : Port p)

/-! ### Independence of embeddings tested on logs -/

private lemma log_far (p : Nat.Primes) (K : Type)
    [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K] (v : K) :
    ∃ n : ℕ, ∃ x : E.boundedOver K,
      E.readingOver K (E.padicLogOver K x) = (p.val ^ n) • v := by
  let b := E.lieBasisOver K E.readingBasis
  have hp : ‖(p.val : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨n,x,e⟩ :=
    ((E.bc (algebraMap ℚ K)).eventually_exists_padicLog p hp (v • b 0)).exists
  refine ⟨n,x,?_⟩
  change b.coord 0 ((E.bc (algebraMap ℚ K)).padicLog x) = _
  rw [e, map_nsmul, map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

def shade (σ : Gal(K/ℚ_[p])) : K →+* ℂ :=
  j.iso.toRingHom.comp ((algebraMap K _).comp σ.toRingEquiv.toRingHom)

lemma shade_up (σ) (x : K) : shade j K σ x = j.iso (K.up σ x) := by
  rw [K.up_apply]
  rfl

lemma shade_independent :
    LinearIndependent ℂ (fun σ => (shade j K σ : K → ℂ)) := by
  refine (linearIndependent_monoidHom K ℂ).comp (fun σ => (shade j K σ).toMonoidHom) ?_
  intro σ τ eq
  ext x
  exact j.iso.injective (DFunLike.congr_fun eq x)

lemma shade_cmp (a b : Gal(K/ℚ_[p]) → ℂ) :
    (∀ x : E.boundedOver K,
      ∑ σ, a σ * shade j K σ (E.readingOver K (E.padicLogOver K x)) =
      ∑ σ, b σ * shade j K σ (E.readingOver K (E.padicLogOver K x))) ↔
    (∀ σ, a σ = b σ) := by
  constructor
  · intro h σ
    rw [← sub_eq_zero]
    refine Fintype.linearIndependent_iff.mp (shade_independent j K) (fun σ => a σ - b σ) ?_ σ
    ext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
    obtain ⟨n,x,hx⟩ := log_far E p K v
    have r : (↑(p.val ^ n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)
    specialize h x
    rw [hx] at h
    apply mul_right_cancel₀ r
    simpa only [nsmul_eq_mul, map_mul, map_natCast, mul_comm (↑(p.val ^ n) : ℂ), Finset.sum_mul, mul_assoc] using h
  · intro h x; rw [funext h]

/-! ### Read a presentation at one port -/

abbrev wire := (E.cof.over p K.emb).V.Z1

def bdReading (t : E.wire K) : K :=
  E.bkScalar K.cove (CRep.H1.mk t)

lemma shade_trace (u : K) :
    j.base (Algebra.trace ℚ_[p] K u) = ∑ σ, shade j K σ u := by
  change j.iso (algebraMap ℚ_[p] _ (Algebra.trace ℚ_[p] K u)) = _
  rw [IsScalarTower.algebraMap_apply _ K, trace_eq_sum_automorphisms, map_sum, map_sum]
  rfl

set_option maxHeartbeats 65000 in
lemma keelC_wire (t : E.wire K) (x : E.boundedOver K) :
    E.keelC j K x.val (fun g i => j.base (t g i)) =
      ∑ σ, shade j K σ (E.bdReading K t) * shade j K σ (E.readingOver K (E.padicLogOver K x)) := by
  refine (E.keelC_Q j K x.val t).trans ?_
  have h :=
    E.keelQ_eq K.cove x (CRep.H1.mk t)
  refine (congrArg j.base h).trans ?_
  change j.base (Algebra.trace ℚ_[p] K
    (E.readingOver K (E.padicLogOver K x) * E.bdReading K t)) = _
  rw [mul_comm, shade_trace]
  simp only [map_mul]

variable {E K j} {I : Type} [Fintype I]
variable {ν : GalAbs ℚ → ℂ} {z : GalAbs ℚ → E.cofShape → ℂ}
  {c : I → ℂ} {t : I → E.wire K}
  (eqn : ∀ g i, z (K.res g) i = ∑ u, c u * j.base (t u g i))

private lemma sum_lin {G V H : Type} [Fintype H]
    (f : (G → V → ℂ) →ₗ[ℂ] ℂ)
    (Ω : ℂ) (r : I → G → V → ℂ) (w : H → I → ℂ) (l : H → ℂ)
    (h : ∀ u, f (r u) = ∑ σ, w σ u * l σ)
    {z : G → V → ℂ} (e : ∀ g i, z g i = ∑ u, c u * r u g i) :
    Ω * f z = ∑ σ, (Ω * ∑ u, c u * w σ u) * l σ := by
  rw [show z = ∑ u, c u • r u from by ext; simp [Finset.sum_apply, e]]
  simp only [map_sum, map_smul, smul_eq_mul, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, mul_assoc]

include eqn

lemma keelC_read (Ω : ℂ) (x : E.boundedOver K) :
    Ω * E.keelC j K x.val (fun g => z (K.res g)) =
      ∑ σ, (Ω * ∑ u, c u * shade j K σ (E.bdReading K (t u))) *
        shade j K σ (E.readingOver K (E.padicLogOver K x)) := by
  exact sum_lin _ _ (fun u (g : GalAbs K) i => j.base (t u g i))
    (fun σ u => shade j K σ (E.bdReading K (t u)))
    (fun σ => shade j K σ (E.readingOver K (E.padicLogOver K x)))
    (fun u => E.keelC_wire j K (t u) x) eqn

omit eqn in
lemma scale_readingTrace (L : ℂ) (x : E.boundedOver K) :
    L * E.readingTrace j ν K x =
      ∑ σ, (L * (ν ((ratPlace p).loc (K.up σ)))⁻¹) *
        shade j K σ (E.readingOver K (E.padicLogOver K x)) := by
  simp only [readingTrace, Finset.mul_sum, mul_assoc]; rfl

lemma read_iff_fin (Ω L : ℂ) :
    (∀ x : E.boundedOver K, Ω * E.keelC j K x.val (fun g => z (K.res g)) =
      L * E.readingTrace j ν K x) ↔
    ∀ σ, Ω * ∑ u, c u * shade j K σ (E.bdReading K (t u)) =
      L * (ν ((ratPlace p).loc (K.up σ)))⁻¹ := by
  simp only [keelC_read eqn, scale_readingTrace]
  exact E.shade_cmp j K
    (fun σ => Ω * ∑ u, c u * shade j K σ (E.bdReading K (t u)))
    (fun σ => L * (ν ((ratPlace p).loc (K.up σ)))⁻¹)

omit eqn in
lemma fin_iff_abs (split : K.Sees ν) (a : I → K) (Ω L : ℂ) :
    (∀ σ, Ω * ∑ u, c u * shade j K σ (a u) =
      L * (ν ((ratPlace p).loc (K.up σ)))⁻¹) ↔
    (∀ g : GalAbs ℚ_[p], Ω * ∑ u, c u * j.iso (g (a u)) =
      L * (ν ((ratPlace p).loc g))⁻¹) := by
  simp only [shade_up]
  constructor
  · intro h g
    let σ := GalAbs.quotient K.val g
    have e (x : K) : K.up σ x = g x :=
      (K.up_apply σ x).trans (GalAbs.quotient_apply K.val g x)
    simpa only [e, split _ _ e] using h σ
  · exact fun h σ => h _

lemma read_iff (split : K.Sees ν) (Ω L : ℂ) :
    (∀ x : E.boundedOver K, Ω * E.keelC j K x.val (fun g => z (K.res g)) =
      L * E.readingTrace j ν K x) ↔
    ∀ g : GalAbs ℚ_[p], Ω * ∑ u, c u * j.iso (g (E.bdReading K (t u))) =
      L * (ν ((ratPlace p).loc g))⁻¹ :=
  (read_iff_fin eqn Ω L).trans (fin_iff_abs split _ Ω L)

/-! ### Compatibility across fields -/
omit eqn
variable {M : Port p} (h : K ≤ M)

def towWire (h : K ≤ M) (r : E.wire K) : E.wire M :=
  E.haul K.cove M.cove (Port.cove_mono h) r

lemma bdReading_tow (r : E.wire K) :
    (E.bdReading M (towWire h r) : AlgebraicClosure ℚ_[p]) = E.bdReading K r := by
  apply (algebraMap (AlgebraicClosure ℚ_[p]) (BDR p)).injective
  exact E.bkScalar_haul K.cove M.cove (Port.cove_mono h) r

include eqn
lemma tow_eqn (g i) :
    z (M.res g) i = ∑ u, c u * j.base (towWire h (t u) g i) := by
  have e : K.res (K.cove.res M.cove (Port.cove_mono h) g) = M.res g :=
    gate_res _ _ (Port.cove_mono h) g
  rw [← e]
  exact eqn _ _

include h in
lemma tow_iff (split : K.Sees ν) (Ω L : ℂ) :
    (∀ x : E.boundedOver M, Ω * E.keelC j M x.val (fun g => z (M.res g)) =
      L * E.readingTrace j ν M x) ↔
    ∀ g : GalAbs ℚ_[p], Ω * ∑ u, c u * j.iso (g (E.bdReading K (t u))) =
      L * (ν ((ratPlace p).loc g))⁻¹ := by
  refine (read_iff (t := fun u => towWire h (t u)) (tow_eqn eqn h) (split.mono h) Ω L).trans ?_
  simp only [bdReading_tow]

variable (y : E.cofShape → ℤ)

/-- The Pass predicate is equivalent to a formula giving dual exponential values at
a single field K through which the local twist factors. This holds for *any* presentation
`eqn` of z over K by ordinary local cocycles with complex coefficients.

Here we write all conjugations of the de Rham scalar `bdReading` in K by using each
absolute Galois element (only its action on K matters). -/
lemma pass_bk_iff (split : K.Sees ν) (L : ℂ) :
    E.Pass y j ν z L ↔
    ∀ g : GalAbs ℚ_[p], E.readingPeriod y * ∑ u, c u * j.iso (g (E.bdReading K (t u))) =
      L * (ν ((ratPlace p).loc g))⁻¹ := by
  rw [pass_iff]
  constructor
  · intro f
    obtain ⟨M,h,f⟩ := ((eventually_ge_atTop K).and f).exists
    exact (tow_iff eqn h split _ _).mp f
  · intro f
    filter_upwards [eventually_ge_atTop K] with M h
    exact (tow_iff eqn h split _ _).mpr f

end EC
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
