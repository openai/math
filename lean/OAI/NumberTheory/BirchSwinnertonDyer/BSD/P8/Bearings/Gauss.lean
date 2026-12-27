module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.IsAlgClosed.Classification
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Angles detected by places

Linear maps on ℝ/ℚπ, taking a phase, then log-norm for every
possible embedding of its exponential. Joint injectivity is
Kronecker's theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Bearings

open Common.Hodge Real
open scoped ComplexConjugate

abbrev Angle := ℝ ⧸ (ℚ ∙ π)

def arc : ℝ →ₗ[ℚ] Angle := (ℚ ∙ π).mkQ

lemma arc_pi : arc π = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)

def ang (z : ℂ) : Angle := arc z.arg

private def ray (t : ℝ) := Complex.exp (t * Complex.I)

private lemma ray_add (a b) : ray (a+b) = ray a * ray b := by
  simp [ray, add_mul, Complex.exp_add]

private lemma ray_ne (a) : ray a ≠ 0 := Complex.exp_ne_zero _

private lemma arc_eq {a b} (h : ray a = ray b) : arc a = arc b := by
  have e : ray (a-b) = 1 :=
    mul_right_cancel₀ (ray_ne b) (by rw [← ray_add, sub_add_cancel, h, one_mul])
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp e
  have eb : a-b = (n:ℝ) * (2*π) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    push_cast; ring
  rw [← sub_eq_zero, ← map_sub, eb, ← zsmul_eq_mul, two_mul, map_zsmul, map_add, arc_pi,
    add_zero]
  exact smul_zero n

private lemma ray_arg {z : ℂ} (h : z ≠ 0) : ray z.arg = z / ‖z‖ := by
  rw [eq_div_iff (by simp [h]), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

lemma ang_mul {z w} (hz : z ≠ 0) (hw : w ≠ 0) : ang (z*w) = ang z + ang w := by
  unfold ang
  rw [← map_add]
  refine arc_eq ?_
  rw [ray_arg (mul_ne_zero hz hw), ray_add, ray_arg hz, ray_arg hw]
  rw [norm_mul, Complex.ofReal_mul, div_mul_div_comm]

lemma ang_real (x : ℝ) : ang x = 0 := by
  rcases lt_or_ge x 0 with h|h
  · rw [ang, Complex.arg_ofReal_of_neg h, arc_pi]
  · rw [ang, Complex.arg_ofReal_of_nonneg h, map_zero]

@[simp] lemma ang_one : ang 1 = 0 := by simpa using ang_real 1

lemma ang_pow {z} (h : z ≠ 0) (n : ℕ) : ang (z^n) = n • ang z := by
  induction n with
  | zero => rw [pow_zero, ang_one, zero_smul]
  | succ n ih => rw [pow_succ, ang_mul (pow_ne_zero _ h) h, ih, succ_nsmul]

lemma ang_conj {z} (h : z ≠ 0) : ang (conj z) = -ang z := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← ang_mul h ((map_ne_zero _).mpr h), Complex.mul_conj]
  exact ang_real _

lemma ang_div {z w} (hz : z ≠ 0) (hw : w ≠ 0) : ang (z/w) = ang z - ang w := by
  rw [eq_sub_iff_add_eq, ← ang_mul (div_ne_zero hz hw) hw, div_mul_cancel₀ _ hw]

lemma ang_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i, f i ≠ 0) :
    ang (∏ i ∈ s, f i) = ∑ i ∈ s, ang (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ang_mul (h i)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => h _), ih]

private def rayLog {K : Type} [NormedField K] (i : ℂ ≃+* K) : ℝ →+ ℝ where
  toFun a := log ‖i (ray a)‖
  map_zero' := by simp [ray]
  map_add' _ _ := by rw [ray_add,map_mul,norm_mul,log_mul] <;> simp [ray_ne]

/-- Log-norm on angles. -/
@[no_expose] def altitude {K : Type} [NormedField K] (i : ℂ ≃+* K) : Angle →ₗ[ℚ] ℝ :=
  (ℚ ∙ π).liftQ { rayLog i with map_smul' := map_rat_smul (rayLog i) } (by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change log ‖i (ray π)‖ = 0
    simp [ray])

lemma altitude_ang {K : Type} [NormedField K] (i : ℂ ≃+* K) {z : ℂ}
    (hz : ‖z‖ = 1) : altitude i (ang z) = log ‖i z‖ := by
  change log ‖i (ray _)‖ = _
  rw [ray_arg (by intro e; simp [e] at hz), hz, Complex.ofReal_one, div_one]

/-- Finite-place divisors on angles. -/
def order (p : Nat.Primes) (i : ℂ ≃+* Cp p) : Angle →ₗ[ℚ] ℝ :=
  -(log p.val)⁻¹ • altitude i

lemma order_ang (p : Nat.Primes) (i : ℂ ≃+* Cp p) {z : ℂ}
    (hz : ‖z‖ = 1) : order p i (ang z) = -log ‖i z‖ / log p.val := by
  rw [order, LinearMap.smul_apply, altitude_ang i hz, smul_eq_mul]
  ring

lemma ang_root {z : ℂ} {n : ℕ} (pos : 0 < n) (h : z^n = 1) : ang z = 0 := by
  have e : (n:ℚ) • ang z = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← ang_pow, h, ang_one]
    intro he; rw [he, zero_pow pos.ne'] at h; exact zero_ne_one h
  exact (smul_eq_zero.mp e).resolve_left (by positivity)

/-! ### Kronecker -/

private lemma rat {x : ℚ} (hi : ‖(algebraMap ℚ ℂ) x‖ < 1)
    (h : ∀ p : Nat.Primes, ‖(algebraMap ℚ (Cp p)) x‖ ≤ 1) : x = 0 := by
  have d : x.den = 1 := by
    by_contra ne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
    replace hd : (⟨p,hp⟩ : Nat.Primes).val ∣ x.den := hd
    generalize (⟨p,hp⟩ : Nat.Primes) = v at hd
    have e : ‖(x : ℚ_[v])‖ ≤ 1 := by
      rw [← norm_algebraMap' (Cp v), map_ratCast]
      exact h v
    have u := PadicInt.isUnit_den x e
    have lt : ‖(x.den : ℤ_[v])‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd _).mpr (Nat.cast_dvd_cast hd)
    exact lt.ne (PadicInt.isUnit_iff.mp u)
  have num : (x.num : ℚ) = x := by simpa [d] using x.num_div_den
  rw [←num,map_intCast] at hi
  have : |x.num| < 1 := by
    have : |(x.num : ℝ)| < 1 := by simpa using hi
    exact_mod_cast this
  rw [abs_lt] at this
  have : x.num = 0 := by omega
  rwa [←num,Int.cast_eq_zero]

private lemma nf {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (hi : ∀ i : K →ₐ[ℚ] ℂ, ‖i x‖ < 1)
    (h : ∀ p (i : K →ₐ[ℚ] Cp p), ‖i x‖ ≤ 1) : x = 0 := by
  by_contra ne
  apply show Algebra.norm ℚ x ≠ 0 from Algebra.norm_ne_zero_iff.mpr ne
  apply rat
  · rw [Algebra.norm_eq_prod_embeddings,norm_prod]
    have : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    refine lt_of_lt_of_eq (Finset.prod_lt_prod_of_nonempty₀
      (fun _ _ => norm_pos_iff.mpr ((map_ne_zero _).mpr ne))
      (fun i _ => hi i) Finset.univ_nonempty) (by simp)
  · intro p
    rw [Algebra.norm_eq_prod_embeddings,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h p i)

private lemma kronecker {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (ne : x ≠ 0) (hi : ∀ i : K →ₐ[ℚ] ℂ, ‖i x‖ = 1)
    (h : ∀ p (i : K →ₐ[ℚ] Cp p), ‖i x‖ = 1) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let u (n : ℕ) (i : K →ₐ[ℚ] ℂ) := i (x^n)
  obtain ⟨_,_,φ,hφ,l⟩ := (isCompact_closedBall 0 1).tendsto_subseq (x := u) (by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [u,hi])
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp l.cauchySeq 1 one_pos
  have e : x^φ n - x^φ (n+1) = 0 := by
    apply nf
    · intro i
      rw [map_sub, ← dist_eq_norm]
      exact (dist_pi_lt_iff one_pos).mp (hn n le_rfl (n+1) n.le_succ) i
    · intro p i
      rw [map_sub,sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
      simp [h]

  have lt := hφ n.lt_succ_self
  refine ⟨_, Nat.sub_pos_of_lt lt, mul_right_cancel₀ (pow_ne_zero (φ n) ne) ?_⟩
  rw [← pow_add,Nat.sub_add_cancel lt.le,one_mul,← sub_eq_zero.mp e]

open Polynomial Cardinal in
private lemma algebraic {x : ℂ} (hi : ∀ i : ℂ ≃+* ℂ, ‖i x‖ = 1) :
    IsAlgebraic ℚ x := by
  by_contra hx
  have hm : Transcendental ℚ (2*x) := by
    intro h
    apply hx
    rw [show x = (2*x)/2 by ring]
    rw [← mem_algebraicClosure_iff]
    exact div_mem (mem_algebraicClosure_iff.mpr h) (by norm_num)
  have : Countable ℚ[X] := mk_le_aleph0_iff.mp (cardinalMk_le_max.trans (by simp))
  obtain ⟨σ,hσ⟩ := Modular.Geo.exists_complex_equiv_ext (aeval (R := ℚ) x).toRingHom
    (aeval (2*x)).toRingHom (transcendental_iff_injective.mp hx)
    (transcendental_iff_injective.mp hm)
  have e : σ x = 2*x := by simpa using hσ X
  have ex : ‖x‖ = 1 := hi 1
  specialize hi σ
  rw [e,norm_mul,ex] at hi
  norm_num at hi

open IntermediateField

private lemma over_complex {x : ℂ} (hi : ∀ i : ℂ ≃+* ℂ, ‖i x‖ = 1)
    (h : ∀ p (i : ℂ ≃+* Cp p), ‖i x‖ = 1) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let K := ℚ⟮x⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (algebraic hi).isIntegral
  have : Countable K := by
    apply Cardinal.mk_le_aleph0_iff.mp
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ K
  let y : K := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have e : K.val y = x := rfl
  have ne : y ≠ 0 := fun hy => by
    have : ‖K.val y‖ = 1 := hi 1
    simp [hy] at this
  refine (kronecker ne ?_ ?_).imp fun n hn => ⟨hn.1, by rw [← e,← map_pow,hn.2,map_one]⟩
  · intro i
    obtain ⟨σ,hσ⟩ := Modular.Geo.exists_complex_equiv_ext K.val.toRingHom i.toRingHom
      (RingHom.injective _) (RingHom.injective _)
    rw [← show σ x = i y from hσ y, hi]
  · intro p i
    let g := Modular.Geo.atPlace p
    obtain ⟨σ,hσ⟩ := Modular.Geo.exists_complex_equiv_ext K.val.toRingHom
      (g.symm.toRingHom.comp i.toRingHom) (RingHom.injective _) (RingHom.injective _)
    rw [← show (σ.trans g) x = i y from
      (congrArg g (hσ y)).trans (g.apply_symm_apply _)]
    exact h _ _

lemma detect (θ : Angle) (hi : ∀ i : ℂ ≃+* ℂ, altitude i θ = 0)
    (h : ∀ p i, order p i θ = 0) : θ = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a, arc a = θ := Submodule.mkQ_surjective _ _
  have ok {K : Type} [NormedField K] (i : ℂ ≃+* K)
      (e : altitude i (arc a) = 0) : ‖i (ray a)‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.mpr ((map_ne_zero i).mpr (ray_ne a)))]
    exact (congrArg Real.exp e).trans Real.exp_zero
  obtain ⟨n,hn,e⟩ := over_complex (fun i => ok i (hi i)) (fun p i => ok i (by
    have hy := h p i
    rw [order, LinearMap.smul_apply, smul_eq_mul] at hy
    have pos : 0 < log p.val := Real.log_pos (by exact_mod_cast p.2.one_lt)
    exact (mul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr (inv_ne_zero pos.ne'))))
  have eq : ang (ray a) = arc a := by
    refine arc_eq ?_
    rw [ray_arg (ray_ne a)]
    simp [ray]
  rw [←eq]
  exact ang_root hn e

/-- The summand supported above a single rational prime. -/
def shore (p : Nat.Primes) : Submodule ℚ Angle :=
  (⨅ i : ℂ ≃+* ℂ, (altitude i).ker) ⊓
  (⨅ q, ⨅ _ : q ≠ p, ⨅ i, (order q i).ker)

lemma mem_shore (p : Nat.Primes) (θ : Angle) :
    θ ∈ shore p ↔ (∀ i : ℂ ≃+* ℂ, altitude i θ = 0) ∧
      ∀ q, q ≠ p → ∀ i, order q i θ = 0 := by
  simp [shore, Submodule.mem_iInf]

lemma test {p : Nat.Primes} {θ : Angle} (h : θ ∈ shore p) :
    θ = 0 ↔ ∀ i, order p i θ = 0 := by
  rw [mem_shore] at h
  constructor
  · rintro rfl i; exact map_zero _
  intro e
  refine detect _ h.1 fun q => ?_
  rcases eq_or_ne q p with rfl|ne
  · exact e
  exact h.2 q ne

theorem shores_independent : iSupIndep shore := by
  intro p
  rw [Submodule.disjoint_def]
  intro θ hm hm'
  apply (test hm).mpr
  intro i
  suffices (⨆ q, ⨆ _ : q ≠ p, shore q) ≤ (order p i).ker by exact this hm'
  refine iSup_le fun q => iSup_le fun ne θ hm => ?_
  exact ((mem_shore _ _).mp hm).2 p (Ne.symm ne) i

end BSD.P8.Bearings

/-!
# Gauss phases
-/

namespace BSD.P8.Bearings

open Common.Hodge
open scoped ComplexConjugate
variable {q : Nat.Primes}

def G (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar

def U (χ : DirichletCharacter ℂ q) : ℂ := G χ ^ 2 / q.val

variable {χ : DirichletCharacter ℂ q}

lemma norm_id (h : χ ≠ 1) : G χ * conj (G χ) = q.val := by
  unfold G
  rw [starRingEnd_apply,star_gaussSum_eq,
    gaussSum_mul_gaussSum_eq_card h (ZMod.isPrimitive_stdAddChar _),ZMod.card]

lemma G_ne (h : χ ≠ 1) : G χ ≠ 0 := by
  have e := norm_id h
  intro e'
  rw [e',zero_mul] at e
  exact (by exact_mod_cast q.2.ne_zero : (q.val:ℂ) ≠ 0) e.symm

lemma pow_chi (χ : DirichletCharacter ℂ q) {x} (hx : x ≠ 0) : χ x ^ (q.val - 1) = 1 := by
  rw [← map_pow,ZMod.pow_card_sub_one_eq_one hx,map_one]

lemma norm_root {K : Type} [NormedField K] {x : K} {n : ℕ} (hn : n ≠ 0)
    (h : x^n = 1) : ‖x‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (by rw [← norm_pow,h,norm_one,one_pow])

lemma norm_chi (χ : DirichletCharacter ℂ q) {x} (hx : x ≠ 0) : ‖χ x‖ = 1 :=
  norm_root (Nat.sub_pos_of_lt q.2.one_lt).ne' (pow_chi χ hx)

private lemma norm_term {K : Type} [NormedField K] (i : ℂ ≃+* K)
    (χ : DirichletCharacter ℂ q) {x} (hx : x ≠ 0) :
    ‖i (χ x * ZMod.stdAddChar x)‖ = 1 := by
  rw [map_mul,norm_mul]
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (one_mul 1)
  · exact norm_root (Nat.sub_pos_of_lt q.2.one_lt).ne'
      (by rw [← map_pow,pow_chi χ hx,map_one])
  · exact norm_root q.2.ne_zero (by
      rw [← map_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
        AddChar.map_zero_eq_one,map_one])

lemma arch_sq (h : χ ≠ 1) (i : ℂ ≃+* ℂ) : ‖i (G χ)‖ ^ 2 = q.val := by
  have comm : i (conj (G χ)) = conj (i (G χ)) := by
    unfold G gaussSum
    simp only [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_ne x 0 with rfl|hx
    · simp [MulChar.map_zero]
    rw [← Complex.inv_eq_conj (norm_term i χ hx), ← Complex.inv_eq_conj, map_inv₀]
    exact norm_term (RingEquiv.refl ℂ) χ hx
  have e := congrArg i (norm_id h)
  rw [map_mul,comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,map_natCast] at e
  exact_mod_cast e

lemma arch (h : χ ≠ 1) (i : ℂ ≃+* ℂ) : ‖i (U χ)‖ = 1 := by
  rw [U,map_div₀,map_pow,map_natCast,norm_div,norm_pow,Complex.norm_natCast,
    arch_sq h, div_self]
  exact_mod_cast q.2.ne_zero

lemma unit (h : χ ≠ 1) : ‖U χ‖ = 1 := arch h (RingEquiv.refl ℂ)

private lemma integral (χ : DirichletCharacter ℂ q) (p) (i : ℂ ≃+* Cp p) :
    ‖i (G χ)‖ ≤ 1 := by
  rw [G,gaussSum,map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rcases eq_or_ne x 0 with rfl|hx
  · simp [MulChar.map_zero]
  exact (norm_term i χ hx).le

private lemma away (h : χ ≠ 1) {p} (hp : p ≠ q) (i : ℂ ≃+* Cp p) :
    ‖i (U χ)‖ = 1 := by
  have pq : ‖(q.val : Cp p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)),norm_algebraMap',Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes p.2 q.2).mpr fun e => hp (Subtype.ext e)
  have e : ‖i (G χ)‖ = 1 := by
    apply le_antisymm (integral χ _ i)
    calc
      _ = ‖i (G χ)‖ * ‖i (conj (G χ))‖ := by
        rw [← norm_mul, ← map_mul,norm_id h,map_natCast,pq]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _)
        (integral χ _ (Complex.conjAe.toRingEquiv.trans i))
  rw [U,map_div₀,map_pow,map_natCast,norm_div,norm_pow,e,pq,one_pow,div_one]

lemma home (h : χ ≠ 1) : ang (U χ) ∈ shore q := by
  rw [mem_shore]
  constructor
  · intro i; rw [altitude_ang i (unit h),arch h,Real.log_one]
  · intro p hp i; rw [order_ang _ i (unit h),away h hp,Real.log_one,neg_zero,zero_div]

/-- Prime-conductor phase problem. -/
structure Dial (q : Nat.Primes) (m : ℕ) where
  ψ : DirichletCharacter ℂ q
  exactOrder : orderOf ψ = m
  large : 2 < m

namespace Dial
variable {m : ℕ} [NeZero m] (D : Dial q m)

def twist (j : ZMod m) := D.ψ ^ j.val

omit [NeZero m] in
lemma twist_zero : D.twist 0 = 1 := by simp [twist]

lemma non {j} (h : j ≠ 0) : D.twist j ≠ 1 := by
  rw [twist, Ne, ← orderOf_dvd_iff_pow_eq_one, D.exactOrder]
  exact Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr h) (ZMod.val_lt _)

lemma m_pow {x} (hx : x ≠ 0) : D.ψ x ^ m = 1 := by
  rw [← MulChar.pow_apply' _ (NeZero.ne m), show D.ψ^m=1 from
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq D.exactOrder), MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

omit [NeZero m] in
include D in
lemma divides : m ∣ q.val-1 := by
  have eq : D.ψ ^ (q.val-1) = 1 := MulChar.ext fun x => by
    rw [MulChar.pow_apply_coe,pow_chi _ x.ne_zero,MulChar.one_apply_coe]
  exact dvd_trans (dvd_of_eq D.exactOrder.symm) (orderOf_dvd_iff_pow_eq_one.mpr eq)

lemma generator :
    ∃ g : ZMod q, IsPrimitiveRoot g (q.val-1) ∧ IsPrimitiveRoot (D.ψ g) m := by
  have : NeZero (q.val-1) := ⟨(Nat.sub_pos_of_lt q.2.one_lt).ne'⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have pg : IsPrimitiveRoot (g.val) (q.val-1) := by
    simpa [orderOf_units,hg,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
      using IsPrimitiveRoot.orderOf g.val
  refine ⟨_,pg,⟨D.m_pow g.ne_zero, fun n hn => ?_⟩⟩
  refine dvd_trans (dvd_of_eq D.exactOrder.symm)
    (orderOf_dvd_iff_pow_eq_one.mpr (MulChar.ext fun x => ?_))
  obtain ⟨k,_,ek⟩ := pg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one x.ne_zero)
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,← ek,map_pow,pow_right_comm,hn,one_pow]

end Dial

lemma primitive_auto {n : ℕ} [NeZero n] {t u : ℂ}
    (ht : IsPrimitiveRoot t n) (hu : IsPrimitiveRoot u n) :
    ∃ g : ℂ ≃+* ℂ, g t = u := by
  obtain ⟨x,rfl⟩ := (Modular.Geo.mem_range_qbarComplex t).mpr
    (ht.isIntegral (NeZero.pos n)).tower_top.isAlgebraic
  obtain ⟨y,rfl⟩ := (Modular.Geo.mem_range_qbarComplex u).mpr
    (hu.isIntegral (NeZero.pos n)).tower_top.isAlgebraic
  have mn : minpoly ℚ x = minpoly ℚ y := by
    rw [← minpoly.algHom_eq _ (qbarComplex.injective) x,
      ← minpoly.algHom_eq _ (qbarComplex.injective) y,
      ← Polynomial.cyclotomic_eq_minpoly_rat ht (NeZero.pos n),
      ← Polynomial.cyclotomic_eq_minpoly_rat hu (NeZero.pos n)]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (x := y)
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x) (by rw [mn,minpoly.aeval])
  obtain ⟨g,rfl⟩ := Modular.Geo.autRat_surjective σ
  exact ⟨g,by rw [← Modular.Geo.qbarComplex_autRat,hσ]⟩

namespace Dial

variable {m : ℕ} [NeZero m] (D : Dial q m)

def step (_D : Dial q m) := (q.val - 1) / m

omit [NeZero m] in
lemma stride : D.step * m = q.val - 1 := Nat.div_mul_cancel D.divides

abbrev tooth (a : ZMod m) : ℕ := D.step * a.val

omit [NeZero m] in
lemma step_pos : 0 < D.step :=
  Nat.pos_of_mul_pos_right (D.stride.symm ▸ Nat.sub_pos_of_lt q.2.one_lt)

omit [NeZero m] in
lemma tooth_pos {a} (ha : a ≠ 0) : 0 < D.tooth a := mul_pos D.step_pos (ZMod.val_pos.mpr ha)

lemma bound (a) : D.tooth a < q.val-1 :=
  (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) D.step_pos).trans_eq D.stride

variable (T : ZMod q →* Cp q)

/-- Index a place according to how ψ is realized by Teichmüller powers there. -/
def Faces (i : ℂ ≃+* Cp q) (a : (ZMod m)ˣ) : Prop :=
  ∀ x, x ≠ 0 → i (D.ψ x) = T x⁻¹ ^ D.tooth a

omit [NeZero m] in
private lemma fac {i} {a : (ZMod m)ˣ} {g : ZMod q} (pg : IsPrimitiveRoot g (q.val-1))
    (h : i (D.ψ g) = T g⁻¹ ^ D.tooth (a : ZMod m)) : D.Faces T i a := by
  have : NeZero (q.val-1) := ⟨(Nat.sub_pos_of_lt q.2.one_lt).ne'⟩
  intro x hx
  obtain ⟨k,_,rfl⟩ := pg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  rw [map_pow,map_pow,← inv_pow,map_pow,h,pow_right_comm]

omit [NeZero m] in
private lemma cog (hT : Function.Injective T) {g : ZMod q}
    (pg : IsPrimitiveRoot g (q.val-1)) : IsPrimitiveRoot (T g⁻¹ ^ D.step) m :=
  (pg.inv.map_of_injective hT).pow (Nat.sub_pos_of_lt q.2.one_lt) D.stride.symm

lemma exists_face (hT : Function.Injective T) (i : ℂ ≃+* Cp q) :
    ∃ a, D.Faces T i a := by
  obtain ⟨g,pg,p⟩ := D.generator
  have p₁ := D.cog T hT pg
  have p₂ := p.map_of_injective i.injective
  obtain ⟨k,hk,e⟩ := p₁.eq_pow_of_pow_eq_one p₂.pow_eq_one
  have cp := (p₁.pow_iff_coprime (NeZero.pos m) k).mp (by rw [e]; exact p₂)
  refine ⟨ZMod.unitOfCoprime k cp, D.fac T pg ?_⟩
  change i (D.ψ g) = T g⁻¹ ^ (D.step * (k:ZMod m).val)
  rw [ZMod.val_natCast_of_lt hk,pow_mul,e]

lemma exists_place (hT : Function.Injective T) (a : (ZMod m)ˣ) :
    ∃ i, D.Faces T i a := by
  let i := Modular.Geo.atPlace q
  obtain ⟨g,pg,p⟩ := D.generator
  have p₁ := (D.cog T hT pg).pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  obtain ⟨σ,e⟩ := primitive_auto p (p₁.map_of_injective i.symm.injective)
  refine ⟨σ.trans i, D.fac T pg ?_⟩
  rw [RingEquiv.trans_apply,e,RingEquiv.apply_symm_apply,tooth,pow_mul]

omit [NeZero m] in
lemma face_twist {i a} (h : D.Faces T i a) (j : ZMod m) {x} (hx : x ≠ 0) :
    i (D.twist j x) = T x⁻¹ ^ D.tooth (a * j) := by
  have eq : D.twist j x = D.ψ x ^ j.val :=
    MulChar.pow_apply_coe _ _ (Units.mk0 x hx)
  have e : (T x⁻¹ ^ D.step) ^ m = 1 := by
    rw [← pow_mul,D.stride,← map_pow,ZMod.pow_card_sub_one_eq_one (inv_ne_zero hx),map_one]
  rw [eq,map_pow,h x hx,tooth,tooth,pow_mul,pow_mul,ZMod.val_mul,← pow_mul _ a.val.val]
  exact pow_eq_pow_mod _ e

end Dial
end BSD.P8.Bearings

end OAI.NumberTheory.BirchSwinnertonDyer
