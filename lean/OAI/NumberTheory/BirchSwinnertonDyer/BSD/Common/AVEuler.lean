module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerLinear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVResult
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Euler compatibility via specialization

Combine specialization with the finite-field calculation (Chevalley,
Lang and abelian variety theory) for the neutral special fiber, giving
the ℓ-adic rational characteristic polynomial and mixed traces, weights
and central-point value. At good places we can use just the full special
fiber (an abelian variety; no Chevalley). Then apply the projected
compatibility criterion.

Also 𝔾ₘ, by direct cyclotomic character calculation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial
open scoped TensorProduct

namespace BSD.Common.AV.AVEulerImpl

open GS

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K) (v : FPlace K)
  {X : GS (LocalRes v.Completion)}
  {sp : End (A.locAV v).toGS → End X}

section

variable (p : Nat.Primes) (r : (A.locAV v).SpecialRealization X sp p)

include r

lemma exists_equiv :
    ∃ e : X.Vp p ≃ₗ[ℚ_[p]] inertiaSpace (A.ρV p) v.inertia,
      ∀ x, A.resVp p v.prolong (e x) = r.map x := by
  let t := (A.resVp p v.prolong).toLinearEquiv
  let f := t.symm.toLinearMap ∘ₗ r.map
  have hi : Function.Injective f := t.symm.injective.comp r.injective
  have hr : LinearMap.range f = inertiaSpace (A.ρV p) v.inertia := by
    ext x
    have h : x ∈ inertiaSpace (A.ρV p) v.inertia ↔ t x ∈ LinearMap.range r.map := by
      rw [r.range_eq]
      exact LocalAVImpl.mem_inertia_res (A.resVp p v.prolong) _ x
    rw [h]
    exact exists_congr fun y => t.symm_apply_eq
  refine ⟨(LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ hr),fun x => ?_⟩
  exact t.apply_symm_apply _


lemma transfer [X.IsSmooth] [X.FiniteType] [NeZero (p.val : LocalRes v.Completion)] :
    frobPoly true (A.ρV p) v = (X.ffGeo p).charpoly ∧
    ∀ (n : ℕ) (f : End A.toGS),
      A.traceVpI p v n (1 ⊗ₜ f) =
        LinearMap.trace _ _ (onVpEnd p (sp (f.bc (algebraMap K v.Completion))) * X.ffGeo p ^ n) := by
  obtain ⟨e,h⟩ := exists_equiv A v p r
  have frob (x) : e (X.ffGeo p x) = frobOp true (A.ρV p) v (e x) := by
    apply Subtype.ext
    apply (A.resVp p v.prolong).toLinearEquiv.injective
    change A.resVp p v.prolong _ = A.resVp p v.prolong _
    rw [h, r.geo, ← h, frobOp_apply, v.frob_true, FPlace.arithFrob, ← map_inv]
    exact ((A.resVp p v.prolong).comm _ _).symm
  rw [frobPoly_eq]
  refine ⟨transfer_charpoly e frob, fun n f => ?_⟩
  rw [traceVpI_apply]
  apply transfer_trace_mul_pow e _ frob
  intro x
  apply Subtype.ext
  apply (A.resVp p v.prolong).toLinearEquiv.injective
  change A.resVp p v.prolong _ = A.resVp p v.prolong _
  rw [h, r.comm, ← h, actVpI_val, actVp_tmul, one_smul, resVp_natural]
  rfl

end

lemma neZero_aux (p : Nat.Primes) (hp : p ≠ v.p) :
    NeZero (p.val : LocalRes v.Completion) := by
  have := v.charP_localRes
  constructor
  rw [Ne, CharP.cast_eq_zero_iff _ v.p, Nat.prime_dvd_prime_iff_eq v.p.prop p.prop]
  exact fun h => hp (Subtype.ext h.symm)

lemma of_factor [X.IsSmooth] [X.FiniteType]
    (r : ∀ p : Nat.Primes, [NeZero (p.val : LocalRes v.Completion)] →
      (A.locAV v).SpecialRealization X sp p)
    {P : ℚ[X]} {d : ℕ} (h : X.FiniteFactor P d) :
    A.HasEuler v (-1/2) P where
  frob p hp :=
    have := neZero_aux v p hp
    (transfer A v p (r p)).1.trans (h.charpoly p)
  weight hz := by
    obtain ⟨w,i⟩ := h.weight hz
    rw [v.card_localRes] at w i
    refine ⟨w,i,?_⟩
    have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
    have h0 : 0 ≤ (v.q : ℝ) := by positivity
    rcases w with w|w
    · rw [w, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg h0]
    · rw [w, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by norm_num)
  mixed n f := by
    obtain ⟨q,hq⟩ := h.mixed (sp (f.bc (algebraMap K v.Completion))) n
    exact ⟨q,fun p hp =>
      have := neZero_aux v p hp
      ((transfer A v p (r p)).2 n f).trans (hq p)⟩

lemma good_factor [(A.locAV v).special.IsAV] (d : AVWeil (A.locAV v).special) :
    A.HasEuler v (-1/2) (d.mixedPoly 1 1) :=
  of_factor A v (fun p _ => (A.locAV v).specialRealization p) d.finiteFactor

lemma weight_good (hv : A.GoodAt v) {x : ℂ} (hx : x ∈ (A.euler v).roots) :
    ‖x‖ = (Real.sqrt v.q)⁻¹ := by
  have := hv.isAV
  obtain ⟨d⟩ := (A.locAV v).special.nonempty_avWeil
  rw [← v.card_localRes]
  exact (d.weight_poly ((good_factor A v d).aeval_of_mem hx)).1

lemma degree : (A.euler v).natDegree ≤ 2 * A.dim :=
  (A.euler_deg_bound v).trans (A.finrank_Vp _).le

lemma compatible : A.EulerCompatible (-1/2) :=
  A.compatible_of_local (fun w =>
    let ⟨_,_,h,_⟩ := (A.locAV w).special.neutral.exists_finiteFactor
    ⟨_,of_factor A w (fun p _ => (A.locAV w).neutralRealization p) h⟩) ⟨_, degree A⟩

lemma dim_loc : (A.locAV v).dim = A.dim := by
  have h : Module.finrank ℚ_[v.p] (A.Vp v.p) =
      Module.finrank ℚ_[v.p] ((A.locAV v).Vp v.p) :=
    (A.resVp v.p v.prolong).toLinearEquiv.finrank_eq
  rw [finrank_Vp, finrank_Vp] at h
  omega

lemma count :
    (A.euler v).eval 1 =
      (Nat.card ((A.locAV v).special.neutral.pts (LocalRes v.Completion)) : ℂ) /
        (v.q : ℂ) ^ A.dim := by
  obtain ⟨_,_,h,-⟩ := (A.locAV v).special.neutral.exists_finiteFactor
  have eq := congrArg (algebraMap ℚ ℂ) h.count
  rw [(of_factor A v (fun p _ => (A.locAV v).neutralRealization p) h).euler]
  rw [dim_special_neutral, dim_loc, v.card_localRes, ← eval₂_at_apply,
    ← Polynomial.eval_map, map_div₀, map_pow,map_one,map_natCast,map_natCast] at eq
  exact eq

lemma unram (hv : A.GoodAt v) (p : Nat.Primes) (hp : p ≠ v.p) :
    v.inertia ≤ (A.ρT p).ker := by
  rintro _ ⟨σ,hσ,rfl⟩
  have h := LocalAVImpl.unram (A.locAV v) hv p (neZero_aux v p hp).out hσ
  rw [MonoidHom.mem_ker] at h ⊢
  apply LinearMap.ext
  intro x
  apply (A.resTp p v.prolong).toLinearEquiv.injective
  exact ((A.resTp p v.prolong).comm σ x).trans (LinearMap.congr_fun h _)

end BSD.Common.AV.AVEulerImpl

namespace BSD.Common.GS.GmEulerImpl

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (d : Module.finrank k V = 1)
    {F : Module.End k V} {q : k} (h : ∀ x, F x = q • x)

include h d

lemma charpoly_scalar [Infinite k] :
    F.charpoly = X - C q := by
  apply Polynomial.funext
  intro t
  rw [LinearMap.eval_charpoly, eval_sub, eval_X, eval_C,
    show F = q • 1 from LinearMap.ext h, Algebra.algebraMap_eq_smul_one,
    ← sub_smul, LinearMap.det_smul,d,pow_one,map_one,mul_one]

lemma trace_scalar (m : ℤ) (n : ℕ) :
    LinearMap.trace k V ((m • 1) * F ^ n) = (m : k) * q ^ n := by
  rw [show F = q • 1 from LinearMap.ext h, smul_pow, one_pow,
    ← Int.cast_smul_eq_zsmul k, smul_mul_assoc, one_mul, smul_smul,
    map_smul, LinearMap.trace_one, d, Nat.cast_one, smul_eq_mul, mul_one]

end

variable {K : Type} [Field K] [NumberField K] [Places K]
  (v : FPlace K) (p : Nat.Primes) (hp : p ≠ v.p)

include hp

lemma unram : v.inertia ≤ ((Gm K).ρT p).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext fun x => by rw [Gm.ρT_cyc, cyc_inertia v hp.symm hg,
    Units.val_one, one_smul, Module.End.one_apply]

lemma dim :
    Module.finrank ℚ_[p] (inertiaSpace ((Gm K).ρV p) v.inertia) = 1 := by
  have e : inertiaSpace ((Gm K).ρV p) v.inertia = ⊤ := by
    refine top_unique (fun x _ => (mem_inertiaSpace ..).mpr ?_)
    intro g hg
    rw [Gm.ρV_cyc, cyc_inertia v hp.symm hg, Units.val_one, map_one, one_smul]
  rw [e, finrank_top, Gm.finrank_Vp]

lemma scalar (x) :
    frobOp true ((Gm K).ρV p) v x = (v.q : ℚ_[p])⁻¹ • x := by
  apply Subtype.ext
  rw [frobOp_apply, v.frob_true, Gm.ρV_cyc, map_inv]
  suffices algebraMap ℤ_[p] ℚ_[p] (cyc K p v.arithFrob)⁻¹.val = (v.q : ℚ_[p])⁻¹ by
    rw [this]; rfl
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_natCast (algebraMap ℤ_[p] ℚ_[p]), ← cyc_arithFrob v hp.symm,
    ← map_mul, Units.inv_mul, map_one]

lemma trace (m : ℤ) (n : ℕ) :
    (Gm K).traceVpI p v n (1 ⊗ₜ (m • (1 : End (Gm K)))) =
      (m : ℚ_[p]) * ((v.q : ℚ_[p])⁻¹)^n := by
  rw [traceVpI_apply, TensorProduct.tmul_smul, map_zsmul,
    ← Algebra.TensorProduct.one_def, map_one]
  exact trace_scalar (dim v p hp) (scalar v p hp) m n

omit hp

lemma factor : (Gm K).HasEuler v (-1) (X - C ((v.q : ℚ)⁻¹)) where
  frob ℓ hℓ := by
    rw [frobPoly_eq, charpoly_scalar (dim v ℓ hℓ) (scalar v ℓ hℓ)]
    simp
  weight hz := by
    rw [map_sub, aeval_X, aeval_C, map_inv₀, map_natCast, sub_eq_zero] at hz
    rw [hz, norm_inv, Complex.norm_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr v.q_pos.ne'), Real.rpow_neg_one]
    exact ⟨.inr rfl, isIntegral_one, le_rfl⟩
  mixed n f := by
    obtain ⟨m,rfl⟩ := Gm.end_surjective f
    exact ⟨m * ((v.q : ℚ)⁻¹)^n, fun ℓ hℓ => by
      rw [map_mul,map_intCast,map_pow,map_inv₀,map_natCast]
      exact trace v ℓ hℓ m n⟩

lemma compatible : (Gm K).EulerCompatible (-1) :=
  compatible_of_local _ (fun w => ⟨_,factor w⟩) ⟨1,fun w =>
    (euler_deg_bound _ w).trans Gm.finrank_Vp.le⟩

lemma euler : (Gm K).euler v = X - C ((v.q : ℂ)⁻¹) := by
  simpa using (factor v).euler

end BSD.Common.GS.GmEulerImpl

end OAI.NumberTheory.BirchSwinnertonDyer
