module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Good.DRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Hodge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog

/-!
# Crystalline compatibility from the special-fiber action

Combine:

* AV good reduction ⇒ crystalline, and choice of action of End(special)
  on crystalline periods, from the crystalline calculation;
* determinant comparison (including p-parts!) and purity of the
  annihilating polynomial, from the finite-field calculation;
* Euler compatibility via specialization.

For 𝔾ₘ this is elementary given the properties of Fontaine's t.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial
open scoped TensorProduct

namespace BSD.Common.CrisImpl

open GS Hodge

section AV

open AV AVEulerImpl

variable (A : AV ℚ) (p : Nat.Primes)

private lemma av_trace {K : Type} [Field K] [NumberField K] [Places K]
    (B : AV K) (v : FPlace K) [(B.locAV v).special.IsAV]
    (d : AVWeil (B.locAV v).special) (f : End B.toGS) (n : ℕ) :
    B.mixedTrace v n (1 ⊗ₜ f) =
      algebraMap ℚ ℂ (-(d.mixedPoly ((B.locAV v).specialEndo
        (f.bc (algebraMap K v.Completion))) n).nextCoeff) := by
  let ℓ := auxPrime v
  let := padicComplex ℓ
  have := neZero_aux v ℓ (auxPrime_ne v)
  change B.traceVpCI ℓ v n (1 ⊗ₜ f) = _
  rw [traceVpCI_base, (transfer B v ℓ ((B.locAV v).specialRealization ℓ)).2 n f,
    d.trace_mixed (d.isRealization_Vp ℓ) (ffGeo_mul_arith ..)]
  simp

private lemma av_data (h : A.GoodAt (ratPlace p)) :
    IsCris (base p) (A.localVpRep p) ∧
    ∃ ρ : End (A.locAV (ratPlace p)).special →+*
        Module.End ℚ_[p] (Cris (base p) (A.localVpRep p)),
      IsRealization ρ ∧
      A.phi p * ρ (A.locAV (ratPlace p)).special.arith = 1 ∧
      ∀ f : End A.toGS,
        ρ ((A.locAV (ratPlace p)).specialEndo
          (f.bc (algebraMap ℚ (ratPlace p).Completion))) = A.mapCris p f := by
  let B : AV ℚ_[p] := A.locAV (ratPlace p)
  have good : B.Good := h
  have cr : IsCris (base p) (A.localVpRep p) := good.isCris (base p)
  obtain ⟨ρ,frob,map,det⟩ := good.exists_special_action
  refine ⟨cr,ρ,⟨?_,det⟩,frob,fun f => LinearMap.ext (map _)⟩
  rw [dim_special]
  exact cr.finrank_eq.trans (B.finrank_Vp p)

lemma av (h : A.GoodAt (ratPlace p)) : A.CrisCompatible p := by
  have := h.isAV
  obtain ⟨d⟩ := (A.locAV (ratPlace p)).special.nonempty_avWeil
  obtain ⟨cr,ρ,realize,frob,map⟩ := av_data A p h
  have : Module.Finite ℚ_[p] (A.localVpRep p) := cr.finite
  exact {
    isCris := cr
    euler := by
      intros
      rw [(good_factor A _ d).euler, d.charpoly realize frob, Polynomial.map_map]
      exact congrArg (fun σ => Polynomial.map σ _) (Subsingleton.elim _ _)
    mixed := by
      intro _ n f
      rw [av_trace A _ d, ← map, d.trace_mixed realize frob]
      simp
    semisimple := ⟨_, d.sep_annGeo, d.aeval_annGeo frob⟩
  }

end AV

variable (p : Nat.Primes)

open Hodge.BDR in
lemma cyc_phi (V : CRep ℚ_[p] (Gp p))
    (h : ∀ g, V.ρ g = algebraMap ℤ_[p] ℚ_[p] (cyc ℚ_[p] p g).val • 1)
    (x : Cris (base p) V) :
    Cris.phi (base p) V x = (p.val : ℚ_[p])⁻¹ • x := by
  apply D.ext
  apply Periods.ext
  intro l
  change BDR.phi (x.val l) = (p.val : ℚ_[p])⁻¹ • x.val l
  have inv (g : Gp p) : g • (t p * x.val l) = t p * x.val l := by
    have e := DFunLike.congr_fun (x.property.1 g) l
    rw [Periods.gal_def, h, Periods.map_smul_left] at e
    change g • (algebraMap _ ℚ_[p] (cyc ℚ_[p] p g).val • x.val l) = x.val l at e
    rw [← smul_comm, algebraMap_smul] at e
    rw [smul_mul', smul_t, smul_mul_assoc, ← mul_smul_comm, e]
  obtain ⟨a,ha⟩ := BDR.invariant _ inv
  have eq := phi_padic (p := p) a
  rw [ha, phi_mul (t_mem_st p) (cris_le_st p (x.property.2 _)), phi_t] at eq
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr p.prop.ne_zero) (t_ne_zero p))
  rw [eq, Algebra.smul_def, map_inv₀,map_natCast,
    mul_comm (p.val : BDR p), mul_assoc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero)]

lemma mapCris_smul (G : GS ℚ) [G.IsSmooth] [G.FiniteType] (m : ℤ) :
    G.mapCris p (m • 𝟙 G) = m • 1 := by
  ext x l
  let B := G.bc (algebraMap ℚ ℚ_[p])
  change x.val (l.comp ((m • 𝟙 B).onVp p)) = m • x.val l
  rw [onVp_zsmul,onVp_id]
  have e : l.comp (m • LinearMap.id) = m • l := by ext; simp
  rw [e,map_zsmul]

private lemma gm_cyc (g : Gp p) :
    ((Gm ℚ).localVpRep p).ρ g =
      algebraMap ℤ_[p] ℚ_[p] (cyc ℚ_[p] p g).val • 1 :=
  LinearMap.ext (Gm.ρV_cyc g)

lemma gm_isCris : IsCris (base p) ((Gm ℚ).localVpRep p) :=
  (tate_isCris_weights (gm_cyc p)).1

private lemma gm_trace (m : ℤ) (n : ℕ) :
    (Gm ℚ).mixedTrace (ratPlace p) n (1 ⊗ₜ (m • (1 : End (Gm ℚ)))) =
      (m : ℂ) * ((p.val : ℂ)⁻¹)^n := by
  let v := ratPlace p
  let := padicComplex (auxPrime v)
  change (Gm ℚ).traceVpCI (auxPrime v) _ _ _ = _
  rw [traceVpCI_base,GmEulerImpl.trace v _ (auxPrime_ne v),map_mul,map_intCast,map_pow,
    map_inv₀,map_natCast]
  rfl

lemma gm : (Gm ℚ).CrisCompatible p := by
  have scalar (x) : (Gm ℚ).phi p x = (p.val : ℚ_[p])⁻¹ • x :=
    cyc_phi p _ (gm_cyc p) x
  have dim : Module.finrank ℚ_[p] (Cris (base p) ((Gm ℚ).localVpRep p)) = 1 :=
    (gm_isCris p).finrank_eq.trans (Gm.finrank_Vp (p := p) (K := ℚ_[p]))
  exact {
    isCris := gm_isCris p
    euler := by
      intros
      rw [GmEulerImpl.euler,GmEulerImpl.charpoly_scalar dim scalar,
        Polynomial.map_sub,map_X,map_C,map_inv₀ (algebraMap ℚ_[p] ℂ),map_natCast]
      rfl
    mixed := by
      intro _ n f
      obtain ⟨m,rfl⟩ := Gm.end_surjective f
      refine (gm_trace p m n).trans ?_
      rw [mapCris_smul,GmEulerImpl.trace_scalar dim scalar,
        map_mul,map_intCast,map_pow,map_inv₀,map_natCast]
    semisimple := by
      refine ⟨X - C ((p.val : ℚ)⁻¹), separable_X_sub_C, ?_⟩
      rw [Polynomial.map_sub,map_X,map_C,map_inv₀,map_natCast,map_sub,
        aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,sub_eq_zero]
      exact LinearMap.ext scalar
  }

end BSD.Common.CrisImpl

end OAI.NumberTheory.BirchSwinnertonDyer
