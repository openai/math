module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorArtin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Impl.Impl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Truncated leading terms

Real structure as needed for K₁.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
noncomputable section

open BSD BSD.Common Abelian
open scoped ComplexOrder ComplexConjugate

/-! ## Analytic facts -/

section
variable {ι : Type*} [Euler.Base ι] {D E : Euler ι}

lemma conjugate_lead (hd : D.Good (-1/2))
    (h : ∀ v, (D v).map (starRingEnd ℂ) = E v)
    {n c} (hc : HasLead D.L n c) : HasLead E.L n (conj c) := by
  obtain ⟨u,hu,he,rfl⟩ := hc
  refine ⟨conj ∘ u ∘ conj, ?_, ?_, by simp⟩
  · intro z hz
    obtain ⟨ha,hne⟩ := hu (conj z) (by simpa)
    refine ⟨DifferentiableOn.analyticAt (s := {x | AnalyticAt ℂ u (conj x)})
      (fun _ hy => (differentiableAt_conj_conj_iff.mpr
        (AnalyticAt.differentiableAt hy)).differentiableWithinAt)
      (Complex.continuous_conj.continuousAt.eventually ha.eventually_analyticAt), by simpa⟩
  · intro z hz
    suffices E.L z = conj (D.L (conj z)) by
      rw [this, he _ (by simpa using hz)]
      simp
    have has := hd.hasProd_L (z := conj z) (by simp; linarith)
    apply HasProd.tprod_eq
    refine (has.map _ Complex.continuous_conj).congr_fun (fun v => ?_)
    have hr : (D v).reverse.map conj = (E v).reverse := by
      ext
      rw [← h, Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
        Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, Polynomial.coeff_map]
    simp only [Function.comp_apply, Euler.D, map_inv₀]
    rw [← Polynomial.eval_map_apply, Euler.conj_q_cpow, map_neg, starRingEnd_self_apply, hr]

public lemma lead_without (hd : D.Good (-1/2)) {n c} (hc : HasLead D.L n c)
    (S : Finset ι) :
    HasLead (D.without S).L n (D.DS S 0 * c) := by
  have h : HasLead (D.DS S) 0 (D.DS S 0) :=
    ⟨D.DS S, fun z hz => ⟨D.analyticAt_DS _ _, hd.DS_ne_zero
      (by rcases hz with h|rfl; linarith; norm_num) S⟩, by simp, rfl⟩
  simpa using (h.mul hc).congr fun z hz => (hd.L_without (by linarith) S).symm

end

variable {K : Type} [Field K] [NumberField K] [Places K]

/-! ## Twists -/

section
variable {F T V : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A : AV K) (S : Finset (FinitePrime K))
  (τ : Representation ℂ Gal(F/K) T) (σ : Representation ℂ Gal(F/K) V)

local notation "S'" => S.map FPlace.equivPrime.symm.toEmbedding

def W := (A.twistEuler 1 (τ.pull (GalAbs.quotient IsAlgClosed.lift).toMonoidHom)).without S'

lemma trunc_eq {D} (h : IsArtin A.spec 1 τ D) :
    truncated D S = ofCovariant (W A S τ) := by
  rw [(isArtin_iff A 1 τ IsAlgClosed.lift .one _).mp h, truncated_eq, map_one]; rfl

lemma W_good : (W A S τ).Good (-1/2) :=
  (A.twistEuler_good .one (openKer_pull_quotient τ _)).without _

lemma W_lead : ∃ c, HasLead (W A S τ).L (multiplicity A.spec 1 τ) c := by
  obtain ⟨c,hc⟩ := (BSD.P8.artin A 1 .one τ IsAlgClosed.lift).1
  rw [multiplicity_eq, map_one]
  exact ⟨_, lead_without (A.twistEuler_good .one (openKer_pull_quotient τ _)) hc S'⟩

lemma W_map (f : ℂ →+* ℂ) (h : ∀ g, f (τ.character g) = σ.character g) (v) :
    (W A S τ v).map f = W A S σ v := by
  classical
  unfold W
  rw [Euler.without_apply, Euler.without_apply]
  split
  · simp
  · exact AV.Impl.twistEuler_one_map A τ σ _ f h _

end

public theorem realStructure : RealStructure := by
  intro K F _ _ _ _ _ _ X S hX T _ _ _ τ D hD
  let := Places.canonical K
  let A := hX.av
  have hg := W_good A S τ
  rw [trunc_eq A S τ hD]
  refine ⟨converges_ofCovariant _ hg, leading_unique _ _ (W_lead A S τ), fun c hc => ?_⟩
  have hc' := (leading_iff ..).mp hc
  refine ⟨hc'.ne_zero, ?_, ?_⟩
  · intro h
    exact hc'.pos fun x hx => hg.L_pos (W_map A S τ τ _ h) (by linarith)
  · intro V _ _ _ σ E hE
    obtain ⟨d,hd⟩ := W_lead A S σ
    rw [trunc_eq A S σ hE, leading_iff, leading_iff]
    constructor
    · intro h
      have eq : W A S τ = W A S σ := by
        funext v
        simpa using W_map A S τ σ (RingHom.id ℂ) (congrFun h) v
      rw [eq] at hc'
      exact (hd.unique hc').2 ▸ hd
    · intro h
      exact (hd.unique (conjugate_lead hg (W_map A S τ σ _ h) hc')).2 ▸ hd

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
