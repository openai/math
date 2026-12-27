module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import Mathlib.RepresentationTheory.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.NumberTheory.LSeries.Injectivity


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped TensorProduct RepNotation

namespace BSD.Common
namespace Euler

/-- Index logarithmic derivative terms by integers. -/
private def index (i : Nat.Primes × ℕ) : ℕ := i.1.val ^ (i.2 + 1)

private lemma index_inj : Function.Injective index := by
  intro i j h
  obtain ⟨a,b⟩ := i.1.prop.pow_inj j.1.prop h
  exact Prod.ext (Subtype.ext a) b

private lemma index_ne (i : Nat.Primes × ℕ) : index i ≠ 0 :=
  pow_ne_zero _ i.1.prop.ne_zero

private def von (E : Euler Nat.Primes) : ℕ → ℂ :=
  Function.extend index (fun i => E.tr i.1 (i.2 + 1) * Real.log i.1.val) 0

private lemma von_index (E : Euler Nat.Primes) (i : Nat.Primes × ℕ) :
    von E (index i) = E.tr i.1 (i.2 + 1) * Real.log i.1.val :=
  index_inj.extend_apply _ _ _

variable {E E' : Euler Nat.Primes}

private lemma von_sum (h : E.Good (-1/2)) (z : ℂ) (hz : 1/2 < z.re) :
    HasSum (LSeries.term (von E) z) (-logDeriv E.L z) := by
  have hz' : -(1:ℝ) / 2 + 1 < z.re := by linarith
  rw [h.logDeriv_L hz', ← index_inj.hasSum_iff]
  · refine (h.hasSum_negDerivTerm hz').congr_fun fun i => ?_
    rw [Function.comp_apply, LSeries.term_def, _root_.ite_eq_right (index_ne _), von_index,
      div_eq_mul_inv, ← Complex.cpow_neg, negDerivTerm, q_natPrime, index]
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, mul_right_comm]
  · intro n hn
    rw [LSeries.term_def, von, Function.extend_apply' _ _ _ hn]
    simp

private lemma von_conv (h : E.Good (-1/2)) :
    LSeries.abscissaOfAbsConv (von E) < ⊤ :=
  (LSeriesSummable.abscissaOfAbsConv_le
    (von_sum h 1 (by norm_num)).summable).trans_lt (EReal.coe_lt_top _)

/-- Uniqueness, for Euler products indexed by rational primes. -/
theorem tr_eq_of_L_eq (h : E.Good (-1/2)) (h' : E'.Good (-1/2))
    (he : ∀ z : ℂ, 1/2 < z.re → E.L z = E'.L z) (p : Nat.Primes) (j : ℕ) :
    E.tr p (j+1) = E'.tr p (j+1) := by
  suffices hv : von E (index (p,j)) = von E' (index (p,j)) by
    rw [von_index, von_index] at hv
    exact (mul_left_inj' (Complex.ofReal_ne_zero.mpr (log_q_pos p).ne')).mp hv
  apply LSeries.eq_of_LSeries_eventually_eq (von_conv h) (von_conv h') _ (index_ne _)
  filter_upwards [eventually_gt_atTop (1/2)] with x hx
  rw [LSeries, LSeries, (von_sum h x hx).tsum_eq, (von_sum h' x hx).tsum_eq]
  have hx' : 1/2 < (x:ℂ).re := hx
  have he' : EventuallyEq (nhds (x:ℂ)) E.L E'.L :=
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hx')).mono he
  rw [logDeriv, logDeriv, Pi.div_apply, Pi.div_apply, he _ hx', he'.deriv_eq]

end Euler

section
variable {k G V W : Type*} [NontriviallyNormedField k] [CompleteSpace k] [Algebra k ℂ]
  [Monoid G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul k V]
  [AddCommGroup W] [Module ℂ W]

/-- Continuity after testing with an arbitrary linear functional over `k`.
No topology on ℂ needed. -/
private theorem continuous_test
    (ρ : Representation k G V) (σ : Representation ℂ G W)
    (cont : ∀ x, Continuous (fun g => ρ g x))
    (f : σ →ᵣ ρ.baseChange ℂ) (hf : Function.Injective f)
    (test : ℂ →ₗ[k] k) :
    Continuous (fun g => test (σ.character g)) := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  let cut : Module.End ℂ (ℂ ⊗[k] V) →ₗ[ℂ] Module.End ℂ W :=
    { toFun := fun u => r ∘ₗ u ∘ₗ f.toLinearMap
      map_add' := by intros; simp only [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := by intros; simp [LinearMap.smul_comp, LinearMap.comp_smul] }
  have cut_eq (g : G) : cut ((ρ.baseChange ℂ) g) = σ g := by
    change r ∘ₗ _ ∘ₗ f.toLinearMap = _
    rw [← f.isIntertwining', ← LinearMap.comp_assoc, hr]
    rfl
  let tr := (LinearMap.trace ℂ W ∘ₗ cut).restrictScalars k ∘ₗ LinearMap.baseChangeHom k ℂ V V
  have tr_eq (g : G) : tr (ρ g) = σ.character g :=
    congrArg (LinearMap.trace ℂ W) (cut_eq g)

  let b := Module.finBasis k V
  let T := test ∘ₗ tr ∘ₗ (b.constr k).toLinearMap
  have cv : Continuous (fun g i => ρ g (b i)) := continuous_pi (fun _ => cont _)
  apply (T.continuous_of_finiteDimensional.comp cv).congr
  intro g
  have hb : b.constr k (fun i => ρ g (b i)) = ρ g := b.ext fun i => b.constr_basis ..
  change test (tr (b.constr k _)) = test _
  rw [hb, tr_eq]

end

namespace AV

variable {W W' : Type*} [AddCommGroup W] [AddCommGroup W'] [Module ℂ W] [Module ℂ W']

open scoped BSD.ModuleTop in
private theorem continuous_test_vpc (A : AV ℚ) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    (σ : Representation ℂ (GalAbs ℚ) W)
    (f : σ →ᵣ A.ρVC p) (hf : Function.Injective f) (test : ℂ →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun g => test (σ.character g)) := by
  refine continuous_test (A.ρV p) σ ?_ f hf test
  intro x
  change Continuous (fun g => (A.VpRep p).ρ g x)
  exact CRep.continuous_ρ continuous_id' continuous_const

/-- The primes `q` satisfying `U` suffice for density, even ignoring finite sets. -/
@[expose] def Sufficient (U : Nat.Primes → Prop) : Prop :=
  ∀ P : GalAbs ℚ → Prop, IsClosed {g | P g} →
    (∀ᶠ q in cofinite, U q → ∀ g, P (g * (ratPlace q).arithFrob * g⁻¹)) → ∀ x, P x

lemma sufficient_all : Sufficient (fun _ => True) :=
  fun _ hc h => Modular.of_frob hc (h.mono fun _ hq => hq True.intro)

/-- Euler datum agreeing at almost all primes. -/
structure Follows (A : AV ℚ) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    (σ : Representation ℂ (GalAbs ℚ) W) (E : Euler (FPlace ℚ)) : Prop where
  embed : ∃ f : σ →ᵣ A.ρVC p, Function.Injective f
  euler : ∀ᶠ v in cofinite, E v = frobPoly true σ v

lemma follows (A : AV ℚ) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    Follows A p (A.ρVC p) A.euler where
  embed := ⟨.id _, fun _ _ h => h⟩
  euler := by
    change ∀ᶠ q : Nat.Primes in cofinite, A.euler (ratPlace q) = _
    filter_upwards [eventually_cofinite_ne p] with q h
    exact A.eulerCompatible.eq_frobPoly _ _ h.symm

variable {A B : AV ℚ} {p : Nat.Primes} [Algebra ℚ_[p] ℂ]
  {σ : Representation ℂ (GalAbs ℚ) W} {τ : Representation ℂ (GalAbs ℚ) W'}
  {E E' : Euler (FPlace ℚ)}

private lemma Follows.tr (h : Follows A p σ E) :
    ∀ᶠ q in cofinite, ∀ g, σ.character ((g * (ratPlace q).arithFrob * g⁻¹)⁻¹) =
      E.tr (ratPlace q) 1 := by
  obtain ⟨f, hf⟩ := h.embed
  have : FiniteDimensional ℂ W := Module.Finite.of_injective f.toLinearMap hf
  have eq : ∀ᶠ q in cofinite, E (ratPlace q) = frobPoly true σ (ratPlace q) := h.euler
  have good : ∀ᶠ q in cofinite, A.GoodAt (ratPlace q) := A.eventually_goodAt
  filter_upwards [eq, good, eventually_cofinite_ne p] with q e hg hp g
  have unr : (ratPlace q).inertia ≤ σ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    ext y
    apply hf
    rw [f.comm, MonoidHom.mem_ker.mp (A.unram_ρVC _ hg p hp.symm hx)]
    rfl
  rw [frobPoly_unramified _ _ _ unr, FPlace.frob_true] at e
  rw [Euler.tr_eq_trace e, pow_one, mul_inv_rev, mul_inv_rev, inv_inv,
    Representation.char_mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  rfl

lemma Follows.character_eq (h : Follows A p σ E) (h' : Follows B p τ E')
    {U : Nat.Primes → Prop} (hU : Sufficient U)
    (he : ∀ᶠ q in cofinite, U q → E.tr (ratPlace q) 1 = E'.tr (ratPlace q) 1) :
    σ.character = τ.character := by
  obtain ⟨f, hf⟩ := h.embed
  obtain ⟨f', hf'⟩ := h'.embed
  let b := Module.Free.chooseBasis ℚ_[p] ℂ
  funext x
  apply b.repr.injective
  ext i
  let t := b.coord i
  change t (σ.character x) = t (τ.character x)
  rw [← inv_inv x]
  apply hU (fun g => t (σ.character g⁻¹) = t (τ.character g⁻¹))
  · exact isClosed_eq ((continuous_test_vpc A p σ f hf t).comp continuous_inv)
      ((continuous_test_vpc B p τ f' hf' t).comp continuous_inv)
  · filter_upwards [h.tr, h'.tr, he] with q cq cq' e hq g
    rw [cq, cq', e hq]

theorem isogenous_of_eventually_tr_eq
    (he : ∀ᶠ v in cofinite, A.euler.tr v 1 = B.euler.tr v 1) : A.Isogenous B := by
  obtain ⟨ℓ, h⟩ := (A.large_rigidity_character B).exists
  let := padicComplex ℓ
  apply h
  exact (A.follows ℓ).character_eq (B.follows ℓ) sufficient_all (by simpa using! he)

theorem isogenous_iff_L (A B : AV ℚ) :
    A.Isogenous B ↔ ∀ s : ℂ, 3/2 < s.re → A.L s = B.L s := by
  refine ⟨fun h s _ => ?_, fun h => ?_⟩
  · rw [L, L, h.euler_eq]
  · have he (z : ℂ) (hz : 1/2 < z.re) : A.euler.L z = B.euler.L z := by
      simpa [L] using h (z+1) (by simp; linarith)
    apply isogenous_of_eventually_tr_eq
    exact Eventually.of_forall fun v => Euler.tr_eq_of_L_eq A.eulerCompatible.good
      B.eulerCompatible.good he v 0

end AV
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
