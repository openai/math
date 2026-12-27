module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Assemble

/-! # Continuation for prime squares -/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD BSD.Common Abelian Sonar Filter Pole

variable {K : Type} [Field K] [NumberField K]

public theorem squares_zeta [Places K] (A : Points K) (h : A.IsAV)
    (c : FinitePrime K → ℂ) (hc : ∀ᶠ v in cofinite, c v = tones A.euler v 2) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | -1/2 < z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => c v / (q v : ℂ) ^ (2 + z)) (g z - A.tau * logZeta K (1+z)) := by
  let X := h.av
  obtain ⟨n,n',_,_,sym,alt,e⟩ := sq_poles X
  let a v := (sqFactors X .alt v).sum
  have t : ∀ᶠ v in cofinite, c v.toPrime + a v = (sqFactors X .sym v).sum := by
    have hi : Function.Injective (FPlace.toPrime (K := K)) := FPlace.equivPrime.injective
    filter_upwards [ev_sq X, hi.tendsto_cofinite.eventually hc] with v h1 h2
    exact eq_sub_iff_add_eq.mp (h2.trans h1.symm)
  obtain ⟨f,hf,r⟩ := sym.hasPole.first sym.valid t
  obtain ⟨g,hg,s⟩ := alt.hasPole.first (c := a) alt.valid (.of_forall fun _ => rfl)
  refine ⟨fun z => f z - g z,hf.sub hg,fun z hz => ?_⟩
  apply (FPlace.equivPrime (K := K)).hasSum_iff.mp
  have m := (r z hz).sub (s z hz)
  rw [show (fun v => c v / (q v : ℂ) ^ (2+z)) ∘ FPlace.equivPrime =
      (fun v : FPlace K => (c v.toPrime + a v) * (v.q : ℂ) ^ (-(2+z)) -
        a v * (v.q : ℂ) ^ (-(2+z))) from by
    funext v
    change c v.toPrime / (q v.toPrime : ℂ) ^ (2 + z) = _
    rw [Complex.cpow_neg, div_eq_mul_inv, add_mul,add_sub_cancel_right,
      show q v.toPrime = v.q from v.q_eq.symm]]
  dsimp only
  rw [show A.tau = _ from e]
  push_cast
  rw [sub_mul,sub_sub_eq_add_sub, sub_add_eq_add_sub, sub_sub]
  exact m

public theorem squares_log (A : Points K) (h : A.IsAV) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | -1/2 < z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => tones A.euler v 2 / (q v : ℂ)^(2 + z))
          (H z + A.tau * Complex.log z) := by
  let := choices K
  obtain ⟨f,hf,r⟩ := squares_zeta A h _ (.of_forall fun _ => rfl)
  obtain ⟨g,hg,s⟩ := logZeta_correction K
  refine ⟨fun z => f z - A.tau * g z,hf.sub (analyticOnNhd_const.mul hg),fun z hz => ?_⟩
  specialize r z hz
  rwa [s z hz,mul_sub,sub_sub_eq_add_sub,← sub_add_eq_add_sub] at r

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
