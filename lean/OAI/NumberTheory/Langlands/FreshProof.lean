module

public import OAI.NumberTheory.Langlands.FreshTheorem.Fresh
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.ImaginaryQuadratic

/-!
# Split field with fresh ramification: proof

P8 ascent from imaginary quadratics.
-/

public section

namespace OAI.NumberTheory.Langlands

private lemma no_sqrt (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ‖x‖ ^ 2 ≠ ‖(p : ℚ_[p])‖ := by
  intro h
  have hp := Fact.out (p := p.Prime)
  have hn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← norm_pow] at h
  have hx : x ^ 2 ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ norm_ne_zero_iff.mpr hn)
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hn,
    Padic.valuation_pow, Padic.valuation_p] at h
  have := (zpow_right_strictMono₀ (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)).injective h
  omega

private lemma fresh (v : FinPlace ℚ)
    (normLift : ∀ z ∈ maxUnram v.Comp, ∃ t : v.Comp, ‖t‖ = ‖z‖)
    {F : Type} [Field F] [NumberField F] (x : F) (hx : x ^ 2 = -(v.p.val : F))
    (e : ClosureHom ℚ F) :
    ∃ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∉ e.galMap.toMonoidHom.range := by
  by_contra! h
  let p := v.p.val
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : AlgClosure ℚ)) (n := 2) (by decide)
  have hx' : e.bar y ^ 2 = algebraMap F (AlgClosure F) x ^ 2 := by
    rw [← map_pow, hy, map_neg, map_natCast, ← map_pow, hx, map_neg, map_natCast]
  have hm (σ : AbsGal F) : e.galMap σ y = y := by
    apply e.bar.injective
    rw [e.bar_galMap]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with eq | eq <;> simp [eq]
  have hz : v.loc.bar y ∈ maxUnram v.Comp := by
    rintro ⟨g,hg⟩
    change g (v.loc.bar y) = _
    obtain ⟨σ,r⟩ := h g hg
    change e.galMap σ = _ at r
    rw [← v.loc.bar_galMap, ← r, hm]
  obtain ⟨t, ht⟩ := normLift _ hz
  have hz' : v.loc.bar y ^ 2 =
      -(algebraMap v.Comp (AlgClosure v.Comp) p) := by
    rw [← map_pow, hy, map_neg, map_natCast, map_natCast]
  have : Fact (v.p.val = p) := ⟨rfl⟩
  apply no_sqrt p (v.ratCompEquiv p t)
  rw [FinPlace.norm_ratCompEquiv, ht, ← norm_pow, hz', norm_neg, norm_algebraMap',
    ← FinPlace.norm_ratCompEquiv v p, map_natCast]

set_option backward.isDefEq.respectTransparency.types false in
theorem freshTheorem_of_normLift
    (h : ∀ v : FinPlace ℚ, ∀ z ∈ maxUnram v.Comp, ∃ t : v.Comp, ‖t‖ = ‖z‖) :
    FreshTheorem := by
  constructor
  intro s S hS
  obtain ⟨M,h2,hc,hs,_,r,hr,hv,x,hx⟩ :=
    exists_split_imaginary_quadratic_many s (hS.image (fun v => v.p.val))
      (⊥ : IntermediateField ℚ (AlgClosure ℚ))
  have : NumberField M := { }
  have mq : ImagQuad M := ⟨h2.finrank_eq_two, by infer_instance⟩
  let v := FinPlace.ratEquiv.symm ⟨r,hr⟩
  have vp : v.p.val = r := by simp [v]
  refine ⟨M, inferInstance, inferInstance, mq, (fun p hp => ⟨mq,hs p hp⟩), v,
    (fun hv' => hv ⟨v,hv',vp⟩), ?_⟩
  exact fresh v (h v) x (by rwa [vp])

end OAI.NumberTheory.Langlands
