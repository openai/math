module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.GoodHeat.Heat
public import OAI.NumberTheory.Langlands.StepAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.FppfClosed

/-!
# Soundness over one measured patch, for Paper 2 (`fc:fm:global`)

Interface to measured readings: maps on physical Hilbert spaces and on harmonic
sections which agree on raw expressions, reflecting physical norm inequalities.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Forms Sites Filter Topology
open scoped TensorProduct

variable {k : Type} [Field k] {A : CommAlgCat.{0} k}

/-- Continuity of trusted masks, tested by numerator size after clearing. -/
def Forms.Deco.Sees (d : Deco A) (σ : A → ℝ) : Prop :=
  ∀ (x : A) (m : Mask (away A x)), d.trust (toAway A x) m →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
      ∃ (a : A) (n : ℕ), m s * toAway A x (x^n) = toAway A x a ∧ σ a ≤ ε

lemma Forms.Deco.Sees.mono {d : Deco A} {σ τ : A → ℝ} (h : d.Sees σ)
    {C : ℝ} (hC : 0 < C) (hστ : ∀ a, τ a ≤ C * σ a) : d.Sees τ := by
  intro x m hm ε hε
  obtain ⟨δ, hd, he⟩ := h x m hm (ε/C) (by positivity)
  refine ⟨δ, hd, fun s hs => ?_⟩
  obtain ⟨a,n,eqn,le⟩ := he s hs
  exact ⟨a,n,eqn, (hστ a).trans ((le_div_iff₀' hC).mp le)⟩

namespace Measured

variable [Points k] {R : CommAlgCat.{0} k}

/-- Compatibility of a linear read with measured symbols, coefficients and convergence. -/
structure Reads {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {d : Deco A} (f : A ⟶ R)
    (act : Complexes R →⋆ₐ[ℂ] K →L[ℂ] K) (put : Phi R → K)
    (read : d.O →ₗ[ℂ] K) : Prop where
  symbol (x : Symbol d) :
    Tendsto (fun n => put (Phi.map f (x n))) atTop
      (𝓝 (read (Expr.realize (1 ⊗ₜ[ℚ] x))))
  coeff (a : Complexes A) (x) :
    read (d.act a x) = act (a.comp (spaceMap f.op)) (read x)
  small {x} : d.Small x → Tendsto (fun n => read (x n)) atTop (𝓝 0)


namespace Reads

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {d : Deco A} {f : A ⟶ R}
    {act : Complexes R →⋆ₐ[ℂ] K →L[ℂ] K} {put : Phi R → K}
    {read : d.O →ₗ[ℂ] K}

lemma comp [HaveOmega k] (h : Reads f act put read) {B : CommAlgCat.{0} k}
    {e : Deco B} {g : B ⟶ A} (hg : e.Hom d g) :
    Reads (g ≫ f) act put (read.comp hg.omap) where
  symbol x := by
    rw [LinearMap.comp_apply, hg.omap_realize, Expr.map_tmul, map_one]
    simp_rw [Phi.map_comp]
    exact h.symbol _
  coeff a x := by
    rw [LinearMap.comp_apply, hg.omap_act, h.coeff]
    rfl
  small hx := h.small (hx.map hg)

end Reads

variable [RatPSD.StepAction] {G : Type}

/-- A measured reading of sections at the root of a grove. -/
structure Audience (d : Deco A) (f : A ⟶ R) (S : Grove R G)
    (q : G → RatPSD (Phi R)) [∀ g, (q g).TurnInvariant] (rt : G) where
  K : Type
  [norm : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  act : Complexes R →⋆ₐ[ℂ] K →L[ℂ] K
  hear : (q rt).H →L[ℂ] K
  contract (x) : ‖hear x‖ ≤ ‖x‖
  hear_act (h : (q rt).IsLCQ) (c x) : hear (h.action c x) = act c.val (hear x)
  descend {g} : S.Reach rt g → ((q rt).H →L[ℂ] (q g).H)
  descend_of {g} (r : S.Reach rt g) (p) : descend r ((q rt).of p) = (q g).of p
  reflect {ι : Type} (s : Finset ι) (x : ι → (q rt).H) (w : ι → ℝ) (c : ℝ) :
    (∀ g (r : S.Reach rt g), c ≤ ∑ i ∈ s, w i * ‖descend r (x i)‖ ^ 2) →
    c ≤ ∑ i ∈ s, w i * ‖hear (x i)‖ ^ 2
  read : d.O →ₗ[ℂ] K
  reads : Reads f act (fun p => hear ((q rt).of p)) read
  readL (x : A) : IsUnit (f x) → ((d.push (toAway A x)).O →ₗ[ℂ] K)
  readsL (x h) (f' : away A x ⟶ R) : toAway A x ≫ f' = f →
    Reads f' act (fun p => hear ((q rt).of p)) (readL x h)
  res (x h y) : readL x h (d.ores x y) = read y

attribute [instance] Audience.norm Audience.inner Audience.complete

variable (k) in
/-- Measured interface for pinching. -/
class HaveAudience : Prop where
  exists_audience {A R : CommAlgCat.{0} k} {G : Type}
      (d : Deco A) (f : A ⟶ R) (S : Grove R G) (a : G → Trop.Price k R)
      (q : G → RatPSD (Phi R)) [∀ g, (q g).TurnInvariant] (rt : G) :
    FppfClosed A → (∀ x ∈ d.denom, IsUnit (f x)) → d.Sees (fun x => S.size rt (f x)) →
    Trop.ManyUnits k R → GoodHeat S a → (∀ g, q g = (a g).q) →
    Nonempty (Audience d f S q rt)

end Measured
end OAI.NumberTheory.Langlands.FundamentalCurve
