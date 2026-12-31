module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge.Commute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CaliperScale
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceCalibrated

/-! Joint recovery of the metric. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift Product

variable {k : Type} [Field k] [Points k] [HaveOmega k] {C D E : Display k}
  [IsSite C] [IsSite D] [IsSite E]
  {G G' : Ground} [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul G'.Z G'.Pt]
  {S : Deck D G.Z} {S' : Deck E G'.Z}
  {U : Setup D (Div G)} {V : Setup E (Div G')} {W : Setup C (Div G')}
  {L : DisplayMap D C} {R : DisplayMap E C} {φ : Div G ≃ₗ[ℝ] Div G'}
  {H : Harmonic G.K} {J : Harmonic G'.K}
  {u : U.Leaf H} {v : V.Leaf J}
  {deg : Div G →ₗ[ℝ] ℝ} {deg' : Div G' →ₗ[ℝ] ℝ}


/-- The canonical pairing of forms intertwines movements and scales degree and metric. -/
theorem Joint.metric
    (h : Joint L R U V W φ) (b : Solo G S u deg) (c : Solo G' S' v deg')
    (g : G.Z → G'.Z)
    (moves : ∀ z, Moves L R (S.move z) (S'.move (g z))) :
    ∃ r : ℝ, 0 < r ∧ (∀ p, deg' (φ p) = r * deg p) ∧
      ∃ e : H ≃ₗ[ℂ] J, (∀ x, v.forms (e x) = h.cross (u.forms x)) ∧
        (∀ z x, e (H.pull z x) = J.pull (g z) (e x)) ∧
        ∀ x y, inner ℂ (e x) (e y) = r * inner ℂ x y := by
  have := b.good
  have := c.good
  let U₀ := LinearEquiv.ofBijective u.forms b.unary.bijective
  let V₀ := LinearEquiv.ofBijective v.forms c.unary.bijective
  let e := U₀.trans (h.cross.trans V₀.symm)
  have comm (x) : v.forms (e x) = h.cross (u.forms x) := V₀.apply_symm_apply _
  have surj (r) : ∃ p, deg p = r := by
    obtain ⟨p,f,-⟩ := b.unit
    exact ⟨r • p, by rw [map_smul, f, smul_eq_mul, mul_one]⟩
  have imp x p (hp : ‖x‖ ^ 2 = deg p) : ‖e x‖ ^ 2 = deg' (φ.toLinearMap p) := by
    obtain ⟨_,r⟩ := b.ready
    obtain ⟨_,s⟩ := c.ready
    rw [← b.trace.calibrated r x p, h.square, ← comm] at hp
    exact (c.trace.calibrated s _ _).mp hp
  have : Nontrivial H := by
    obtain ⟨T,-,i,-⟩ := b.voice
    exact Function.Injective.nontrivial (Subtype.val_injective (p := fun x => x ∈ T))
  obtain ⟨r,pos,d,-,i⟩ := Setup.scale_of_degree_imp surj e imp
  refine ⟨r,pos,d,e,comm,fun z x => c.unary.bijective.1 ?_,i⟩
  rw [comm]
  change h.cross (u.forms (((H.pull z).restrictScalars ℝ) x)) =
    v.forms (((J.pull (g z)).restrictScalars ℝ) (e x))
  rw [← (b.moves z).forms x, ← (c.moves (g z)).forms (e x), comm]
  exact h.cross_motion (moves z) _ _ _
