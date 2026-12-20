module
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Exact Gaussian widths on Euclidean patches

We apply the flat law to the rates induced by the price on the patch.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Ice

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {S K E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two spectral rate APIs have the same point axioms. Transporting
the witnesses leaves the price of each tensor unchanged. -/
private def asRates (q : ExtendedRiemannHypothesis.TensorRate.Rates K S) : Rates K S := by
  refine ⟨q.val, fun s => ?_⟩
  rcases q.property s with h | ⟨⟨f, hf⟩, a, ha, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨f, hf.nonneg, hf.zero, hf.one, hf.res, hf.mul, hf.direct⟩, a, ha, he⟩

private lemma rates_d (p : Ice S K) (a b : S) :
    (asRates p.price.toRates).d a b = p.dist a b := by
  classical
  rw [Rates.d, Raw.edge_label]
  let f (i : Bool) := if i then b else a
  change p.price.toRates.width f = _
  have e : (Set.finite_range f).toFinset = {a,b} := by ext; simp [f, eq_comm]
  rw [p.price.toRates_width, e, QPrice.dist_eq]

public lemma gaussian [DecidableEq S] (p : Ice S K) {C : Set E} (hc : Convex ℝ C)
    (f : E → S) (hd : ∀ x ∈ C, ∀ y ∈ C, p.dist (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (hsc : (s : Set E) ⊆ C) :
    p.width (s.image f) = OAI.NumberTheory.HeckeWeil.T.width s := by
  classical
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have := hs.to_subtype
  let g (x : s) : C := ⟨x, hsc x.prop⟩
  have h := FlatLaw.holds (asRates p.price.toRates) C hc (f ∘ Subtype.val)
    (fun x y => by rw [rates_d]; exact hd x x.prop y y.prop) g
  have e : (Set.finite_range ((f ∘ Subtype.val) ∘ g)).toFinset = s.image f := by
    ext; simp [g]
  have e' : Finset.univ.image (fun x => (g x : E)) = s := by ext; simp [g]
  change p.price.toRates.width ((f ∘ Subtype.val) ∘ g) = _ at h
  rw [p.price.toRates_width, e, e', ← HeckeWeil.T.width_W] at h
  exact h

public lemma gaussian_full (p : Ice E K) (hd : ∀ x y, p.dist x y = dist x y)
    {s : Finset E} (hs : s.Nonempty) :
    p.width s = OAI.NumberTheory.HeckeWeil.T.width s := by
  classical
  simpa using p.gaussian (convex_univ) id (fun x _ y _ => hd x y) hs (Set.subset_univ _)

end OAI.NumberTheory.BSD.RADCOM.TPM.Ice
