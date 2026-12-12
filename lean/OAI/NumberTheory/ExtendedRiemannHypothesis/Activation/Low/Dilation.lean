module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs

/-!
# Momentum dilation

Normalization used in applying the transfer theorem for `r:eligible`.
Dilation by a positive scalar is a homeomorphism preserving momentum
addition and taking affine cuts to affine cuts. Thus we can pull back the
spectrum of a SpectralAlgebra along it.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Momentum

variable {c : ℝ}

/-- Common closure calculation: a homeomorphism under which a parametrization
is scaled preserves the closure of its range. -/
private lemma scale_closure {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y]
    (hc : 0 < c) (f : X → Y) (e : Y ≃ₜ Y) (h : ∀ x, e (f x) = f (c • x)) :
    e ⁻¹' closure (range f) = closure (range f) := by
  have hs : Function.Surjective (fun x : X => c • x) :=
    fun x => ⟨_, smul_inv_smul₀ hc.ne' x⟩
  have hi : e '' closure (range f) = closure (range f) := by
    rw [e.image_closure, ← range_comp,
      show e ∘ f = f ∘ (c • ·) from funext h, hs.range_comp]
  simpa only [hi] using preimage_image_eq (closure (range f)) e.injective

/-- Positive dilation on extended reals. -/
def scaleE (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ _ hc).withTopCongr.withBotCongr

lemma scaleE_coe (hc : 0 < c) (x : ℝ) : scaleE hc x = ↑(c * x) := by rfl

private def ambient (hc : 0 < c) : (Plane → EReal) ≃ₜ (Plane → EReal) :=
  .piCongrRight fun _ => (scaleE hc).toHomeomorph

private lemma ambient_eval (hc : 0 < c) (x : Plane) :
    ambient hc (evalMomentum x) = evalMomentum (c • x) := by
  funext u
  change scaleE hc (evalMomentum x u) = _
  simp only [evalMomentum, inner_smul_right, scaleE_coe]

/-- Dilation homeomorphism of momentum space. -/
def dilation (hc : 0 < c) : Momentum ≃ₜ Momentum :=
  (ambient hc).sets (scale_closure hc _ _ (ambient_eval hc)).symm

lemma coord_dilation (hc : 0 < c) (P : Momentum) (u : Plane) :
    (dilation hc P).coord u = scaleE hc (P.coord u) := by rfl

lemma dilation_of (hc : 0 < c) (x : Plane) : dilation hc (of x) = of (c • x) :=
  Subtype.ext (ambient_eval hc x)

lemma dilation_zero (hc : 0 < c) : dilation hc 0 = 0 := by
  change dilation hc (of 0) = of 0
  simpa only [smul_zero] using dilation_of hc 0

lemma dilation_sumsTo (hc : 0 < c) (X Y Z : Momentum) :
    SumsTo (dilation hc X) (dilation hc Y) (dilation hc Z) ↔ SumsTo X Y Z := by
  let f (xy : Plane × Plane) := (of xy.1, of xy.2, of (xy.1 + xy.2))
  let e := (dilation hc).prodCongr ((dilation hc).prodCongr (dilation hc))
  change (X, Y, Z) ∈ e ⁻¹' closure (range f) ↔ (X, Y, Z) ∈ closure (range f)
  rw [scale_closure hc]
  intro xy
  simp [e, f, dilation_of, smul_add]

end Momentum

namespace SpectralAlgebra

open Momentum

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) {c : ℝ}

/-- Pull the spectrum back by momentum dilation; for example a horizontal
coordinate of `c` becomes `1`. -/
@[expose] def normalize (hc : 0 < c) : SpectralAlgebra k m where
  carrier := A
  spec i x := dilation hc ⁻¹' A.spec i x
  isClosed_spec i x := (A.isClosed_spec i x).preimage (dilation hc).continuous
  spec_bot x := by rw [A.spec_bot, preimage_empty]
  spec_mono {_ _} h {_} := preimage_mono (A.spec_mono h)
  spec_subset_last i {_} := preimage_mono (A.spec_subset_last i)
  spec_last_eq_empty := by
    simp [preimage_eq_empty_iff, (dilation hc).surjective.range_eq, A.spec_last_eq_empty]
  spec_one_subset P h := by
    apply (dilation hc).injective
    rw [dilation_zero]
    exact A.spec_one_subset h
  spec_add i x y := preimage_mono (A.spec_add i x y)
  spec_smul_subset i a x := preimage_mono (A.spec_smul_subset i a x)
  product {i x y P} h := by
    obtain ⟨X', Y', a, b, hsum, hx, hy, ha, hb, hab⟩ := A.product h
    obtain ⟨X, rfl⟩ := (dilation hc).surjective X'
    obtain ⟨Y, rfl⟩ := (dilation hc).surjective Y'
    rw [dilation_sumsTo] at hsum
    rw [← dilation_zero hc, (dilation hc).injective.ne_iff, (dilation hc).injective.ne_iff]
      at hab
    exact ⟨X, Y, a, b, hsum, hx, hy, ha, hb, hab⟩
  split u b := by
    obtain ⟨L, R, hadd, hL, hR⟩ := A.split u (c * b)
    refine ⟨L, R, hadd, ?_, ?_⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hL i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hR i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩

lemma normalize_pass (hc : 0 < c) (i : ℕ) (x : A) (P : Momentum) :
    (A.normalize hc).Pass i x P ↔ A.Pass i x (dilation hc P) := Iff.rfl

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis
