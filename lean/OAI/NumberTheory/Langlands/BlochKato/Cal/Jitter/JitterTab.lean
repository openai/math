module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tab
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Jitter.JitterPair

/-!
# Projection with uniform errors

A family of comparisons of pairs is approximately convex: a measurable
allowance (small mean) handles each interpolation step. The allowance
is required to work for any choice of an additional parameter `g`
(think of a gate); no measurability assumption on the comparisons.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open MeasureTheory

namespace Jitter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] {J : Jitter X}

/-- Propagate comparison through projection.

If `δ` is near-convex on a suitable bounded class `B` and invariant
under the jitter, projecting the arguments `x x'` to `p p'` doesn't
increase the comparison, up to a small mean error. -/
lemma project_tab {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (B : X → Prop)
    (bj : ∀ k y, B y → B (J.j k y))
    (bc : ∀ y z, B y → B z → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → B (interp y z s))
    {G : Type*} (δ : Ω → G → X → X → ℝ)
    (dj : ∀ k w g x y, δ w g (J.j k x) (J.j k y) ≤ δ w g x y)
    (dl : ∀ w g x y x' y', δ w g y y' ≤ δ w g x x' + (dist x y + dist x' y'))
    (dc : ∀ x x' y y', B x → B x' → B y → B y' → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∃ e, Tab μ (ε^5) e ∧ ∀ w g, δ w g (interp x y s) (interp x' y' s) ≤
        (1-s) * δ w g x x' + s * δ w g y y' + e w)
    {x x' p p' : X} (hx : B x) (hx' : B x') (hp : J.Projects x p) (hp' : J.Projects x' p')
    (hb : ∀ y y', B y → B y' → dist p y + dist p' y' ≤ ε⁻¹) :
    ∃ e, Tab μ (5 * ε) e ∧ ∀ w g, δ w g p p' ≤ δ w g x x' + e w := by
  let L z z' c := B z ∧ B z' ∧ ∃ e, Tab μ c e ∧ ∀ w g, δ w g z z' ≤ δ w g x x' + e w
  have base : L x x' 0 := ⟨hx,hx',_,.zero _,by simp⟩
  have stab : ∀ k y y', L y y' 0 → L (J.j k y) (J.j k y') 0 := by
    rintro k y y' ⟨h,h',e,he1,he2⟩
    exact ⟨bj k y h,bj k y' h',e,he1,fun w g => (dj k w g y y').trans (he2 w g)⟩
  obtain ⟨z,z',c,⟨_,_,e,he1,he2⟩,hd⟩ :=
    improves_pair hp hp' he he' L base (fun y y' h => hb y y' h.1 h.2.1)
      (by rintro _ _ _ ⟨_,_,_,h,_⟩; exact h.nonneg) stab (by
        rintro z z' c y y' ⟨hz,hz',e,he1,he2⟩ ⟨hy,hy',f,hf1,hf2⟩ s hs hs'
        have s1 : 0 ≤ 1-s := by linarith
        obtain ⟨d,hd,cmp⟩ := dc z z' y y' hz hz' hy hy' s hs hs'
        refine ⟨bc z y hz hy s hs hs',bc z' y' hz' hy' s hs hs',_,
          (((he1.mul s1).add (hf1.mul hs)).add hd).weaken (by simp), ?_⟩
        intro w g
        linarith only [cmp w g,mul_le_mul_of_nonneg_left (he2 w g) s1,
          mul_le_mul_of_nonneg_left (hf2 w g) hs])
  have t := Tab.const (μ := μ) (show 0 ≤ dist z p + dist z' p' by positivity)
  refine ⟨_,(he1.add t).weaken hd,fun w g => ?_⟩
  linarith only [dl w g z p z' p', he2 w g]

end Jitter

end OAI.NumberTheory.Langlands.BlochKato.Cal
