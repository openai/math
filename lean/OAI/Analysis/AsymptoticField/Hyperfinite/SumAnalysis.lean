module

public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Analysis with hyperfinite sums

Summation is an `IsNIFunctional`, so it commutes with
integration and derivatives under suitable hypotheses.

`RegFamily` packages the joint near-internality conditions on a family
of regular functions (including all derivatives). These are automatic
when slicing a jointly regular function; they give regularity and
jet estimates under summation.

Separately: bounded analytic discs sum under much weaker conditions
(pointwise NI in the index only).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

open Set Filter

section

variable [Scale] {α : Type} [Nonempty α]
  {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  {S : Hyper (Finset α)} {f : 𝓡 → Hyper α → E} {A : ℝ}

theorem Hyper.Poly.functional (h : S.card.Poly) :
    IsNIFunctional (Y := E) S.carrier S.sum where
  congr hfg := Hyper.sum_congr h fun _ hx => hfg hx
  add := Hyper.sum_add h
  smul := Hyper.sum_smul h
  ni := NearlyInternalOn.hyperSum h

theorem intervalIntegral_hyperSum {a b : 𝓡} (h : S.card.Poly)
    (hf : NearlyInternalOn (fun p : 𝓡 × Hyper α => f p.1 p.2) (Set.uIcc a b ×ˢ S.carrier)) :
    intervalIntegral a b (fun t => S.sum (f t)) = S.sum
      (fun j => intervalIntegral a b (fun t => f t j)) :=
  h.functional.comm_intervalIntegral hf

theorem BDisc.hyperSum (h : S.card.Poly)
    (hf : ∀ j ∈ S, BDisc (fun x => f x j) A)
    (hni : ∀ x, ‖x‖ < 1 → NearlyInternalOn (f x) S.carrier) :
    BDisc (fun x => S.sum (f x)) (‖S.card.colNat‖ * A) := by
  simpa only [Hyper.sum_isum, h.isize] using
    (BDisc.isum (f := fun x i => f x (S.enum i)) (fun _ hi => hf _ (h.enum_mem hi))
      (fun x hx => h.niOn_enum_comp (hni x hx)))

theorem BDisc.hyperSum_small (h : S.card.Small) (hA : 0 ≤ A)
    (hf : ∀ j ∈ S, BDisc (fun x => f x j) A)
    (hni : ∀ x, ‖x‖ < 1 → NearlyInternalOn (f x) S.carrier) :
    BDisc (fun x => S.sum (f x)) A :=
  (BDisc.hyperSum h.poly hf hni).weaken (mul_le_of_le_one_left hA h.norm_le)

end

variable [Scale] {X Y I : Type} {X₀ Y₀ I₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model I I₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

structure RegFamily (f : I → X → Y) (T : Set I) (S : Set X) : Prop where
  reg : ∀ i ∈ T, RegularOn (f i) S
  ni_cds (vs : List X) : NearlyInternalOn (fun p => cds S vs (f p.2) p.1) (S ×ˢ T)

namespace RegFamily
variable {S : Set X}

section
variable {T : Set I} {f : I → X → Y}

theorem ni (hf : RegFamily f T S) : NearlyInternalOn (fun p => f p.2 p.1) (S ×ˢ T) :=
  hf.ni_cds []

theorem eval (hf : RegFamily f T S) {x} (hx : x ∈ S) : NearlyInternalOn (fun i => f i x) T :=
  hf.ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ hi => ⟨hx, hi⟩)

theorem derivs (hf : RegFamily f T S) (hu : UniqueDiffOn 𝓡 S) (vs : List X) :
    RegFamily (fun i => cds S vs (f i)) T S where
  reg i hi := (hf.reg i hi).cds hu vs
  ni_cds ws := by simpa only [cds_append] using hf.ni_cds (ws ++ vs)

/-- Slicing a jointly regular function along a nearly internal family
of parameter values. -/
theorem slice {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {U : Set (Z × X)} {g : Z × X → Y} (hg : RegularOn g U) (hU : UniqueDiffOn 𝓡 U)
    {a : I → Z} (ha : NearlyInternalOn a T) (hs : UniqueDiffOn 𝓡 S)
    (h : ∀ i ∈ T, ∀ x ∈ S, (a i, x) ∈ U) :
    RegFamily (fun i x => g (a i, x)) T S where
  reg i hi := hg.comp ((RegularOn.const (a i)).prod RegularOn.id) fun x => h i hi x
  ni_cds vs := by
    apply ((hg.cds hU (vs.map fun v => (0, v))).ni.comp
      ((ha.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)).prod NearlyInternalOn.id.fst)
      (fun _ hp => h _ hp.2 _ hp.1)).congr
    rintro ⟨x, i⟩ ⟨hx, hi⟩
    exact (hg.cdr hU (h i hi x hx)).sliceRight hs hx
      (eventually_mem_nhdsWithin.mono fun _ => h i hi _) vs

end

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]
variable {α : Type} [Nonempty α] {T : Hyper (Finset α)} {f : Hyper α → X → Y}
  (hf : RegFamily f T.carrier S)
  (hc : T.card.Poly) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)

include hf hc hs hu

theorem hyperSum : RegularOn (fun y => T.sum (fun i => f i y)) S :=
  (hc.functional.regOn hs hu (f := fun x i => f i x) hf.reg hf.ni_cds).1

theorem cds_hyperSum (vs) {x} (hx : x ∈ S) :
    cds S vs (fun y => T.sum (fun i => f i y)) x =
      T.sum (fun i => cds S vs (f i) x) :=
  (hc.functional.regOn hs hu (f := fun x i => f i x) hf.reg hf.ni_cds).2 x hx vs

theorem dirDerivWithin_hyperSum (v) {x} (hx : x ∈ S) :
    dirDerivWithin S v (fun y => T.sum (fun i => f i y)) x =
      T.sum (fun i => dirDerivWithin S v (f i) x) :=
  hf.cds_hyperSum hc hs hu [v] hx

theorem jetNorm_hyperSum {x : X} (hx : S ∈ nhds x)
    {P : Set X} {A : ℝ} (hj : ∀ i ∈ T, JetBound P (f i) x A) :
    JetBound P (fun y => T.sum (fun i => f i y)) x (‖T.card.colNat‖ * A) := by
  have hx' := mem_of_mem_nhds hx
  refine ⟨(hf.hyperSum hc hs hu).regAt hx, fun vs hv => ?_⟩
  rw [← cds_of_mem_nhds hx vs, hf.cds_hyperSum hc hs hu vs hx']
  apply Hyper.norm_sum_le hc ((hf.derivs hu vs).eval hx')
  intro i hi
  rw [cds_of_mem_nhds hx]
  exact (hj i hi).bound vs hv

end RegFamily

end Hyperfinite

end

end OAI.Analysis.AsymptoticField
