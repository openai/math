module

public import OAI.Analysis.AsymptoticField.Matrix
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import OAI.Analysis.AsymptoticField.OpenImage
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Representatives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Inversion and implicit regularity

Two complementary results:
* **On sets** (need not be open), bootstrap near-internal solutions
  of implicit equations to regular solutions. This uses matrix
  inversion in the finite-dimensional unknowns (parameters need not
  be finite-dimensional). See `RegularOn.implicit`.
* **At points** (on open neighborhoods), invert a regular chart
  with nonsingular derivative in finite dimension; derive a jet
  bound in the new coordinates from one on the composite. Uses
  strict differentiability and regular descent.
  See `RegularAt.exists_inverse`, `JetBound.descend_ball`.

## Regularity in an implicit equation

Here we don't discuss existence; the unknown is already nearly-internal and solves
the equation. If the differential in the unknown is invertible, we
bootstrap to all orders.

Idea: In `F(p(x), i(x)) = g(x)`, solve algebraically for the pair
`(dp, di)` using inversion of a block-triangular differential. First,
this proves existence of the differential `di` from continuity of
`i` (a converse chain rule). Then, since the inverse matrix giving
`(dp, di)` from `(dp, dg)` depends regularly on `(p, i)`, induction
proves regularity in all orders.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
open Set Filter Function
open scoped Matrix Matrix.Norms.Elementwise Topology FastNormed FastCol FastMatrix

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

section Equations
variable {S : Set X} {T : Set Y} {i : X → Y}

variable [ModelVectorSpace Y Y₀]

/-- Invert a finite-dimensional family of linear maps, preserving
regularity (or just near-internality, taking `n = 0`). Choose a basis and pull
back matrix inversion, for which regularity is known (`RegularOn.matInv`). -/
theorem linear_family_inverse [FiniteDimensional 𝓡 Y]
    (L : X → Y →L[𝓡] Y) (h : ∀ x ∈ S, Bijective (L x)) :
    ∃ A : X → Y →L[𝓡] Y, (∀ x ∈ S, LeftInverse (A x) (L x)) ∧
      ∀ n, (∀ v, RegularUpToOn n (fun x => L x v) S) →
        RegularUpToOn n (fun p : X × Y => A p.1 p.2) (S ×ˢ univ) := by
  let b := Module.finBasis 𝓡 Y
  let M x := LinearMap.toMatrix b b (L x).toLinearMap
  have hm x (hx : x ∈ S) : IsUnit (M x).det :=
    (LinearEquiv.ofBijective (L x).toLinearMap (h x hx)).isUnit_det b b
  let e := b.equivFun
  let B (N : Matrix _ _ 𝓡) := (e.symm.toLinearMap ∘ₗ (N⁻¹).mulVecLin ∘ₗ
    e.toLinearMap).toContinuousLinearMap
  refine ⟨fun x => B (M x), fun x hx y => ?_, fun n hk => ?_⟩
  · have he : M x *ᵥ e y = e (L x y) :=
      LinearMap.toMatrix_mulVec_repr b b (L x).toLinearMap y
    change e.symm ((M x)⁻¹ *ᵥ e (L x y)) = y
    rw [← he, inv_mulVec _ (hm x hx), LinearEquiv.symm_apply_apply]
  · have hM : RegularUpToOn n M S := by
      refine RegularUpToOn.pi fun i => RegularUpToOn.pi fun j => ?_
      simp only [M, LinearMap.toMatrix_apply]
      exact ((RegularOn.id.linear (b.coord i)) n).after (hk _)
    have r : RegularOn (fun p : Matrix _ _ 𝓡 × Y => B p.1 p.2) {p | p.1.det ≠ 0} :=
      ((RegularOn.id.fst.matInv fun _ hp => hp).mulVec
        (RegularOn.id.snd.linear e.toLinearMap)).linear e.symm.toLinearMap
    have u : RegularUpToOn n (fun p : X × Y => (M p.1, p.2)) (S ×ˢ univ) :=
      (hM.comp (.fst) (fun _ hp => hp.1)).prod .snd
    exact (r n).comp (f := fun p : X × Y => (M p.1, p.2)) u
      (fun _ hp => (hm _ hp.1).ne_zero)

variable [ModelVectorSpace X X₀]

/-- Given differentiability of the solution-to-data map and a regular
family of left inverses for its derivative along the solution,
deduce regularity of the solution from that of the data. -/
private theorem reflect_regular {F : Y → Y} (hi : NearlyInternalOn i S) (hm : MapsTo i S T)
    (hS : UniqueDiffOn 𝓡 S) {D : Y → Y →L[𝓡] Y}
    (hT : ∀ y ∈ T, HasFDerivWithinAt F (D y) T y) (h : RegularOn (F ∘ i) S)
    (A : Y → Y →L[𝓡] Y) (hr : RegularOn (fun p : Y × Y => A p.1 p.2) ((i '' S) ×ˢ univ))
    (hA : ∀ y ∈ i '' S, LeftInverse (A y) (D y)) :
    RegularOn i S := by
  intro n
  induction n with
  | zero => exact hi
  | succ n ih =>
    refine ⟨hi, fun x => (A (i x)).comp (fderivWithin 𝓡 (F ∘ i) S x), fun x hx => ?_, ?_⟩
    · exact HasFDerivWithinAt.of_comp_of_leftInverse
        ((hi.continuousOn x hx).tendsto_nhdsWithin hm) (hT _ (hm hx))
        (h.diff x hx).hasFDerivWithinAt .rfl (hA _ ⟨x, hx, rfl⟩) hx
    · exact (hr n).comp (ih.first.prod (h.tangent hS n))
        (fun _ hp => ⟨⟨_, hp.1, rfl⟩, trivial⟩)

variable [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Y]

/-- Implicit regularity, finite-dimensional unknown.

Apply to `F(p(x), i(x)) = g(x)` with known regular `p` and `g`.
Requires the solution `i` to be NI, staying in the (fiberwise)
interior of the regularity region with invertible vertical derivative. -/
theorem RegularOn.implicit {p : X → Z} {F : Z × Y → Y} {V : Set (Z × Y)}
    (hF : RegularOn F V) (hp : RegularOn p S) (hi : NearlyInternalOn i S)
    (hS : UniqueDiffOn 𝓡 S) (hV : UniqueDiffOn 𝓡 V)
    (h : RegularOn (fun x => F (p x, i x)) S)
    (hd : ∀ x ∈ S, (∀ᶠ y in 𝓝 (i x), (p x, y) ∈ V) ∧
      Bijective (fderiv 𝓡 (fun y => F (p x, y)) (i x))) :
    RegularOn i S := by
  have hm : MapsTo (fun x => (p x, i x)) S V := fun _ hx => (hd _ hx).1.self_of_nhds
  let G (q : Z × Y) := (q.1, F q)
  let D := fderivWithin 𝓡 F V
  let U := (fun x => (p x, i x)) '' S
  have sub : U ⊆ V := mapsTo_iff_image_subset.mp hm
  -- Invert the vertical block over the actual graph.
  obtain ⟨A, inv, reg⟩ := linear_family_inverse (S := U) (fun q => (D q).comp (.inr 𝓡 _ _))
    (by
      rintro _ ⟨x, hx, rfl⟩
      refine (congrArg Bijective (funext ?_)).mp (hd x hx).2
      intro v
      rw [← dirDerivWithin_univ]
      exact hF.cds_right hV (hd x hx).1 [v])
  have hr : RegularOn (fun q : (Z × Y) × Y => A q.1 q.2) (U ×ˢ univ) :=
    fun n => reg n fun v => (hF.cd hV (0, v)).mono sub n
  -- Then invert the whole triangular derivative.
  let fst := ContinuousLinearMap.fst 𝓡 Z Y
  let lift (q) := fst.prod ((A q).comp (ContinuousLinearMap.snd 𝓡 _ _ - (D q).comp (fst.prod 0)))
  have g q (hq : q ∈ V) : HasFDerivWithinAt G (fst.prod (D q)) V q :=
    hasFDerivAt_fst.hasFDerivWithinAt.prodMk (hF.diff q hq).hasFDerivWithinAt
  refine (reflect_regular (hp.ni.prod hi) hm hS g (hp.prod h) lift ?_ ?_).snd
  · have v : RegularOn (fun q : (Z × Y) × (Z × Y) => D q.1 (q.2.1, 0)) (U ×ˢ univ) :=
      (hF.tangent hV).comp (.prod RegularOn.id.fst (.prod RegularOn.id.snd.fst (.const _)))
        fun _ h => ⟨sub h.1, trivial⟩
    change RegularOn (fun q : (Z × Y) × (Z × Y) => (q.2.1, A q.1 (q.2.2 - D q.1 (q.2.1, 0)))) _
    exact .prod RegularOn.id.snd.fst <| hr.comp (.prod RegularOn.id.fst (RegularOn.id.snd.snd.sub v))
      fun _ h => ⟨h.1, trivial⟩
  · intro q hq v
    refine Prod.ext rfl ?_
    show A q (D q v - D q (v.1, 0)) = v.2
    rw [← map_sub, show v - (v.1, 0) = (0, v.2) by ext <;> simp]
    exact inv q hq _

theorem bijective_fderiv_of_deriv_ne {f : 𝓡 → 𝓡} {x : 𝓡} (h : deriv f x ≠ 0) :
    Bijective (fderiv 𝓡 f x) := by
  refine (congrArg Bijective (funext ?_)).mp (mulRight_bijective₀ _ h)
  intro v
  change v • fderiv 𝓡 f x 1 = _
  rw [← map_smul, smul_eq_mul, mul_one]

end Equations

/-!
## Local inversion and jets

Pointwise version of regular descent (`OpenImage`) and its quantitative
consequence for jet control. If the coordinate map is regular and its
linearization an isomorphism, we can evaluate a jet **downstairs** from
a jet of its pullback. Uses local injectivity by strict differentiability,
then the quantitative implicit jet lemma.
-/

variable [FiniteDimensional 𝓡 X]
variable {f : X → Y} {g : Y → Z} {x : X}

theorem RegularAt.continuousAt_fderiv (hf : RegularAt f x) : ContinuousAt (fderiv 𝓡 f) x := by
  refine continuousAt_clm_apply.mpr fun v => ?_
  simpa only [show AsymptoticField.dirDerivWithin univ v f =
    _ from funext (fun _ => dirDerivWithin_univ f v)]
    using (hf.cd v).diff.continuousAt

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

/-- In finite dimension, regularity gives continuity of the
differential in operator norm; by MVT, strict differentiability. -/
theorem RegularAt.hasStrictFDerivAt (hf : RegularAt f x) :
    HasStrictFDerivAt f (fderiv 𝓡 f x) x := by
  let L := fderiv 𝓡 f x
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := hf.continuousAt_fderiv
  obtain ⟨S, hS, hx, hfS⟩ := hf
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp <|
    inter_mem (hS.mem_nhds hx) (hc (Metric.ball_mem_nhds L hε))
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have hb := Metric.ball_mem_nhds x hr
  filter_upwards [prod_mem_nhds hb hb]
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have seg (t) (ht : t ∈ uIcc (0 : 𝓡) 1) :=
    h (seg_ball' hb ha ((uIcc_of_le zero_le_one).subset ht))
  have hd y (hy : y ∈ S) := (hfS.diff.differentiableAt
    (hS.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt (s := S)
  have hh := hfS.ni.dc_segment (A := ε * ‖a - b‖) (w := L (a - b)) hd
    (fun t ht => (seg t ht).1) fun t ht =>
      (fderiv 𝓡 f _ - L).le_of_opNorm_le
        (mem_ball_iff_norm.mp (seg t ht).2).le _
  simpa only [one_smul, add_sub_cancel, norm_one, one_mul] using hh

/-- Regular inverse function theorem for a finite-dimensional regular germ
with nonsingular derivative. First invert as in the ordinary inverse function
theorem; regularity follows by descent, restricting to a ball. -/
theorem RegularAt.exists_inverse (hf : RegularAt f x)
    (hd : Bijective (fderiv 𝓡 f x)) :
    ∃ i : Y → X, RegularAt i (f x) ∧
      i ∘ f =ᶠ[𝓝 x] _root_.id ∧ f ∘ i =ᶠ[𝓝 (f x)] _root_.id := by
  let L := (LinearEquiv.ofBijective (fderiv 𝓡 f x).toLinearMap hd).toContinuousLinearEquiv
  have : CompleteSpace X := ModelVectorSpace.complete
  have hs : HasStrictFDerivAt f (L : X →L[𝓡] Y) x := hf.hasStrictFDerivAt
  refine ⟨_, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have hbe : ∀ᶠ y in 𝓝 x, Bijective (fderiv 𝓡 f y) := by
    filter_upwards [hf.continuousAt_fderiv
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, rfl⟩)]
    rintro y ⟨M, hM⟩
    rw [← hM]
    exact M.bijective
  obtain ⟨S, hS, hx, hfS⟩ := hf
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp <|
    inter_mem (hS.mem_nhds hx) (hs.eventually_left_inverse.and hbe)
  have hi := (hfS.mono (fun _ hy => (h hy).1)).leftInv (OpenRep.ball x r)
    (fun _ hy => (h hy).2.2) (fun _ hy => (h hy).2.1)
  refine hi.regAt ?_
  rw [← hs.map_nhds_eq_of_equiv]
  exact image_mem_map (Metric.ball_mem_nhds x hr)

variable [ModelVectorSpace Z Z₀]
variable {P : Set X} {Q : Set Y} {A : ℝ}

-- Pull back again along the local inverse. Need a jet bound for it;
-- this obligation will be met by the implicit jet lemma.
private theorem descend_via (hg : JetBound P (g ∘ f) x A) (hf : RegularAt f x)
    (hd : Bijective (fderiv 𝓡 f x))
    (lift : ∀ (i : Y → X) y, RegularAt i y → i y = x →
      f ∘ i =ᶠ[𝓝 y] id → PositiveOrderJetBound Q i y P) :
    JetBound Q g (f x) A := by
  obtain ⟨i, hi, hl, hr⟩ := hf.exists_inverse hd
  have e : i (f x) = x := hl.self_of_nhds
  have h : JetBound P (g ∘ f) (i (f x)) A := by rwa [e]
  exact (h.comp (lift i _ hi e hr)).congr (hr.symm.fun_comp g)

/-- Descend a jet through a regular change of coordinates.
Here `h₂` is the nonlinear (second and higher) part of the bounds for
a jet mapping `P` to `Q`; the linear part only needs control in the reverse
direction (`hd'`). -/
theorem JetBound.descend_of_higher (hg : JetBound P (g ∘ f) x A) (hf : RegularAt f x)
    (hd : Bijective (fderiv 𝓡 f x))
    (h0 : 0 ∈ Q) (hs : ∀ a ∈ Q, ∀ b ∈ Q, a - b ∈ Q)
    (h₂ : ∀ vs, (∀ v ∈ vs, v ∈ P) → 2 ≤ vs.length → AsymptoticField.cds univ vs f x ∈ Q)
    (hd' : ∀ v, AsymptoticField.dirDerivWithin univ v f x ∈ Q → v ∈ P) : JetBound Q g (f x) A := by
  exact descend_via hg hf hd fun _ _ hi he₁ he₂ =>
    PositiveOrderJetBound.of_comp hi (F := f) (R := Q) (by rwa [he₁])
      ((PositiveOrderJetBound.id h0 Subset.rfl).congr he₂) h0 hs
      (by rwa [he₁]) (by rwa [he₁])

theorem JetBound.descend (hg : JetBound P (g ∘ f) x A) (hf : PositiveOrderJetBound P f x Q)
    (hd : Bijective (fderiv 𝓡 f x))
    (h0 : 0 ∈ Q) (hs : ∀ a ∈ Q, ∀ b ∈ Q, a - b ∈ Q)
    (hd' : ∀ v, AsymptoticField.dirDerivWithin univ v f x ∈ Q → v ∈ P) : JetBound Q g (f x) A :=
  hg.descend_of_higher hf.reg hd h0 hs
    (fun vs hv hs => hf.maps vs hv (by rintro rfl; cases hs)) hd'

/-- Descend through a not-too-ill-conditioned chart. With input radius
`r` mapping to radius `B`, and inverse derivative bounded by `K`, we get
control on the output jet at radius `e² * B` where `e` is a factor ≤ 1
with `e * K * B ≤ r`. -/
theorem JetBound.descend_ball {r B K e : ℝ}
    (hg : JetBound {v | ‖v‖ ≤ r} (g ∘ f) x A)
      (hf : PositiveOrderJetBound {v | ‖v‖ ≤ r} f x {v | ‖v‖ ≤ B})
    (hd : Bijective (fderiv 𝓡 f x))
    (hd' : ∀ v, ‖v‖ ≤ K * ‖AsymptoticField.dirDerivWithin univ v f x‖)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (he : 0 < e) (he' : e ≤ 1) (hr : e * K * B ≤ r) :
    JetBound {v | ‖v‖ ≤ e ^ 2 * B} g (f x) A := by
  have hr' : e * r ≤ r :=
    mul_le_of_le_one_left (le_trans (by positivity) hr) he'
  have hg' : JetBound {v | ‖v‖ ≤ e * r} (g ∘ f) x A := hg.mono_set fun _ hv => le_trans hv hr'
  refine descend_via hg' hf.reg hd fun _ _ hi he₁ he₂ =>
    PositiveOrderJetBound.of_comp_ball hi ?_ ?_ ?_ hB hK he he' hr (F := f)
  · rwa [he₁]
  · have h0 : (0 : Y) ∈ {v | ‖v‖ ≤ B} := norm_zero.trans_le hB
    exact (PositiveOrderJetBound.id h0 Subset.rfl).congr he₂
  · rwa [he₁]

end AsymptoticField

end

end OAI.Analysis
