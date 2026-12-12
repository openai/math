module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AnalyticSubgroups
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A local inverse restricted to linear subspaces

IFT step similarly DigitBand.inverse (OAI.NumberTheory.Transcendence.IteratedPeriods).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

theorem reel {K E F : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K E] [FiniteDimensional K F]
    {f : E → F} {d : E →L[K] F}
    (a : AnalyticAt K f 0) (z : f 0 = 0) (df : HasFDerivAt f d 0)
    (U : Submodule K E) (V : Submodule K F)
    (bij : BijOn d U V)
    (maps : ∀ᶠ x in 𝓝 (0 : E), x ∈ U → f x ∈ V) :
    ∃ g : F → E, AnalyticAt K g 0 ∧ (∀ y, g y ∈ U) ∧
      (∀ᶠ x in 𝓝 (0 : E), x ∈ U → g (f x) = x) ∧
      ∀ᶠ y in 𝓝 (0 : F), y ∈ V → f (g y) = y := by
  let := FiniteDimensional.complete K U
  obtain ⟨p,e⟩ := (d.toLinearMap.comp U.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun x y h => Subtype.ext (bij.injOn x.property y.property h))
  let P := p.toContinuousLinearMap
  have ed (x : U) : P (d x.val) = x := DFunLike.congr_fun e x
  have de : ∀ y ∈ V, d (P y).val = y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := bij.surjOn hy
    exact congrArg (fun x : U => d x.val) (ed ⟨x,hx⟩)
  let k := P ∘ f ∘ U.subtypeL
  have ak : AnalyticAt K k 0 :=
    (P.analyticAt _).comp ((show AnalyticAt K f (U.subtypeL 0) from a).comp
      (U.subtypeL.analyticAt _))
  have zk : k 0 = 0 := by change P (f 0) = _; rw [z,map_zero]
  have dk : HasFDerivAt k (ContinuousLinearEquiv.refl K U).toContinuousLinearMap 0 :=
    (P.hasFDerivAt.comp _ ((show HasFDerivAt f d (U.subtypeL 0) from df).comp
      _ U.subtypeL.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext ed)
  obtain ⟨i,ai,l,r⟩ : ∃ i, AnalyticAt K i 0 ∧
      (∀ᶠ x in 𝓝 0, i (k x) = x) ∧ ∀ᶠ y in 𝓝 0, k (i y) = y := by
    have c := ak.contDiffAt (n := ⊤)
    have s := c.hasStrictFDerivAt' dk (by simp)
    refine ⟨_,?_,s.eventually_left_inverse,?_⟩
    · simpa only [zk] using! (c.to_localInverse dk (by simp)).analyticAt
    · simpa only [zk] using s.eventually_right_inverse
  let g := U.subtypeL ∘ i ∘ P
  have ag : AnalyticAt K g 0 :=
    (U.subtypeL.analyticAt _).comp ((show AnalyticAt K i (P 0) by simpa).comp (P.analyticAt _))
  have iz := l.self_of_nhds
  rw [zk] at iz
  have zg : g 0 = 0 := by simp [g,iz]
  refine ⟨g,ag,fun y => (i (P y)).property,?_,?_⟩
  · rw [nhds_subtype] at l
    obtain ⟨s,hs,h⟩ := l
    filter_upwards [hs] with x hx hu
    exact congrArg Subtype.val (show i (k ⟨x,hu⟩) = _ from h hx)
  · have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [zg] using ag.continuousAt.tendsto
    have tp : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    filter_upwards [tp.eventually r,tg.eventually maps] with y ey hy h
    change P (f (g y)) = P y at ey
    calc
      _ = d (P (f (g y))).val := (de _ (hy (i _).property)).symm
      _ = y := by rw [ey,de y h]
