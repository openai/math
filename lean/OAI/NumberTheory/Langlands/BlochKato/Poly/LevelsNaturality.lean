module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Levels
public import OAI.NumberTheory.Langlands.FRep.Level

import OAI.NumberTheory.Langlands.GlobalMap
import Mathlib.RingTheory.Flat.Basic

/-!
# Coefficient-field descent: naturality at levels

Encode all compatibility as relations in s base changed to v.Comp.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly.Family

open FRep

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable [PeriodRings]
  {Y : Family E F H} {s : Model E (H × AbsGal F)} {v : FinPlace E}
  (e : (s.baseChange v.Comp).ρ.Equiv (Y.shadows v).ρ)
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : ClosureHom F K) (j : ClosureHom K L)

/-- Identify local Selmer classes with vectors of s (extended to v.Comp)
through the fixed-space isomorphism `levelIso`. -/
abbrev embedLevel :=
  s.levelEmbed i v.Comp ∘ₗ (levelIso e i).symm.toLinearMap

theorem embedLevel_apply (z) :
    embedLevel e i (levelIso e i z) = s.levelEmbed i v.Comp z := by
  simp only [embedLevel, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

private lemma embed_trace (l : ClosureHom F L) {I : Type*} [Fintype I]
    (q : I → H × AbsGal F) (x : Y.localLevel v i) (y : Y.localLevel v l)
    (h : (Y.M0 v).galAtGerm l y =
      ∑ r, joint (Y.M v) (q r) ((Y.M0 v).galAtGerm i x)) :
    embedLevel e l y = ∑ r, (s.baseChange v.Comp).ρ (q r) (embedLevel e i x) := by
  refine (level_trace e i l q _ _).mpr ?_
  simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h

private lemma embed_single (l : ClosureHom F L) (q : H × AbsGal F)
    (x : Y.localLevel v i) (y : Y.localLevel v l)
    (h : (Y.M0 v).galAtGerm l y = joint (Y.M v) q ((Y.M0 v).galAtGerm i x)) :
    embedLevel e l y = (s.baseChange v.Comp).ρ q (embedLevel e i x) := by
  rw [embed_trace e i l (fun _ : Unit => q) x y (by rw [Fintype.sum_unique]; exact h),
    Fintype.sum_unique]

lemma embedLevel_up (x) :
    embedLevel e (j.comp i) ((Y.M0 v).selmerUp v.p.val ∅ i j x) = embedLevel e i x := by
  rw [embed_single e i _ 1 x]
  · simp
  · rw [galAtGerm_up, map_one, Module.End.one_apply]

lemma embedLevel_down [Fintype (AbsGal K ⧸ j.range)] (x) :
    embedLevel e i ((Y.M0 v).selmerDown v.p.val ∅ i j x) =
      ∑ r : AbsGal K ⧸ j.range, (s.baseChange v.Comp).ρ
        (1,i.galMap r.out) (embedLevel e (j.comp i) x) := by
  apply embed_trace; simp_rw [galAtGerm_down, joint_right]

lemma embedLevel_conj (g x) :
    embedLevel e (conjLevel i g) ((Y.M0 v).selmerConj v.p.val ∅ i g x) =
      (s.baseChange v.Comp).ρ (1,g) (embedLevel e i x) := by
  apply embed_single; rw [joint_right]; exact galAtGerm_conj ..


variable (Y v) in
def actLevel (h : H) : Module.End v.Comp (Y.localLevel v i) :=
  (levelAct (Y.M v) i h).pushH1.restrict fun _ hz =>
    selmerOver_functorial _ _ _ hz

lemma embedLevel_act (h x) :
    embedLevel e i (Y.actLevel v i h x) =
      (s.baseChange v.Comp).ρ (h,1) (embedLevel e i x) :=
  embed_single e i _ _ x _ (joint_left_galAt ..).symm

end OAI.NumberTheory.Langlands.BlochKato.Poly.Family

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

lemma Model.levelEmbed_injective {E F H K : Type}
    [Field E] [Field F] [Field K] [Group H]
    (s : Model E (H × AbsGal F)) (i : ClosureHom F K)
    (l : Type) [Field l] [Algebra E l] :
    Function.Injective (s.levelEmbed i l) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (s.level i).subtype_injective

end OAI.NumberTheory.Langlands.BlochKato.Poly
