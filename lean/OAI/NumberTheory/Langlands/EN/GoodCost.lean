module

public import OAI.NumberTheory.Langlands.EN.CostDefs
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.EReal.Inv

/-!
# Sublinear costs

Hypotheses for HN minimization on a complete CAT(0) cone.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X]

/-- Good costs: lower semicontinuous, never `-∞`, convex and positively
homogeneous. -/
structure GoodCost (f : X → EReal) : Prop where
  zero : f 0 = 0
  lsc : LowerSemicontinuous f
  hom (x : X) {c : ℝ} (hc : 0 < c) : f (dilate c x) = ↑c * f x
  convex : EGeoConvex f
  ne_bot (x : X) : f x ≠ ⊥

variable {f : X → EReal}

namespace GoodCost

open Langlands

lemma zeroCost : GoodCost (fun _ : X => 0) where
  zero := rfl
  lsc := lowerSemicontinuous_const
  hom := by intros; rw [mul_zero]
  convex := by
    intro _ a ha _ b hb t ht ht'
    rw [EReal.coe_nonneg] at ha hb ⊢
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hb)
  ne_bot := fun _ => EReal.zero_ne_bot

lemma exists_real (h : GoodCost f) {x} (hx : f x ≠ ⊤) : ∃ a : ℝ, f x = ↑a :=
  ⟨_, (EReal.coe_toReal hx (h.ne_bot _)).symm⟩

lemma coneAdd_le (h : GoodCost f) (x y : X) :
    f (coneAdd x y) ≤ f x + f y := by
  by_cases hx : f x = ⊤
  · rw [hx, EReal.top_add_of_ne_bot (h.ne_bot y)]; exact le_top
  by_cases hy : f y = ⊤
  · rw [hy, EReal.add_top_of_ne_bot (h.ne_bot x)]; exact le_top
  obtain ⟨a,ha⟩ := h.exists_real hx
  obtain ⟨b,hb⟩ := h.exists_real hy
  have hm := h.convex ha.le hb.le (t := 1/2) (by norm_num) (by norm_num)
  rw [coneAdd, h.hom _ (by norm_num), ha, hb]
  refine (mul_le_mul_of_nonneg_left hm (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  rw [← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

lemma sub_of_convex (h : GoodCost f) (g : X → ℝ)
    (hg : Continuous g) (hz : g 0 = 0)
    (hs : ∀ x, ∀ c : ℝ, 0 < c → g (dilate c x) = c * g x)
    (hc : EGeoConvex fun x => f x - ↑(g x)) :
    GoodCost (fun x => f x - ↑(g x)) where
  zero := by simp [h.zero, hz]
  lsc := lsc_sub_coe h.lsc hg
  hom x c hc := by rw [h.hom x hc, hs x c hc, coe_mul_sub_coe]
  convex := hc
  ne_bot x := sub_coe_ne_bot.mpr (h.ne_bot _)

lemma sub (h : GoodCost f) (g : X → ℝ)
    (hg : Continuous g) (hz : g 0 = 0)
    (hs : ∀ x, ∀ c : ℝ, 0 < c → g (dilate c x) = c * g x)
    (hc : GeoConcaveOn Set.univ g) :
    GoodCost (fun x => f x - ↑(g x)) := by
  apply h.sub_of_convex g hg hz hs
  intro x a hx y b hy t ht ht'
  rw [sub_coe_le_coe] at hx hy ⊢
  refine (h.convex hx hy ht ht').trans (EReal.coe_le_coe_iff.mpr ?_)
  linear_combination hc.2 (Set.mem_univ x) (Set.mem_univ y) ht ht'

variable [CAT0Cone X]

lemma dilate_eq (h : GoodCost f) (x : X) {c : ℝ} (hc : 0 ≤ c) :
    f (dilate c x) = ↑c * f x := by
  rcases hc.eq_or_lt with he|hp
  · rw [← he, zero_dilate, h.zero, EReal.coe_zero, zero_mul]
  · exact h.hom x hp

lemma geoConcaveOn_pairing (z : X) :
    GeoConcaveOn Set.univ (fun x => pairing x z) :=
  ⟨fun _ _ _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ ht ht' => pairing_interp_ge _ _ _ ht ht'⟩

lemma sub_pairing (h : GoodCost f) (z : X) :
    GoodCost (fun x => f x - ↑(pairing x z)) :=
  h.sub _ (continuous_id.pairing continuous_const) (zero_pairing z)
    (fun _ _ hp => pairing_dilate _ _ hp.le) (geoConcaveOn_pairing _)

end GoodCost

variable {V : Type} {wt : V → ℝ}

lemma CostConvex.height {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]
    {R : ∀ v, SunMap X (Y v)} (h : CostConvex wt f R) :
    EGeoConvex f := by
  have he : baseCost wt f R ∅ (fun _ => 0) = f := by funext; simp [baseCost]
  exact he ▸ h ∅ _

variable {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
  {R : ∀ p, SunMap X (Y p)}

lemma GoodHeight.goodCost (h : GoodHeight wt f R) : GoodCost f where
  zero := h.zero
  lsc := h.lsc
  hom := h.hom
  convex := h.convex.height
  ne_bot x := ((lt_of_le_of_ne bot_le EReal.zero_ne_bot.symm).trans_le (h.nonneg x)).ne'

end OAI.NumberTheory.Langlands.EN
