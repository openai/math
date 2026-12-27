module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Night
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Invoice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi

/-!
# Negative cable window

Thresholds in nominal degrees. The root-high condition charges
credits to the root from all leaves (whose positive widths can be
used to pay allowances). Then the same nominal degree suffices
at every magnification. Root-low simply forces a negative-side root
width bound (non-strict) with its margin.

This supplies stable bare wire boxes with the exact pitch geometry.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Theme
variable (T) (C : Context) (c : Instruments) (a : ↥T.A)

def shade (z : ℝ) : Twist ↥T.A Pole Seam :=
  T.shadow a + Twist.unary a (Pole.uniform (Finsupp.single arch z))

def shadeMargin (i : ↥T.A) : ℝ :=
  (T.murk c a 0).margin C.model.cost i

lemma shadeMargin_away (i : ↥T.A) (n : i ≠ a) :
    T.shadeMargin C c a i = 0 :=
  WW.margin_of_notMem _ _ _ (T.murk_away _ _ _ _ n)

lemma seam_shade (z) :
    (T.shade a z).seam = (T.shadow a).seam := add_zero _

lemma width_shade (z) (i : ↥T.A) :
    (T.shade a z).width i = (T.shadow a).width i + if i = a then z else 0 := by
  rw [shade,Twist.width_add,Pi.add_apply,Twist.width_unary]
  simp

structure Range (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  high : (T.shade a z).WideWith (T.shadeMargin C c a)
  low : T.shadeMargin C c a a ≤ -(T.shade a (-z)).width a

lemma exists_range : ∃ z, T.Range C c a z := by
  let cost (i : ↥T.A) :=
    ((T.shadow a).seam i a).credit ((T.shadow a).width i)
  obtain ⟨z,n,h,l⟩ : ∃ z : ℝ, 0 ≤ z ∧
      Invoice.total a cost ≤ (T.shadow a).width a + z - T.shadeMargin C c a a ∧
      T.shadeMargin C c a a ≤ -((T.shadow a).width a + -z) := by
    generalize Invoice.total a cost = b
    generalize (T.shadow a).width a = m
    generalize T.shadeMargin C c a a = k
    let z := max 0 (max (b-m+k) (k+m))
    have h₁ : _ ≤ z := le_max_of_le_right (le_max_left ..)
    have h₂ : _ ≤ z := le_max_of_le_right (le_max_right ..)
    exact ⟨z, le_max_left .., by linarith, by linarith⟩
  refine ⟨z,n,?_,by rwa [width_shade,ite_eq_left rfl]⟩
  unfold Twist.WideWith Twist.BigOn
  rw [seam_shade]
  apply Invoice.star_fits (Set.mem_univ a) (cost := cost)
  · exact fun _ u _ v => T.shadow_zero u v
  · intro i _ u
    rw [Pi.sub_apply,width_shade, ite_eq_right u, add_zero, shadeMargin_away T C c a i u, sub_zero]
    exact Seam.credit_allowance _ _ (T.width_shadow_pos u)
  · exact fun i _ => Seam.credit_nonneg ..
  · rwa [Pi.sub_apply,width_shade,ite_eq_left rfl]

/-- Chosen nominal root threshold for a negative grade. -/
def threshold := (T.exists_range C c a).choose

lemma range_threshold : T.Range C c a (T.threshold C c a) :=
  (T.exists_range C c a).choose_spec

end Theme

namespace Orbit
variable {p : J → Motion.Place} (h : Orbit u p)
variable (hs : C.Zone T.A) (c : Instruments) (a : ↥T.A)

@[instance_reducible]
def tray : (hs.wx u).Tray :=
  ⟨h.word T c a, []⟩

@[instance_reducible]
def dusk : (hs.wx u).WireBox where
  base := ⟨h.tray hs c a, h.veil C T a⟩
  root := a
  ceil := h.scale.sc (.const _ (T.threshold C c a))
  floor := h.scale.sc (.const _ (-(T.threshold C c a)))

lemma ceil (j) :
    (h.dusk hs c a).ceil j = (p j).len * T.threshold C c a :=
  rfl

lemma floor (j) :
    (h.dusk hs c a).floor j = (p j).len * -(T.threshold C c a) :=
  rfl

lemma match_dusk (ρ : I → J) (hr : Lin v (u ∘ ρ)) :
    (hs.step ρ hr).MatchWire (h.dusk hs c a) ((h.reindex ρ hr).dusk hs c a) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,rfl,rfl,rfl⟩
  · exact hs.step_word ..
  · exact .nil
  · rw [Context.Zone.step_tm]
    rfl

lemma valid (c) (a : ↥T.A) : (hs.wx u).Valid (h.word T c a) :=
  C.model.valid (Budget.light_basic u) (hs.wx u).allows (h.word_ctrl c a)

open scoped Perf

private abbrev cap (z : ℝ) : Caps (Budget.basic u).u :=
  h.scale.sc (.const _ (Finsupp.single arch z))

private lemma deg_cap (z) :
    (h.cap z).deg = h.scale.sc (.const _ z) := by
  ext
  simp [cap, Finsupp.smul_single]

private lemma scale_cap (z) :
    (h.cap z).uniform = h.scale.sc (.const _ (Pole.uniform (Finsupp.single arch z))) :=
  Ctrl.ext (funext fun _ => Pole.uniform_smul ..)

private lemma box_d (z) :
    ((h.dusk hs c a).boxE (h.cap z)).d =
      LegTwist.plain (h.scale.tau C.R T.A ((T.shade a z).const 0)) := by
  change h.veil C T a + LegTwist.unary a (h.cap z).uniform = _
  rw [veil_plain,scale_cap,Theme.shade,Twist.const_add,Twist.const_unary,
    TMap.add,Scale.lin_unary,map_add]
  rfl

private lemma tax :
    (hs.wx u).margins (h.valid hs c a) 0 =
      fun i => h.scale.sc (.const _ (T.shadeMargin C c a i)) := by
  funext i
  ext j
  simp [WX.margins,word,T.murk_margin c a i (p j).logLen,Theme.shadeMargin]
  exact .inl rfl

lemma stable :
    (h.dusk hs c a).Stable := by
  have r := T.range_threshold C c a
  apply WX.WireBox.Clear.stable
  refine ⟨h.valid hs c a, rfl, ⟨_, h.deg_cap _, ?_⟩, ⟨_, h.deg_cap _, ?_⟩⟩
  · rw [box_d,LegTwist.twist_plain,LegTwist.leg_plain]
    erw [h.tax hs c a]
    exact h.scale.wideWith_tau _ (r.high.const _)
  · rw [box_d,LegTwist.twist_plain,LegTwist.leg_plain,
      Scale.width_tau,Twist.width_const]
    erw [h.tax hs c a]
    erw [← map_neg h.scale.sc]
    exact h.scale.sc.monotone' (fun _ => r.low)

end Orbit

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
