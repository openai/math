module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rules
import OAI.NumberTheory.BSD.RADCOM.C14.Back.PriceRules
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import Mathlib.Tactic.LinearCombination

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut BackLocalData

namespace Place
variable {s h : ℝ}

/-- Bounded midpoint concavity implies chord bound (after subtracting
the chord). -/
lemma mid (f : ℝ → ℝ) (hs : 0 ≤ s) (l : s ≤ h)
    (b : ℝ) (lb : ∀ x ≤ h, b ≤ f x) (z : f 0 = 0) (e : f h = 0)
    (q : ∀ t x : ℝ, 0 ≤ t → 0 ≤ x → f x + f (t + (t+x)) ≤ 2 * f (t+x)) :
    0 ≤ f s := by
  let m := sInf (f '' Set.Icc 0 h)
  have inf {x} (a : 0 ≤ x) (c : x ≤ h) : m ≤ f x :=
    csInf_le ⟨b, by rintro _ ⟨y, ⟨-, hy⟩, rfl⟩; exact lb y hy⟩
      ⟨x, ⟨a,c⟩, rfl⟩
  have half : m/2 ≤ m := by
    refine le_csInf ⟨_, s, ⟨hs,l⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨a,c⟩, rfl⟩
    rcases le_total (x+x) h with d|d
    · have z' := q x 0 a le_rfl
      rw [add_zero, z] at z'
      linarith only [z', inf (add_nonneg a a) d]
    · have p := sub_nonneg.mpr d
      have e' := q (h-x) _ (sub_nonneg.mpr c) p
      rw [show h-x + (x+x-h) = x by abel, sub_add_cancel, e] at e'
      linarith only [e', inf p (by linarith only [c])]
  exact le_trans (by linarith only [half]) (inf hs l)

variable {W : Coh} [W.Strict] (v : W.Place) {A : W.C.Ob}

lemma chord (hs : 0 ≤ s) (l : s ≤ h) (k : v.Killed h A) :
    s * W.d A ≤ h * (W.d A - W.charge (v.power s A)) := by
  rw [← sub_nonneg]
  have nn : 0 ≤ W.d A := k.tor.strict.nonneg le_rfl
  refine mid (fun x => h * (W.d A - W.charge (v.power x A)) - x * W.d A) hs l
    (0 - h * W.d A) ?_ ?_ ?_ ?_
  · intro x c
    exact sub_le_sub (mul_nonneg k.nonneg
      (sub_nonneg.mpr (k.tor.strict.mono_le le_rfl (v.power_le ..))))
        (mul_le_mul_of_nonneg_right c nn)
  · simp
  · rw [k.power, W.charge.zero, sub_zero, sub_self]
  · intro t x ht hx
    have g := (k.tor.shift v (-t)).strict.gap_map_le (v.incoming t A)
      (v.shiftCut_le_full _ (v.power_le x A)) (v.shiftCut (-t) (v.power (t+x) A))
    have htx := add_nonneg ht hx
    have m := fun (y : ℝ) (hy : 0 ≤ y) => v.power_anti hy (le_add_of_nonneg_left ht) A
    rw [v.map_incoming_shift _ (v.power_le ..), v.map_incoming_shift _ (v.power_le ..),
      ← v.power_add ht hx, ← v.power_add ht htx,
      Charge.gap_of_ge _ (m _ htx), Charge.gap_of_ge _ (v.shiftCut_mono _ (m x hx)),
      k.tor.charge_shiftCut v _ (v.power_le ..), k.tor.charge_shiftCut v _ (v.power_le ..)] at g
    linear_combination mul_le_mul_of_nonneg_left g k.nonneg

variable [BackAPI]
attribute [local instance] sliceRules

lemma prefix_le (hs : 0 ≤ s) (l : s ≤ h) {U} (hu : U ≤ (v.bred h A).full) :
    s * W.bmass U ≤ h * W.bmass (v.frontPart s h A U) := by
  have p := orth_le (v.red h A) U
  have g := v.chord hs l ((v.killed_red (hs.trans l) A).quot ((v.red h A).orth U))
  rw [W.d_quot p, ← v.map_power_of_epi s (proj_on ..) (epi_proj ..),
    W.charge.map_proj p (v.power_le ..), Charge.gap] at g
  rw [frontPart, W.bmass.comap_mono_arr (v.mono_paste hs l A),
    bmass_orth hu, bmass_orth (inf_le_of_right_le hu),
    orth_inf, paste, (v.down_on hs l A).orth_im, ker_down]
  refine g.trans_eq (congrArg (h * ·) ?_)
  linear_combination W.charge.val (v.power s (v.red h A)) ((v.red h A).orth U)

variable (W) in
theorem prefixRules : PrefixRules W where
  prefix_bound v hs le _ hu := v.prefix_le hs le hu
  map_im_paste_le {s _ _ _ f} v _ _ rf := by
    rw [paste, ← im_comp, ← f.back_front, ← back_comp, v.down_nat s rf.front_eq,
      back_comp, paste]
    exact im_comp_le_im ..

end Place

attribute [local instance] Place.redRules Place.productRules

/-- Dual local laws from the sheet duality API and primal arithmetic. -/
public theorem BackLocal.proved [BackAPI] : BackLocal where
  redRules := Place.redRules
  barRules := Place.barRules
  normalRules := Place.normalRules
  productRules := Place.productRules
  sliceRules := Place.sliceRules
  partRules := Place.partRules
  prefixRules W _ := Place.prefixRules W
  restrictRules W _ := Place.restrictRules W
  chargeRules W _ := Place.chargeRules W
  towardRules W _ := Place.towardRules W

end OAI.NumberTheory.BSD.RADCOM.Coh
