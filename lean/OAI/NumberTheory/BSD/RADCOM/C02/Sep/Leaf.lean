module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Sound
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.FareBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cost of a contact pair at a leaf

If both boxes at an unamplified leaf are contacts, their
raw half cost is at least twice the square of their
(concatenated) ordinary volume gain. Apply ordinary score convexity:
the sum of strikes dominates twice the gain less the strike parameter,
for each strike. The integrand is also nonnegative.

All integrability here is elementary: antitone strikes vanishing
eventually on positive strikes (boxes are good).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Book

open OAI.NumberTheory.HeckeWeil G T Filter MeasureTheory
open scoped Classical

variable {τ : Type} {D : Decor τ}
  {b : Book D} {d : Distances D} (sound : b.Sound d)
  {L : Layout τ} {i : Slots}
  {x y : QBox i (D.Let L)}

include sound

private lemma nonneg (hx : x.Good) (s : ℝ) :
    0 ≤ b.strike L i x y s :=
  sub_nonneg.mpr (sound.mono _ _ hx (hx.concat _) (x.le_concat_left _))

private lemma anti (hx : x.Good) (y : QBox i (D.Let L)) :
    Antitone (b.strike L i x y) := by
  intro s t h
  unfold strike
  gcongr
  apply sound.mono _ _ (hx.concat _) (hx.concat _)
  exact QBox.concat_le (x.le_concat_left _)
    ((QBox.shift_mono le_rfl (neg_le_neg h)).trans (x.le_concat_right _))

private lemma tail (hx : x.Good) (y : QBox i (D.Let L))
    {s : ℝ} (hs : x.radius + y.radius ≤ s) :
    b.strike L i x y s = 0 := by
  refine le_antisymm ?_ (nonneg sound hx _)
  apply sub_nonpos.mpr
  apply sound.mono _ _ (hx.concat _) hx
  refine QBox.concat_le le_rfl ?_
  have h : y ≤ x.shift (x.radius + y.radius) := by
    rw [← QBox.shift_shift]
    exact y.radius_upper.trans (QBox.shift_mono hx.radius_lower le_rfl)
  refine (QBox.shift_mono h le_rfl).trans ?_
  rw [QBox.shift_shift]
  exact (QBox.shift_mono le_rfl (by linarith : x.radius + y.radius + -s ≤ 0)).trans
    x.shift_zero.le


private lemma integrable (hx : x.Good) (y : QBox i (D.Let L)) :
    IntegrableOn (b.strike L i x y) (Set.Ioi 0) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (add_nonneg x.radius_nonneg y.radius_nonneg)]
  exact integrableOn_union.mpr ⟨((anti sound hx y).intervalIntegrable).1,
    integrableOn_zero.congr_fun (fun _ h => (tail sound hx _ (le_of_lt h)).symm)
      measurableSet_Ioi⟩

public lemma Sound.leaf [Law.VolRules] {f : Sep.Fare}
    (dom : ∀ z : QBox i (D.Let L), z.Good → f.w z ≤ b.weigh L i z)
    (hx : x.Good) (hy : y.Good) {g : ℝ} (hg : 0 ≤ g)
    (gain : (b.weigh L i x + b.weigh L i y) / 2 + g ≤ f.w (x.concat y)) :
    2 * g ^ 2 ≤ b.cube 0 L i x y := by
  let k s := b.strike L i x y s + b.strike L i y x s
  have lo (s : ℝ) : 2*g - s ≤ k s := by
    unfold k strike
    linarith [f.w_strike hx.full y s,
      dom _ (hx.concat (y.shift (-s))), dom _ (hy.concat (x.shift (-s)))]
  have hi : IntegrableOn k (Set.Ioi 0) volume :=
    (integrable sound hx y).add (integrable sound hy x)
  rw [cube]
  calc
    _ = ∫ s in Set.Ioc 0 (2*g), 2*g - s := by
      rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*g),
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    _ ≤ ∫ s in Set.Ioc 0 (2*g), k s :=
      setIntegral_mono_on
        ((continuous_const.sub continuous_id').intervalIntegrable _ _).1
        (hi.mono_set fun _ h => h.1) measurableSet_Ioc fun _ _ => lo _
    _ ≤ _ := setIntegral_mono_set hi
      (.of_forall fun _ => add_nonneg (nonneg sound hx _) (nonneg sound hy _))
      (.of_forall fun _ h => h.1)

end OAI.NumberTheory.BSD.RADCOM.Stamp.Book
