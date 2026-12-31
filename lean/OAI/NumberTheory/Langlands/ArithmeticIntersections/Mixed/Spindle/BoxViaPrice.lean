module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.ColorCarrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsActive.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Spindle box laws from price and aperture
-/


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r


open Price

public lemma short (B : Box 0.54) (p) : B.band.len ≤ logPrime p :=
  B.band.len_le.trans (tapeBandwidth_lt_logPrime p).le

public class BotPlaces : Prop where
  prime (p : Nat.Primes) : (botPrime p).p = p
  valid {R : Arith} {A : Palettes R} {S : Set GField} : A.Good S → A.P.Valid
  rate (x : ℝ) : Price.rate ⊥ x = 100 * Real.log (2/x)

namespace Valid

open MeasureTheory.Langlands

variable (hs : s.Valid A S r) (hg : A.Good S)
include hs hg

lemma active (hw : 0 ≤ w) :
    IsActive (A ⊥) (s.X w) r w (s.slot w ⊥) :=
  (hs.holds hw).active hg.bot

lemma cluster [ApertureTheory] (hw : 0 ≤ w) (p) :
    ClusterLaw (A ⊥) (s.X w) w (s.slot w ⊥) (botPrime p) :=
  (hs.active hg hw).cluster (hg.good hg.bot) _

variable [PricingTheory] [ArchPriceTheory] [R.Ambient]

public lemma slot_quote (hf : F ∈ S) (hw : 0 ≤ w) (B : Box 0.54) (Z : Set F.G) :
    (↑(-B.quote F Z r w) : EReal) ≤ (s.X w).d (s.slot w F (B.colored Z)) := by
  rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]
  have eq : B.quote F Z r w =
      r * (B.colored Z).moment * (w + B.age * rate F B.band.len) := by
    rw [Box.quote, Box.colored, B.moment_bar]; ring
  rw [eq]
  exact ((hs.holds hw).active hf).colored_upper (hg.good hf) _ _
    (B.band.len_le.trans (by norm_num))

variable [BotPlaces]

lemma scalar_quote (hw : 0 ≤ w) (B : Box 0.54) :
    (↑(-(r * B.moment * (w + 100 * B.age * Real.log (2/B.band.len)))) : EReal) ≤
      (s.X w).d (s.box w B) := by
  have eq : r * B.moment * (w + 100 * B.age * Real.log (2/B.band.len)) =
      B.quote ⊥ Set.univ r w := by
    rw [Box.quote, BotPlaces.rate]
    rw [show (haarProb (⊥ : GField).G).real Set.univ = 1 by simp]; ring
  rw [eq]
  exact hs.slot_quote hg hg.bot hw B _

variable [ApertureTheory]

lemma scalar_box : s.BoxValid A.P r where
  shaft := hs.shaft
  pos := hs.pos
  box_rank {w B} h := by
    rw [box, (hs.active hg (B.mass_pos.le.trans h.le)).slot_rank, B.mass_profile,
      min_eq_right h.le]
  box_mono {w B C} h k _ :=
    (hs.active hg (C.mass_pos.le.trans k.le)).mono (Box.profile_mono h)
  box_push B h := hs.push h hg.bot _
  affine B := by
    refine ⟨-r * intercept (⊥ : GField) B.profile, fun w hw => ?_⟩
    have a := hs.active hg (B.mass_pos.le.trans hw.le)
    have h := (a.priced (hg.good hg.bot)).affine B.profile (Profile.step_bar _ _ .univ _)
      (by rwa [B.mass_profile])
    rw [box, ← neg_neg ((s.X w).d _), h, B.moment_profile, ← EReal.coe_neg]
    congr 1
    ring
  price := ⟨100, fun _ B h => hs.scalar_quote hg (B.mass_pos.le.trans h.le) B⟩
  period {p t' x y l} hl {w a b} h e hw _ := by
    have w0 : 0 ≤ w := hw.symm ▸ mul_nonneg hl.le (logPrime_pos p).le
    exact (hs.cluster hg w0 p).period hl h (by rwa [BotPlaces.prime]) (by rwa [BotPlaces.prime])
  increment {p B} _ _ _ _ h k win dep := by
    have m := mul_pos B.pos (logPrime_pos p)
    exact (hs.holds ((m.trans h).le.trans k)).increment h k win dep
  cross {p j B C} _ _ _ h k _ :=
    (hs.cluster hg (B.mass_pos.le.trans k.le) p).cross (j := j)
      (by rwa [BotPlaces.prime]) (short ..) k.le

public lemma seated [ScalarOffset] :
    s.Seated A S r ∧ s.BoxValid A.P r ∧ (t).Cheap 100 := by
  have h := hs.scalar_box hg
  have hp := BotPlaces.valid hg
  refine ⟨⟨hg, hs, ⟨h.complete_laws hp, hp⟩, h.complete_ev hp⟩, h, fun B w => ?_⟩
  obtain ⟨v,hv⟩ := exists_gt B.mass
  have bd := hs.scalar_quote hg (B.mass_pos.le.trans hv.le) B
  have nb := ((EReal.bot_lt_coe _).trans_le bd).ne'
  rw [← EReal.coe_toReal (Bundle.d_ne_top _ _) nb, EReal.coe_le_coe_iff] at bd
  rw [h.complete_deg hp B w hv]
  change -_ ≤ r * _ * _
  linarith only [bd]

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
