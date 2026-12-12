module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Pressure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Good
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase

/-!
# Tag pressure comparison

The input is a finite family of simple masks, eligible for
lowering according to tag certificates. We exchange masks one
at a time (on both the thermal and cold sides). The new phases
preserve goodness of the weight by `PhaseLaw`. Induction on the
size of the family now gives the pressure comparison.

This file proves `tagPressure` (cf. "Tag pressure inequality").
* We only seek o(1), still uniform over prices.
* No finiteness assumption on pressure.
* We state it for normalized pressure. This is equivalent since
  all dummies agree.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose Pressure.Exchange

variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}

private lemma Bose.Embeds.eligible
    {T : Bose R L X} {U : Bose R L Y} {f : X → Y}
    (h : T.Embeds U f) {z : Signal R L X} {F : SimpleMask}
    {n : ℕ} (he : T.Eligible p z F n) :
    U.Eligible p (Signal.rename f z) F n := by
  obtain ⟨l, δ, ht, hδ, hg⟩ := he.gap
  exact ⟨h.read he.read, he.neg, he.small, l, δ, h.tag ht, hδ, hg⟩

namespace LocalData

/-! ## Why the new phase gives a good weight -/

section

variable (D : LocalData R K p) (T : Bose R L X) (F : SimpleMask) (n : ℕ)

-- Swapped system, with fresh row U. Use with D.phaseWeight n.
private def swapped : Bose R L (X ⊕ Unit) :=
  T.phaseSide (D.loweredDual n F.head) (fun y => D.loweredDual n (F.row y))

private lemma embeds_swapped : T.Embeds (D.swapped T F n) Sum.inl :=
  (T.embeds_addRows _).trans (embeds_addTaps ..)

-- U is read by taps on the dual of the lowered profile.
private lemma tapped_swapped :
    ∃ g, (D.swapped T F n).Tapped (Signal.var (.inr ())) g ∧
      ∀ x, n * D.beta - g (-x) ≤ F.profile x := by
  let a (y : Option F.Y) := D.loweredDual n (y.elim F.head F.row)
  refine ⟨finSup (fun y => (a y).pl), Tapped.finSup ?_, fun x => ?_⟩
  · intro y
    apply Taps.tapped
    cases y with
    | none => exact Taps.row (T := D.swapped T F n) (.inr ())
    | some y => exact taps_addTaps _ _ _ y
  · have h (y : Option F.Y) :
        n * D.beta - y.elim F.head F.row x ≤ finSup (fun y => (a y).pl) (-x) :=
      (D.loweredDual_neg n (y.elim F.head F.row) x).symm.le.trans
        (le_finSup (fun y => (a y).pl) y (-x))
    rw [F.le_profile]
    exact ⟨sub_le_comm.mp (h none), fun y => sub_le_comm.mp (h (some y))⟩

private lemma good_swapped [PhaseLaw] [Fact p.Prime] [CharZero K] [Finite X] [Finite L]
    {z : Signal R L X} (he : T.Eligible p z F n)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good (D.swapped T F n) (D.phaseWeight n z w) := by
  obtain ⟨l, δ, ht, hδ, hgap⟩ := he.gap
  obtain ⟨g, hu, hg⟩ := D.tapped_swapped T F n
  have emb := D.embeds_swapped T F n
  refine PhaseLaw.phase (hw.rename emb) (emb.tag ht) he.small hu
    (Signal.Vanishes.var _) ⟨δ, hδ, fun x => ?_⟩
  linear_combination hg x + hgap x

end

/-! ## Exchanging one member of a family of masks -/

variable [Finite X] [Finite L] [Finite ι]

section reorder

variable (T : Bose R L X) (w : BoseWeight K L X) (M : ι → Mask) (z : ι → Signal R L X)
    (P : Pricing R K) (t : ℝ)

private def familyPress : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w)

variable [Bose.Law] {t} (ht : 0 < t)

include ht

-- Isolate one mask on top of the remaining family.
private lemma peel (i : ι) (a : Pair) (ha : ∀ j, (M i).head j = a)
    (he : ∀ y, IsEmpty ((M i).J y)) :
    familyPress T w M z P t =
      ((T.masks (fun k : {k // k ≠ i} => M k) (fun k => z k)).maskSide a
        (M i).row (Signal.rename Sum.inl (z i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [familyPress, T.press_masks_split P ht w M z i]
  apply (Law.at_scale P ht).press_yoneda_id
  intro Y _ V f _
  rw [mask, maskSide, addTaps_embeds_iff, addTap_embeds_iff]
  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]

-- Move that exchange system through the remaining family.
-- Same Yoneda argument and row swap as press_masks_masks_comm.
private lemma press_swap_comm [CharZero K] (D : LocalData R K p)
    (F : SimpleMask) (n : ℕ) (x : Signal R L X) :
    (D.swapped (T.masks M z) F n).press P t
      (D.phaseWeight n (Signal.rename Sum.inl x) (BoseWeight.rename Sum.inl w)) =
    familyPress (D.swapped T F n) (D.phaseWeight n x w) M
      (fun i => Signal.rename Sum.inl (z i)) P t := by
  let e := swapRight X (Σ i, (M i).Y) Unit
  unfold familyPress
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · simp only [phaseWeight, map_mul, BoseWeight.rename_rename,
      D.rename_phase n ((Signal.Vanishes.var _).mul_left _),
      Signal.rename_var, Signal.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    unfold swapped phaseSide
    rw [addTaps_embeds_iff, addRows_embeds_iff h,
      masks_embeds_iff (h.comp Sum.inl_injective), masks_embeds_iff hf,
      addTaps_embeds_iff, addRows_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, Signal.rename_var, and_assoc]
    exact and_congr_right' (and_comm.trans and_assoc)

end reorder

variable [Fact p.Prime] [CharZero K] [Mask.Law]

section step

variable (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι)

private lemma step_hot (he : T.Eligible p (z i) (F i) (n i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop, ∀ P H, D.Admissible t P H →
      familyPress T w (fun k => (F k).mask) z P t ≤
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => (F k).mask)
        (fun k => Signal.rename Sum.inl (z k)) P t + ε := by
  intro ε hε
  have emb := T.embeds_masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  have hx := D.exchange_hot (F i).head _ (n i) (emb.read he.read) he.neg (F i).head_lt
    (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t ht P H ha
  rw [peel _ _ _ _ _ ha.pos i (F i).head (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact ht P H ha

private lemma step_cold {t : ℝ} {P H : Pricing R K} (ha : D.Admissible t P H) :
    familyPress T w (fun k => D.lower (F k) (n k)) z H t =
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => D.lower (F k) (n k))
        (fun k => Signal.rename Sum.inl (z k)) H t := by
  let a := (D.lower (F i) (n i)).head ()
  rw [peel _ _ _ _ _ ha.pos i a (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact exchange_cold ha _ a _ (n i) _ _

end step

/-! ## Induction -/

variable [PhaseLaw] {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}

private lemma raw (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (familyPress T w (fun i => (F i).mask) z)
      (familyPress T w (fun i => D.lower (F i) (n i)) z) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι X with
  | h c ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact Rel.mono hw.balanced
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).le)
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).ge)
    | inr h =>
      obtain ⟨i⟩ := h
      have hw' := D.good_swapped T (F i) (n i) (he i) hw
      have emb := D.embeds_swapped T (F i) (n i)
      have hlt : Nat.card {k // k ≠ i} < c := by
        rw [← hc]
        exact Finite.card_subtype_lt fun h => h rfl
      have hnext := ih _ hlt hw' (fun k : {k // k ≠ i} => Signal.rename Sum.inl (z k))
        (fun k => F k) (fun k => n k) (fun k => emb.eligible (he k)) rfl
      exact (hnext.trans_left (D.step_hot T w z F n i (he i))).mono
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ ha => (D.step_cold T w z F n i ha).ge)

/-- Thermal-to-cold comparison, with lowering authorized by tags. -/
public theorem tagPressure (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (fun P t => T.normPress P t (fun i => (F i).mask) z w)
      (fun H t => T.normPress H t (fun i => D.lower (F i) (n i)) z w) := by
  have hd (i : ι) (t : ℝ) : (D.lower (F i) (n i)).dummy t = (F i).mask.dummy t := by
    simp [lower, Mask.dummy]
  simp only [normPress, hd]
  exact (raw hw z F n he).sub (fun t => ∑ᶠ i, (F i).mask.dummy t)

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
