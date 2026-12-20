module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Visual
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Rates
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Step
public import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldPrice
import OAI.NumberTheory.BSD.RADCOM.C04.First.RadBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

/-!
# Pricing vertical events
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First Tape Filter Set C04.FA OAI.NumberTheory.HeckeWeil.AR

/-- Clipping all field prices to a common rate. -/
structure Ceiling (E : Curve) (C D : ℝ) : Prop where
  jet : 3 * E.jetC + 1 ≤ D
  field (k : ℕ) (B : Box) : C * B.h * (fieldLog (E.packetField k) + Real.log (2/B.ell)) ≤
    D * (k+1) * B.allowance

variable {E : Curve} {C D : ℝ}

lemma Ceiling.pos (c : Ceiling E C D) : 0 < D :=
  lt_of_lt_of_le (by have := E.jetC_nonneg; positivity) c.jet

lemma exists_ceiling [OAI.NumberTheory.RankCircuits.PlaceAPI] [Curve.PacketFields] (E : Curve) (C : ℝ) :
    ∃ D, Ceiling E C D := by
  obtain ⟨r,hr⟩ := E.packet_fieldLog
  have hr0 : 0 ≤ r := by simpa using (fieldLog_nonneg _).trans (hr 0)
  let D := max (3 * E.jetC + 1) (|C| * (r+1))
  refine ⟨D, le_max_left .., fun k B => ?_⟩
  let s := Real.log (2/B.ell)
  have hs : 1 < s := one_lt_log B
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have h : fieldLog (E.packetField k) + s ≤ r * (1 + k) * s + (1+k) * s :=
    add_le_add ((hr k).trans (le_mul_of_one_le_right (by positivity) hs.le))
      (le_mul_of_one_le_left hs0 (by simp))
  calc
    _ ≤ |C| * B.h * (r * (1 + k) * s + (1+k) * s) :=
      mul_le_mul (by gcongr; exact le_abs_self _ ) h
        (add_nonneg (fieldLog_nonneg _) hs0) (by positivity)
    _ = (|C| * (r+1)) * (k+1) * (B.h * s) := by ring
    _ ≤ D * (k+1) * (B.h * s) := by gcongr; exact le_max_right ..

lemma rate_nonneg {a d : ℝ} (P : E.Point KB) (hd : 0 ≤ d) (ha : d ≤ a) :
    0 ≤ Jet.rate E a P d := add_nonneg (mul_nonneg (hd.trans ha) (E.height_nonneg P))
      (mul_nonneg E.jetC_nonneg (jetErr_nonneg hd ha))

namespace Page.Valid

variable [JetRowThm] {T : First} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Page T E ι} (hp : p.Valid) {B : Box} {w : ℝ} {U : Event ι}
variable {P : ι → E.Point KB}

include hp

lemma expense (hc : Ceiling E C D) (price : T.Price C) {k}
    (sub : E.packetField k ≤ T.K) (c : Gal((E.packetField k)/ℚ))
    (hw : B.mass ≤ w) (hP : ∀ i, P i ∈ E.rational T.K) (hU : Desc U)
    {I : Finset ι} (rd : ReadsOnly U ↑I)
    {d} (hd : 0 ≤ d) (ha : d ≤ p.span) (hwth : Within B.h p.span U ↑I d) :
    let s := ∑ i ∈ I, Jet.rate E (p.span i) (P i) (d i)
    let x := p.event w B (colorsOver T c) (fun _ => P) U
    (p.A w).eht x ≤ ENNReal.ofReal (len x * (boxRate D k B w + B.avgNu * s)) := by
  intro s x
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => rate_nonneg _ (hd i) (ha i)
  unfold x event
  simp only [mem_colorsOver sub]
  refine (price.paint (E.imag_le_packetField k) sub c hw hs (hp.portrait hP hU _) ?_).trans ?_

  · intro u hu
    exact ⟨_,_,hp.small_slice _ _ hP ha (fun n y hy =>
      hwth u hu _ ((p.slot n).ages_indoor hp.pos y) hy),
      .of_forall fun n => congrFun (p.slice_none rd P u) n⟩
  · rw [mul_assoc, boxRate, ← mul_add, add_right_comm w _ s]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hc.field k B)) B.avgNu_pos.le) (len_nonneg _))

lemma expense_full (hc : Ceiling E C D) (price : T.Price C) {k}
    (sub : E.packetField k ≤ T.K) (c : Gal((E.packetField k)/ℚ))
    (hw : B.mass ≤ w) (hP : ∀ i, P i ∈ E.rational T.K) (hU : Desc U)
    {I : Finset ι} (rd : ReadsOnly U ↑I) :
    let s := ∑ i ∈ I, Jet.rate E (p.span i) (P i) (p.span i)
    let x := p.event w B (colorsOver T c) (fun _ => P) U
    (p.A w).eht x ≤ ENNReal.ofReal (len x * (boxRate D k B w + B.avgNu * s)) :=
  hp.expense hc price sub c hw hP hU rd (fun i => (hp.pos i).le) le_rfl
    fun _ _ _ hy _ i _ => (hy i).2.le

variable [T.Valid]

variable (hw : B.mass ≤ w) (S : Set T.Color)
variable (hP : ∀ i, P i ∈ E.rational T.K) (hU : Desc U)
include hw hP hU

lemma len_desc :
    len (p.event w B S (fun _ => P) U) =
      Nat.card S * (B.ell * ∫ u in Ioc 0 B.h, (p.rows P U u).ratio) :=
  (p.slot_indep hw).len_biSup_const S
    (fun g _ => hp.rows_inside hw (named_const hP) hU g)
    (fun g _ => T.len_paint hw g (hp.portrait hP hU _))

lemma hom_desc (I) (hI : I ≤ B.band) :
    let x := p.event w B S (fun _ => P) U
    I.ell / B.ell * len x ≤ len (x ⊓ T.slots p.dim w (B.withBand I)) := by
  have hw' := (Box.mass_le_mass (B.withBand_le hI)).trans hw
  refine le_trans ?_ (len_mono (inf_le_inf le_rfl (show p.packet w (B.withBand I) S ≤ _ from
    iSup₂_le fun g _ => le_iSup (T.slot _ _ _) g)))
  rw [hp.event_restrict hw (B.withBand_le hI) Subset.rfl (named_const hP) hU,
    hp.len_desc hw S hP hU, hp.len_desc hw' S hP hU, Box.h_withBand, Box.band_withBand]
  apply le_of_eq
  field_simp


lemma step_desc {s} (hs : 0 ≤ s) (q) :
    T.Step q s (p.event w B S (fun _ => P) U) (p.event (w+s) B S (fun _ => P) U) where
  map := by
    simp only [event, Pull.map_iSup]
    exact iSup_congr fun g => iSup_congr fun _ => T.rad_paint q hs hw le_rfl g (hp.portrait hP hU _)
  len := by
    rw [hp.len_desc hw S hP hU,
      hp.len_desc (hw.trans (le_add_of_nonneg_right hs)) S hP hU]

end Page.Valid

end OAI.NumberTheory.BSD.RADCOM.Jet
