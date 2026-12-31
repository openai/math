module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Taylor

/-!
# Posting the unposed trial bundle

Passing from aperture Hist to slot histories in MCad. Values on
the life; the convention of extension is not needed. We issue
`Slate`: these are all the bundles dispatched to Main along the
calibration path.

We also set the score and check its credential, downstream,
at the ticket actually chosen.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set FrameRegistration
open Coupon
open scoped FastCol

/-! ## Issuing the slate -/

lemma slot_hours [Scale] [Params] : uIcc 0 Slot.last ⊆ hours := by
  rw [uIcc_of_le Slot.last_pos.le]
  exact Icc_subset_hours

section

variable [Scale] [p : Params] [Coupon] {f : Line} {A : ℝ}

lemma tape_info (h : MovingDomain.LineExtensionBound dial.clock f A) :
    ‖tape f‖ ≤ A ∧ ∀ t ∈ Age.life, tape f t = f t.col := by
  have hf := h.ni.mono slot_hours
  constructor
  · refine MCad.norm_le (fun t => ?_)
    rw [tape, MCad.ofCurve_apply hf]
    exact h.bound (slot_hours (Hyper.clipCol_mem _ _ _))
  · intro t ht
    exact MCad.traces_ofCurve hf t ⟨(during ht).moderate, Icc_subset_uIcc (during_slot ht)⟩

lemma scroll (h : MovingDomain.PathExtensionBound dial.clock f A) : Scroll f A :=
  ⟨h, (tape_info h.val).1, (tape_info h.val).2 _⟩

end

section

variable [Scale] [p : Params] [Rest.Law] {t : Tm}

open Mask

lemma dose (a b : Fields) (h j : Line)
    (ha : ∀ t ∈ Age.life, a t = h t.col)
    (hb : ∀ t ∈ Age.life, b t = j (Slot.warp t.col)) :
    lookFeed (rest a b).1.1.2 t = diffuse h j (Slot.center t.col) 1 t := by
  refine (congrArg (·.1.1.2) (Rest.Law.look a b t)).trans ?_
  have hm {X : Type} [Zero X] {l : Tm} {x y : X} (e : t ∈ Ico l Age.last → x = y) :
      cut l Age.last t x = cut l Age.last t y := by
    unfold cut
    split
    · apply e; assumption
    · rfl
  refine Prod.ext (Prod.ext (hm ?_) (hm ?_)) (Prod.ext rfl (Prod.ext rfl (Prod.ext (hm ?_) rfl)))
  · intro ht
    rw [ha _ ⟨ht.1.trans' (by norm_num), ht.2⟩]
  · intro ht
    exact ha _ ⟨le_trans (by norm_num [Tests.left]) (Tests.left_lt_right.le.trans ht.1), ht.2⟩
  · intro ht
    rw [hb _ ((Age.good.up_lifespan t).mpr ht), during_child ⟨zero_le_one.trans ht.1, ht.2⟩,
      child, ite_eq_left (one_le_col ht)]

variable [Coupon]

lemma dose_draft (c : Code)
    (ha : Scroll (hDot c) (tier 990)) (hb : Scroll (jDot c) (tier 990)) :
    lookFeed (draft c) t = diffuse (hDot c) (bid c).j 0 0 t := by
  rw [draft, feedReads.sub, dose _ _ _ _ (fun _ => ha.value) (fun _ => hb.value),
    dose 0 0 0 0 (by simp) (by simp), sub_eq_iff_eq_add, add_comm]
  simpa using diffuse_shift 0 0 (hDot c) (bid c).j (Slot.center t.col) 1 1 t

end

theorem slate :
    WStep (FarApart Pillar Profile Rest.Law) (: Slate) := by
  filter_upwards with p
  intros
  have hd := Pillar.dial_ok
  have hp := Profile.report hd
  have cheap : 1 ≤ tier 299 := Real.one_le_exp (p.B_pos _).le
  have ext {x} (hx : Stamp x) : MovingDomain.PathExtensionBound dial.clock x.J
    (tier 299) ∧ Mute x.J startup := by
    have q := (Pillar.issued hx).price
    refine ⟨hp.outgoing.add_same (q.j.mono cheap) hd.clock, fun t ht hs => ?_⟩
    rw [Pack.J, Pi.add_apply, Profile.mute t ht hs, zero_add]
    exact q.mute t ht hs
  have h {x} (hx : Stamp x) : Scroll (regular x) (tier 299) :=
    scroll (hp.reg.add_same ((Pillar.issued hx).price.h.mono cheap) hd.clock)
  have j {x} (hx : Stamp x) : Scroll (shadow x) (tier 299) :=
    scroll (hd.warp_pathExtensionBound (ext hx).1)
  refine ⟨h, j, ext, ?_, ?_, ?_⟩
  · intro x hx
    apply um_stay Rest.Law.base
    refine (Rest.Law.lip ..).trans ?_
    rw [sub_zero, sub_zero]
    exact (max_le (h hx).norm (j hx).norm).trans (by trop)
  · exact fun hx _ => dose _ _ _ _ (fun _ => (h hx).value) (fun _ => (j hx).value)
  · intro c t
    have q := (Pillar.column c).price
    exact dose_draft c (scroll q.h) (scroll (hd.warp_pathExtensionBound q.j))

/-!
## Score for the chosen ticket

Regular and exterior histories presented on-slot with their slot
derivatives. Besides reading values, we supply

* the quadratic-remainder bound needed in reading played slots;
* the sharp band charges needed in persistence (GT).
-/

open Score Home MovingDomain ExchangeMoments

section

variable [Scale] [p : Params] [Coupon] [FarApart] [Pillar] {f : Line} {A : ℝ}

lemma quad_life (hf : PathExtensionBound dial.clock f A) :
    Quadratic (tape f) (tape (deriv f)) := by
  have hc := Pillar.dial_ok.clock
  have reg := hf.val.reg hc.sheet
  obtain ⟨B, hb⟩ :=
    ((reg.cds_univ hc.sheet.open_dom [1, 1]).ni.mono slot_hours).interval_bounded
  refine ⟨B, fun t ht u hu => ?_⟩
  rw [(tape_info hf.val).2 _ ht, (tape_info hf.val).2 _ hu, (tape_info hf.dot).2 _ ht]
  have loc (s) (hs : s ∈ uIcc 0 (u.col - t.col)) :
      t.col + s • (1 : 𝓡) ∈ uIcc 0 Slot.last := by
    apply Icc_subset_uIcc
    apply uIcc_subset_Icc (during_slot ht) (during_slot hu)
    simpa using (show Monotone (t.col + ·) from fun _ _ h => add_le_add_right h _).mapsTo_uIcc hs
  rw [mul_comm]
  simpa [dirDerivWithin_one] using reg.quadratic_open hc.sheet.open_dom
    (fun s hs => slot_hours (loc s hs))
    (fun s hs => hb _ (loc s hs))

variable (beacon : ‖dial.beacon‖ ≤ tier 701)
include beacon

lemma window_span {t} (ht : t ∈ Icc 0.002 0.29) : rateGT ≤ dial.clock.span t := by
  have hd := Pillar.dial_ok
  have k : dial.Level 0 t :=
    Dial.level_zero.mpr ⟨Or.inl ht.1, Or.inl (ht.2.trans hd.stop.1)⟩
  change _ ≤ dial.span _
  rw [hd.level_span k, Dial.norm_radius, Slot.beat_zero, norm_one]
  trop [hd.beacon_norm_pos, beacon]

/-- All-edge band, starting at a fog window. `phi_lineExtensionBound` keeps
the Loan price under advancement through as many slots as needed. -/
lemma run_band (n : ℕ) (hf : LineExtensionBound dial.clock f A) (g : Tm → FieldsAt)
    (hg : ∀ t ∈ Age.life, f t.col = g t) : Band n g := by
  induction n generalizing f g with
  | zero =>
    have hc := Pillar.dial_ok.clock
    have hs := (uIcc_subset_Icc (during_slot (lo_life 0)) (during_slot (hi_life 0))).trans
      Icc_subset_hours
    refine band_of_trace (M := A) (Icc_subset_uIcc.trans hs)
      (fun t ht => hg t (band_life _ (Ico_subset_Icc_self ht))) (hf.reg hc.sheet) ?_
    intro t ht
    refine (hf.cjet_clock hc (hs (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))).mono_set
      (fun _ hv => le_trans hv (window_span beacon ?_))
    rw [lo_col, hi_col] at ht
    change t ∈ Ioo 0.02 0.055 at ht
    exact ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
  | succ n ih =>
    have move := Pillar.dial_ok.phi_lineExtensionBound hf
    have a : Band n (fun t => g (Age.dn t)) := by
      refine ih move _ (fun t ht => ?_)
      have lt := (Age.good.dn_lifespan _).mpr ht
      rw [← hg _ ⟨zero_le_one.trans lt.1, lt.2⟩, during_parent ht]
    simpa only [Age.good.dn_up] using a.up

lemma run_ranges (hf : LineExtensionBound dial.clock f A) : Ranges (tape f) :=
  fun n _ => run_band beacon n hf _ (fun t ht => ((tape_info hf).2 t ht).symm)

end

open GaugeSpace

theorem byline :
    WStep (FarApart Pillar HomeReady Slate FinalInsertion.Footage) (Score Valid Script : Scores) := by
  filter_upwards with p
  intros
  have b : ‖dial.beacon‖ ≤ tier 701 := by
    rw [FinalInsertion.Footage.dial]
    change ‖cpowN (1.09 * p.B 700)‖ ≤ _
    trop
  have ha := HomeReady.ready.pack
  let score : Score :=
    ⟨tape (regular address.1), tape (deriv (regular address.1)),
      tape (shadow address.1), tape (deriv (shadow address.1))⟩
  have h := (Slate.h ha).hist
  have j := (Slate.j ha).hist
  have hp : tier 299 ≤ stepFee 540 := by trop
  let valid : Valid :=
    ⟨(tape_info h.val).1.trans hp, (tape_info h.dot).1.trans hp,
      (tape_info j.val).1.trans hp, (tape_info j.dot).1.trans hp,
      quad_life h, quad_life j⟩
  let script : Script :=
    ⟨rfl, fun ht => ⟨(tape_info h.val).2 _ ht, (tape_info j.val).2 _ ht,
      (tape_info h.dot).2 _ ht, (tape_info j.dot).2 _ ht⟩⟩
  exact ⟨score, valid, script, run_ranges b h.val, run_ranges b h.dot, run_ranges b j.val⟩

/-!
## Fog at nominal score

On-pulse cancellation is exact, not to residual.
-/

open AmbientField

theorem chalk :
    WStep (Dock Vent Script HomeReady) (: Blackboard) := by
  filter_upwards with p
  intros
  constructor
  intro t ht
  have l : t ∈ Age.life := band_life 0 (Ico_subset_Icc_self ht)
  unfold Read.black
  dsimp only
  rw [Dock.fog HomeReady.ready.pack t ht, (Script.reads l).1, sub_self, map_zero]

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
