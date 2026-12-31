module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Credentials
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Aura CapsuleExposure ReturnCalibration Concert
open scoped FastCol

section
variable [Scale] [p : Params]

section

def bell (v : Bell.X) (t : Hyper ℝ) := SolX.evalLift (SmTime.trace v t)
abbrev broad := Real.exp (-p.S 143)
abbrev mat := (budget .late)⁻¹

variable [Width] [Gates]

/-- Given the whole movement (entry–flash–exit), upgrade both the
through-movement tape and the storage shelves. No dependencies on
the rest of the year, any other age or even actual linkage of these
three sections. The width input is broad enough to replay the charge
at every age while taking advantage of wider time rates in the
calibration assays. -/
class Room : Prop where
  matting {w a b c R} : Triple w a b c → R ∈ Icc rateGT broad →
    w.1 ∈ locker _ 0.020 0.055 →
    Warp 0.020 0.055 R mat (bell w.1) →
    WarpFee 0.020 0.055 R mat (screen (a + b + c)) (budget .late) ∧
    (∀ t, 0.055 ≤ t → SmTime.trace (a + b + c) t = 0) ∧
    ((w, a, b, c) : PVM.X) ∈ Shelf.minus

end

/-!
## Piece of playback
-/

local notation "Tape" => RepresentativeSequence (ℝ → R3 → R3)

/-- The tape is blank off the piece and plays the raw record within. -/
structure Piece (a b : Hyper ℝ) (u : Tape) (f : Fax.X) : Prop where
  span : Span a b
  zero {t} : t ∉ Ico a b → SmTime.trace f t = 0
  copy : Copies a b u (screen f)

section
variable {a b c : Hyper ℝ} {u : Tape} {f g : Fax.X}

theorem Piece.before (h : Piece a b u f) {t} (ht : t < a) :
    SmTime.trace f t = 0 :=
  h.zero fun he => ht.not_ge he.1

theorem Piece.after (h : Piece a b u f) {t} (ht : b ≤ t) :
    SmTime.trace f t = 0 :=
  h.zero fun he => ht.not_gt he.2

theorem Piece.add (h : Piece a b u f) (k : Piece b c u g) : Piece a c u (f + g) := by
  have hab := h.span.lt.le
  have hbc := k.span.lt.le
  refine ⟨⟨h.span.left, k.span.right, h.span.pos.trans k.span.pos⟩, ?_, ?_⟩
  · intro t ht
    rw [map_add, MCad.add_apply, h.zero, k.zero, zero_add]
    · exact fun ht' => ht ⟨hab.trans ht'.1, ht'.2⟩
    · exact fun ht' => ht ⟨ht'.1, ht'.2.trans_le hbc⟩
  · intro t ht x X hx
    rw [screen, map_add, MCad.add_apply]
    rcases lt_or_ge (Hyper.mk t) b with he | he
    · rw [k.before he, add_zero]
      exact h.copy ⟨ht.1, he⟩ hx
    · rw [h.after he, zero_add]
      exact k.copy ⟨he, ht.2⟩ hx

/-- Split a whole-record receipt to store any one piece. -/
private theorem Receipt.store {P R : ℝ} (h : Receipt a b u P R)
    (hr : rateGT ≤ R) (hw : widthGT ≤ P⁻¹) ⦃l r f⦄
    (hf : Piece l r u f ∧ Spare f) (hl : a ≤ l) (hb : r ≤ b) :
    f ∈ locker _ l r := by
  obtain ⟨_, seen, warp⟩ := h.paid
  have sub : Stringer l r a b := ⟨hf.1.span, h.span, hl, hb⟩
  have price := (warp.shrink hr hw).restrict rateGT_pos.le sub
  exact Tucked.mem ⟨hf.1.span, hf.2, fun _ => hf.1.zero,
    (price.congr hf.1.span (hf.1.copy.unique (fun _ ht => seen (sub.ico ht)))).warp⟩

omit p in
theorem fixed_short {s t : ℝ} (hst : s < t) : Short (Hyper.std s) (Hyper.std t) where
  left := Hyper.moderate_std _
  right := Hyper.moderate_std _
  pos := by rw [Hyper.col_std, Hyper.col_std, fixed_lt]; exact hst
  unit := by rw [Hyper.col_std, Hyper.col_std, ← fixed_sub]; exact norm_fixed_le _

theorem piece {ph : ResponseSwitch.Phase} {m : Movement} {w : Reel}
    (h : Echo ph m w f) :
    Piece (Hyper.std (Movement.start ph m)) (Hyper.std (Movement.finish ph m))
      (w.echo (clearance ph)) f ∧ Spare f := by
  obtain ⟨g, hg, spare, he⟩ := h.plays
  refine ⟨⟨(fixed_short (spacing ph m).1).toSpan, h.zero, ?_⟩, _, hg, spare⟩
  intro t ht x X hx
  refine (SolX.evalLift_represents (by decide) (SmTime.trace_at hg (t := Hyper.mk t) rfl) hx).congr ?_
  have here : Ev i, t i ∈ Movement.slot ph m := raw_Ico.mp ht
  filter_upwards [he, here] with i h0 hi
  exact congrFun (h0 _ hi) _

end

/-! ## Book upgrade -/

omit p in
theorem eval_zero {m : ℕ} {L : RepresentativeSequence ℝ} (hm : 1 ≤ m) (x) :
    SolX.evalLift (0 : SolX.ModelField m L) x = 0 :=
  map_zero (SolX.evalMap hm x)

theorem bell_zero : bell 0 = fun _ _ => 0 := by
  funext t x
  rw [bell, map_zero, MCad.zero_apply, eval_zero (by decide)]

theorem dark_bell {a b : Hyper ℝ} {R S : ℝ} :
    Warp a b R S (bell 0) := by
  rw [bell_zero]
  exact Warp.const 0

section
variable [Overture]

theorem book_sees {ph : ResponseSwitch.Phase} {s t : ℝ} {w : Reel} {v} {b : Bell.X} {g}
    (h : Book ph s v w) (hv : Represents v b) (hs : s ≤ t)
    (hg : AmbientField.Records g (fun _ => Icc (Movement.start ph .entry) t)
      (fun i => (score ph i).H)) (h0 : Movement.start ph .entry < s) :
    Copies (Hyper.mk w.a) (Hyper.mk w.b) w.H (fun u x => g u.col x + bell b u x) := by
  intro u hu x X hx
  have span : Short (Hyper.mk w.a) (Hyper.mk w.b) := by
    rw [h.start, h.finish]; exact fixed_short h0
  have ho := raw_Ico.mp hu
  have live : Ev i, u i ∈ Icc (Movement.start ph .entry) t := by
    rw [h.start, h.finish] at ho
    exact ho.mono fun _ hi => ⟨hi.1, hi.2.le.trans hs⟩
  refine ((hg (Hyper.projectsTo_mk.mp (span.mod hu).represents) live hx).add
    (SolX.evalLift_represents (by decide) (SmTime.trace_at hv (t := Hyper.mk u) rfl) hx)).congr ?_
  filter_upwards [ho, h.climate] with i hi ei
  rw [ei _ hi]
  rfl

/-- Upgrade a book if the (campaign-dependent) bell already has Warp. -/
private theorem book_upgrade [Moment] {ph : ResponseSwitch.Phase} {s t : ℝ} {a d : Hyper ℝ}
    {R : ℝ} {w : Reel} {v} {b : Bell.X} {g} {C}
    (h : Book ph s v w) (hv : Represents v b) (hs : s ≤ t) (h0 : Movement.start ph .entry < s)
    (left : Hyper.std (Movement.start ph .entry) = a) (right : Hyper.std s = d)
    (hk : AmbientField.Gentle g C)
      (hg : AmbientField.Records g (fun _ => Icc (Movement.start ph .entry) t)
      (fun i => (score ph i).H))
    (hb : Warp a d R (budget ph)⁻¹ (bell b))
    (n : Terms (budget ph) R (clearance ph)) (hw : R ≤ C⁻¹) (hc : (budget ph)⁻¹ ≤ C⁻¹) :
    Receipt a d (w.echo (clearance ph)) (budget ph) R := by
  have ha : Hyper.mk w.a = a := by rw [h.start]; exact left
  have hd : Hyper.mk w.b = d := by rw [h.finish]; exact right
  have st : Short a d := by rw [← left, ← right]; exact fixed_short h0
  have sky := book_sees h hv hs hg h0
  rw [ha, hd] at sky
  exact Moment.collect h.logs h.fees ha hd st n sky
    (((ambient_warp st ⟨n.rate.le, hw⟩ hk.reg hk.jet).shrink le_rfl hc).add hb)

end

/-! ## Storing both shelves -/

section

variable [HarmonicTransfer.FarApart]

theorem main_terms : Terms (budget .early) (Real.exp (-p.S 208)) (clearance .early) :=
  Terms.radius (by tfast) (by tfast) (by tfast) (by tfast) (by tfast)

variable [Overture] [PressureFeedback.Cage.Cloud] [AmbientField.Front]
variable [Moment]
variable [Width] [Gates] [Claims]

private theorem room : Room := by
  constructor
  intro x a b c R hc hr hm hb
  obtain ⟨v, hv⟩ := exists_represents x.1
  obtain ⟨w, h, ha, hb', hc⟩ := Claims.minus hc v hv
  have pa := piece ha
  have pb := piece hb'
  have pc := piece hc
  simp only [Movement.start, Movement.finish, Hyper.std_ofScientific] at pa pb pc
  have n : Terms (budget .late) R (clearance .late) :=
    Terms.radius (by tfast) (lt_of_lt_of_le (by tfast) hr.1)
      ((mul_le_mul_of_nonneg_right hr.2 (by tfast)).trans_lt (by tfast))
      (by tfast) (by tfast)
  obtain ⟨g, hk, hg⟩ := AmbientField.Front.fog
  rw [show (0.02 : ℝ) = 0.020 from by norm_num] at hg
  have receipt := book_upgrade h hv le_rfl (by norm_num [Movement.start])
    (Hyper.std_ofScientific ..) (Hyper.std_ofScientific ..) hk hg hb n
    (hr.2.trans (by tfast)) (by tfast)
  have store := receipt.store hr.1 (by tfast)
  -- Also give the full warp through cuts.
  have play := (pa.1.add pb.1).add pc.1
  exact ⟨receipt.use play.copy, fun _ => play.after, ⟨hm, trivial⟩,
    store pa le_rfl (by norm_num), store pb (by norm_num) (by norm_num),
    store pc (by norm_num) le_rfl⟩

private theorem lined [Room] : Lined := by
  constructor
  · intro _ _ _ h
    exact (Room.matting h ⟨by tfast, le_rfl⟩ (Submodule.zero_mem _) dark_bell).2.2
  · intro a b hp
    obtain ⟨w, h, ha, hb⟩ := Claims.start hp rfl (fun _ => 0) Represents.zero
    have pa := piece ha
    have pb := piece hb
    simp only [Movement.start, Movement.finish, Hyper.std_ofScientific] at pa pb
    obtain ⟨g, hk, hg, -⟩ := AmbientField.Front.main
    rw [show (0.13 : ℝ) = 0.130 from by norm_num] at hg
    have receipt := book_upgrade (t := 0.18) h Represents.zero
      (by norm_num) (by norm_num [Movement.start])
      (Hyper.std_ofScientific ..) (Hyper.std_ofScientific ..) hk hg dark_bell main_terms
      (by tfast) (by tfast)
    have store := receipt.store (by tfast) (by tfast)
    exact ⟨⟨Submodule.zero_mem _, trivial⟩, store pa le_rfl (by norm_num),
      store pb (by norm_num) le_rfl⟩

end

end

theorem mattingStep [Moment] :
    WStep (HarmonicTransfer.FarApart Overture
      PressureFeedback.Cage.Cloud AmbientField.Front Width Gates Claims)
      (Room : Lined) := by
  filter_upwards
  intros
  let := room
  exact ⟨room, lined⟩

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
