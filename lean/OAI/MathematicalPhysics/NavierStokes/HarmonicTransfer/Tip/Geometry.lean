module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Vertical
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Horizontal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Program
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Node

/-!
# Completing the geometry theorem

Itinerary has horizontal then vertical visits. We apply the tests
proved in the respective files, using the seat condition as the junction
specification. At entry to the vertical stage we hardwire cap flag False
(agrees with the usual test for seat inputs).

Now by the itinerary criterion the geometry program from `Program`
works for arbitrary admissible feeds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Filter Topology Stretch
variable [Scale] [Params]

def visitH (T : Turn) (E : 𝓡) : Visit where
  m := 1
  posn := T.stop E
  back := T.bw false 1 E
  cap _ := False

def visitV (T : Turn) (E : 𝓡) : Visit where
  m := rim true E
  posn x := T.seatAt E (T.stop maxExp x)
  back := T.bw false 1 maxExp ∘ T.bw true 1 E
  cap x := E ≠ 1 ∧ T.flag E (T.stop maxExp x)

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

lemma initial : T.visitH 1 = Visit.initial :=
  Visit.ext rfl (funext h.stop_one) (funext (h.bw_self le_rfl false)) rfl

lemma junction : T.visitH maxExp = T.visitV 1 := by
  apply Visit.ext <;>
    simp [visitH, visitV, h.seat_one, rim_one, Function.comp_def, h.bw_self le_rfl]

lemma trackH (s : Schedule) :
    T.Track (T.program false s) (fun i => T.visitH (s.e i)) where
  radius := rfl
  m _ := rfl
  ready i := by
    have e := s.one i
    have l := s.le i
    refine ⟨zero_lt_one, norm_one.le, rim_ge e l false,
      h.bw_fw le_rfl e false, h.fw_bw le_rfl e false, h.regular_bw le_rfl e false,
      T.bw_act false _ _, fun _ _ => Iff.rfl, ?_, ?_, ?_, fun _ _ _ m _ => h.stop_probe e m l⟩
    · rintro x ⟨_, _, m⟩
      exact (h.stop_seat e m l).post h
    · rintro x ⟨_, _, m⟩
      have k := h.stop_return le_rfl e m l
      rw [h.stop_one] at k
      exact k
    · rintro x y ⟨_, _, m⟩ ⟨_, _, n⟩
      exact h.stop_neighbors e m l n
  follows {i j} ij := by
    rw [program_back _ _ _ ij]
    refine ⟨?_, fun _ _ => id⟩
    rintro x ⟨_, _, m⟩
    exact h.stop_return (s.one i) (s.mono ij) m (s.le j)

lemma joint_seat {x} (a : T.admits x) : T.Seat (T.stop maxExp x) :=
  let ⟨_, _, m⟩ := a
  h.stop_seat maxExp_big m le_rfl

lemma cap_iff (E) {x} (a : T.admits x) :
    (T.visitV E).cap x ↔ T.flag E (T.stop maxExp x) :=
  ⟨And.right, fun c => ⟨by rintro rfl; exact h.no_flag (h.joint_seat a) c, c⟩⟩

lemma readyV {E} (e : 1 ≤ E) (l : E ≤ maxExp) : T.Ready (T.visitV E) where
  m_pos := rim_pos e true
  m_le := (norm_mono (rim_pos e true).le (rim_le e true)).trans_eq norm_one
  m_ge := rim_ge e l true
  left x := by
    change T.bw false 1 maxExp (T.bw true 1 E (T.fw true 1 E (T.fw false 1 maxExp x))) = x
    rw [h.bw_fw le_rfl e, h.bw_fw le_rfl maxExp_big]
  right y := by
    simp only [visitV, Function.comp_apply, stop, seatAt,
      h.fw_bw le_rfl maxExp_big, h.fw_bw le_rfl e]
  reg := (h.regular_bw le_rfl maxExp_big false).after (h.regular_bw le_rfl e true)
  equiv g x := by simp only [visitV, Function.comp_apply, bw_act]
  cap_equiv g x := by simp only [visitV, stop, fw_act, flag_act]
  post _ a := by
    rw [h.cap_iff E a]
    exact h.seat_post e (h.joint_seat a) l
  ret x a := by
    have s := h.joint_seat a
    obtain ⟨_, _, m⟩ := a
    have r := h.stop_return le_rfl maxExp_big m le_rfl
    rw [h.stop_one] at r
    have t := h.seat_return le_rfl e s
    rw [h.seat_one] at t
    exact r.trans s.toSpot t
  star x y a b := by
    rw [h.cap_iff E a, h.cap_iff E b]
    refine h.seat_neighbors e (h.joint_seat a) (h.joint_seat b) ?_
    obtain ⟨_, _, m⟩ := a
    obtain ⟨_, _, n⟩ := b
    exact h.stop_neighbors maxExp_big m le_rfl n
  probe x _ _ m c :=
    h.seat_probe e (h.joint_seat ⟨_, _, m⟩) (h.regular_bw le_rfl maxExp_big false)
      (h.final_loudX m) (h.stop_loudZ maxExp_big m le_rfl)
      (mt (h.cap_iff E ⟨_, _, m⟩).mpr c)

lemma trackV (s : Schedule) :
    T.Track (T.program true s) (fun i => T.visitV (s.e i)) where
  radius := rfl
  m _ := rfl
  ready i := h.readyV (s.one i) (s.le i)
  follows {i j} ij := by
    rw [program_back _ _ _ ij]
    refine ⟨fun _ a => h.seat_return (s.one i) (s.mono ij) (h.joint_seat a), fun x a => ?_⟩
    rw [h.cap_iff _ a, h.cap_iff _ a]
    exact h.flag_mono (s.one i) (s.mono ij) (h.joint_seat a)

lemma arrival : T.Arrival (T.visitV maxExp) T.profile where
  fits _ a := h.profile_fits (h.joint_seat a)
  gap _ a := h.final_depth (h.joint_seat a)
  bulk x _ _ m l := by
    have s := h.joint_seat (x := x) ⟨_, _, m⟩
    have bright := h.not_black s l
    exact ⟨fun c => bright c.2.1, h.seat_loudX maxExp_big s
      (h.regular_bw le_rfl maxExp_big false) (h.final_loudX m bright)⟩

/-- Pointwise nominal stretch itinerary, contributions of
`Program`, `Horizontal`, and `Vertical`. -/
theorem itinerary : ∃ g u v, T.Itinerary g u v := by
  obtain ⟨s, k⟩ := Schedule.exists_fits h false
  obtain ⟨r, m⟩ := Schedule.exists_fits h true
  refine ⟨⟨T.program false s, T.program true r, T.profile⟩,
    (T.visitH ∘ s.e), (T.visitV ∘ r.e),
    h.program_h k, h.program_v m, h.width, h.trackH s, h.trackV r, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, s.start, h.initial]
  · show T.visitH (s.e s.n) = T.visitV (r.e 0)
    rw [s.last, r.start, h.junction]
  · show T.Arrival (T.visitV (r.e r.n)) T.profile
    rw [r.last]
    exact h.arrival

end Good
end HarmonicTransfer.Tip.Turn

namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set

/-- Tip geometry theorem. -/
theorem geometry [Scale] [Params] [FarApart] {T : Turn} (h : T.Good) :
    ∃ g : Geometry, g.Good T :=
  let ⟨_, _, _, i⟩ := h.itinerary
  ⟨_, i.good⟩

/-! ## Construction steps -/

theorem chooseLayout : WStep (FarApart TurnOK) (Layout : LayoutOK) := by
  filter_upwards with p
  intros
  obtain ⟨g, hg⟩ := geometry TurnOK.good
  let l : Layout := ⟨g⟩
  exact ⟨l, ⟨hg⟩⟩

theorem choosePattern : WStep (LayoutOK FeedOK) (Pattern : PatternOK) := by
  filter_upwards with p
  intros
  obtain ⟨h, v, hv⟩ := LayoutOK.good.adaptable _ FeedOK.good
  let t : Pattern := ⟨h, v⟩
  exact ⟨t, ⟨hv⟩⟩

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
