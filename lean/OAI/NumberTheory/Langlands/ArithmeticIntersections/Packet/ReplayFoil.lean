module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Side.ReplayZip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWk

/-!
# Replay via foil frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise
open Filter

variable {S : Space} {k : ℕ} {r : Set Wire} {B : ZIdx → Ivl S}

def Foil.frame (_ : Foil k r B) (n : ZIdx) : FrameSum S (Side.Knob k n) :=
  Classical.epsilon fun F => F.Good Cut.unit.ivl (fun _ => B n) ∧ Supports r F

lemma Foil.ev_good (f : Foil k r B) :
    ∀ᶠ n in thinU.f, (B n).Bare ∧ (f.frame n).Good Cut.unit.ivl (fun _ => B n) ∧
      Supports r (f.frame n) :=
  f.ev_frame.mono fun _ h => ⟨h.1,Classical.epsilon_spec h.2⟩

namespace Side

lemma frame_eq (i j : Side S k) (er : i.r = j.r) (eB : i.B = j.B) (n) :
    i.foil.frame n = j.foil.frame n := by
  unfold Foil.frame
  rw [er,eB]

def frames : Frames S k where
  F i n := (i.foil.frame n).wk Cut.unit.ivl (fun _ => i.B n) i.I
  good i := by
    filter_upwards [i.foil.ev_good] with n h
    obtain ⟨_,h,s⟩ := h
    simpa only [Ivl.tensor_unit] using h.wk' i.bare
      (i.apart.symm.of_support i.foil.loc
        (.prod (.ivlI .unitK) (.prod (supports_pi.mpr (fun _ => i.foil.supports n)) s)))
  supports i _ hr hi := i.foil.ev_good.mono fun n h =>
    (h.2.2.mono hr).frame_wk (.ivlI .unitK) (fun _ => ((i.foil.supports n).mono hr)) hi
  payload i x hx hd := by
    filter_upwards [i.foil.ev_good] with n h
    obtain ⟨b,h,s⟩ := h
    refine ⟨hx.cyl _, (h.zip_wk_cyl hx i.bare ?_).trans (Ivl.cyl_unit hx)⟩
    exact (i.apart.prod hd).symm.of_support i.foil.loc
      (.prod (.ivlI .unitK) (.prod (supports_pi.mpr (fun _ => i.foil.supports n)) s))
  carry i j er eB _ ha hd := by
    filter_upwards [i.foil.ev_good] with n h
    obtain ⟨b,h,s⟩ := h
    unfold pieces
    rw [← i.frame_eq j er eB, ← eB]
    refine ⟨ha.wk b, (h.zipRel_wk_wk ha Ivl.bare_unit (fun _ => b) i.bare j.bare ?_).trans
      ha.wk_unit⟩
    have e : Apart i.r j.I := er.symm ▸ j.apart
    exact (i.apart.prod (e.prod hd)).symm.of_support i.foil.loc
      (.prod (.ivlI .unitK) (.prod (supports_pi.mpr (fun _ => i.foil.supports n)) s))

end Side
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
