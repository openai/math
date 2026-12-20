module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Ticket
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Chord
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Twist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

@[internal] def loop (i : Pin) : Packet E ⟶ᵢ Tone E :=
  opack fun p => wire p i

theorem loop_lead (j : Marker) : loop (lead j) = note E j := by standardize; rfl

/-- Scalar channel key for a signal on a wire. -/
@[internal] def voice (i : Pin) (p : Pass) : Keys E :=
  bow (loop i) (bar p) (freq p)

theorem voice_rate (i p) (j) :
    rate (voice (E:=E) i p) j = info (Tone E) := by
  rw [rate,voice,bow_val,salt_out]

theorem voice_ok (i p) : Cheap (voice (E:=E) i p) :=
  ⟨by brief, fun j => by rw [voice_rate]; trop [tone_info E, info_nonneg (Tone E)]⟩

theorem voice_zone {s : Ports} {i} (h : i ∈ s) (p) : Uses s (voice (E:=E) i p) := by
  intro j; rw [voice,bow_val]
  refine (salt_keyed ..).of ?_
  standardize with h
  exact fun _ _ e => congrFun e ⟨i,h⟩

theorem voice_cross (p) (i j k l)
    (h : ∀ x : Packet E, wire (crossed i j x) k = wire x l) :
    replay (voice (E:=E) k p) (crossed i j) = voice l p := by
  standardize with h
  funext n
  simp only [Channel.pull,heat,h]

theorem voice_flip (p) (i j) :
    replay (voice (E:=E) i p) (crossed i j) = voice j p :=
  voice_cross _ _ _ _ _ (wire_left i j)

theorem voice_flop (p) (i j) :
    replay (voice (E:=E) j p) (crossed i j) = voice i p :=
  voice_cross _ _ _ _ _ (wire_right i j)

theorem twist_rise [Oven V] (c : Console E V) {k : Keys E}
    {f : HPerm (Packet E)} (b : Broad f) (w : Playable k) :
    c.twist f (c.rise k) = c.rise (replay k f) := c.twist_word b w

/-- Movement doesn't care which wire (via wire swap). -/
theorem voice_echo [Oven V] (c : Console E V) (i j) (p q) :
    Echo snipS (c.rise (voice i p)) (c.rise (voice i q))
      (c.rise (voice j p)) (c.rise (voice j q)) := by
  have h : Broad (crossed (E:=E) i j) := by brief
  simpa only [twist_rise _ h (voice_ok i p).fit, twist_rise _ h (voice_ok i q).fit, voice_flip]
    using (Echo.iso (g:=snipS) (c.twist (crossed i j))
      (c.rise (voice i p)) (c.rise (voice i q))).symm
