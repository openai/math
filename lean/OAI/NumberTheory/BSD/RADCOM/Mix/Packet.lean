module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Back
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

/-!
# Mixed horizontal packets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {T : Tower} {W : Coh} {a : ℕ}
variable (M : Mix T W a) (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ) (P : T.E.dyadic)

/-- Arrow multiplying by a wall at depth r. -/
abbrev wallMult (r : ℚ) :=
  M.mult b Q (r • v.sq) (wall T.E .E v P.val r)

/-- Primal packet: inf of images at all allowable rationals ≤ r. -/
def packet (r : ℝ) : W.G.Cut :=
  meets (W.η.ob (M.obj b Q)).full fun s : {s : ℚ // 0 ≤ s ∧ s ≤ r ∧ b.Fits Q (s • v.sq)} =>
    (M.wallMult b Q v P s).im

/-- Dual packet. -/
def dualPacket (r : ℝ) : W.G.Back.Cut :=
  (W.η.ob (M.obj b Q)).perp (M.packet b Q v P r)

/-- Primal packet along an axis. -/
abbrev hpacket (i : ℕ) := M.packet b Q (QMat.unitRow i)

/-- Dual packet along an axis. -/
abbrev bpacket (i : ℕ) := M.dualPacket b Q (QMat.unitRow i)

variable [W.Metric]

lemma packet_le (r) :
    M.packet b Q v P r ≤ (W.η.ob (M.obj b Q)).full :=
  meets_le_self ..


variable {r : ℝ}

lemma le_packet_iff {U : W.G.Cut} :
    U ≤ M.packet b Q v P r ↔ U ≤ (W.η.ob (M.obj b Q)).full ∧
      ∀ ⦃s : ℚ⦄, 0 ≤ s → s ≤ r → b.Fits Q (s • v.sq) → U ≤ (M.wallMult b Q v P s).im := by
  simp [packet]

lemma packet_le_im {s : ℚ}
    (hs : 0 ≤ s) (hle : s ≤ r) (hf : b.Fits Q (s • v.sq)) :
    M.packet b Q v P r ≤ (M.wallMult b Q v P s).im :=
  ((M.le_packet_iff ..).mp le_rfl).2 hs hle hf

lemma packet_anti : Antitone (M.packet b Q v P) := fun _ _ h =>
  (M.le_packet_iff ..).mpr ⟨M.packet_le ..,
    fun _ hs hle => M.packet_le_im _ _ _ _ hs (hle.trans h)⟩

variable [BackAPI]

omit [W.Metric] in
lemma dualPacket_le (r) : M.dualPacket b Q v P r ≤ (M.H b Q).full :=
  Ob.perp_le ..

lemma dualPacket_mono : Monotone (M.dualPacket b Q v P) := fun _ _ h =>
  Ob.perp_anti _ (M.packet_anti _ _ _ _ h)

end OAI.NumberTheory.BSD.RADCOM.Mix
