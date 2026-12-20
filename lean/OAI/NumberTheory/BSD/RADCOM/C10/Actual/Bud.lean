module
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PulseTr

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09
open scoped Quaternion Classical

namespace Pulse
variable (x : NW) (c : ℝ) (p : Pulse)

/-- Wave for a pulse; `c` is spreading factor. -/
def wave : Wave where
  q := c • p.q
  b := 8 * ‖c • p.q‖
  left := x.w + p.offset
  right := x.w + p.offset + x.w
  amp := le_rfl
  len := by linarith [x.one_lt_w]

lemma wave_L : (p.wave x c).L = x.w := by simp [Wave.L, wave]

/-- Packet for a pulse (literally zero for the zero pulse). -/
def packet : Packet := if p = 0 then 0 else (p.wave x c).packet

@[simp] lemma packet_zero : packet x c 0 = 0 := by simp [packet]

@[simp] lemma packet_q : (p.packet x c).q = c • p.q := by
  by_cases h : p = 0
  · simp [h]
  simp [packet, h, wave]

lemma packet_δ : (p.packet x c).δ = 8 * ‖c • p.q‖ / Real.sqrt x.w := by
  by_cases h : p = 0
  · simp [h]
  rw [packet, ite_eq_right h, Packet.δ_packet, Wave.δ, wave_L]; rfl

lemma packet_mass_le :
    (p.packet x c).mass ≤ Real.exp (-(x.w + p.offset) / 2) * (16 * ‖c • p.q‖) := by
  by_cases h : p = 0
  · simp [h]
  rw [packet, ite_eq_right h, Packet.mass_packet, Wave.mass, wave_L]
  calc
    _ ≤ 2 * Real.exp (-(x.w + p.offset) / 2) * (8 * ‖c • p.q‖) / x.w := by
      have : 0 < x.w := zero_lt_one.trans x.one_lt_w
      simp only [wave]
      gcongr
      exact sub_le_self _ (Real.exp_pos _).le
    _ ≤ _ := (div_le_self (by positivity) x.one_lt_w.le).trans_eq (by ring)

lemma packet_rt {G : QGroup} (z : Z G) :
    (p.rt z).packet x c = (p.packet x c).rt z := by
  by_cases h : p = 0
  · simp [h]
  have h' : p.rt z ≠ 0 := by simp [Ne, ← q_eq_zero, z.s_ne_zero, mt q_eq_zero.mp h]
  rw [packet, packet, ite_eq_right h, ite_eq_right h', Packet.rt_packet]
  apply congrArg Wave.packet
  apply Wave.ext
  · simp [wave]
  · simp [wave, norm_smul, norm_mul, Z.norm_s]
    ring
  · simp [wave, offset_rt h, add_assoc]
  · simp [wave, offset_rt h]
    abel

end Pulse

namespace NW

/-- Anchor leaf packet from an individual. -/
def indPacket (x : NW) (p : Pulse) := p.packet x (Real.sqrt x.n)⁻¹

/-- Anchor leaf packet from a spread leaf. -/
def sprPacket (x : NW) (q : ℍ) := (Pulse.make q 0).packet x (x.n : ℝ)⁻¹

@[simp] lemma indPacket_zero (x : NW) : x.indPacket 0 = 0 := by simp [indPacket]
@[simp] lemma sprPacket_zero (x : NW) : x.sprPacket 0 = 0 := by simp [sprPacket]

lemma indPacket_rt {G : QGroup} (x : NW) (p : Pulse) (z : Z G) :
    x.indPacket (p.rt z) = (x.indPacket p).rt z :=
  Pulse.packet_rt ..

end NW

namespace Atom
variable {I : Type}

/-- Leaves of a spread-out atom. -/
abbrev Leaf (A : Atom I) (n : ℕ) : Type := ((I ⊕ A.spr.J) × Fin n) ⊕ A.K

/-- Probe edges, towards the probe (so stars of the query). -/
def probe (A : Atom I) (x : NW) (p : I → Pulse) : A.Leaf x.n → Packet
  | .inl (.inl i, _) => star (x.indPacket (p i))
  | .inl (.inr _, _) => 0
  | .inr _ => 0

@[simp] lemma probe_zero (A : Atom I) (x : NW) : A.probe x 0 = 0 := by
  funext z
  rcases z with (⟨(i|j),_⟩|k) <;> simp [probe]

/-- Waves added between anchors and non-anchors. -/
def waves (A : Atom I) (x : NW) : Edges (A.Leaf x.n) Packet where
  toFun a b := match a, b with
    | .inl (.inr j, _), .inl (.inl i, _) => x.sprPacket (A.spr.mat i j)
    | .inl (.inl i, _), .inl (.inr j, _) => star (x.sprPacket (A.spr.mat i j))
    | .inr k, .inl (.inl i, _) => x.indPacket (((A.ind k).ask i).val x)
    | .inl (.inl i, _), .inr k => star (x.indPacket (((A.ind k).ask i).val x))
    | _, _ => 0
  diag := by rintro (⟨(i|j),_⟩|k) <;> rfl
  flip := by rintro (⟨(i|j),_⟩|k) (⟨(i|j),_⟩|k) <;> simp

/-- Packet edges on leaves. -/
def leafEdges (A : Atom I) (x : NW) : Edges (A.Leaf x.n) Packet :=
  Edges.block 0 A.bg 0 + A.waves x

/-- Effective widths (query or no query). -/
def leafWidths (A : Atom I) (x : NW) (p : I → Pulse) (z : A.Leaf x.n) : ℝ :=
  match z with
  | .inl (.inl _, _) => 1 - (A.waves x).fee z - (A.probe x p z).comass
  | .inl (.inr _, _) => 1
  | .inr k => A.eff k

/-- Effective width cap after possibly deleting some spread leaves. -/
def leafCap (A : Atom I) (n : ℕ) : A.Leaf n → ℝ := Sum.elim (fun _ => 1) A.eff

/-- Leaves retained when the first `m` are left in slot `q`. -/
def remain (A : Atom I) (n : ℕ) (q : A.spr.J) (m : ℕ) : Set (A.Leaf n) :=
  {z | ∀ i, z = .inl (.inr q, i) → i.val < m}

/-- Last of `i+1` remaining. -/
def lastLeaf (A : Atom I) {n : ℕ} (q : A.spr.J) (i : Fin n) :
    A.remain n q (i.val+1) :=
  ⟨.inl (.inr q, i), by rintro i' h; cases h; exact Nat.lt_succ_self _⟩

end Atom
end OAI.NumberTheory.BSD.RADCOM.C10
