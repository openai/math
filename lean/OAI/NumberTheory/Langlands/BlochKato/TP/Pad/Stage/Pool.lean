module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Kit.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shift
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Charge rooms and ribbon pools for the stage
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {l : Script P} {n : ℕ}

namespace Stage
variable (X : Stage A l n) (K : Kit A w)
variable {I : Band} {s d c : Cost P} {ε δ : ℝ} {x : X.R}

def shift := X.B.shift X.closed (K.H n)

/-- No band restriction. -/
def room (c : Cost P) (ε : ℝ) : AddSubgroup X.R := (X.shift K).box (K.pad n c ε)

/-- Charge profile for a band. -/
def pool (I : Band) (s d : Cost P) (ε : ℝ) : AddSubgroup X.R :=
  (X.shift K).family I (fun r => K.pad n (r • s + d) ε)

theorem room_one (h : 0 ≤ ε) : 1 ∈ X.room K 0 ε :=
  (X.shift K).box_mono (by simpa using K.le_pad (n := n) 0 h) (X.shift K).one_mem

theorem room_mul {y : X.R} (hx : x ∈ X.room K c ε) (hy : y ∈ X.room K d δ) :
    x * y ∈ X.room K (c+d) (ε+δ) := by
  rw [room, K.pad_add]
  exact (X.shift K).mul_mem hx hy

theorem room_cut (a : ℝ) (hx : x ∈ X.room K c ε) :
    X.B.cut a x ∈ X.room K c ε := (X.shift K).cut_mem a hx

theorem room_inf : X.room K (c ⊓ d) ε = X.room K c ε ⊓ X.room K d ε := by
  simp only [room, K.pad_inf, Budget.box_inf]

theorem room_le (h : K.pad n c ε ≤ K.pad n d δ) : X.room K c ε ≤ X.room K d δ :=
  (X.shift K).box_mono h

theorem pool_le_part : X.pool K I s d ε ≤ X.B.part I :=
  (X.shift K).layer.family_le_part _ _

theorem pool_mono (h : ε ≤ δ) : X.pool K I s d ε ≤ X.pool K I s d δ :=
  (X.shift K).layer.family_mono le_rfl fun _ _ => K.pad_mono' _ h

theorem pool_test {J : Band} (hx : x ∈ X.pool K I s d ε)
    (h : ∀ r ∈ J.range, r • s + d ≤ c) : X.B.slice J x ∈ X.room K c ε :=
  ((X.shift K).layer.test hx (fun r _ hj => K.pad_mono (h r hj) ε)).2

theorem part_room_to_pool (hx : x ∈ X.B.part I) (hr : x ∈ X.room K c δ)
    (h : ∀ r ∈ I.range, K.pad n c δ ≤ K.pad n (r • s + d) ε) : x ∈ X.pool K I s d ε :=
  (X.shift K).layer.level_le_family h ⟨hx, hr⟩

theorem pool_band {J : Band} (h : I ≤ J) :
    X.pool K I s d ε ≤ X.pool K J s d ε :=
  (X.shift K).layer.family_mono h fun _ _ => le_rfl

theorem pool_eq :
    X.pool K I s d ε = X.B.ribbon I (K.tilt n s) (K.pad n d ε) := by
  simp only [pool, shift, ← K.pad_affine]
  rw [Budget.shift_family _ _ _ (I.lip_affine _ _)]
  exact X.B.layer.family_congr fun _ _ => by rw [Kit.tilt, smul_add, add_assoc]

theorem pool_stable : X.E.Stable (X.pool K I s d ε : Set X.R) := by
  rw [pool_eq]
  exact (X.B.family_compact X.E _ _).stable

theorem letter_room {t} (h : restrict n (l.charge t) ≤ K.pad n c ε) :
    X.letter t ∈ X.room K c ε := by
  suffices X.letter t ∈ (X.shift K).wire (.upto 1 one_pos) (K.pad n c ε) from this.2
  rw [shift, Budget.shift_wire]
  apply X.B.static_mem_family (X.singing.static t)
  rw [zero_smul, zero_add]
  exact X.B.box_mono h (X.singing.mem t)

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
