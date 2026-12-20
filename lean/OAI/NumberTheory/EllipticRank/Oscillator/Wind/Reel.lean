module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Dial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf

set_option synthInstance.maxSize 4096

namespace Design.Schedule

variable (q : Design.Schedule)

def sumR : ℕ → ℕ
  | 0 => 0
  | t+1 => (q.tap t).r + sumR t

theorem sumR_mono : Monotone q.sumR :=
  monotone_nat_of_le_succ (by intros; rw [sumR]; omega)

def left (t) := q.sumR q.rounds - q.sumR t

theorem deep_mono : Monotone q.deep :=
  monotone_nat_of_le_succ (by intros; rw [deep]; omega)

theorem tap_depth (t) : (q.tap t).depth ≤ q.bias + 2 := by
  unfold Tap.depth tap; dsimp; split <;> simp

theorem deep_bound (t) : q.deep t ≤ t * (q.bias + 2) := by
  induction t with
  | zero => simp [deep]
  | succ t ih =>
    rw [deep,Nat.succ_mul]
    exact (Nat.add_le_add (q.tap_depth t) ih).trans_eq (Nat.add_comm ..)

theorem tap_radius (t) : (q.tap t).r ≤ 2 ^ q.targets := by
  unfold tap
  dsimp
  split
  · dsimp; split
    · exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (Nat.sub_le ..))
    · exact Nat.zero_le _
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem sumR_bound (t) : q.sumR t ≤ t * 2 ^ q.targets := by
  induction t with
  | zero => simp [sumR]
  | succ t ih =>
    rw [sumR,Nat.succ_mul]
    exact (Nat.add_le_add (q.tap_radius t) ih).trans_eq (Nat.add_comm ..)

theorem offset_bound (t i) : q.offsets t i ≤ 2 * q.sumR t := by
  induction t generalizing i with
  | zero => simp [offsets]
  | succ t ih =>
    rw [offsets,sumR,Nat.mul_add]
    exact Nat.add_le_add (by unfold Tap.offset; split_ifs <;> omega) (ih _)

theorem offset_mod (t i) :
    q.offsets t (i % 2 ^ q.deep t) = q.offsets t i := by
  induction t generalizing i with
  | zero => simp [offsets]
  | succ t ih =>
    rw [deep,pow_add,offsets,offsets]
    simp [Nat.mod_mod_of_dvd, Nat.mod_mul_right_div_self, ih]

def key (k t i) := q.left t + q.offsets t i + min (i / 2^q.deep t) (2^k)

theorem key_start (k i) :
    q.key k 0 i = q.sumR q.rounds + min i (2^k) := by
  simp [key,left,sumR,offsets,deep]

theorem key_step (k t i) (e : t < q.rounds) :
    q.key k (t+1) i + (q.tap t).r =
    q.key k t (i / 2^(q.tap t).depth) + (q.tap t).offset (i % 2^(q.tap t).depth) := by
  have h := q.sumR_mono (show t+1 ≤ _ from e)
  rw [sumR] at h
  unfold key left
  rw [sumR,offsets,deep,pow_add,← Nat.div_div_eq_div_mul]
  omega

/-- Pad with low bits. Packet of offsets for a given frame. -/
def packet (k t i) := q.key k t (i / 2^(q.depth - q.deep t))

theorem packet_end (k m i) (w : 2*q.sumR q.rounds ≤ m) :
    q.packet k q.rounds i = stamp k q m i := by
  simp only [packet,key,left,stamp,delay,depth]
  rw [offset_mod,min_eq_right ((q.offset_bound ..).trans w)]
  simp

theorem packet_bounds (k t i) (h : t ≤ q.rounds) :
    let r := min (i / 2^q.depth) (2^k)
    q.packet k t i ∈ Set.Icc r (2*q.sumR q.rounds + r) := by
  have a := q.sumR_mono h
  unfold packet key left
  have b := q.offset_bound t (i / 2^(q.depth - q.deep t))
  rw [Nat.div_div_eq_div_mul,← pow_add,
    Nat.sub_add_cancel (show q.deep t ≤ q.depth from q.deep_mono h)]
  constructor <;> omega

theorem epoch (k j) (hk : k < q.targets) (hj : j < q.length) :
    let t := (q.targets - (k+1)) * q.length + j
    t < q.rounds ∧
    q.tap t =
      if j < q.targets then
        ⟨if j ≤ k then 2 ^ (k-j) else 0, 1⟩
      else
        ⟨2 ^ k, q.bias⟩ := by
  constructor
  · refine (Nat.add_lt_add_left hj _).trans_le ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · unfold tap
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [mul_comm _ q.length, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj,add_zero,
      show q.targets - (q.targets-(k+1)+1) = k by omega]
