module
public import OAI.NumberTheory.EllipticRank.Engine.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open Classical
variable {s : AlphabetH}

@[internal] def messages (s : AlphabetH) : NSA.Obj.{1} := ★(s.Message)
abbrev Message (s : AlphabetH) : Type 1 := messages s

@[internal] def Store.owner (x : Store s) : Owner s := ★(x.owner)

@[simp] theorem clk_owner (x : Store s) (d) : (clk d x).owner = x.owner.tick d := by
  standardize; rfl

namespace Owner
variable (j : Owner s)

@[internal] def time : ℝˢ := ★(j.time)
@[internal] def level : ℕˢ := ★(j.level)
@[internal] def nonce : ℕˢ := ★(j.nonce)
@[internal] def socket : Socket s := ★(j.socket)

@[simp] theorem socket_owner (x) : (j.socket x).owner = j := by standardize; rfl

@[internal] def readout : Message s := ★(Function.invFun s.messageCode j.handle)

@[simp] theorem time_tick (d) : (j.tick d).time = d + j.time := by standardize; rfl
@[simp] theorem level_tick (d) : (j.tick d).level = j.level := by standardize; rfl
@[simp] theorem readout_tick (d) : (j.tick d).readout = j.readout := by standardize; rfl

end Owner

@[internal] def Board.nextLevel (D : Board s) : ℕˢ :=
  ★((D.sup Alphabet.Owner.level)+1)

theorem Board.level_lt {D : Board s} {j : Owner s} (m : j ∈ D) :
    j.level < D.nextLevel := by
  standardize with m; exact Nat.lt_succ_of_le (Finset.le_sup (f := Alphabet.Owner.level) m)

namespace Message

variable (m : Message s) (n : ℕˢ)

@[internal] def parents : Board s := ★(m.parents)
@[internal] def job (f : Socket s) : Guard s := ★(m.job f)

/-- Spawn an owner with given contents, at time zero. -/
@[internal] def birth : Owner s :=
  let l := m.parents.nextLevel
  ★(⟨0,l,n,s.messageCode m⟩)

@[simp] theorem time_birth : (m.birth n).time = 0 := by standardize; rfl
@[simp] theorem level_birth : (m.birth n).level = m.parents.nextLevel := by standardize; rfl
@[simp] theorem nonce_birth : (m.birth n).nonce = n := by standardize; rfl
@[simp] theorem readout_birth : (m.birth n).readout = m := by
  standardize; exact Function.leftInverse_invFun s.messageCode.injective _

end Message

namespace Owner

variable (j : Owner s)

@[internal] def parents : Board s :=
  j.readout.parents.tick j.time

@[internal] def job : Guard s :=
  (j.readout.job (j.tick (-j.time)).socket).tick j.time

theorem parents_tick (d) : (j.tick d).parents = j.parents.tick d := by
  simp [parents,Board.tick_tick]

theorem job_tick (d) : (j.tick d).job = j.job.tick d := by
  simp [job,Guard.tick_tick,tick_tick]

@[simp] theorem parents_birth (m : Message s) (n) : (m.birth n).parents = m.parents := by
  simp [parents]

@[simp] theorem job_birth (m : Message s) (n) :
    (m.birth n).job = m.job (m.birth n).socket := by simp [job]
