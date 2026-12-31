module

public import OAI.MathematicalPhysics.NewtonianGravity.Setting
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit

/-!
# Program availability and schedule lengths (T.2/CL)

Formalizing the program budget in the encounter theorem. A setting can
designate any suitably indexed computation by a fixed finite code.
This is in terms of the **expanded** circuit (Toffoli basis); see also
the expansion theorem for ordinary bit algorithms.

In particular the indexing algorithm may take the *whole* setting as
an operand; it need only work on a specified family. And the
specialization code works for the whole family — allowing coordinated
programs across multiple installations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter OAI.MathematicalPhysics.NewtonianGravity.NC

/-- Exact padded number of bit gates. -/
def Knobs.virtualLen (k : Knobs) (n : ℕ) : ℕ :=
  2 ^ ⌈k.prog * n⌉₊

/-- Virtual computer: a reversible circuit chosen by size index and setting. -/
abbrev Virtual (D : Dim) := ℕ → Setting D → Rev.Circuit

variable {D : Dim}

/-- Universal circuit layout with a specialization budget.

* `index`: Complexity of generating the layout *even with invalid program fields*.
* `specialize`: Allow space rate `k.prog` to generate a layout as a function of
  size and setting (operands include program text). Then it is designated by
  one fixed program code `p`: when `prog` is set to `p`, `V` gives the desired circuit
  up to padding. This is asymptotic over an arbitrary valid input family (`Ctx`);
  the gate-query assumption uses indexing with an extra read-only operand (the gate
  address), formalized by `Each`. In particular one can supply an `Index` (which also
  computes length in NC).

Wire addresses here are plentiful (`n²` bits); only short tapes are used at the
digital interface. The program field allowance tends to infinity.
-/
structure VirtualFor (k : Knobs) (V : Virtual D) : Prop where
  length (n s) : (V n s).length = k.virtualLen n
  wires (n s) : (V n s).Fits (2 ^ (n ^ 2))
  index {α : Type} {C : Ctx α} {s : α → Setting D} (hs : Runs .nc C s) :
    Index (.rate (k.lo 18400)) C (fun x => V (C.n x) (s x))
  specialize {α : Type} {C : Ctx α} {s : α → Setting D} {c : α → Rev.Circuit}
      (hn : Tendsto C.n C.l atTop) (inp : ∀ x, C.inp x = code (s x))
      (len : ∀ᶠ x in C.l, (c x).length ≤ k.virtualLen (C.n x))
      (fits : ∀ᶠ x in C.l, (c x).Fits (2 ^ ((C.n x) ^ 2)))
      (query : Each (.rate k.prog) C (fun x => k.virtualLen (C.n x)) (fun x => (c x).gate)) :
    ∃ p : ℕ, ∀ᶠ x in C.l, (s x).head.prog = p →
      ∃ m, V (C.n x) (s x) = c x ++ List.replicate m .skip

namespace CL

def VirtualTheorem : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy, ∃ V : Virtual D, VirtualFor k V

end CL

/-! ## Padding at different layers -/

namespace Knobs

variable (k : Knobs) (n : ℕ)

/-- Scheduled pulses to implement the virtual computation. -/
def pulses : ℕ := 2 ^ ⌈k.symRate * n⌉₊

/-- Letters of the shared alphabet per pulse; allow grouping into blocks
of any (fixed) length. -/
def letters : ℕ := (n + 2).size.factorial * 2 ^ ⌈k.sch / 2 * n⌉₊

/-- Total scheduled letters. -/
def slots := k.pulses n * k.letters n

/-- Protected ticks for computation (and again for uncomputation). -/
def flank : ℕ := 2 ^ ⌈k.pad / 2 * n⌉₊

/-- Protected ticks per letter. -/
def frameLen := k.flank n + 1 + k.flank n

/-- Issue blanks while preparing the command; issue the command; issue
blanks while uncomputing. -/
def frame {α : Type*} (blank x : α) : List α :=
  List.replicate (k.flank n) blank ++ [x] ++ List.replicate (k.flank n) blank

@[simp] theorem length_frame {α : Type*} (blank x : α) :
    (k.frame n blank x).length = k.frameLen n := by
  simp only [frame, frameLen, List.length_append, List.length_replicate, List.length_singleton]

lemma virtualLen_pos : 0 < k.virtualLen n := Nat.two_pow_pos _
lemma pulses_pos : 0 < k.pulses n := Nat.two_pow_pos _
lemma letters_pos : 0 < k.letters n := Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _)
lemma slots_pos : 0 < k.slots n := Nat.mul_pos (pulses_pos k n) (letters_pos k n)

lemma eventually_dvd_letters {b : ℕ} (h : 0 < b) : ∀ᶠ n in atTop, b ∣ k.letters n := by
  filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
  have : b < (n + 2).size := Nat.lt_size.mpr (hn.trans (Nat.le_add_right ..))
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial h this.le) _

end Knobs

/-! ## Schedule sizes -/

namespace Knobs
variable (k : Knobs)
variable {α : Type*} {l : Filter α} {n : α → ℕ}

lemma rate_virtualLen : RateBound l n k.prog (fun x => (k.virtualLen (n x)).size) :=
  (RateBound.ceil_mul (by positivity)).size_two_pow

lemma rate_pulses : RateBound l n k.symRate (fun x => (k.pulses (n x)).size) :=
  (RateBound.ceil_mul (by positivity)).size_two_pow

lemma rate_letters : RateBound l n (k.sch / 2) (fun x => (k.letters (n x)).size) := by
  have h : Polylog l n (fun x => (n x + 2).size) :=
    (IsPoly.self.add (.const 2)).size_polylog
  have hf : Polylog l n (fun x => (n x + 2).size.factorial.size) :=
    ((h.size.mul h).add (.const 1)).mono (Eventually.of_forall fun _ =>
      (Nat.size_le_size (Nat.factorial_le_pow _)).trans (size_pow ..))
  simpa only [letters, zero_add] using hf.rate.size_mul
    (RateBound.ceil_mul (r := k.sch / 2) (by positivity)).size_two_pow

lemma rate_slots : RateBound l n (k.symRate + k.sch / 2) (fun x => (k.slots (n x)).size) :=
  k.rate_pulses.size_mul k.rate_letters

lemma rate_flank : RateBound l n (k.pad / 2) (fun x => (k.flank (n x)).size) :=
  (RateBound.ceil_mul (by positivity)).size_two_pow

lemma rate_frameLen : RateBound l n (k.pad / 2) (fun x => (k.frameLen (n x)).size) :=
  (k.rate_flank.size_add ((RateBound.const _).of_le (by positivity))).size_add k.rate_flank

lemma virtualLen_ge (n : ℕ) : ((2 : ℝ) ^ n) ^ k.prog ≤ k.virtualLen n := exp_le_pad ..
lemma pulses_ge (n : ℕ) : ((2 : ℝ) ^ n) ^ k.symRate ≤ k.pulses n := exp_le_pad ..
lemma flank_ge (n : ℕ) : ((2 : ℝ) ^ n) ^ (k.pad / 2) ≤ k.flank n := exp_le_pad ..

lemma letters_ge (n : ℕ) : ((2 : ℝ) ^ n) ^ (k.sch / 2) ≤ k.letters n :=
  (exp_le_pad ..).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))

end Knobs
end OAI.MathematicalPhysics.NewtonianGravity.Three
