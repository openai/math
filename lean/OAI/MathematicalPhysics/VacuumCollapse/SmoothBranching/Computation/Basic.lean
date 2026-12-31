module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Basic.Real.Basic

/-!
# Basic computability definitions

* A `Primcodable ℚ` instance, aligned.
* A simple oracle computability layer for the prescription and randomness results.
  C.e. predicates mean a primitive recursive witness check seeing a finite prefix
  of an oracle. This gives a computable enumeration, hence defines the jump.
  Computability of reals is by c.e. strict cuts; as oracle we use a characteristic
  function for the lower cut.

These conventions serve to state theorems. See the other files in this directory
for the theory (including links with mathlib's computability predicates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation

set_option autoImplicit false

@[expose] public section

open Encodable

namespace Extensions.Primrec
open _root_.Primrec

theorem nat_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp₂ (nat_mod.comp₂ .right .left) (.const 0)).of_eq fun _ _ =>
    Nat.dvd_iff_mod_eq_zero.symm

theorem nat_gcd : Primrec₂ Nat.gcd := by
  have pc : PrimrecRel fun ab : ℕ × ℕ => fun i => i ∣ ab.1 ∧ i ∣ ab.2 :=
    PrimrecPred.and (nat_dvd.comp snd (fst.comp fst)) (nat_dvd.comp snd (snd.comp fst))
  apply Primrec₂.mk
  refine (nat_findGreatest (nat_add.comp fst snd) pc).of_eq ?_
  rintro ⟨a, b⟩
  change Nat.findGreatest (fun i => i ∣ a ∧ i ∣ b) (a + b) = Nat.gcd a b
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    rfl
  · have d : a.gcd b ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    have h₀ : 0 < a.gcd b := Nat.pos_of_dvd_of_pos d h
    have le := Nat.le_of_dvd h d
    have good : a.gcd b ∣ a ∧ a.gcd b ∣ b := ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩
    apply Nat.le_antisymm _ (Nat.le_findGreatest le good)
    obtain ⟨ha, hb⟩ := Nat.findGreatest_spec (P := fun i => i ∣ a ∧ i ∣ b) le good
    exact Nat.le_of_dvd h₀ (Nat.dvd_gcd ha hb)

theorem nat_coprime : PrimrecRel Nat.Coprime :=
  Primrec.eq.comp₂ nat_gcd (.const 1)

theorem int_natAbs : Primrec Int.natAbs := by
  refine (nat_div.comp (succ.comp .encode) (.const 2)).of_eq ?_
  rintro (n | n)
  · change (2 * n + 1) / 2 = n
    omega
  · change (2 * n + 1 + 1) / 2 = n + 1
    omega

end Extensions.Primrec

namespace Randomness
open Extensions

theorem encode_rat (q : ℚ) : encode q = Nat.pair (encode q.num) q.den := rfl

theorem codec_rat (n : ℕ) :
    encode (decode n : Option ℚ) =
      let i := Denumerable.ofNat ℤ n.unpair.1
      let d := n.unpair.2
      if 0 < d ∧ i.natAbs.Coprime d then n + 1 else 0 := by
  let flip : ((i : ℤ) × {d : ℕ // 0 < d ∧ i.natAbs.Coprime d}) → ℚ :=
    fun ⟨a, b, c, d⟩ => ⟨a, b, c.ne', d⟩
  have formula : (decode n : Option ℚ) = (decode n).bind (some ∘ flip) := rfl
  let i := Denumerable.ofNat ℤ n.unpair.1
  let d := n.unpair.2
  change _ = if 0 < d ∧ i.natAbs.Coprime d then n + 1 else 0
  split
  · rename_i h
    let q : ℚ := ⟨i, d, h.1.ne', h.2⟩
    have hq : encode q = n := by
      rw [encode_rat]
      change Nat.pair (encode (Denumerable.ofNat ℤ _)) n.unpair.2 = n
      rw [Denumerable.encode_ofNat, Nat.pair_unpair]
    rw [← hq, encodek, encode_some]
  · rw [formula, decode_sigma_val, Denumerable.decode_eq_ofNat]
    rename_i h
    have bad : (decode d : Option {k : ℕ // 0 < k ∧ i.natAbs.Coprime k}) = none := by
      change (if h : 0 < d ∧ i.natAbs.Coprime d
        then some (⟨d, h⟩ : {k : ℕ // 0 < k ∧ i.natAbs.Coprime k}) else none) = _
      rw [dite_eq_right h]
    rw [Option.bind_some, bad]
    rfl

/-- Primitive code agreeing. Note that, as elsewhere
in mathlib, one should not mix this encoding with the denumerable one for ℚ. -/
instance : Primcodable ℚ := by
  refine ⟨Primrec.nat_iff.mp ?_⟩
  have u := Primrec.unpair
  have num := Primrec.int_natAbs.comp ((Primrec.ofNat ℤ).comp (Primrec.fst.comp u))
  have den := Primrec.snd.comp u
  exact (Primrec.ite
    ((Primrec.nat_lt.comp (.const 0) den).and (Primrec.nat_coprime.comp num den))
    .succ (.const 0)).of_eq fun n => (codec_rat n).symm

theorem primrec_rat_num : Primrec Rat.num := by
  exact Primrec.encode_iff.mp <|
    (Primrec.fst.comp (Primrec.unpair.comp .encode)).of_eq fun q => by
      rw [encode_rat, Nat.unpair_pair]

theorem primrec_rat_den : Primrec Rat.den :=
  (Primrec.snd.comp (Primrec.unpair.comp .encode)).of_eq fun q => by
    rw [encode_rat, Nat.unpair_pair]

noncomputable section

open Classical

/-- Oracles are total functions; zero always denotes the constant zero oracle. -/
abbrev Oracle := ℕ → ℕ

def join (o p : Oracle) : Oracle :=
  fun n => if n.unpair.1 = 0 then o n.unpair.2 else p n.unpair.2

def answers (o : Oracle) (n : ℕ) : List ℕ :=
  (List.range n).map o

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- A relatively c.e. predicate. The witness is the length of a sufficient
prefix of the oracle. -/
def CE (o : Oracle) (p : α → Prop) : Prop :=
  ∃ r : α × List ℕ → Prop, PrimrecPred r ∧ ∀ a, p a ↔ ∃ n, r (a, answers o n)

/-- Oracle computability of total functions on discrete types. -/
def Comp (o : Oracle) (f : α → β) : Prop :=
  CE o (fun x : α × β => f x.1 = x.2)

/-- Oracle decidability. -/
structure Dec (o : Oracle) (p : α → Prop) : Prop where
  ce : CE o p
  nce : CE o (fun x => ¬p x)

/-- The Turing degrees agree. -/
def EquivOracle (o p : Oracle) : Prop :=
  Comp o p ∧ Comp p o

/-- Enumeration of relatively c.e. sets. Program `i` accepts on a sufficient
finite oracle prefix; it needn't accept on longer ones. -/
def W (o : Oracle) (i : ℕ) (a : α) : Prop :=
  ∃ n, 0 ∈ Nat.Partrec.Code.eval (Denumerable.ofNat _ i) (encode (a, answers o n))

def jump (o : Oracle) : Oracle :=
  fun n => if W o n.unpair.1 n.unpair.2 then 1 else 0

/-- Uniform lower semicomputability of reals by c.e. strict lower cuts. -/
def Leo (o : Oracle) (f : α → ℝ) : Prop :=
  CE o (fun x : α × ℚ => (x.2 : ℝ) < f x.1)

def Upper (o : Oracle) (f : α → ℝ) : Prop :=
  CE o (fun x : α × ℚ => f x.1 < (x.2 : ℝ))

structure RealComp (o : Oracle) (f : α → ℝ) : Prop where
  leo : Leo o f
  upper : Upper o f

/-- A real as oracle: decide its strict lower cut. -/
def Cut (r : ℝ) : Oracle :=
  fun n => if (((decode n).getD 0 : ℚ) : ℝ) < r then 1 else 0

end

end Randomness

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation
