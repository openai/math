module

public import OAI.Geometry.Langlands.EF.Compactor.Lift
public import OAI.Geometry.Langlands.EF.Word
import Mathlib.Tactic.Linarith

/-!
# Pairing to prefix
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

namespace Pairer

variable {n w : ℕ}

def maskPrefix (x : Mask n) : Mask n :=
  fun i => decide (i.val < (marked x).card)

def complMask (x : Mask n) : Mask n := fun i => !(x i)

lemma marked_complMask (x : Mask n) : marked (complMask x) = (marked x)ᶜ := by
  ext; simp [complMask]

@[tv_rule] lemma tc_complMask : TC (2*n) (@complMask n) := by
  unfold complMask
  tvolume
  simp [finsum_eq_sum_of_fintype]
  omega

lemma card_maskPrefix (x : Mask n) : (marked (maskPrefix x)).card = (marked x).card := by
  have hn : (marked x).card ≤ n := by simpa using card_le_univ (marked x)
  have e : (marked (maskPrefix x)).image Fin.val = range (marked x).card := by
    ext i
    simp [maskPrefix]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · exact fun h => ⟨⟨i, lt_of_lt_of_le h hn⟩, h, rfl⟩
  simpa [card_image_of_injective _ Fin.val_injective] using congrArg Finset.card e

structure Arith : Prop where
  add {w : ℕ} : TC (14 * w) (fun p : BitVec w × BitVec w => p.1 + p.2)
  ult {w : ℕ} : TC (12 * w + 2) (fun p : BitVec w × BitVec w => p.1.ult p.2)

def count (w : ℕ) (s : Finset (Fin n)) (x : Mask n) : BitVec w :=
  BitVec.ofNat w ({i ∈ s | x i}.card)

variable (h : Arith)

include h in
lemma tc_count (s : Finset (Fin n)) :
    TC (s.card * (17*w)) (count w s) := by
  induction s using Finset.induction_on with
  | empty =>
      unfold count
      simp
      tvolume
      omega
  | @insert i s hi ih =>
      have h' : TC ((insert i s).card * (17*w))
          (fun x => count w s x + (bif x i then 1 else 0)) := by
        tvolume [ih, h.add (w := w)]
        rw [card_insert_of_notMem hi, Nat.succ_mul s.card, width_bitVec]
        omega
      refine h'.congr fun x => ?_
      have hi' : i ∉ {j ∈ s | x j} := by simp [hi]
      cases e : x i <;>
        simp [count, filter_insert, e, card_insert_of_notMem hi', BitVec.ofNat_add]

include h in
lemma tc_maskPrefix : TC (31*n*(Nat.clog 2 n + 1)) (@maskPrefix n) := by
  let w := Nat.clog 2 n + 1
  have h' : TC (31*n*w) (fun x : Mask n =>
      let c := count w univ x
      fun i : Fin n => (BitVec.ofNat w i.val).ult c) := by
    tvolume [tc_count (n := n) (w := w) h univ, h.ult (w := w)]
    simp [finsum_eq_sum_of_fintype]
    unfold w
    nlinarith
  refine h'.congr fun x => funext fun i => ?_
  rw [Bool.eq_iff_iff]
  have nx : (marked x).card ≤ n := by simpa using card_le_univ (marked x)
  have nw : n < 2^w := by
    refine (Nat.le_pow_clog (by decide : 1 < 2) n).trans_lt ?_
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  change (BitVec.ofNat w i.val).ult (BitVec.ofNat w (marked x).card) = true ↔ _
  simp [maskPrefix, BitVec.ult, Nat.mod_eq_of_lt (i.isLt.trans nw),
    Nat.mod_eq_of_lt (nx.trans_lt nw)]

variable (Q : Pairer n)

/-- Both directions: prefix and original vector. -/
def both {α : Type} [Bits α] (x : Mask n) (f : Fin n → α) : Vectors n α :=
  let y := maskPrefix x
  let a := Q.act y x (f,f)
  let b := Q.act (complMask y) (complMask x) (f,f)
  (fun i => bif y i then a.1 i else b.1 i, fun j => bif x j then a.2 j else b.2 j)

include h in
lemma tc_both (α : Type) [Bits α] (C : ℕ)
    (hc : Q.Cost α (C*n*(width α + Nat.clog 2 n + 1))) :
    TC ((2*C+40)*n*(width α + Nat.clog 2 n + 1))
      (fun p : Mask n × (Fin n → α) => Q.both p.1 p.2) := by
  unfold Cost at hc
  unfold both
  tvolume [hc, tc_maskPrefix (n := n) h]
  simp [finsum_eq_sum_of_fintype]
  nlinarith

lemma exists_perm (hQ : Q.Full) (x : Mask n) :
    ∃ p : Equiv.Perm (Fin n),
      (∀ i, x (p i) = maskPrefix x i) ∧
      ∀ {α : Type} [Bits α] (f : Fin n → α), Q.both x f = (f ∘ p, f ∘ p.symm) := by
  have pair (i) : ∃ j, x j = maskPrefix x i ∧ ∀ {α : Type} [Bits α] (f : Fin n → α),
      (Q.both x f).1 i = f j ∧ (Q.both x f).2 j = f i := by
    cases e : maskPrefix x i with
    | true =>
        obtain ⟨j, hj, hj'⟩ := hQ _ _ (card_maskPrefix x) i ((mem_marked ..).mpr e)
        rw [mem_marked] at hj
        exact ⟨j, hj, fun f => by simpa [both, hj, e] using hj' (f,f)⟩
    | false =>
        obtain ⟨j, hj, hj'⟩ := hQ (complMask (maskPrefix x)) (complMask x)
          (by simp [marked_complMask, card_compl, card_maskPrefix]) i
          (by simp [complMask, e])
        have hx : x j = false := by simpa [complMask] using hj
        exact ⟨j, hx, fun f => by simpa [both, hx, e] using hj' (f,f)⟩
  choose g hx hg using pair
  have inj : Function.Injective g := by
    intro i j eq
    let f : Fin n → Bool := fun a => decide (a = j)
    have ff : f i = f j := by rw [← (hg i f).2, ← (hg j f).2, eq]
    simpa [f] using ff
  let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨p, hx, fun f => Prod.ext (funext fun i => (hg i f).1) (funext fun j => ?_)⟩
  obtain ⟨i, rfl⟩ := p.surjective j
  simp only [Function.comp_apply, p.symm_apply_apply]
  exact (hg i f).2

set_option backward.isDefEq.respectTransparency.types false in
include h in
theorem compactor : Compactor.API := by
  obtain ⟨C, hC⟩ := exists_pairer
  choose Q hQ cost using hC
  choose p hx hp using fun n => (Q n).exists_perm (hQ n)
  refine ⟨⟨⟨2*C + 40, fun {n} => p n, ?_, ?_, ?_⟩⟩⟩
  · intro n x i
    rw [hx n x i]
    simp [maskPrefix, Nat.card_eq_fintype_card, Fintype.card_subtype, marked]
  · intro n α _
    have hb := TC.fst.comp (tc_both h (Q n) α C (cost n α))
    rw [Nat.zero_add] at hb
    exact hb.congr fun z => congrArg Prod.fst (hp n z.1 z.2)
  · intro n α _
    have hb := TC.snd.comp (tc_both h (Q n) α C (cost n α))
    rw [Nat.zero_add] at hb
    exact hb.congr fun z => congrArg Prod.snd (hp n z.1 z.2)

end Pairer
end OAI.Geometry.Langlands.EF.Compactor
