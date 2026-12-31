module

public import OAI.Geometry.Langlands.EF.TemplateAPI
public import OAI.Geometry.Langlands.EF.Word
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Driving spokes between columns.

To factor a gate system on several columns, messages for each column carry
the payload of its incident crossing wires; their total count is paid for
roughly by twice the crossing widths. This module: widths and packing.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template Classical

namespace Spokes

variable {I V E : Type} (q : E → Bool → I × V) (y : E → ℕ)

def Cross (e : E) : Prop := (q e false).1 ≠ (q e true).1
def Touch (i : I) (e : E) : Prop := (q e false).1 = i ∨ (q e true).1 = i
def Rim (i : I) (e : E) : Prop := Cross q e ∧ Touch q i e

/-- Payload on a set of wires. -/
abbrev Load (P : E → Prop) := Strings (fun e : {e // P e} => y e)

def total : ℕ := ∑ᶠ e, y e

def crossing : ℕ := ∑ᶠ e, if (q e false).1 = (q e true).1 then 0 else y e

abbrev Msg (K v : ℕ) := Fin K → BitVec v

variable [Finite E] {v K : ℕ}

lemma width_load (P : E → Prop) :
    width (Load y P) = ∑ᶠ e, if P e then y e else 0 := by
  simp only [Load, Strings, width_pi, width_bool, FS.sum_const, Nat.card_fin,
    smul_eq_mul, mul_one]
  let := Fintype.ofFinite E
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

lemma width_le (P : E → Prop) : width (Load y P) ≤ total y := by
  rw [width_load]
  apply FS.sum_le
  intro e
  split <;> simp

private lemma width_rims [Finite I] :
    ∑ᶠ i, width (Load y (Rim q i)) = 2 * crossing q y := by
  simp only [width_load]
  rw [FS.sum_comm, crossing, FS.mul_sum]
  apply finsum_congr
  intro e
  split
  · rename_i h
    simp [Rim, Cross, h]
  · rename_i h
    have t i : (if Rim q i e then y e else 0) =
        (if i = (q e false).1 then y e else 0) + if i = (q e true).1 then y e else 0 := by
      by_cases a : (q e false).1 = i
      · subst i; simp [Rim, Touch, Cross, h]
      by_cases b : (q e true).1 = i
      · subst i; simp [Rim, Touch, Cross, h, Ne.symm h]
      simp [Rim, Touch, a, b, Ne.symm a, Ne.symm b]
    simp_rw [t, FS.sum_add]
    let := Fintype.ofFinite I
    simp [finsum_eq_sum_of_fintype, two_mul]

def blocks (v : ℕ) (i : I) : ℕ :=
  width (Load y (Rim q i)) / v + 1

lemma block_sum [Finite I] :
    (∑ᶠ i, blocks q y v i) * v ≤ 2 * crossing q y + Nat.card I * v := by
  rw [FS.sum_mul, ← width_rims, ← smul_eq_mul, ← FS.sum_const, ← FS.sum_add]
  refine FS.sum_le fun i => ?_
  rw [blocks, add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

lemma block_le {T : ℕ} (h : total y ≤ T*v) (i : I) :
    blocks q y v i ≤ T+1 :=
  Nat.add_le_add_right
    (Nat.div_le_of_le_mul (((width_le y _).trans h).trans (mul_comm ..).le)) _

def Active (i : I) (m : Msg K v) : Prop :=
  ∀ a : Fin K, blocks q y v i ≤ a.val → m a = 0

structure Pack (K v : ℕ) where
  send (i) : Load y (Rim q i) → Msg K v
  inj i : Function.Injective (send i)
  rewire i : Rewire (send i)
  active (i z) : Active q y i (send i z)

lemma pack (hv : 0 < v) (h : ∀ i, blocks q y v i ≤ K) :
    Nonempty (Pack q y K v) := by
  let b := blocks q y v
  choose f rew inj using fun i => Rewire.exists_injective
    (α := Load y (Rim q i)) (β := Msg (b i) v) (by
      rw [width_fun, Nat.card_fin, width_bitVec]
      unfold b blocks
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hv).le)
  refine ⟨⟨(fun i z a => if ha : a.val < b i then f i z ⟨a, ha⟩ else 0), ?_, ?_,
    fun _ _ _ ha => dite_eq_right (not_lt.mpr ha)⟩⟩
  · intro i x y eq
    refine inj i (funext fun a => ?_)
    simpa [a.isLt] using congrFun eq ⟨a.val, a.isLt.trans_le (h i)⟩
  · intro i
    refine .pi (fun a => ?_)
    split
    · exact (Rewire.eval _).comp (rew i)
    · exact .const _

end Spokes

end OAI.Geometry.Langlands.EF.Currency
