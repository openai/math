module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Dial
import Mathlib.RingTheory.FreeRing
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Logic.Small.Basic

/-!
# Universal leg value predicate

`O.Plays good x I z` expresses that the operation `x` takes
value `z` on leg parameters in `I`, by an argument using only
marker identities and the jump law over sufficiently small frequency
ranges there, for centers satisfying `good`.

Quantification over a particular universe (same as the inputs)
suffices in the definition: a test on a bigger universe is still generated
by a set of this size. See `Plays.test`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Marker.Ops
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

universe u v
variable {K : Type u} {S : Type v} [Field K] [Ring S]

/-- Jump-law tests on sufficiently short subintervals hear the operation as a scalar. -/
def Plays (O : Ops K S) (good : K → Prop) (x : S)
    (I : NonemptyInterval ℝ) (z : K) : Prop :=
  ∃ ε > 0, ∀ B, B ≤ I → B.length ≤ ε →
    ∀ {T : Type (max u v)} [Ring T]
      (φ : S →+* T) (label : K →+* T),
      JumpRule (O.map φ) label good B →
        φ x = label z

namespace Plays
variable {O : Ops K S} {good : K → Prop} {I : NonemptyInterval ℝ}
variable {x y : S} {z w : K}

lemma mono (h : O.Plays good x I z) {I'} (le : I' ≤ I) :
    O.Plays good x I' z :=
  let ⟨ε,hε,t⟩ := h; ⟨ε,hε,fun _ hb => t _ (hb.trans le)⟩

lemma zero : O.Plays good 0 I 0 :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ φ label _ =>
    (map_zero φ).trans (map_zero label).symm⟩

lemma one : O.Plays good 1 I 1 :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ φ label _ =>
    (map_one φ).trans (map_one label).symm⟩

lemma add (h : O.Plays good x I z) (k : O.Plays good y I w) :
    O.Plays good (x + y) I (z + w) := by
  obtain ⟨ε,e,a⟩ := h
  obtain ⟨δ,d,b⟩ := k
  refine ⟨min ε δ,lt_min e d,?_⟩
  intro B hb len _ _ φ label r
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp len
  rw [map_add, map_add, ← a B hb l₁ _ _ r, ← b B hb l₂ _ _ r]

lemma neg (h : O.Plays good x I z) :
    O.Plays good (-x) I (-z) := by
  obtain ⟨ε,e,a⟩ := h
  refine ⟨ε,e,?_⟩
  intro B hb len _ _ φ label r
  rw [map_neg, map_neg, ← a B hb len _ _ r]

lemma sub (h : O.Plays good x I z) (k : O.Plays good y I w) :
    O.Plays good (x - y) I (z - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : O.Plays good x I z) (k : O.Plays good y I w) :
    O.Plays good (x * y) I (z * w) := by
  obtain ⟨ε,e,a⟩ := h
  obtain ⟨δ,d,b⟩ := k
  refine ⟨min ε δ,lt_min e d,?_⟩
  intro B hb len _ _ φ label r
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp len
  rw [map_mul, map_mul, ← a B hb l₁ _ _ r, ← b B hb l₂ _ _ r]

lemma zero_mul (h : O.Plays good x I 0) :
    O.Plays good (x * y) I 0 := by
  obtain ⟨ε,e,a⟩ := h
  refine ⟨ε,e,?_⟩
  intro B hb len _ _ φ label r
  rw [map_mul, a B hb len _ _ r, map_zero]
  simp

lemma mul_zero (k : O.Plays good y I 0) :
    O.Plays good (x * y) I 0 := by
  obtain ⟨ε,e,a⟩ := k
  refine ⟨ε,e,?_⟩
  intro B hb len _ _ φ label r
  rw [map_mul, a B hb len _ _ r, map_zero]
  simp

lemma sum {ι : Type*} {x : ι → S} {z : ι → K} {s : Finset ι}
    (h : ∀ i ∈ s, O.Plays good (x i) I (z i)) :
    O.Plays good (∑ i ∈ s, x i) I (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hm => h _ (Finset.mem_insert_of_mem hm))

lemma nsmul (h : O.Plays good x I z) (n : ℕ) : O.Plays good (n • x) I (n • z) := by
  induction n with
  | zero => simp only [zero_smul]; exact zero
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma natCast (n : ℕ) : O.Plays good n I n := by
  rw [← nsmul_one, ← nsmul_one (A := K)]; exact one.nsmul _

lemma pow (h : O.Plays good x I z) (n : ℕ) : O.Plays good (x^n) I (z^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Finite overlapping cover (with Lebesgue number). -/
lemma cover {ι : Type*} [Fintype ι] (I' : ι → NonemptyInterval ℝ)
    {δ : ℝ} (pos : 0 < δ)
    (hc : ∀ B : NonemptyInterval ℝ, B ≤ I → B.length ≤ δ → ∃ i, B ≤ I' i)
    (h : ∀ i, O.Plays good x (I' i) z) :
    O.Plays good x I z := by
  obtain ⟨i,_⟩ := hc (.pure I.fst) ⟨le_rfl,I.fst_le_snd⟩ (by simpa using pos.le)
  have : Nonempty ι := ⟨i⟩
  unfold Plays at h
  choose ε hε test using h
  refine ⟨min δ (Finset.univ.inf' Finset.univ_nonempty ε),
    lt_min pos ((Finset.lt_inf'_iff _).mpr (fun i _ => hε i)),?_⟩
  intro B hb len T r
  obtain ⟨lenδ,lenε⟩ := le_min_iff.mp len
  obtain ⟨j,le⟩ := hc B hb lenδ
  exact test j B le (lenε.trans (Finset.inf'_le _ (Finset.mem_univ _)))

end Plays
end BSD.P3.Marker.Ops

namespace BSD.P3.Odd.Ruler

open Marker

variable {K S : Type*} [Field K] [CharZero K] [Ring S]
variable (r : Ruler) {O : Ops K S} (H : O.Laws (· ≠ 0)) (h : O.Full)
variable {good : K → Prop}
include H h

lemma plays (I : NonemptyInterval ℝ) (hi : I ≤ r.band)
    (z : K) (nz : z ≠ 0) (hz : good z) :
    O.Plays good (r.dial O I z) I z := by
  refine ⟨r.s/2,half_pos r.s_pos,?_⟩
  intro B hb len _ _ φ label j
  rw [r.map_dial h]
  exact r.dial_in (H.map _) j (hb.trans hi) len (h.map _) hb z nz hz

lemma plays_away (I : NonemptyInterval ℝ) {J : NonemptyInterval ℝ} (hj : J ≤ r.band)
    (sep : r.Away I J) (z : K) :
    O.Plays good (r.dial O I z) J 0 := by
  refine ⟨r.s/2,half_pos r.s_pos,?_⟩
  intro B hb len _ _ φ label j
  rw [r.map_dial h, map_zero]
  exact r.dial_away (H.map _) j (hb.trans hj) len (h.map _)
    (r.away_mono sep le_rfl hb) z

end BSD.P3.Odd.Ruler

namespace BSD.P3.Marker.Ops
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
universe u v w
variable {K : Type u} {S : Type v} {T : Type w}
variable [Field K] [Ring S] [Ring T]

private lemma factor (f : S →+* T) (g : K →+* T) :
    ∃ (T' : Type (max u v)) (_ : Ring T') (f' : S →+* T') (g' : K →+* T')
      (i : T' →+* T), Function.Injective i ∧ (∀ x, i (f' x) = f x) ∧ (∀ y, i (g' y) = g y) := by
  let p := FreeRing.lift (Sum.elim f g)
  have : Small.{max u v} p.range := small_of_surjective p.rangeRestrict_surjective
  let e := Shrink.ringEquiv.{max u v} p.range
  let f₀ := f.codRestrict p.range fun x => ⟨FreeRing.of (.inl x), FreeRing.lift_of ..⟩
  let g₀ := g.codRestrict p.range fun y => ⟨FreeRing.of (.inr y), FreeRing.lift_of ..⟩
  exact ⟨_,_,e.symm.toRingHom.comp f₀,e.symm.toRingHom.comp g₀,
    p.range.subtype.comp e.toRingHom,Subtype.val_injective.comp e.injective,
    fun x => congrArg Subtype.val (e.apply_symm_apply (f₀ x)),
    fun y => congrArg Subtype.val (e.apply_symm_apply (g₀ y))⟩

/-- Jump-law tests may use a target in any universe. -/
lemma Plays.test {O : Ops K S} {good : K → Prop} {x : S} {I} {z}
    (h : O.Plays good x I z) :
    ∃ ε > 0, ∀ B, B ≤ I → B.length ≤ ε → ∀ {T : Type w} [Ring T]
      (φ : S →+* T) (label : K →+* T),
      JumpRule (O.map φ) label good B → φ x = label z := by
  obtain ⟨ε,pos,t⟩ := h
  refine ⟨ε,pos,?_⟩
  intro B hi len T _ φ label j
  obtain ⟨T', _, φ', label', i, inj, ef, eg⟩ := factor φ label
  rw [← ef, ← eg]
  apply congrArg
  refine t B hi len φ' label' ⟨j.nat,?_,?_⟩
  · intro a u z J
    apply inj
    simp only [map_mul, eg, Ops.map, ef]
    exact j.comm a u z J
  · intro u I J a b c d e f z nz hz
    apply inj
    simp only [map_mul, map_sub, map_zero, eg, Ops.tay, Ops.map, ef]
    exact j.shift a b c d e f z nz hz

end BSD.P3.Marker.Ops

end OAI.NumberTheory.BirchSwinnertonDyer
