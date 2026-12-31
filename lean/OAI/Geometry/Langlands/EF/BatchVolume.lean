module

public import OAI.Geometry.Langlands.EF.BV.Arithmetic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log
import OAI.Geometry.Langlands.EF.Bitonic.BatchFacts
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Trivalent volumes: batch tensors

`TC.reorder` (stable tuple reorder by unsigned keys) and `TC.batch`
(batch evaluation), as `tvolume` rules. Via Batcher merges and adjacent
agreement constraints. For EF pure tensor-volume estimates only.
-/

noncomputable section
namespace OAI.Geometry.Langlands.EF

@[expose] public def reorder {α : Type} {n w : ℕ}
    (keys : Fin n → BitVec w) (xs : Fin n → α) : Fin n → α :=
  xs ∘ Tuple.sort (BitVec.toNat ∘ keys)

@[expose] public def batch {α β ι : Type} (mem : α → β) (idx : ι → α) : ι → β :=
  mem ∘ idx

open Bitonic

variable {α : Type} [Bits α] {n w : ℕ}

private lemma wire_append {m : ℕ} :
    TC 0 (fun x : Vec n α × Vec m α ↦ Fin.append x.1 x.2) := by
  apply TC.rewire
  apply Rewire.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (Rewire.eval i).comp .fst
  | right i =>
    simp only [Fin.append_right]
    exact (Rewire.eval i).comp .snd

private lemma exists_merge (key : α → ℕ) {c : ℕ}
    (h : TC c (fun x : α × α ↦ comparePair key x.1 x.2)) {d : ℕ}
    (hn : n = 2^d) :
    ∃ M : Vec n α → Vec n α, Merges key M ∧ TC (n * c * d) M := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    rw [Nat.mul_zero]
    exact ⟨id, fun x _ ↦ singleton_sorts _ _, .rewire .id⟩
  | succ d ih =>
    rw [pow_succ, Nat.mul_two] at hn
    let p := 2^d
    change n = p+p at hn
    subst n
    obtain ⟨M, hm, tv⟩ := ih (n := p) rfl
    refine ⟨_, split_merges key hm, ?_⟩
    unfold splitStep
    tvolume [tv, h, @wire_append]
    simp [finsum_eq_sum_of_fintype]
    ring_nf
    omega

private lemma exists_sort (key : α → ℕ) {c : ℕ}
    (h : TC c (fun x : α × α ↦ comparePair key x.1 x.2)) {d : ℕ}
    (hn : n = 2^d) :
    ∃ S : Vec n α → Vec n α, Sorts key S ∧ TC (n * c * d^2) S := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    simp only [sq, Nat.mul_zero]
    exact ⟨id, singleton_sorts _, .rewire .id⟩
  | succ d ih =>
    let p := 2^d
    have e : p+p = 2^(d+1) := by rw [pow_succ, Nat.mul_two]
    rw [← e] at hn
    subst n
    obtain ⟨M, hm, tv⟩ := exists_merge key h e
    obtain ⟨S, hs, tv'⟩ := ih (n := p) rfl
    refine ⟨_, join_sorts key hm hs, ?_⟩
    unfold joinStep
    tvolume [tv, tv', @wire_append]
    simp
    ring_nf
    omega

private lemma cmp :
    TC (18 * (w + width α)) (fun x : Rec w α × Rec w α ↦ comparePair val x.1 x.2) := by
  unfold comparePair val
  have hh (x y : BitVec w) : x.ule y = true ↔ x.toNat ≤ y.toNat := BitVec.ule_iff_le
  simp only [← hh, ← Bool.cond_eq_ite]
  tvolume
  simp only [Rec, width_prod, width_bitVec]
  omega

private lemma reo_cost (n W w : ℕ) :
    2 ^ Nat.clog 2 n * (18 * (1 + (w + Nat.clog 2 n) + W)) * Nat.clog 2 n ^ 2 ≤
      36 * n * (W + w + Nat.clog 2 n + 1) * (Nat.clog 2 n + 1)^2 := by
  cases e : Nat.clog 2 n with
  | zero => simp
  | succ d =>
    have h : 2^(d+1) ≤ n * 2 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_lt_of_lt_clog (by omega)).le
    rw [show 36*n = n*2*18 by ring, Nat.mul_assoc (n*2) 18]
    rw [show 1 + (w + d.succ) + W = W + w + d.succ + 1 by omega]
    gcongr <;> omega

@[tv_rule] public lemma TC.reorder :
    TC (36 * n * (width α + w + Nat.clog 2 n + 1) * (Nat.clog 2 n + 1)^2)
      (fun x : (Fin n → BitVec w) × (Fin n → α) ↦ EF.reorder x.1 x.2) := by
  let d := Nat.clog 2 n
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (Nat.le_pow_clog (by decide : 1 < 2) n)
  change 2^d = n + m at e
  obtain ⟨S, hs, tv⟩ := exists_sort _ (cmp (α := α) (w := 1+(w+d))) e.symm
  let a : α := bits.symm fun _ ↦ false
  refine TC.congr (f := fun x ↦
    let y := S (Fin.append (stamp d x.1 x.2) (dummy w d m a))
    fun i ↦ (y (i.castAdd m)).2) ?_ ?_
  · unfold stamp
    tvolume [tv, @wire_append]
    simp only [Nat.add_zero, Nat.zero_add, finsum_zero]
    rw [← e]
    exact reo_cost _ _ _
  · exact fun x ↦ funext (stable e.ge x.1 x.2 a hs)

private lemma enum (A : Type) [Finite A] {k : ℕ} (e : Nat.card A = k) :
    Nonempty (Fin k ≃ A) := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at e
  exact ⟨(Fintype.equivFinOfCardEq e).symm⟩

private lemma encode (α : Type) [Bits α] :
    ∃ f : α → BitVec (width α), Function.Injective f ∧ TC 0 f := by
  obtain ⟨e⟩ := enum (pos α) (k := width α) rfl
  let f (x : α) := BV.ofBits fun i ↦ bits x (e i)
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    have h' : (fun i ↦ bits x (e i)) = fun i ↦ bits y (e i) :=
      (bits (α := BitVec (width α))).symm.injective h
    exact bits.injective (e.surjective.injective_comp_right h')
  · unfold f
    tvolume
    simp

variable {β ι : Type} [Bits β] [Finite ι]
local notation "A" => ((α → β) × (ι → α))
local notation "Out" => (ι → β)

private lemma tc_records (e : Fin n ≃ α ⊕ ι) {f : α → BitVec w} (h : TC 0 f) :
    TC 0 (fun x : A × Out ↦ records e f x.1.1 x.1.2 x.2) := by
  refine (TC.pi (n := fun _ ↦ 0) ?_).mono (by simp)
  intro i
  unfold records
  cases e i
  · simp only [Sum.elim_inl]
    tvolume
    decide
  · simp only [Sum.elim_inr]
    tvolume [h]
    decide

private def budget (n b : ℕ) :=
  n * (b + Nat.clog 2 n + 1) * (Nat.clog 2 n + 1)^2

private lemma cost_aux (n b a : ℕ) (ha : a ≤ Nat.clog 2 n) :
    n * b + n * (3 * b + 12 * a) +
      36 * n * (a + b + a + Nat.clog 2 n + 1) * (Nat.clog 2 n + 1)^2 ≤ 125 * budget n b := by
  unfold budget
  generalize Nat.clog 2 n = l at *
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  ring_nf
  omega

private lemma tv_graph (e : Fin n ≃ α ⊕ ι)
    (hw : width α ≤ Nat.clog 2 n) :
    TV (125 * budget n (width β))
      (fun x : A × Out ↦ iv (batch x.1.1 x.1.2 = x.2)) := by
  obtain ⟨f, hf, h⟩ := encode α
  have tr := tc_records (β := β) e h
  refine TV.congr (T := fun x ↦
    let r := records e f x.1.1 x.1.2 x.2
    let s := reorder (fun i ↦ (r i).1) r
    iv (lhs s = rhs s)) ?_ ?_
  · unfold lhs rhs
    tvolume [tr]
    simp [finsum_eq_sum_of_fintype, Rec]
    exact cost_aux _ _ _ hw
  · intro x
    exact congrArg iv (propext (lookup e hf _ _ _))

private lemma cost_out (n b k : ℕ) (h : k ≤ n) :
    125 * budget n b + k * b ≤
      126 * n * (b + Nat.clog 2 n + 1) * (Nat.clog 2 n + 1)^2 := by
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right b h) _).trans
  unfold budget
  ring_nf
  omega

@[tv_rule] public lemma TC.batch :
    TC (126 * (Nat.card α + Nat.card ι) * (width β + Nat.clog 2 (Nat.card α + Nat.card ι) + 1) *
          (Nat.clog 2 (Nat.card α + Nat.card ι) + 1)^2)
      (fun x : (α → β) × (ι → α) ↦ EF.batch x.1 x.2) := by
  let n := Nat.card α + Nat.card ι
  obtain ⟨e⟩ := enum (α ⊕ ι) (k := n) Nat.card_sum
  have hw : width α ≤ Nat.clog 2 n := by
    have h : Nat.clog 2 (Nat.card α) = width α := by
      rw [Bits.card, Nat.clog_pow _ _ (by decide)]
    exact h ▸ Nat.clog_mono_right _ (Nat.le_add_right _ _)
  refine (TC.ofGraph (tv_graph e hw)).mono ?_
  rw [width_fun]
  exact cost_out _ _ _ (Nat.le_add_left _ _)

end OAI.Geometry.Langlands.EF
