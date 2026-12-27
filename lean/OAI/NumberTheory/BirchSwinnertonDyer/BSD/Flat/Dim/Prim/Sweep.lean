module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim.Scan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BN.Bitonic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Sweeps

An array of rows (key, rank, value). We sum the values at the same key
and lesser rank. Tied rows (same key and rank) allowed when both values zero.
This will cover segmented prefixes as well as many-to-one lookup;
the ties are useful so lookup needn't pay for sorting by the query indices.

Check answers by sorting along with the input and then using local
equations as in Scan. `Honors.equations` applies.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

open BN Fintype

@[expose] public section

abbrev Row := (ℕ × ℕ) × ℕ

variable {I : Type}

def Ties (t : I → Row) := ∀ i j, i ≠ j → (t i).1 = (t j).1 → (t i).2 = 0

def smallRow (b : ℕ) (x : Row) :=
  x.1.1 < 2^b ∧ x.1.2 < 2^b ∧ x.2 < 2^b

/-- Prefix sums per key, by rank. -/
def sweep [Fintype I] (t : I → Row) (j : I) : ℕ :=
  ∑ i with (t i).1.1 = (t j).1.1 ∧ (t i).1.2 < (t j).1.2, (t i).2

end

variable {I Ω : Type} {b : ℕ}

private abbrev Frame := Row × ℕ

private def small (b : ℕ) (x : Frame) := smallRow b x.1 ∧ x.2 < 2^b

private def key (x : Frame) : ℕ ×ₗ ℕ := toLex x.1.1

private def one (s : Stage I) (x : I → Frame) (i : I) :=
  x (s.route (key ∘ x) i)

private def sort (l : List (Stage I)) (x : I → Frame) : I → Frame :=
  l.foldl (fun x s => one s x) x

private theorem keys (l : List (Stage I)) (x : I → Frame) :
    key ∘ sort l x = run l (key ∘ x) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [run_cons]
    have e : s.run (key ∘ x) = key ∘ one s x := funext (s.run_apply _)
    rw [e]
    exact ih _

private theorem arrange (l : List (Stage I)) (x : I → Frame) :
    ∃ e : I ≃ I, sort l x = fun i => x (e i) := by
  induction l generalizing x with
  | nil => exact ⟨.refl _,rfl⟩
  | cons s l ih =>
    obtain ⟨e,he⟩ := ih (one s x)
    exact ⟨e.trans (s.route_involutive (key ∘ x)).toPerm,he⟩

private lemma cmp (x : Ω → Frame × Frame) (h : ∀ ω, small b (x ω).1)
    (k : ∀ ω, small b (x ω).2) :
    Honors (40*(b+1)) x (fun a => decide (key a.1 < key a.2)) := by
  have A := (Honors.id x).fst.fst.fst
  have B := (Honors.id x).snd.fst.fst
  have C := A.fst.pair B.fst
  have L := C.trans (ltN _ (fun _ => (h _).1.1) (fun _ => (k _).1.1))
  have E := C.trans (eqN _ (fun _ => (h _).1.1) (fun _ => (k _).1.1))
  have R := (A.snd.pair B.snd).trans (ltN _ (fun _ => (h _).1.2.1) (fun _ => (k _).1.2.1))
  refine (((L.pair (E.pair R)).trans
    (tri (fun a => a.1 || a.2.1 && a.2.2) _)).congr ?_).mono (by omega)
  intro a
  simp [key, Prod.Lex.toLex_lt_toLex]

private lemma width (x : Ω → Frame) (h : ∀ ω, small b (x ω)) : Fits (4*b) x := by
  rw [show 4*b = b+b+b+b by omega]
  exact (((Fits.nat (fun _ => (h _).1.1)).pair
    (.nat (fun _ => (h _).1.2.1))).pair
    (.nat (fun _ => (h _).1.2.2))).pair
    (.nat (fun _ => (h _).2))

variable [Fintype I]

private lemma op_one (s : Stage I) (x : Ω → I → Frame)
    (h : ∀ ω i, small b (x ω i)) :
    Honors (card I * (64*(b+1))) x (one s) := by
  apply Honors.pi_const
  intro i
  let j := s.mate i
  let a := if s.hi i then i else j
  let d := if s.hi i then j else i
  have X := Honors.id x
  have T := ((X.app a).pair (X.app d)).trans (cmp _ (fun _ => h _ _) (fun _ => h _ _))
  refine (((T.pair ((X.app j).pair (X.app i))).trans
    (mux _ (width (b := b) _ ?_))).congr ?_).mono (by omega)
  · rintro (ω|ω) <;> exact h _ _
  · intro t
    cases k : s.hi i <;> simp [one, Stage.route, a, d, k, j] <;> split <;> rfl

private lemma op_sort (l : List (Stage I)) (x : Ω → I → Frame)
    (h : ∀ ω i, small b (x ω i)) :
    Honors (l.length * (card I * (64*(b+1)))) x (sort l) := by
  induction l generalizing x with
  | nil => rw [List.length_nil, zero_mul]; exact Honors.id x
  | cons s l ih =>
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact (op_one s x h).trans (ih _ (fun _ _ => h _ _))

section Verify
variable [LinearOrder I]

private theorem from_sorted {t : I → Row} (ht : Ties t)
    (e : I ≃ I) (he : Monotone (fun i => toLex (t (e i)).1)) (j : I) :
    partials (fun i => (t (e i)).1.1) (fun i => (t (e i)).2) j = sweep t (e j) := by
  rw [sweep, Finset.sum_filter, ← e.sum_comp, partials, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    split
    · rfl
    rename_i k
    refine ht _ (e j) (e.injective.ne h.1.ne) (Prod.ext h.2 ?_)
    have q := Prod.Lex.toLex_le_toLex.mp (he h.1.le)
    omega
  · rename_i h
    split
    · rename_i k
      exact False.elim (h ⟨he.reflect_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr k)), k.1⟩)
    · rfl

private noncomputable def stepR (x : I → Frame) :=
  rhs (fun i => (x i).1.1.1) (fun i => (x i).1.2) (fun i => (x i).2)

private theorem verified {l : List (Stage I)} (hl : Sorts l)
    {t : I → Row} (ht : Ties t) (z : I → ℕ) :
    let y := sort l (fun i => (t i,z i))
    stepR y = (fun i => (y i).2) ↔ z = sweep t := by
  let x i := (t i,z i)
  obtain ⟨e,he⟩ := arrange l x
  have h : Monotone (key ∘ sort l x) := by rw [keys]; exact hl _
  rw [he] at h
  dsimp only; rw [he,stepR,equation]
  · simp only [x, funext_iff, from_sorted ht e h]
    exact ⟨fun v i => by obtain ⟨j,rfl⟩ := e.surjective i; exact v j, fun v i => v _⟩
  · intro i j ij
    rcases Prod.Lex.toLex_le_toLex.mp (h ij) with a|a
    · exact a.le
    · exact a.1.le

private theorem op_check (l : List (Stage I)) (x : Ω → I → Frame)
    (h : ∀ ω i, small b (x ω i)) :
    Honors ((l.length + 1) * (card I * (64*(b+1)))) x
      (fun t => (stepR (sort l t), fun i => (sort l t i).2)) := by
  let y ω := sort l (x ω)
  have hy ω i : small b (y ω i) := by
    obtain ⟨e,he⟩ := arrange l (x ω)
    unfold y
    rw [he]
    exact h _ _
  have K := Wired.pi fun i : I => ((Wired.id (α := I → Frame)).app i).fst.fst.fst
  have V := Wired.pi fun i : I => ((Wired.id (α := I → Frame)).app i).fst.snd
  have Z := Wired.pi fun i : I => ((Wired.id (α := I → Frame)).app i).snd
  have T := Honors.pre y (K.pair (V.pair Z))
    (op_rhs _ (fun ω i => (hy ω i).1.1) (fun ω i => (hy ω i).1.2.2) (fun ω i => (hy ω i).2))
  exact ((op_sort l x h).trans (T.pair (.wired _ Z))).mono (by ring_nf; exact le_rfl)

private theorem via_sort {α : Type} [View α]
    (x : Ω → α) (xr : HasReadings x)
    (t : α → I → Row) (wt : Wired t) (ht : ∀ a, Ties (t a))
    (sm : ∀ ω i, smallRow b (t (x ω) i))
    (bd : ∀ ω i, sweep (t (x ω)) i < 2^b)
    {d : ℕ} (ci : card I = 2^d) :
    Honors ((d^2 + 1) * (card I * (64*(b+1)))) x
      (fun a => sweep (t a)) := by
  obtain ⟨l,sz,hl⟩ := exists_sorter d I ci
  have p : Wired (fun z : α × (I → ℕ) => fun i => (t z.1 i,z.2 i)) :=
    Wired.pi fun i => ((wt.app i).comp Wired.id.fst).pair (Wired.id.snd.app i)
  refine Honors.equations xr (.pi (fun i => readable (fun ω => bd ω i))) ?_ ?_
    ((Honors.pre _ p (op_check l _ (fun ω i => ⟨sm ω i,bd ω i⟩))).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1)))
  · exact fun ω => (verified hl (ht _) _).mpr rfl
  · exact fun _ _ => (verified hl (ht _) _).mp

end Verify

private lemma next {d m : ℕ} (hm : 0 < m) (hd : m ≤ 2^d) :
    ∃ n, n ≤ d ∧ m ≤ 2^n ∧ 2^n ≤ 2*m := by
  induction d with
  | zero => exact ⟨0,le_rfl,hd,by omega⟩
  | succ d ih =>
    by_cases h : m ≤ 2^d
    · obtain ⟨n,hn,g⟩ := ih h
      exact ⟨n,by omega,g⟩
    · exact ⟨_,le_rfl,hd,by rw [pow_succ]; omega⟩

public theorem op_sweep {α : Type} [View α]
    (x : Ω → α) (xr : HasReadings x)
    (t : α → I → Row) (wt : Wired t) (ht : ∀ a, Ties (t a))
    (pos : ∀ a i, (t a i).1.2 ≠ 0)
    (sm : ∀ ω i, smallRow b (t (x ω) i))
    (bd : ∀ ω i, sweep (t (x ω)) i < 2^b)
    {d : ℕ} (ci : card I ≤ 2^d) :
    Honors ((d^2 + 1) * ((2 * card I) * (64*(b+1)))) x
      (fun a => sweep (t a)) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    exact ((Honors.const x (fun _ => 0)).congr (fun _ => funext (fun i => isEmptyElim i))).mono
      (Nat.zero_le _)
  | inr _ =>
    obtain ⟨n,hn,m,M⟩ := next card_pos ci
    let J := Fin (2^n - card I)
    have c : card (I ⊕ J) = 2^n := by
      rw [card_sum, card_fin, Nat.add_sub_of_le m]
    let e := equivFin (I ⊕ J)
    let := LinearOrder.lift' e e.injective
    let t' a : I ⊕ J → Row := Sum.elim (t a) (fun _ => ((0,0),0))
    have w : Wired t' := by
      apply Wired.pi
      rintro (i|j)
      · exact wt.app i
      · exact Wired.const _
    have h a : Ties (t' a) := by
      rintro (i|i) (j|j) ne eq
      · exact ht a i j (fun k => ne (congrArg _ k)) eq
      · exact False.elim (pos a i (congrArg Prod.snd eq))
      · rfl
      · rfl
    have z : 0 < 2^b := Nat.pow_pos (by decide)
    have s ω : ∀ i, smallRow b (t' (x ω) i) := by
      rintro (i|i)
      · exact sm ω i
      · exact ⟨z,z,z⟩
    have eq a i : sweep (t' a) (.inl i) = sweep (t a) i := by
      simp [sweep, Finset.sum_filter, Fintype.sum_sum_type, t']
    have sz ω : ∀ i, sweep (t' (x ω)) i < 2^b := by
      rintro (i|i)
      · rw [eq]; exact bd ω i
      · simp [sweep,t']
    have a := via_sort x xr t' w h s sz c
    refine ((a.map (Wired.pi (fun i => Wired.id.app (.inl i)))).congr
      (fun a => funext (eq a))).mono ?_
    rw [c]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left hn _) _)
      (Nat.mul_le_mul_right _ M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
