module

public import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-!
# Sequential scans for many independent keys

Also offsets for interval allocation, and scatter. With near-linear
circuit bounds via sorting.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Seg

variable {α β γ : Type} {n : ℕ} (z : γ) (step : β × γ → γ)

/-- Scan for single key. -/
def states (x : Fin n → α × β) (a : α) : Fin (n + 1) → γ :=
  run n z (fun i c => if (x i).1 = a then step ((x i).2, c) else c)

/-- State before each item (its own key). -/
def scan (x : Fin n → α × β) (i : Fin n) : γ :=
  states z step x (x i).1 i.castSucc

lemma states_zero (x : Fin n → α × β) (a : α) :
    states z step x a 0 = z := rfl

lemma states_step (x : Fin n → α × β) (a : α) (i : Fin n) :
    states z step x a i.succ =
      if (x i).1 = a then step ((x i).2, states z step x a i.castSucc)
      else states z step x a i.castSucc :=
  run_succ ..

lemma states_idle (x : Fin n → α × β) (a : α) (l r : Fin (n + 1)) (hle : l ≤ r)
    (h : ∀ i, l.val ≤ i.val → i.val < r.val → (x i).1 ≠ a) :
    states z step x a r = states z step x a l := by
  induction r using Fin.induction with
  | zero => rw [hle.antisymm (Fin.zero_le _)]
  | succ i ih =>
    rcases hle.eq_or_lt with rfl | _
    · rfl
    have : i.succ.val = i.val + 1 := rfl
    have : i.castSucc.val = i.val := rfl
    rw [states_step, ite_eq_right (h i (by omega) (by omega))]
    exact ih (by omega) (fun j u v => h j u (by omega))

def nextIdx (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨_, h⟩ else i

/-- Single state; reset on key change. -/
def sorted (y : Fin n → α × β) : Fin n → γ :=
  let us := run n z (fun i c =>
    if (y i).1 = (y (nextIdx i)).1 then step ((y i).2, c) else z)
  fun i => us i.castSucc

lemma sorted_rule [Bus α] [Finite (Pin α)] (x : Fin n → α × β) :
    let σ := Tuple.sort (fun i => serial (x i).1)
    ∀ i, sorted z step (x ∘ σ) i = scan z step x (σ i) := by
  intro σ
  let y := x ∘ σ
  let key := fun i => (y i).1
  obtain ⟨mono, tie⟩ := Tuple.eq_sort_iff.mp
    (show σ = Tuple.sort (fun i => serial (x i).1) from rfl)
  change Monotone (serial ∘ key) at mono
  -- Stable order.
  have t (j i : Fin n) (h : key j = key i) : j < i ↔ σ j < σ i := by
    rcases lt_trichotomy j i with l | rfl | r
    · exact iff_of_true l (tie _ _ l (congrArg serial h))
    · simp
    · exact iff_of_false r.not_gt (tie _ _ r (congrArg serial h.symm)).not_gt
  have first (i : Fin n) (h : ∀ j, j < i → key j ≠ key i) :
      scan z step x (σ i) = z := by
    unfold scan
    rw [states_idle _ _ _ _ 0 _ (Fin.zero_le _), states_zero]
    intro m
    obtain ⟨j, rfl⟩ := σ.surjective m
    intro _ jm e
    exact h j ((t j i e).mpr jm) e
  intro i
  change sorted z step y i = _
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val = 0
    · rw [first i (by intro; omega)]
      simp only [sorted, show i.castSucc = 0 from Fin.ext h, run_zero]
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have jvi : j.val + 1 = i.val := by simp [j]; omega
    have ji : j < i := by omega
    have ji' : i.castSucc = j.succ := Fin.ext jvi.symm
    have nx : nextIdx j = i :=
      (dite_eq_left (jvi.trans_lt i.isLt)).trans (Fin.ext jvi)
    simp only [sorted, ji', run_succ, nx]
    change (if key j = key i then step (_, sorted z step y j) else z) = _
    split
    · rename_i e
      -- Adjacent in sorted order, same key: idle between them in original order.
      rw [ih j ji]
      unfold scan; symm
      rw [states_idle _ _ _ _ (σ j).succ _ ((t _ _ e).mp ji),
        states_step, ite_eq_left (show (x (σ j)).1 = (x (σ i)).1 from e)]
      · rw [← show (x (σ j)).1 = (x (σ i)).1 from e]; rfl
      · intro a
        obtain ⟨l, rfl⟩ := σ.surjective a
        intro jl li ee
        have := (t _ _ (e.trans ee.symm)).mpr jl
        have := (t l i ee).mpr li
        omega
    · rename_i ne
      symm
      apply first
      intro l li e
      apply ne
      exact serial_injective <| (mono ji.le).antisymm <|
        (congrArg serial e.symm).trans_le (mono (by omega))

@[wire_rule]
lemma scan_gates [Bus α] [Bus β] [Bus γ] [Finite (Pin α)] [Finite (Pin β)]
    [Finite (Pin γ)] {k : ℕ} (hk : Gates step k) :
    Gates (scan (α := α) (n := n) z step)
      (2 ^ (shield 50) * sortCost n (width α + width β + width γ + k)) := by
  refine Gates.congr (f := fun x =>
    let keys := fun i => serial (x i).1
    let y := reorder keys x
    reorder (sortIdx keys) (sorted z step y)) ?_ ?_
  · wire [sorted, hk]; oom
  · intro x
    funext i
    simp [reorder, sortIdx, Tuple.sort_perm, sorted_rule]

/-! ## Offsets -/

variable {ι : Type} [Fintype ι] {d : ℕ} (w : ι → α × Fin d)

def charge (k : ℕ) (a : α) :=
  ∑ j, if ((Finite.equivFin ι) j).val < k ∧ (w j).1 = a then (w j).2.val else 0

lemma charge_lt (k) (a : α) : charge w k a < Nat.card ι * d + 1 := by
  apply Nat.lt_succ_of_le
  exact le_trans (sum_le_card_nsmul _ _ d (fun j _ => by split; exact (w j).2.isLt.le; simp))
    (by simp [Nat.card_eq_fintype_card])

/-- Offset allocating an interval of the requested size per key. -/
def offset (i : ι) : Fin (Nat.card ι * d + 1) :=
  ⟨charge w ((Finite.equivFin ι) i).val (w i).1, charge_lt ..⟩

lemma charge_step (i : ι) (a : α) :
    charge w (((Finite.equivFin ι) i).val + 1) a =
    charge w ((Finite.equivFin ι) i).val a + if (w i).1 = a then (w i).2.val else 0 := by
  unfold charge
  rw [← Fintype.sum_ite_eq' i (fun i => if (w i).1 = a then (w i).2.val else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · have ne : ((Finite.equivFin ι) j).val ≠ ((Finite.equivFin ι) i).val :=
      fun e => h ((Finite.equivFin ι).injective (Fin.ext e))
    simp only [ite_eq_right h, add_zero,
      show ((Finite.equivFin ι) j).val < ((Finite.equivFin ι) i).val + 1 ↔
        ((Finite.equivFin ι) j).val < ((Finite.equivFin ι) i).val by omega]

lemma offset_end (i : ι) :
    (offset w i).val + (w i).2.val ≤ ∑ j, if (w j).1 = (w i).1 then (w j).2.val else 0 := by
  have h := charge_step w i (w i).1
  rw [ite_eq_left rfl] at h
  simp only [offset, ← h]
  exact sum_le_sum fun j _ => by split; rename_i hj; rw [ite_eq_left hj.2]; simp

lemma offset_le {i j : ι} (e : (w i).1 = (w j).1)
    (lt : (Finite.equivFin ι) i < (Finite.equivFin ι) j) :
    (offset w i).val + (w i).2.val ≤ (offset w j).val := by
  have h := charge_step w i (w i).1
  rw [ite_eq_left rfl] at h
  simp only [offset, ← h]
  exact sum_le_sum fun k _ => by
    split
    · rename_i hk
      rw [ite_eq_left ⟨by omega, hk.2.trans e⟩]
    · simp

lemma offset_inj {i j : ι} (e : (w i).1 = (w j).1) {k l : ℕ}
    (hi : k < (w i).2.val) (hj : l < (w j).2.val)
    (h : (offset w i).val + k = (offset w j).val + l) : i = j ∧ k = l := by
  rcases lt_trichotomy ((Finite.equivFin ι) i) ((Finite.equivFin ι) j) with a | a | a
  · have := offset_le w e a; omega
  · simp at a; subst j; exact ⟨rfl, by omega⟩
  · have := offset_le w e.symm a; omega

@[wire_rule] lemma offset_gates [Bus α] [Finite (Pin α)] :
    Gates (offset (ι := ι) (α := α) (d := d))
      (2 ^ (shield 120) * sortCost (Nat.card ι) (width α + Nat.clog 2 d)) := by
  let inc := fun p : Fin d × Fin (Nat.card ι * d + 1) =>
    let k := p.2.val + p.1.val
    if h : k < Nat.card ι * d + 1 then (⟨k, h⟩ : Fin _) else 0
  have hi : Gates inc (2 ^ 24 * (1 + Nat.clog 2 d + Nat.clog 2 (Nat.card ι * d + 1))) := by
    unfold inc; wire; oom
  let e := Finite.equivFin ι
  refine Gates.congr (f := fun w =>
    let y := scan 0 inc (fun j => w (e.symm j))
    fun i => y (e i)) ?_ ?_
  · wire [hi]; oom
  intro w
  have st (a) (k) : (states 0 inc (fun j => w (e.symm j)) a k).val =
      charge w k.val a := by
    induction k using Fin.induction with
    | zero => simp [states_zero, charge]
    | succ j ih =>
      have he := charge_step w (e.symm j) a
      rw [show (Finite.equivFin ι) (e.symm j) = j from e.apply_symm_apply _] at he
      rw [states_step, Fin.val_succ]
      simp only [Fin.val_castSucc] at ih
      split
      · rename_i ok
        rw [ite_eq_left ok] at he
        generalize states 0 inc _ a j.castSucc = q at ih ⊢
        simp only [inc, ih, ← he, charge_lt, dite_true]
      · rename_i no
        rw [ih, he, ite_eq_right no, Nat.add_zero]
  ext i
  simp [scan, offset, st]; rfl

/-! ## Scatter -/

variable [Finite α]

@[wire_rule] def overwrite (q : Option β × Option β) : Option β :=
  if q.1.isSome then q.1 else q.2

def line (x : ι → α × Option β) :=
  Fin.append (fun j => x ((Finite.equivFin ι).symm j))
    (fun j => ((Finite.equivFin α).symm j, none))

/-- Scatter present payloads by key. If several, one wins (cf. `scatter_spec`). -/
def scatter (x : ι → α × Option β) : α → Option β :=
  let y := scan none overwrite (line x)
  fun a => y (((Finite.equivFin α) a).natAdd _)

@[wire_rule] lemma scatter_gates [Bus α] [Bus β] [Finite (Pin α)] [Finite (Pin β)] :
    Gates (scatter (ι := ι) (α := α) (β := β))
      (2 ^ (shield 100) * sortCost (Nat.card ι + Nat.card α) (width α + width β)) := by
  unfold scatter line
  wire; oom

lemma scatter_spec (x : ι → α × Option β) (a : α) :
    (scatter x a = none ∧ ∀ i, (x i).1 = a → (x i).2 = none) ∨
    ∃ i b, x i = (a, some b) ∧ scatter x a = some b := by
  unfold scatter scan
  simp only [line, Fin.append_right, Equiv.symm_apply_apply]
  have h k :
      (states none overwrite (line x) a k = none ∧
        ∀ j, j.val < k.val → (line x j).1 = a → (line x j).2 = none) ∨
      ∃ j b, line x j = (a, some b) ∧ states none overwrite (line x) a k = some b := by
    induction k using Fin.induction with
    | zero => simp [states_zero]
    | succ j ih =>
      rw [states_step]
      by_cases ok : (line x j).1 = a ∧ (line x j).2.isSome
      · obtain ⟨e, b, z⟩ := And.imp_right Option.isSome_iff_exists.mp ok
        exact .inr ⟨j, b, Prod.ext e z, by simp [e, z, overwrite]⟩
      push Not at ok
      rw [show (if (line x j).1 = a then overwrite ((line x j).2, _) else _) = _ from
        (ite_eq_right_iff.mpr (fun e => by simp [overwrite, ok e]))]
      rcases ih with ⟨z, t⟩ | v
      · left; refine ⟨z, fun i l e => ?_⟩
        rcases (show i ≤ j from Nat.lt_succ_iff.mp l).lt_or_eq with lt | rfl
        · exact t i lt e
        · simpa using ok e
      · exact .inr v
  rcases h (((Finite.equivFin α) a).natAdd (Nat.card ι)).castSucc with ⟨z, t⟩ | ⟨j, b, p, q⟩
  · left; refine ⟨z, fun i => ?_⟩
    specialize t (((Finite.equivFin ι) i).castAdd _) (by
      change ((Finite.equivFin ι) i).val < Nat.card ι + _; omega)
    simpa [line] using t
  · induction j using Fin.addCases with
    | left j => exact .inr ⟨_, _, by simpa [line] using p, q⟩
    | right j => simp [line] at p

lemma scatter_has (x : ι → α × Option β) {a : α} {b : β} (h : scatter x a = some b) :
    ∃ i, x i = (a, some b) := by
  have t := scatter_spec x a
  rw [h] at t
  obtain ⟨i, c, k, l⟩ := t.resolve_left (by simp)
  exact ⟨i, Option.some.inj l ▸ k⟩

lemma scatter_eq (x : ι → α × Option β) {a : α} {b : β} {i : ι}
    (h : x i = (a, some b)) (inj : ∀ j u, x j = (a, some u) → j = i) :
    scatter x a = some b := by
  rcases scatter_spec x a with ⟨_, t⟩ | ⟨j, u, k, l⟩
  · specialize t i; simp [h] at t
  · rw [inj j u k, h] at k
    exact l.trans (congrArg Prod.snd k.symm)

end OAI.NumberTheory.HeckeWeil.Flats.Seg
