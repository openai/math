module

public import OAI.NumberTheory.HeckeWeil.Flats.Sort
public import OAI.NumberTheory.HeckeWeil.Flats.CheckSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-!
# Parsimonious certificate for batched lookup using a permutation tag

`verify_iff`: correct reads iff some valid permutation call verifies;
call then unique. Verification, *excluding* validity, has cost linear
in size of call (`verify`; `test_gates`, `records_zero`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace LoadTag

variable {α ι κ : Type} {n w : ℕ}

-- Flat list of key/value pairs; certify that the key determines the value.
@[oom_inline] abbrev Log (ι α : Type) (n : ℕ) := Fin n → ι × α

variable [Bus ι] [Bus α] [Finite (Pin ι)] [Finite (Pin α)]

def Agrees (u : Log ι α n) : Prop :=
  ∀ i j, (u i).1 = (u j).1 → (u i).2 = (u j).2

def key (u : Log ι α n) (i : Fin n) := serial (u i).1

/-- Stable-sort order by key, *and* consistent value across ties. -/
@[wire_rule] def ordered (a b : (ι × α) × Fin n) : Prop :=
  serial a.1.1 ≤ serial b.1.1 ∧
    (serial a.1.1 = serial b.1.1 → a.1.2 = b.1.2 ∧ a.2 < b.2)

omit [Bus α] [Finite (Pin α)] in
lemma ordered_trans {a b d : (ι × α) × Fin n} (h₁ : ordered a b) (h₂ : ordered b d) :
    ordered a d := by
  refine ⟨h₁.1.trans h₂.1, fun h => ?_⟩
  obtain ⟨e, i⟩ := h₁.2 (h₁.1.antisymm (h₂.1.trans_eq h.symm))
  obtain ⟨f, j⟩ := h₂.2 (h₂.1.antisymm (h.symm.trans_le h₁.1))
  exact ⟨e.trans f, i.trans j⟩

omit [Bus α] [Finite (Pin α)] in
lemma ordered_iff (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    (∀ i j, i < j → ordered (u (σ i), σ i) (u (σ j), σ j)) ↔
      Agrees u ∧ σ = Tuple.sort (key u) := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    refine ⟨?_, monotone_iff_forall_lt.mpr (fun i j he => (h i j he).1),
      fun i j he e => ((h i j he).2 e).2⟩
    intro i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    intro e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((h _ _ lt).2 (congrArg serial e)).1
    · rfl
    · exact ((h _ _ gt).2 (congrArg serial e.symm)).1.symm
  · rintro ⟨a, m, t⟩ i j hij
    exact ⟨m hij.le, fun e => ⟨a _ _ (serial_injective e), t i j hij e⟩⟩

variable (hw : width ((ι × α) × Fin n) ≤ w)

def call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : Call n w :=
  ⟨σ.symm, fun i => enc hw (u i, i), fun i => enc hw (u (σ i), σ i)⟩

lemma valid_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : (call hw u σ).Valid :=
  ⟨σ.symm.bijective, by simp [call]⟩

def increasing (x : Fin n → (ι × α) × Fin n) : Prop :=
  ∀ i j, i < j → ordered (x i) (x j)

/-- Verify permutation-call records; destination side in order. -/
def test (u : Log ι α n) (p : Call n w) : Prop :=
  let xs := fun i => (dec hw (p.tgt i)).getD (u i, i)
  p.src = (fun i => enc hw (u i, i)) ∧
    increasing xs

lemma test_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    test hw u (call hw u σ) ↔ Agrees u ∧ σ = Tuple.sort (key u) := by
  simp [test, call, increasing, ordered_iff]

lemma test_iff (u : Log ι α n) (p : Call n w) :
    test hw u p ∧ p.Valid ↔ Agrees u ∧ p = call hw u (Tuple.sort (key u)) := by
  constructor
  · rintro ⟨h, hp⟩
    let σ := (Equiv.ofBijective _ hp.1).symm
    have e : p = call hw u σ := by
      refine Call.ext rfl h.1 ?_
      funext i
      obtain ⟨j, rfl⟩ := hp.1.2 i
      rw [hp.2, h.1]
      change _ = enc hw (u (σ (σ.symm j)), σ (σ.symm j))
      rw [σ.apply_symm_apply]
    rw [e, test_call] at h
    exact ⟨h.1, e.trans (by rw [h.2])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(test_call ..).mpr ⟨a, rfl⟩, valid_call ..⟩

@[wire_rule]
lemma increasing_gates :
    Gates (increasing (α := α) (ι := ι) (n := n))
      (2 ^ 24 * n * (1 + width ((ι × α) × Fin n))) := by
  -- Only need to test adjacent pairs.
  refine Gates.congr (f := fun x =>
    ∀ j : Fin n, let i : Fin n := ⟨j.val - 1, by omega⟩; i ≥ j ∨ ordered (x i) (x j)) ?_ ?_
  · wire; oom
  · intro x
    dsimp only
    ext
    constructor
    · intro h i j lt
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        let k : Fin n := ⟨j.val - 1, by omega⟩
        have kj : k < j := by simp [k, Fin.lt_def]; omega
        have ik : i ≤ k := by simp [k, Fin.le_def]; omega
        have b := (h j).resolve_left kj.not_ge
        rcases ik.lt_or_eq with e | e
        · exact ordered_trans (ih k kj e) b
        · exact e.symm ▸ b
    · exact fun h _ => or_iff_not_imp_left.mpr (fun e => h _ _ (not_le.mp e))

@[wire_rule] lemma test_gates [Ready ι] [Ready α] :
    Gates (fun p : Log ι α n × Call n w => test hw p.1 p.2)
      (2 ^ (shield 50) * (1 + n) * (1 + w)) := by
  unfold test
  wire; oom [hw]

variable [Finite ι] [Finite κ] [Nonempty ι] (hn : Nat.card ι + Nat.card κ ≤ n)

/-- Concatenate memory and read claims (and pad). -/
def records (data : ι → α) (keys : κ → ι) (values : κ → α) : Log ι α n :=
  let e := (Finite.equivFin ι).symm
  let f := (Finite.equivFin κ).symm
  let u := Fin.append (fun j => (e j, data (e j)))
    (fun j => (keys (f j), values (f j)))
  let z : ι := Classical.ofNonempty
  fun j => if hj : j.val < Nat.card ι + Nat.card κ then u ⟨j.val, hj⟩ else (z, data z)

omit [Finite (Pin ι)] [Finite (Pin α)] in
@[wire_rule] lemma records_zero :
    Gates (fun p : (ι → α) × (κ → ι) × (κ → α) =>
      records (n := n) p.1 p.2.1 p.2.2) 0 := by
  unfold records
  wire; oom

omit [Bus ι] [Bus α] [Finite (Pin ι)] [Finite (Pin α)] in
include hn in
lemma agrees_records (data : ι → α) (keys : κ → ι) (values : κ → α) :
    Agrees (records (n := n) data keys values) ↔ values = data ∘ keys := by
  constructor
  · intro h
    funext i
    let j := ((Finite.equivFin κ) i).natAdd (Nat.card ι)
    let l := ((Finite.equivFin ι) (keys i)).castAdd (Nat.card κ)
    specialize h (j.castLE hn) (l.castLE hn)
    simp only [records, Fin.val_castLE, dite_eq_left j.isLt, dite_eq_left l.isLt, Fin.eta] at h
    simpa [j, l] using h
  · rintro rfl
    let v := records (n := n) data keys (data ∘ keys)
    have e (i : Fin n) : (v i).2 = data (v i).1 := by
      unfold v; simp only [records]
      split
      · generalize (⟨_, _⟩ : Fin _) = j
        induction j using Fin.addCases <;> simp
      · rfl
    intro i j h
    exact (e i).trans ((congrArg data h).trans (e j).symm)

@[wire_rule] def verify (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) :
    Prop := test hw (records data keys values) p

def witness (data : ι → α) (keys : κ → ι) (values : κ → α) : Call n w :=
  let u : Log ι α n := records data keys values
  call hw u (Tuple.sort (key u))

include hn in
lemma verify_iff (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) :
    verify hw data keys values p ∧ p.Valid ↔
      values = data ∘ keys ∧ p = witness hw data keys values := by
  rw [verify, test_iff, agrees_records hn]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.LoadTag
