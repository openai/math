module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Mixer
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Certified sort on rows of length b

Use a Tag call per row of length `b`, plus an ordinary circuit for
the order check (adjacent comparisons). Tie-break by row input index,
so with sufficient width the verified table is unique.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

/-- Pad/truncate records to a payload width. -/
def pad (W : ℕ) {α : Type} [Bus α] [Finite (Pin α)] (x : α) : Bits W :=
  fun j => if h : j.val < width α then send x ((Finite.equivFin _).symm ⟨_, h⟩) else false

@[wire_rule] lemma pad_gates (W : ℕ) (α : Type) [Bus α] [Finite (Pin α)] :
    Gates (fun x : α => pad W x) 0 := by
  wire [pad]; oom

lemma pad_inj {W : ℕ} {α : Type} [Bus α] [Finite (Pin α)] (h : width α ≤ W) :
    Function.Injective (fun x : α => pad W x) := by
  intro x y eq
  apply Bus.inj
  funext i
  let j := Finite.equivFin _ i
  have hj : j.val < width α := j.isLt
  have := congrFun eq (⟨_, hj.trans_le h⟩ : Fin W)
  simp only [pad, dite_eq_left hj] at this
  change send x ((Finite.equivFin (Pin α)).symm j) =
    send y ((Finite.equivFin (Pin α)).symm j) at this
  simpa only [j, Equiv.symm_apply_apply] using this

/-- Address-keyed record. -/
@[oom_inline] abbrev Rec (n w : ℕ) := Fin n × Bits w

/-- Rows of records. -/
@[oom_inline] abbrev Rows (B b n w : ℕ) := Fin B × Fin b → Rec n w

/-- Rows, with claimed gathering indices within their rows. -/
@[oom_inline] abbrev Table (B b n w : ℕ) := Rows B b n w × (Fin B → Fin b → Fin b)

namespace Local

variable {B b n w : ℕ}

def check (t : Table B b n w) : Prop :=
  ∀ i, StrictMono (fun j => toLex ((t.1 (i, j)).1, t.2 i j))

/-- Verify row rearrangement using backwards tag (new index to old). -/
@[wire_rule] def socket (x : Rows B b n w) (t : Table B b n w) (i : Fin B) : Call b (4 * w) :=
  ⟨t.2 i, fun j => pad _ (t.1 (i, j)), fun j => pad _ (x (i, j))⟩

def perm (x : Rows B b n w) (i : Fin B) : Equiv.Perm (Fin b) :=
  Tuple.sort (fun j => (x (i, j)).1)

/-- The unique passing table (with sufficient width). -/
def sort (x : Rows B b n w) : Table B b n w :=
  ((fun p => x (p.1, perm x p.1 p.2)), fun i => perm x i)

lemma sorted (x : Rows B b n w) : Sorted (fun p => ((sort x).1 p).1) :=
  fun i => Tuple.monotone_sort (fun j => (x (i, j)).1)

lemma row (x : Rows B b n w) (i : Fin B) :
    Same (fun j => (sort x).1 (i, j)) (fun j => x (i, j)) :=
  ⟨perm x i, fun _ => rfl⟩

lemma same (x : Rows B b n w) : Same (sort x).1 x :=
  .row (row x)

/-- Order check and Tag validity characterize the sort table. -/
lemma verify (x : Rows B b n w) (t : Table B b n w) (h : Nat.clog 2 n ≤ w) :
    check t ∧ (∀ i, (socket x t i).Valid) ↔ t = sort x := by
  constructor
  · rintro ⟨hc, hv⟩
    let e i := Equiv.ofBijective (t.2 i) (hv i).1
    have eq i j : t.1 (i, j) = x (i, e i j) :=
      (pad_inj (α := Rec n w) (W := 4 * w) (by oom)) ((hv i).2 j).symm
    have pe i : e i = perm x i := by
      rw [perm, Tuple.eq_sort_iff']
      have := hc i
      simp_rw [eq] at this
      exact this
    exact Prod.ext
      (funext (fun ⟨i, j⟩ => by rw [eq, pe]; rfl))
      (funext (fun i => by change ⇑(e i) = _; rw [pe]; rfl))
  · rintro rfl
    refine ⟨?_, fun i => ⟨(perm x i).bijective, fun _ => rfl⟩⟩
    intro i
    exact (Tuple.eq_sort_iff' (f := fun j => (x (i, j)).1)).1 rfl

@[wire_rule] lemma check_gates :
    Gates (fun t : Table B b n w => check t)
      (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) := by
  cases b with
  | zero =>
    have : ∀ t : Table B 0 n w, check t := fun _ _ i => Fin.elim0 i
    simp_rw [this]
    wire; oom
  | succ b =>
    unfold check
    simp only [Fin.strictMono_iff_lt_succ, Prod.Lex.toLex_lt_toLex]
    wire; oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Local
