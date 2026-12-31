module

public import OAI.NumberTheory.Langlands.Ac.Quiver.Abel

/-!
# Sequential systems
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

abbrev SeqA.shape : Ac.Quiver := ⟨ℕ, ℕ, id, Nat.succ⟩

/-- Category of sequences with transition maps. -/
abbrev SeqA (C : Ac) := SeqA.shape.cat C

namespace SeqA

variable {C D : Ac}

abbrev ev (i : ℕ) : AF (SeqA C) C := shape.eval i

abbrev step (X : SeqA C) (i : ℕ) : Mor (ev i X) (ev (i+1) X) :=
  shape.arrow i X

abbrev mk (X : ℕ → C) (d : ∀ i, Mor (X i) (X (i+1))) : SeqA C :=
  shape.obj X d

abbrev map (F : AF C D) : AF (SeqA C) (SeqA D) := shape.map F

abbrev const (C : Ac) : AF C (SeqA C) := shape.const C

variable (X : SeqA C) {i j k : ℕ}

def tr (h : i ≤ j) : Mor (ev i X) (ev j X) :=
  Nat.leRec (motive := fun k _ => Mor (ev i X) (ev k X))
    (aid _) (fun k _ ih => ih ≫ₐ step X k) h


@[simp] theorem tr_refl : tr X (le_refl i) = aid _ := Nat.leRec_self ..

theorem tr_succ (h : i ≤ j) :
    tr X (h.trans (Nat.le_succ j)) = tr X h ≫ₐ step X j := by
  exact Nat.leRec_succ _ _ h

@[simp] theorem tr_step : tr X (Nat.le_succ i) = step X i := by
  rw [tr_succ X le_rfl, tr_refl, Mor.aid_seq]

@[simp] theorem tr_tr (h : i ≤ j) (k' : j ≤ k) :
    tr X h ≫ₐ tr X k' = tr X (h.trans k') := by
  induction k' using Nat.leRec with
  | refl => simp
  | le_succ_of_le hk ih =>
    rw [tr_succ X hk, ← Mor.seq_assoc, ih, tr_succ X (h.trans hk)]

variable {X} {Y : SeqA C}

theorem natural (h : i ≤ j) (f : Mor X Y) :
    (ev i).map f ≫ₐ tr Y h = tr X h ≫ₐ (ev j).map f := by
  induction h using Nat.leRec with
  | refl => simp
  | le_succ_of_le h ih =>
    rw [tr_succ Y h, tr_succ X h, ← Mor.seq_assoc, ih, Mor.seq_assoc, Mor.seq_assoc]
    congr 1
    exact shape.natural _ f

@[simp] theorem tr_map (F : AF C D) (h : i ≤ j) :
    tr (map F X) h = F.map (tr X h) := by
  induction h using Nat.leRec with
  | refl => simp
  | le_succ_of_le h ih => rw [tr_succ _ h,tr_succ X h,ih,F.map_seq]; rfl

@[simp] theorem tr_const (X : C) (h : i ≤ j) :
    tr (const C X) h = aid X := by
  induction h using Nat.leRec with
  | refl => simp
  | le_succ_of_le h ih => rw [tr_succ _ h, ih]; exact Mor.aid_seq _

end SeqA
end OAI.CategoryTheory.Langlands
