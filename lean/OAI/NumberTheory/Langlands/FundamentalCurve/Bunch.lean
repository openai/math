module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Context

/-!
# Bunches

Contexts with clusters numbered 0..n-1 and chosen representative of each.
For clustered tubes (FC §71).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory

/-- Context with a numbering and representatives of clusters. -/
structure Bunch (Z : Type) (n : ℕ) where
  /-- Context of the bunch. -/
  c : Context Z
  /-- Cluster index of a position. -/
  idx : Fin c.n → Fin n
  /-- Representative position in a cluster. -/
  rep : Fin n → Fin c.n
  idx_rep (i) : idx (rep i) = i
  part_iff {i j} : c.part.r i j ↔ idx i = idx j

namespace Bunch

attribute [simp] idx_rep

/-- Ordinary bunch with one position per cluster. -/
abbrev ordinary (Z : Type) (n : ℕ) : Bunch Z n :=
  ⟨.free Z n, id, id, fun _ => rfl, Iff.rfl⟩

theorem double_idx_rep {n} (i : Fin n) :
    Fin.append (m := n) (n := n) id id (Fin.castAdd n i) = i :=
  Fin.append_left ..

/-- Two positions per cluster. -/
def double (Z : Type) (n : ℕ) : Bunch Z n :=
  let idx : Fin (n+n) → Fin n := Fin.append id id
  ⟨⟨n+n, Setoid.ker idx⟩, idx, Fin.castAdd n, double_idx_rep, Iff.rfl⟩

variable {Z : Type} {n : ℕ}

/-- Left half of the double. Also the representatives. -/
abbrev left (Z : Type) {n : ℕ} : Fin n → Fin (double Z n).c.n := Fin.castAdd n

/-- Right half of the double. -/
abbrev right (Z : Type) {n : ℕ} : Fin n → Fin (double Z n).c.n := Fin.natAdd n

@[simp] theorem idx_left (i : Fin n) : (double Z n).idx (left Z i) = i := double_idx_rep i

@[simp] theorem idx_right (i : Fin n) : (double Z n).idx (right Z i) = i :=
  Fin.append_right ..

theorem double_cases {p : Fin (double Z n).c.n → Prop}
    (hleft : ∀ i, p (left Z i)) (hright : ∀ i, p (right Z i))
    (j : Fin (double Z n).c.n) : p j :=
  Fin.addCases (motive := p) hleft hright j

variable (b : Bunch Z n) [Monoid Z]

/-- One output per cluster, via some chosen position. -/
def column (pos : Fin n → Fin b.c.n) : b.c ⟶ Context.free Z n :=
  Context.toFree fun i => b.c.coord (pos i)

@[simp] theorem column_label (pos : Fin n → Fin b.c.n) (i) :
    (b.column pos).label i = b.c.coord (pos i) := rfl

/-- Repeat one position per cluster. -/
def diag : Context.free Z n ⟶ b.c where
  label i := (Context.free Z n).coord (b.idx i)
  good _ _ h := b.part_iff.mp h

@[simp] theorem diag_label (i) :
    b.diag.label i = (Context.free Z n).coord (b.idx i) := rfl

theorem diag_column (pos : Fin n → Fin b.c.n) (hp : ∀ i, b.idx (pos i) = i) :
    b.diag ≫ b.column pos = 𝟙 _ := by
  ext i <;> simp [hp]

variable {c : Context Z}

/-- Positionwise pairing, landing in the double. -/
def pair (s t : c ⟶ Context.free Z n)
    (h : ∀ i, c.part.r (s.label i).leg (t.label i).leg) :
    c ⟶ (double Z n).c where
  label := Fin.append s.label t.label
  good {i j} h' := by
    rw [part_iff] at h'
    have ha (k : Fin (double Z n).c.n) : c.part.r (Fin.append s.label t.label k).leg
        (t.label ((double Z n).idx k)).leg := by
      induction k using double_cases with
      | hleft => rw [idx_left, left, Fin.append_left]; exact h _
      | hright => rw [idx_right, right, Fin.append_right]
    apply c.part.trans' (ha i)
    rw [h']
    exact c.part.symm' (ha j)

@[simp] theorem pair_left (s t : c ⟶ Context.free Z n) (h) :
    pair s t h ≫ (double Z n).column (left Z) = s := by
  apply Context.hom_ext
  intro
  rw [Context.comp_label, column_label, Context.Subst.pull_coord]
  exact Fin.append_left ..

@[simp] theorem pair_right (s t : c ⟶ Context.free Z n) (h) :
    pair s t h ≫ (double Z n).column (right Z) = t := by
  apply Context.hom_ext
  intro
  rw [Context.comp_label, column_label, Context.Subst.pull_coord]
  exact Fin.append_right ..

end Bunch
end OAI.NumberTheory.Langlands.FundamentalCurve
