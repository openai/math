module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.InsertDay
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste

/-!
# Packs of vertical catalysts

Finite additions of vertical cubes and their intercepts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

variable {D : DivSys} {F : Fam D} {i : Bool} {d : D} {M : F.Model}
  {ι : Type} {s : Finset ι} {V : ι → F.Model}

/-- Meet with a finite family of models. -/
def load (M : F.Model) (s : Finset ι) (V : ι → F.Model) : F.Model :=
  s.fold (· ⊓ ·) M V

@[simp] theorem load_empty : load M ∅ V = M := by simp [load]

theorem load_insert [DecidableEq ι] {j : ι} (hj : j ∉ s) :
    load M (insert j s) V = load M s V ⊓ V j := by
  rw [load, Finset.fold_insert hj, inf_comm]; rfl

theorem le_load {X} : X ≤ load M s V ↔ X ≤ M ∧ ∀ j ∈ s, X ≤ V j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih => rw [load_insert hj]; simp only [le_inf_iff, ih,
      Finset.forall_mem_insert]; tauto

theorem load_le : load M s V ≤ M := (le_load.mp le_rfl).1

/-- In integral position, pasting just means meeting. -/
theorem load_paste {e : ι → D} (p : Split s e)
    (n : ∀ j ∈ s, Near (e j) F.free (V j))
    (v : ∀ j ∈ s, V j ≤ F.free) :
    Paste F.free s e V (load F.free s V) := by
  classical
  induction s using Finset.induction with
  | empty => rw [load_empty]; exact Paste.empty
  | @insert j s hj ih =>
    have q := ih p.tail (fun _ k => n _ (Finset.mem_insert_of_mem k))
      (fun _ k => v _ (Finset.mem_insert_of_mem k))
    rw [load_insert hj]
    have sep := p.head hj
    have a := n j (Finset.mem_insert_self ..)
    apply q.insert p hj a
    refine ⟨?_,?_⟩
    · simpa only [inf_eq_right.mpr (v j (Finset.mem_insert_self ..))] using
        q.near.inf (Near.refl (V j)) sep.right
    · simpa only [inf_eq_left.mpr load_le] using
        (Near.refl (load F.free s V)).inf a sep.left

/-- A family of vertical cubes, disjointly capped. -/
structure Cargo (i : Bool) (s : Finset ι) (e : ι → D) (V : ι → F.Model) : Prop where
  glass : ∀ j ∈ s, Glass i (e j) (V j)
  principal : ∀ j ∈ s, e j ∈ D.pr
  split : Split s e

namespace Cargo

variable {e : ι → D}

theorem pure (k : Cargo i s e V) : D.deg (∑ j ∈ s, e j) (!i) = 0 := by
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j h => (k.glass j h).pure

theorem subset (k : Cargo i s e V) {t} (sub : t ⊆ s) : Cargo i t e V :=
  ⟨fun _ h => k.glass _ (sub h), fun _ h => k.principal _ (sub h), k.split.mono sub⟩

variable [F.Sound] [AxisAPI]

theorem fort (k : Cargo i s e V) (h : Fort d M) :
    Fort (d + ∑ j ∈ s, e j) (load M s V) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, load_insert hj, add_comm (e j), ← add_assoc]
    exact (ih (k.subset (Finset.subset_insert _ _))).inf
      (k.glass j (Finset.mem_insert_self ..)).fort

variable [BasicAPI] (k : Cargo i s e V) (h : Fort d M)
    (sep : ∀ j ∈ s, Separate d (e j))
include k h sep

theorem charges :
    (load M s V).charges = M.charges + ∑ j ∈ s, (V j).charges := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have tail := k.subset (Finset.subset_insert j s)
    rw [Finset.sum_insert hj, load_insert hj,
      (tail.fort h).charge_inf (k.glass j (Finset.mem_insert_self ..)).fort
        (((sep j (Finset.mem_insert_self ..)).symm.add (k.split.head hj)).symm),
      ih tail (fun _ z => sep _ (Finset.mem_insert_of_mem z))]
    abel

theorem trans :
    (load M s V).charges (!i) = M.charges (!i) := by
  rw [k.charges h sep, Pi.add_apply, Finset.sum_apply,
    Finset.sum_eq_zero (fun j hj => (k.glass j hj).toWall.transverse), add_zero]

theorem day_sum {a} (ha : D.deg d (!i) ≤ a) :
    day M i a - day (load M s V) i a =
      ∑ j ∈ s, (day M i a - day (M ⊓ V j) i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have tail := k.subset (Finset.subset_insert j s)
    have t := fun j (z : j ∈ s) => sep j (Finset.mem_insert_of_mem z)
    have w : j ∈ insert j s := Finset.mem_insert_self ..
    rw [load_insert hj, Finset.sum_insert hj,
      h.insert_invariant (tail.fort h) load_le (tail.trans h t)
        ⟨e j, k.principal j w⟩ (k.glass j w) (sep j w)
        (((sep j w).symm.add (k.split.head hj)).symm) ha (by rwa [map_add, Pi.add_apply, tail.pure, add_zero]),
      ← ih tail t]
    abel

end Cargo

variable [F.Sound] [AxisAPI]

theorem Glass.free (F : Fam D) [F.Sound] (i : Bool) : Glass i 0 F.free :=
  ⟨⟨le_rfl, by simp, by simp, le_rfl⟩, F.ax.chi_free⟩

theorem Glass.bundle {e : ι → D} (p : Split s e)
    (k : ∀ j ∈ s, Glass i (e j) (V j)) :
    Glass i (∑ j ∈ s, e j) (load F.free s V) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Glass.free F i
  | @insert j s hj ih =>
    have tail := ih p.tail (fun _ z => k _ (Finset.mem_insert_of_mem z))
    have a := k j (Finset.mem_insert_self ..)
    rw [load_insert hj, Finset.sum_insert hj]
    have z : D.deg (e j + ∑ x ∈ s, e x) (!i) = 0 := by
      rw [map_add, Pi.add_apply, a.pure, tail.pure, add_zero]
    exact (tail.mono (le_add_of_nonneg_left a.nonneg) z).inf
      (a.mono (le_add_of_nonneg_right tail.nonneg) z)

end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
