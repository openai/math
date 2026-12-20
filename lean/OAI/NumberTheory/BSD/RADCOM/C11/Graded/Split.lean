module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Split

/-!
# Split cuts on a graded object
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ} {U V : C.Cut}

theorem split_cut (f : C.Fil γ) (U : C.Cut) : f.stack.Split (f.cut U) :=
  f.stack.split_box _

namespace Valid
variable (hf : f.Valid)
include hf

theorem pull_sup (i : γ) (U V : C.Cut) :
    f.pull i (U ⊔ V) = f.pull i U ⊔ f.pull i V := by
  rw [pull, Arr.map_sup]
  exact (hf.cell i).pull_sup ..

theorem pull_inf (i : γ) (hu : f.stack.Split U) (hv : f.stack.Split V) :
    f.pull i (U ⊓ V) = f.pull i U ⊓ f.pull i V := by
  rw [pull, ← (hu.inf hv).comap_inc, Arr.comap_inf, hu.comap_inc, hv.comap_inc]
  exact (hf.cell i).pull_inf ..

theorem le_iff (hu : U ≤ f.gr.full) (hv : f.stack.Split V) :
    U ≤ V ↔ ∀ i, f.pull i U ≤ f.pull i V := by
  refine ⟨fun h i => f.pull_mono i h, fun h => (hv.le_iff hu).mpr fun i => ?_⟩
  rw [← hf.push_pull, ← hf.push_pull]
  exact (f.cell i).push_mono (h i)

theorem eq_iff (hu : f.stack.Split U) (hv : f.stack.Split V) :
    U = V ↔ ∀ i, f.pull i U = f.pull i V := by
  rw [le_antisymm_iff, hf.le_iff hu.le_full hv, hf.le_iff hv.le_full hu,
      ← forall_and]
  simp only [← le_antisymm_iff]

theorem exists_split {W : γ → C.Cut} (hl : ∀ i, f.lo i ≤ W i)
    (hh : ∀ i, W i ≤ f.hi i) :
    ∃ V, f.stack.Split V ∧ ∀ i, f.pull i V = W i := by
  refine ⟨f.stack.box fun i => (f.cell i).push (W i), f.stack.split_box _, fun i => ?_⟩
  rw [pull_box _ _ (fun j => hf.push_le (W j) j)]
  exact (hf.cell i).pull_push (hl i) (hh i)

end Valid

namespace Over

variable {x y : C.Arr} (h : f.Over g x y)
include h

theorem split_map (hu : f.stack.Split U) : g.stack.Split (y.map U) :=
  h.diag ▸ hu.map_diag _ h.cell_on

theorem split_comap (hv : g.stack.Split V) : f.stack.Split (y.comap V) :=
  h.diag ▸ hv.comap_diag _ h.cell_on

theorem map_le_iff (hv : g.stack.Split V) :
    y.map U ≤ V ↔ ∀ i, x.map (f.pull i U) ≤ g.pull i V := by
  rw [h.tgt.le_iff (h.gr.tgt ▸ y.map_le_full U) hv]
  simp only [h.pull_map, sup_le_iff, g.lo_le_pull, and_true]

end Over

namespace Bundle

variable {ι : Type*} [Finite ι] {m : ι → C.Fil γ} {a b : C.Stack ι}
    (h : Bundle m f a b) {W : ι → C.Cut}
include h

theorem split_box (hw : ∀ i, (m i).stack.Split (W i)) : f.stack.Split (b.box W) := by
  classical
  let := Fintype.ofFinite ι
  rw [Stack.box_eq]
  generalize (Finset.univ : Finset ι) = d
  induction d using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact f.stack.split_bot
  | @insert i d _ ih =>
      rw [Finset.sup_insert]
      exact ((h.inc i).split_map (hw i)).sup ih

theorem split_box_iff (hw : ∀ i, W i ≤ (m i).gr.full) :
    f.stack.Split (b.box W) ↔ ∀ i, (m i).stack.Split (W i) := by
  refine ⟨fun h' i => ?_, h.split_box⟩
  rw [← b.map_pr_box (U := W) (fun j => h.gr_part j ▸ hw j) i]
  exact (h.pr i).split_map h'

end Bundle

namespace Valid
variable (hf : f.Valid) (hg : g.Valid)
include hf hg

theorem split_plus_iff (hu : U ≤ f.gr.full) (hv : V ≤ g.gr.full) :
    (f ⊞ g).stack.Split (f.gr.box g.gr U V) ↔ f.stack.Split U ∧ g.stack.Split V := by
  have h := (hf.bundle_pair hg).split_box_iff (W := fun b => cond b V U)
    (by rintro (_|_); exact hu; exact hv)
  rw [Stack.pair_box, Bool.forall_bool] at h
  exact h

theorem split_plus (hu : f.stack.Split U) (hv : g.stack.Split V) :
    (f ⊞ g).stack.Split (f.gr.box g.gr U V) :=
  (hf.split_plus_iff hg hu.le_full hv.le_full).mpr ⟨hu,hv⟩

end Valid
end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
