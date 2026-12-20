module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chain
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Split

/-!
# Embedding abstract grading in concrete grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil.Chain
open OAI.NumberTheory.HeckeWeil.AR Set OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete]
  {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ} (hf : f.Chain)

/-- Assemble interval cuts into a cut of the graded object. -/
def embed (W : hf.fchain.Gr) : Iic f.gr.full :=
  ⟨f.stack.box fun i => (f.cell i).push (W i).val.val, f.stack.box_le_full _⟩

/-- Pull each grade projection into the corresponding interval. -/
def pullGr (V : C.Cut) : hf.fchain.Gr :=
  WProd.mk fun i => ⟨⟨f.pull i V, hf.pull_le ..⟩, f.lo_le_pull .., f.pull_le_hi ..⟩

@[simp] theorem coe_pullGr (V : C.Cut) (i : γ) :
    (hf.pullGr V i).val.val = f.pull i V := rfl

variable (W : hf.fchain.Gr)

theorem lo_le_val (i : γ) : f.lo i ≤ (W i).val.val := (W i).property.1

theorem val_le_hi (i : γ) : (W i).val.val ≤ f.hi i := (W i).property.2

theorem coe_embed :
    (hf.embed W : C.Cut) = f.stack.box fun i => (f.cell i).push (W i).val.val := rfl

theorem pr_embed (i : γ) :
    (f.stack.pr i).map (hf.embed W) = (f.cell i).push (W i).val.val :=
  f.stack.map_pr_box (fun j => hf.push_le (W j).val.val j) i

theorem pull_embed (i : γ) : f.pull i (hf.embed W) = (W i).val.val := by
  rw [pull, hf.pr_embed]
  exact (hf.cell i).pull_push (hf.lo_le_val W i) (hf.val_le_hi W i)

@[simp] theorem pullGr_embed : hf.pullGr (hf.embed W) = W :=
  WProd.ext fun i => Subtype.ext (Subtype.ext (hf.pull_embed W i))

theorem embed_pullGr (V : C.Cut) :
    (hf.embed (hf.pullGr V) : C.Cut) = f.stack.box (fun i => (f.stack.pr i).map V) :=
  congrArg f.stack.box (funext fun i => hf.push_pull i V)

theorem pullGr_mono : Monotone hf.pullGr := fun _ _ h i => f.pull_mono i h

theorem embed_mono : Monotone hf.embed := by
  intro U V h
  exact f.stack.box_mono fun i => (f.cell i).push_mono (h i)

theorem embed_injective : Function.Injective hf.embed :=
  Function.LeftInverse.injective (g := fun x : Iic f.gr.full => hf.pullGr x) (hf.pullGr_embed)

@[simp] theorem embed_top : hf.embed ⊤ = ⊤ := by
  apply Subtype.ext
  change _ = f.stack.total.full
  refine Eq.trans ?_ f.stack.box_full
  exact congrArg f.stack.box (funext fun i => (hf.obj i ▸ (hf.cell i).push_hi))

theorem embed_inf (U V : hf.fchain.Gr) :
    hf.embed (U ⊓ V) = hf.embed U ⊓ hf.embed V := by
  apply Subtype.ext
  refine Eq.trans ?_ (f.stack.box_inf
    (fun i => (f.cell i).push (U i).val.val)
    (fun i => (f.cell i).push (V i).val.val))
  exact congrArg f.stack.box (funext fun i => (hf.cell i).push_inf (hf.lo_le_val V i) _)

theorem pullGr_cut (X : Iic f.base.full) :
    hf.pullGr (f.cut X) = hf.fchain.grade X := by
  refine WProd.ext fun i => Subtype.ext (Subtype.ext ?_)
  rw [coe_pullGr, hf.pull_cut, sup_comm, inf_comm]
  rfl

theorem embed_grade (X : Iic f.base.full) :
    (hf.embed (hf.fchain.grade X) : C.Cut) = f.cut X := by
  rw [← hf.pullGr_cut, hf.embed_pullGr]
  exact congrArg f.stack.box (funext fun i => hf.pr_cut i X)

theorem split_embed : f.stack.Split (hf.embed W) := f.stack.split_box _

theorem embed_pullGr_of_split {V : C.Cut} (hv : f.stack.Split V) :
    (hf.embed (hf.pullGr V) : C.Cut) = V := (hf.embed_pullGr _).trans hv

theorem mem_range_embed_iff (V : Iic f.gr.full) :
    V ∈ Set.range hf.embed ↔ f.stack.Split V :=
  ⟨by rintro ⟨_,rfl⟩; exact hf.split_embed _,
    fun hv => ⟨_, Subtype.ext (hf.embed_pullGr_of_split hv)⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil.Chain
