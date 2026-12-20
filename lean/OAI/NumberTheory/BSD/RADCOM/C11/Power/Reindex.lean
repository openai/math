module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.BundleMk
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chain

/-! Reindexing the grades of a filtration, and chainability. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable (f : C.Fil γ) (e : α ≃ γ)

def reindex : C.Fil α :=
  ⟨f.base, fun i => f.cell (e i), f.stack.reindex e⟩

@[simp, wt] theorem reindex_base : (f.reindex e).base = f.base := rfl
@[simp] theorem reindex_gr : (f.reindex e).gr = f.gr := rfl
@[simp] theorem reindex_cell (i : α) : (f.reindex e).cell i = f.cell (e i) := rfl
@[simp] theorem reindex_stack : (f.reindex e).stack = f.stack.reindex e := rfl
@[simp] theorem reindex_lo (i : α) : (f.reindex e).lo i = f.lo (e i) := rfl
@[simp] theorem reindex_hi (i : α) : (f.reindex e).hi i = f.hi (e i) := rfl
@[simp] theorem reindex_pull (i : α) : (f.reindex e).pull i = f.pull (e i) := rfl
@[simp] theorem reindex_refl : f.reindex (Equiv.refl _) = f := rfl
@[simp] theorem reindex_reindex (d : β ≃ α) :
    (f.reindex e).reindex d = f.reindex (d.trans e) := rfl

@[simp] theorem reindex_cut (U : C.Cut) : (f.reindex e).cut U = f.cut U :=
  f.stack.reindex_box e (fun i => (f.cell i).push U)

private theorem transp_reindex {ι : Type*} [Finite ι] (s : C.Stack ι)
    (r : ι → C.Stack γ) (c : γ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total) (h : ∀ i j, (r i).part j = (c j).part i) :
    s.transp (fun i => (r i).reindex e) (fun j => c (e j)) hr (fun i j => h i (e j)) =
      (s.transp r c hr h).reindex e := by
  refine Stack.ext_inc _ _ rfl rfl (funext fun j => ?_)
  rw [Stack.reindex_inc]
  refine s.pr_ext (X := (c (e j)).total) (by simp) (by simp) fun i => ?_
  rw [Stack.pr_inc_transp, Stack.pr_inc_transp]
  rfl

theorem reindex_amp {ι : Type*} [Finite ι] (a b : C.Stack ι) (hb : ∀ i, b.part i = f.gr) :
    (f.reindex e).amp a b hb = (f.amp a b hb).reindex e := by
  refine Fil.ext rfl rfl ?_
  exact transp_reindex e b (fun _ => f.stack) (threads (fun _ => f)) hb (fun _ _ => rfl)

theorem reindex_cols (ι : Type*) [Finite ι] : (f.reindex e).cols ι = (f.cols ι).reindex e :=
  f.reindex_amp e _ _ _

variable {f e}

theorem Valid.reindex (hf : f.Valid) (e : α ≃ γ) : (f.reindex e).Valid :=
  ⟨fun _ => hf.cell _, fun _ => hf.host _, fun _ => hf.obj _⟩

theorem valid_reindex_iff : (f.reindex e).Valid ↔ f.Valid :=
  ⟨fun h => by simpa using h.reindex e.symm, fun h => h.reindex e⟩

theorem Over.reindex {g : C.Fil γ} {x y : C.Arr} (h : f.Over g x y) (e : α ≃ γ) :
    (f.reindex e).Over (g.reindex e) x y :=
  (h.src.reindex e).over_of_inc (h.tgt.reindex e) h.arr h.gr
    (k := fun i => f.cellAct g x (e i))
    (fun i => h.cell_over (e i)) (fun i => h.inc (e i))

def Chainable (f : C.Fil γ) : Prop :=
  ∃ _ : LinearOrder γ, f.Chain

theorem Chain.chainable [LinearOrder γ] (hf : f.Chain) : f.Chainable := ⟨_, hf⟩

theorem Chainable.valid (hf : f.Chainable) : f.Valid := by
  obtain ⟨_, h⟩ := hf
  exact h.toValid

theorem Valid.chainable (hf : f.Valid) (c : FChain (Set.Iic f.base.full)) (e : γ ≃ c.ι)
    (hl : ∀ i, f.lo i = (c.lo (e i)).val)
    (hh : ∀ i, f.hi i = (c.hi (e i)).val) : f.Chainable := by
  classical
  let := e.linearOrder
  let d : γ ≃o c.ι := ⟨e, Iff.rfl⟩
  refine ⟨inferInstance, hf, fun {i j} h => ?_, fun {i} h => ?_, fun {i} h => ?_, ?_⟩
  · rw [hh, hl]
    exact congrArg Subtype.val (c.step ((apply_covBy_apply_iff d).mpr h))
  · have min : IsMin (e i) := by
      intro j
      obtain ⟨j, rfl⟩ := e.surjective j
      exact fun hj => h (show j ≤ i from hj)
    rw [hl, c.first min]
    rfl
  · have max : IsMax (e i) := by
      intro j
      obtain ⟨j, rfl⟩ := e.surjective j
      exact fun hj => h (show i ≤ j from hj)
    rw [hh, c.last max]
    rfl
  · intro emp
    have := e.symm.isEmpty
    exact congrArg Subtype.val c.empty.symm

theorem Chainable.reindex (hf : f.Chainable) (e : α ≃ γ) : (f.reindex e).Chainable := by
  obtain ⟨_, h⟩ := hf
  exact (h.toValid.reindex e).chainable h.fchain e (fun _ => rfl) (fun _ => rfl)

theorem chainable_reindex_iff : (f.reindex e).Chainable ↔ f.Chainable :=
  ⟨fun h => by simpa using h.reindex e.symm, fun h => h.reindex e⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
