module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Fil
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Functoriality of grading
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {f g g₂ : C.Fil γ}
  {x x' y y' : C.Arr} {U V : C.Cut}

section Cuts
variable (f)

theorem lo_le_hi (i : γ) : f.lo i ≤ f.hi i := (f.cell i).lo_le_hi

theorem cut_mono (hu : U ≤ V) : f.cut U ≤ f.cut V :=
  f.stack.box_mono fun i => (f.cell i).push_mono hu

theorem cut_le (U : C.Cut) : f.cut U ≤ f.gr.full := f.stack.box_le_full _

theorem pull_mono (i : γ) (h : U ≤ V) : f.pull i U ≤ f.pull i V :=
  (f.cell i).pull_mono ((f.stack.pr i).map_mono h)

theorem lo_le_pull (i : γ) (V : C.Cut) : f.lo i ≤ f.pull i V :=
  (f.cell i).lo_le_pull _

theorem pull_le_hi (i : γ) (V : C.Cut) : f.pull i V ≤ f.hi i :=
  (f.cell i).pull_le_hi _

theorem pull_box (V : γ → C.Cut) (hv : ∀ i, V i ≤ (f.stack.part i).full) (i : γ) :
    f.pull i (f.stack.box V) = (f.cell i).pull (V i) := by
  rw [pull, Stack.map_pr_box _ hv]

theorem pull_bot (i : γ) : f.pull i ⊥ = f.lo i := by
  rw [← f.stack.box_bot, pull_box _ _ (fun _ => bot_le), Slice.pull_bot]

end Cuts

theorem proj_le (f : C.Fil γ) (V : C.Cut) (i : γ) :
    (f.stack.pr i).map V ≤ (f.stack.part i).full := by
  simpa using (f.stack.pr i).map_le_full V

namespace Valid
variable (hf : f.Valid)
include hf

theorem hi_le (i : γ) : f.hi i ≤ f.base.full := hf.host i ▸ (hf.cell i).hi_le

theorem lo_le (i : γ) : f.lo i ≤ f.base.full := (f.lo_le_hi i).trans (hf.hi_le i)

theorem pull_le (i : γ) (V : C.Cut) : f.pull i V ≤ f.base.full :=
  (f.pull_le_hi ..).trans (hf.hi_le i)

theorem push_le (U : C.Cut) (i : γ) :
    (f.cell i).push U ≤ (f.stack.part i).full :=
  hf.obj i ▸ (hf.cell i).push_le U

theorem proj_le (V : C.Cut) (i : γ) :
    (f.stack.pr i).map V ≤ (f.cell i).obj.full :=
  hf.obj i ▸ f.proj_le V i

theorem cut_bot : f.cut ⊥ = ⊥ := by
  unfold cut
  simp only [(hf.cell _).push_bot, Stack.box_bot]

theorem cut_full : f.cut f.base.full = f.gr.full := by
  rw [cut, gr, ← f.stack.box_full]
  congr 1
  funext i
  rw [← hf.host i, (hf.cell i).push_full, hf.obj]

theorem pr_cut (i : γ) (U : C.Cut) :
    (f.stack.pr i).map (f.cut U) = (f.cell i).push U :=
  f.stack.map_pr_box (hf.push_le U) i

theorem pull_cut (i : γ) (U : C.Cut) :
    f.pull i (f.cut U) = U ⊓ f.hi i ⊔ f.lo i := by
  rw [pull, hf.pr_cut]
  exact (hf.cell i).pull_push' U

theorem push_pull (i : γ) (V : C.Cut) :
    (f.cell i).push (f.pull i V) = (f.stack.pr i).map V :=
  (hf.cell i).push_pull (hf.proj_le V i)

theorem pull_full (i : γ) : f.pull i f.gr.full = f.hi i := by
  rw [gr, ← f.stack.box_full, pull_box _ _ (fun _ => le_rfl), ← hf.obj]
  exact (hf.cell i).pull_full

end Valid

section OfCuts
variable [C.Ab] (X : C.Ob) (lo hi : γ → C.Cut)

@[simp] theorem ofCuts_base : (ofCuts X lo hi).base = X := rfl

theorem valid_ofCuts : (ofCuts X lo hi).Valid :=
  ⟨fun _ => X.valid_slice .., fun _ => rfl, fun _ => rfl⟩

variable {X lo hi}

theorem ofCuts_lo {i : γ} (hl : lo i ≤ hi i) (hh : hi i ≤ X.full) :
    (ofCuts X lo hi).lo i = lo i := Ob.lo_slice hl hh

theorem ofCuts_hi (lo : γ → C.Cut) {i : γ} (hh : hi i ≤ X.full) :
    (ofCuts X lo hi).hi i = hi i := Ob.hi_slice hh

end OfCuts

abbrev cellAct (f g : C.Fil γ) (x : C.Arr) (i : γ) : C.Arr :=
  (f.cell i).act (g.cell i) x

theorem act_on (f g : C.Fil γ) (x : C.Arr) :
    f.act g x :ₒ f.gr ⟶ g.gr := f.stack.diag_on ..

namespace Span
variable (h : f.Span g x)
include h

theorem over : f.Over g x (f.act g x) := ⟨h, rfl⟩

theorem cell (i : γ) : (f.cell i).Span (g.cell i) x where
  src := h.src.cell i
  tgt := h.tgt.cell i
  arr := by rw [h.src.host, h.tgt.host]; exact h.arr
  lo := h.lo i
  hi := h.hi i

theorem cell_over (i : γ) :
    (f.cell i).Over (g.cell i) x (f.cellAct g x i) := (h.cell i).over

theorem cell_on (i : γ) :
    f.cellAct g x i :ₒ f.stack.part i ⟶ g.stack.part i := by
  rw [← h.src.obj, ← h.tgt.obj]
  exact (h.cell_over i).obj

end Span

namespace Over
variable (h : f.Over g x y)
include h

theorem diag : f.stack.diag g.stack (f.cellAct g x) = y := h.act

theorem gr : y :ₒ f.gr ⟶ g.gr := h.act ▸ f.act_on g x

theorem unique (h' : f.Over g x y') : y = y' := h.act.symm.trans h'.act

theorem inc (i : γ) :
    y ⊚ f.stack.inc i = g.stack.inc i ⊚ f.cellAct g x i := by
  rw [← h.diag, Stack.diag_inc _ _ h.cell_on]

theorem pr (i : γ) :
    g.stack.pr i ⊚ y = f.cellAct g x i ⊚ f.stack.pr i := by
  rw [← h.diag, Stack.pr_diag _ _ h.cell_on]

theorem map_cut_le (hu : x.map U ≤ V) : y.map (f.cut U) ≤ g.cut V := by
  rw [← h.diag, cut, cut, Stack.map_diag_box _ _ h.cell_on]
  refine g.stack.box_mono fun i => ?_
  rw [← (h.src.cell i).push_inf_hi U, (h.cell_over i).map_push inf_le_right]
  exact (g.cell i).push_mono ((x.map_mono inf_le_left).trans hu)

theorem iso (hx : x.Mono) (hlo : ∀ i, x.map (f.lo i) = g.lo i)
    (hhi : ∀ i, x.map (f.hi i) = g.hi i) : y.Iso := by
  rw [← h.diag, Stack.iso_diag_iff _ _ h.cell_on]
  exact fun i => (h.cell_over i).iso hx (hlo i) (hhi i)

end Over

namespace Valid
variable (hf : f.Valid) (hg : g.Valid)
include hf hg

theorem over_diag (hx : x :ₒ f.base ⟶ g.base) {k : γ → C.Arr}
    (h : ∀ i, (f.cell i).Over (g.cell i) x (k i)) :
    f.Over g x (f.stack.diag g.stack k) where
  src := hf
  tgt := hg
  arr := hx
  lo i := (h i).span.lo
  hi i := (h i).span.hi
  act := congrArg (f.stack.diag g.stack) (funext fun i => (h i).act)

omit hg in
theorem over_id : f.Over f f.base.id f.gr.id := by
  rw [gr, ← f.stack.diag_id]
  refine hf.over_diag hf (by simp) (fun i => ?_)
  rw [← hf.host i, ← hf.obj]
  exact (hf.cell i).over_id

theorem over_zero : f.Over g (f.base.zero g.base) (f.gr.zero g.gr) := by
  rw [gr, gr, ← f.stack.diag_zero g.stack]
  refine hf.over_diag hg (by simp) (fun i => ?_)
  rw [← hf.host i, ← hg.host i, ← hf.obj, ← hg.obj]
  exact (hf.cell i).over_zero (hg.cell i)

end Valid

namespace Over

theorem comp (h' : g.Over g₂ x' y') (h : f.Over g x y) :
    f.Over g₂ (x' ⊚ x) (y' ⊚ y) := by
  rw [← h'.diag, ← h.diag, Stack.diag_comp_diag _ _ _ h.cell_on]
  refine h.src.over_diag h'.tgt (h'.arr.comp h.arr) (fun i => ?_)
  exact (h'.cell_over i).comp (h.cell_over i)

theorem neg (h : f.Over g x y) : f.Over g (-x) (-y) := by
  rw [← h.diag, ← Stack.diag_neg]
  exact h.src.over_diag h.tgt (by simp [h.arr.src, h.arr.tgt]) fun i => (h.cell_over i).neg

theorem add (h : f.Over g x y) (h' : f.Over g x' y') :
    f.Over g (x + x') (y + y') := by
  rw [← h.diag, ← h'.diag,
      ← Stack.diag_add _ _ (fun i => (h.cell_on i).par (h'.cell_on i))]
  exact h.src.over_diag h.tgt (by simp [h.arr.src, h.arr.tgt]) fun i =>
    (h.cell_over i).add (h'.cell_over i)

theorem sub (h : f.Over g x y) (h' : f.Over g x' y') :
    f.Over g (x - x') (y - y') := by
  rw [← h.diag, ← h'.diag,
      ← Stack.diag_sub _ _ (fun i => (h.cell_on i).par (h'.cell_on i))]
  exact h.src.over_diag h.tgt (by simp [h.arr.src, h.arr.tgt]) fun i =>
    (h.cell_over i).sub (h'.cell_over i)

end Over

theorem Span.comp (h' : g.Span g₂ x') (h : f.Span g x) :
    f.Span g₂ (x' ⊚ x) := (h'.over.comp h.over).toSpan

theorem Span.act_comp (h' : g.Span g₂ x') (h : f.Span g x) :
    f.act g₂ (x' ⊚ x) = g.act g₂ x' ⊚ f.act g x := (h'.over.comp h.over).act

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
