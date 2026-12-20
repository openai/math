module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.BundleAPI
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Stack

/-!
# Filtration biproduct construction

Existence of compatible direct sums and column amplifications via
`bundle`, `amp` and `cols`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {ι : Type*} [Finite ι]

namespace Valid

variable {f g : C.Fil γ} {x y : C.Arr} {k : γ → C.Arr}
    (hf : f.Valid) (hg : g.Valid) (hx : x :ₒ f.base ⟶ g.base) (hy : y :ₒ f.gr ⟶ g.gr)
    (hk : ∀ i, (f.cell i).Over (g.cell i) x (k i))
include hf hg hx hy hk

theorem over_of_inc (he : ∀ i, y ⊚ f.stack.inc i = g.stack.inc i ⊚ k i) :
    f.Over g x y := by
  have hd := hf.over_diag hg hx hk
  suffices y = f.stack.diag g.stack k from this ▸ hd
  refine f.stack.inc_ext hy hd.gr fun i => ?_
  rw [he, Stack.diag_inc]
  intro j
  rw [← hf.obj, ← hg.obj]
  exact (hk j).obj

theorem over_of_pr (he : ∀ i, g.stack.pr i ⊚ y = k i ⊚ f.stack.pr i) :
    f.Over g x y := by
  have hd := hf.over_diag hg hx hk
  suffices y = f.stack.diag g.stack k from this ▸ hd
  refine g.stack.pr_ext hy hd.gr fun i => ?_
  rw [he, Stack.pr_diag]
  intro j
  rw [← hf.obj, ← hg.obj]
  exact (hk j).obj

end Valid

section Bundle
variable {f : ι → C.Fil γ} {a b : C.Stack ι} (hf : ∀ i, (f i).Valid)
  (ha : ∀ i, a.part i = (f i).base) (hb : ∀ i, b.part i = (f i).gr)
include hf ha

theorem bundle_cell_spec (k : γ) :
    Slice.Bundle (fun i => (f i).cell k) ((bundle f a b hb).cell k) a (threads f k) :=
  Slice.bundle_spec (fun i => (hf i).cell k)
    (fun i => (ha i).trans ((hf i).host k).symm)
    (fun i => ((hf i).obj k).symm)

theorem valid_bundle : (bundle f a b hb).Valid :=
  ⟨fun k => (bundle_cell_spec hf ha hb k).total, fun _ => rfl, fun _ => rfl⟩

theorem bundle_spec : Bundle f (bundle f a b hb) a b := by
  have hv := valid_bundle hf ha hb
  have hc := bundle_cell_spec hf ha hb
  refine ⟨hf, hv, rfl, rfl, ha, hb, fun i => ?_, fun i => ?_⟩
  · apply (hf i).over_of_inc hv (by simp [ha]) (by simp [hb]) (fun k => (hc k).inc i)
    intro k
    rw [bundle_stack, Stack.transp_inc_inc]
  · apply hv.over_of_pr (hf i) (by simp [ha]) (by simp [hb]) (fun k => (hc k).pr i)
    intro k
    rw [bundle_stack, Stack.transp_pr_pr]

end Bundle

variable {f : C.Fil γ} {a b : C.Stack ι}

namespace Valid
variable (hf : f.Valid) (ha : ∀ i, a.part i = f.base) (hb : ∀ i, b.part i = f.gr)
include hf ha

theorem amp_cell_spec (k : γ) :
    Slice.Bundle (fun _ => f.cell k) ((f.amp a b hb).cell k)
      a ((f.stack.part k).colsStack ι) :=
  bundle_cell_spec (fun _ => hf) ha hb k

theorem amp_spec : Amp f (f.amp a b hb) a b := ⟨bundle_spec (fun _ => hf) ha hb, hf⟩

theorem amp : (f.amp a b hb).Valid := (hf.amp_spec ha hb).total

omit ha
variable (ι)

theorem cols_cell_spec (k : γ) :
    Slice.Bundle (fun _ => f.cell k) ((f.cols ι).cell k)
      (f.base.colsStack ι) ((f.stack.part k).colsStack ι) :=
  hf.amp_cell_spec (a := f.base.colsStack ι) (b := f.gr.colsStack ι)
    (fun _ => rfl) (fun _ => rfl) k

theorem cols_spec : Amp f (f.cols ι) (f.base.colsStack ι) (f.gr.colsStack ι) :=
  hf.amp_spec (fun _ => rfl) (fun _ => rfl)

theorem cols : (f.cols ι).Valid := (hf.cols_spec ι).total

end Valid

theorem Chain.amp [LinearOrder γ] (hf : f.Chain)
    (ha : ∀ i, a.part i = f.base) (hb : ∀ i, b.part i = f.gr) :
    (f.amp a b hb).Chain := (hf.amp_spec ha hb).chain hf

theorem Chain.cols [LinearOrder γ] (hf : f.Chain) (ι : Type*) [Finite ι] :
    (f.cols ι).Chain := (hf.cols_spec ι).chain hf

theorem Valid.amp_single (hf : f.Valid) :
    Amp f f (Stack.single f.base) (Stack.single f.gr) where
  src := hf
  valid _ := hf
  total := hf
  base := rfl
  gr := rfl
  base_part _ := rfl
  gr_part _ := rfl
  inc _ := hf.over_id
  pr _ := hf.over_id

namespace Bundle

variable {m : ι → C.Fil γ} (hb : Bundle m f a b)
include hb

theorem sigma {κ : ι → Type*} [∀ i, Finite (κ i)]
    {g : ∀ i, κ i → C.Fil γ} {a' b' : ∀ i, C.Stack (κ i)}
    (hm : ∀ i, Bundle (g i) (m i) (a' i) (b' i)) :
    Bundle (fun p : Σ i, κ i => g p.1 p.2) f
      (a.sigma a' fun i => (hb.base_part i).trans (hm i).base.symm)
      (b.sigma b' fun i => (hb.gr_part i).trans (hm i).gr.symm) where
  total := hb.total
  valid p := (hm p.1).valid p.2
  base := hb.base
  gr := hb.gr
  base_part p := (hm p.1).base_part p.2
  gr_part p := (hm p.1).gr_part p.2
  inc p := (hb.inc p.1).comp ((hm p.1).inc p.2)
  pr p := ((hm p.1).pr p.2).comp (hb.pr p.1)

theorem prod {κ : Type*} [Finite κ]
    {g : ι → κ → C.Fil γ} {a' b' : ι → C.Stack κ}
    (hm : ∀ i, Bundle (g i) (m i) (a' i) (b' i)) :
    Bundle (fun p : ι × κ => g p.1 p.2) f
      (a.prod a' fun i => (hb.base_part i).trans (hm i).base.symm)
      (b.prod b' fun i => (hb.gr_part i).trans (hm i).gr.symm) where
  total := hb.total
  valid p := (hm p.1).valid p.2
  base := hb.base
  gr := hb.gr
  base_part p := (hm p.1).base_part p.2
  gr_part p := (hm p.1).gr_part p.2
  inc p := (hb.inc p.1).comp ((hm p.1).inc p.2)
  pr p := ((hm p.1).pr p.2).comp (hb.pr p.1)

end Bundle

theorem Amp.trans {g h : C.Fil γ} {κ : Type*} [Finite κ] {a' b' : C.Stack κ}
    (hfg : Amp f g a b) (hgh : Amp g h a' b') :
    Amp f h
      (a'.prod (fun _ => a) fun i => (hgh.base_part i).trans hfg.base.symm)
      (b'.prod (fun _ => b) fun i => (hgh.gr_part i).trans hfg.gr.symm) :=
  ⟨hgh.toBundle.prod (fun _ => hfg.toBundle), hfg.src⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
