module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsWt
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-! The diagonal action on columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


variable {X Y : C.Ob} {f g : C.Arr}

namespace Ob

section
variable (X Y) (ι : Type*) [Finite ι]

@[simp] theorem colsMap_id : X.colsMap X ι X.id = (X.cols ι).id :=
  (X.colsStack ι).diag_id

@[simp] theorem colsMap_zero : X.colsMap Y ι (X.zero Y) = (X.cols ι).zero (Y.cols ι) :=
  (X.colsStack ι).diag_zero (Y.colsStack ι)

theorem colsMap_add (p : f.Par g) :
    X.colsMap Y ι (f + g) = X.colsMap Y ι f + X.colsMap Y ι g :=
  (X.colsStack ι).diag_add (Y.colsStack ι) (f := fun _ => f) (g := fun _ => g) (fun _ => p)

theorem colsMap_sub (p : f.Par g) :
    X.colsMap Y ι (f - g) = X.colsMap Y ι f - X.colsMap Y ι g :=
  (X.colsStack ι).diag_sub (Y.colsStack ι) (f := fun _ => f) (g := fun _ => g) (fun _ => p)

theorem colsMap_neg (f : C.Arr) :
    X.colsMap Y ι (-f) = -X.colsMap Y ι f :=
  (X.colsStack ι).diag_neg (Y.colsStack ι) (fun _ => f)

end

variable (ι : Type*) [Finite ι]

theorem colsMap_eq (h : f :ₒ X ⟶ Y) : X.colsMap Y ι f = f.cols ι := by
  rw [← h.src, ← h.tgt]; rfl

theorem colsMap_comp (h : f :ₒ X ⟶ Y) (Z : C.Ob) (g : C.Arr) :
    X.colsMap Z ι (g ⊚ f) = Y.colsMap Z ι g ⊚ X.colsMap Y ι f :=
  ((X.colsStack ι).diag_comp_diag (Y.colsStack ι) (Z.colsStack ι)
    (f := fun _ => f) (fun _ => h) (fun _ => g)).symm

theorem colsMap_inc (h : f :ₒ X ⟶ Y) (i : ι) :
    X.colsMap Y ι f ⊚ (X.colsStack ι).inc i = (Y.colsStack ι).inc i ⊚ f :=
  (X.colsStack ι).diag_inc (Y.colsStack ι) (f := fun _ => f) (fun _ => h) i

theorem pr_colsMap (h : f :ₒ X ⟶ Y) (i : ι) :
    (Y.colsStack ι).pr i ⊚ X.colsMap Y ι f = f ⊚ (X.colsStack ι).pr i :=
  (X.colsStack ι).pr_diag (Y.colsStack ι) (f := fun _ => f) (fun _ => h) i

end Ob

namespace Arr
variable (ι : Type*) [Finite ι]

theorem On.cols (h : f :ₒ X ⟶ Y) : f.cols ι :ₒ X.cols ι ⟶ Y.cols ι := by
  simp [h.src,h.tgt]

theorem cols_eq (h : f :ₒ X ⟶ Y) : f.cols ι = X.colsMap Y ι f :=
  (Ob.colsMap_eq ι h).symm

@[simp] theorem cols_id (X : C.Ob) : X.id.cols ι = (X.cols ι).id :=
  X.colsMap_id ι

@[simp] theorem cols_zero (X Y : C.Ob) :
    (X.zero Y).cols ι = (X.cols ι).zero (Y.cols ι) :=
  X.colsMap_zero Y ι

theorem cols_comp (h : f.tgt = g.src) :
    (g ⊚ f).cols ι = g.cols ι ⊚ f.cols ι := by
  simpa only [cols,src_comp,tgt_comp,← h] using
    (Ob.colsMap_comp ι (show f :ₒ f.src ⟶ f.tgt from ⟨rfl,rfl⟩) g.tgt g)

theorem cols_add (p : f.Par g) :
    (f + g).cols ι = f.cols ι + g.cols ι := by
  simp only [cols,src_add,tgt_add,p.src,p.tgt]
  exact Ob.colsMap_add _ _ _ p

theorem cols_sub (p : f.Par g) :
    (f - g).cols ι = f.cols ι - g.cols ι := by
  simp only [cols,src_sub,tgt_sub,p.src,p.tgt]
  exact Ob.colsMap_sub _ _ _ p

theorem cols_neg (f : C.Arr) : (-f).cols ι = -f.cols ι :=
  Ob.colsMap_neg _ _ _ _

theorem cols_inc (h : f :ₒ X ⟶ Y) (i : ι) :
    f.cols ι ⊚ (X.colsStack ι).inc i = (Y.colsStack ι).inc i ⊚ f := by
  rw [cols_eq ι h, Ob.colsMap_inc ι h]

theorem pr_cols (h : f :ₒ X ⟶ Y) (i : ι) :
    (Y.colsStack ι).pr i ⊚ f.cols ι = f ⊚ (X.colsStack ι).pr i := by
  rw [cols_eq ι h, Ob.pr_colsMap ι h]

theorem map_cols_box (h : f :ₒ X ⟶ Y) (U : ι → C.Cut) :
    (f.cols ι).map ((X.colsStack ι).box U) = (Y.colsStack ι).box (fun i => f.map (U i)) := by
  rw [cols_eq ι h]
  exact Stack.map_diag_box _ _ (f := fun _ => f) (fun _ => h) U

theorem comap_cols_box (h : f :ₒ X ⟶ Y) (U : ι → C.Cut) :
    (f.cols ι).comap ((Y.colsStack ι).box U) = (X.colsStack ι).box (fun i => f.comap (U i)) := by
  rw [cols_eq ι h]
  exact Stack.comap_diag_box _ _ (f := fun _ => f) (fun _ => h) U

theorem im_cols (f : C.Arr) :
    (f.cols ι).im = (f.tgt.colsStack ι).box (fun _ => f.im) :=
  (f.src.colsStack ι).im_diag (f.tgt.colsStack ι) (f := fun _ => f) (fun _ => ⟨rfl,rfl⟩)

theorem ker_cols (f : C.Arr) :
    (f.cols ι).ker = (f.src.colsStack ι).box (fun _ => f.ker) :=
  (f.src.colsStack ι).ker_diag (f.tgt.colsStack ι) (f := fun _ => f) (fun _ => ⟨rfl,rfl⟩)

@[wt] theorem Mono.cols (h : f.Mono) : (f.cols ι).Mono :=
  (f.src.colsStack ι).mono_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

@[wt] theorem Epi.cols (h : f.Epi) : (f.cols ι).Epi :=
  (f.src.colsStack ι).epi_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

@[wt] theorem Iso.cols (h : f.Iso) : (f.cols ι).Iso :=
  (f.src.colsStack ι).iso_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
