module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion RealInnerProductSpace

/-- Spectrum. The predicate is not intended to hold for arbitrary
families with the "right" Gram matrix; especially, the assignment
must respect mixed products and alignment to the vertical. -/
structure Spectrum (T : Tower) (D : Coh) (a : ℕ) where
  Shows : Pen T D.C → (ℕ → Fin a → ℍ) → Prop

namespace Spectrum

variable {a : ℕ} {T : Tower} {D : Coh}

/-- Vector matrix on given marks (zero off). -/
def matrix (s : Finset ℕ) (v : ℕ → Fin a → ℍ) : QMat ℕ (Fin a) :=
  QMat.of (fun i j => if i ∈ s then v i j else 0) ⟨s,Finset.univ,by simp; exact fun _ _ h _ => h⟩

@[simp] lemma matrix_apply (s : Finset ℕ) (v : ℕ → Fin a → ℍ) (i j) :
    matrix s v i j = if i ∈ s then v i j else 0 := rfl

variable (S : Spectrum T D a)

class Laws [D.C.Linear KB] : Prop where
  family {F v} : S.Shows F v → F.Family
  axis {F v} : S.Shows F v → ∀ i ∈ F.supp, color i = .E
  rank {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom → D.r (F.obj u) = 1
  neutral {F v} : S.Shows F v → D.Neutral (F.obj 0)
  semi {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom →
    D.Semi (F.obj u) ⟪u, (matrix F.supp v).cov⟫
  congr {F v w} : S.Shows F v → (∀ i ∈ F.supp, v i = w i) → S.Shows F w
  iso {F G v f} : S.Shows F v → F.Iso G f → G.Family → G.supp = F.supp → S.Shows G v
  prod {F G v} : S.Shows F v → S.Shows G v → Disjoint F.supp G.supp →
    S.Shows (F.prod G) v
  joint {F G H v} : S.Shows F v → S.Shows G v → Pen.Joint H F G → H.Family →
    S.Shows H v
  slice {F v s} : S.Shows F v → s ⊆ F.supp → S.Shows (F.slice s 0) v
  ren {F v s f} : S.Shows F v → (∀ i ∈ s, color i = .E) →
    (∀ i ∈ s, f i ∈ F.supp) → S.Shows (F.ren s f) (v ∘ f)
  of_one {F v} : Pen.IsOne F → S.Shows F v
  exists_shows {s} : (∀ i ∈ s, color i = .E) → ∀ v, ∃ F, S.Shows F v ∧ F.supp = s

structure Calibrated (Y : Tests T D.C) : Prop where
  gram {F v} : S.Shows F v → F.gram Y D.d 0 = (matrix F.supp v).cov

namespace Shows
export Laws (family axis rank neutral semi congr iso prod joint slice ren)

end Shows

variable [D.C.Linear KB] [S.Laws]

lemma of_one {F : Pen T D.C} (h : F.IsOne) (v) : S.Shows F v :=
  Laws.of_one h

lemma exists_shows {s} (h : ∀ i ∈ s, color i = .E) (v) :
    ∃ F, S.Shows F v ∧ F.supp = s :=
  Laws.exists_shows h v

end Spectrum
end OAI.NumberTheory.BSD.RADCOM.C12
