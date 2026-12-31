module

public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
public import OAI.NumberTheory.Langlands.AG.Tensor

/-!
# Absolute Frobenius on weak K
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k}
variable {s : Set X.Pt} {t : Set Y.Pt}

namespace WPerf

variable (σ : k →+* k)

/-- Coefficient change by a ring endomorphism. -/
def baseChange (P : WPerf X) : WPerf (X.baseChange σ) where
  obj {A} x := @P.obj (restrictAlg σ A) x
  perf _ := P.perf _
  map {_ _ φ} _ _ a := P.map (φ := restrictMap σ φ) ⟨a.down⟩
  cart a := P.cart ⟨a.down⟩
  comp a b := P.comp ⟨a.down⟩ ⟨b.down⟩

def Hom.baseChange {P Q : WPerf X} (f : Hom P Q) : Hom (P.baseChange σ) (Q.baseChange σ) where
  app _ := f.app _
  nat a := f.nat ⟨a.down⟩

lemma Triangle.baseChange {P Q R : WPerf X} (h : Triangle P Q R) :
    Triangle (P.baseChange σ) (Q.baseChange σ) (R.baseChange σ) :=
  let ⟨f,g,t,n,h⟩ := h
  ⟨f.baseChange σ,g.baseChange σ,fun _ => t _,fun a => n ⟨a.down⟩,fun _ => h _⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobPull (P : WPerf X) : WPerf X := pull (X.relFrob p) (P.baseChange (pfrob k p))


lemma Triangle.frobPull {P Q R : WPerf X} (h : Triangle P Q R) :
    Triangle (P.frobPull p) (Q.frobPull p) (R.frobPull p) :=
  (h.baseChange (pfrob k p)).pullF _

lemma Supp.frobPull {P : WPerf X} (h : P.Supp s) : (P.frobPull p).Supp s := by
  intro A i x a ha
  let := i.toField
  refine h (A := restrictAlg (pfrob k p) A) i (X.map (relFrobAlg p A) x) a ?_
  erw [point_map, Subsingleton.elim (primeMap (relFrobAlg p A) a) a]
  exact ha

lemma pull_frobPull (f : X ⟶ Y) (P : WPerf Y) :
    pull f (P.frobPull p) = (pull f P).frobPull p := by
  change pull (f ≫ Y.relFrob p) (P.baseChange _) = _
  rw [← relFrob_nat]
  rfl

variable [PerfectRing k p]

lemma frobPull_baseChange (P : WPerf X) :
    (P.frobPull p).baseChange (rootTwist p) = pull (X.rootProjHom p) P :=
  Space.relFrob_baseChange p (fun σ f => pull f (P.baseChange σ))

lemma Supp.root {P : WPerf X} (h : P.Supp s) :
    (P.baseChange (rootTwist p)).Supp (ptMap (X.rootProjHom p) ⁻¹' s) := by
  intro A i x a ha
  change point (X.map (rootProj p A) x) a ∉ s at ha
  erw [point_map] at ha
  exact h (A := restrictAlg (rootTwist p) A) i x _ ha

end WPerf


namespace WK

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobPull : WK s →ₗ[ℚ] WK s :=
  lift (fun P h => of (P.frobPull p) (h.frobPull p))
    (fun _ _ _ _ _ _ t => of_triangle _ _ _ (t.frobPull p))

@[simp] lemma frobPull_of (P : WPerf X) (h : P.Supp s) :
    frobPull p (of P h) = of (P.frobPull p) (h.frobPull p) := lift_of ..

private lemma of_eq {P Q : WPerf X} {hp : P.Supp s} {hq : Q.Supp s}
    (e : P = Q) : of P hp = of Q hq := by subst Q; rfl

lemma pull_frobPull (f : X ⟶ Y) (h : ptMap f ⁻¹' t ⊆ s) (x : WK t) :
    pull f h (frobPull p x) = frobPull p (pull f h x) := by
  induction x using WK.inductionOn with
  | of => rw [frobPull_of, pull_of, pull_of, frobPull_of]; exact of_eq (WPerf.pull_frobPull ..)
  | _ => simp [*]

lemma frobPull_mul {t u} (h : s ∩ t ⊆ u) (x : WK s) (y : WK t) :
    frobPull p (mul h x y) = mul h (frobPull p x) (frobPull p y) := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of => simp; rfl
    | _ => simp [*]
  | _ => simp [*]

lemma frobPull_one :
    frobPull p (1 : WK (Set.univ : Set X.Pt)) = 1 := frobPull_of ..


variable [PerfectRing k p]

def root (s : Set X.Pt) : WK s →ₗ[ℚ] WK (ptMap (X.rootProjHom p) ⁻¹' s) :=
  lift (fun P h => of (P.baseChange (rootTwist p)) (h.root p))
    (fun _ _ _ _ _ _ t => of_triangle _ _ _ (t.baseChange _))

@[simp] lemma root_of (P : WPerf X) (h : P.Supp s) :
    root p s (of P h) = of (P.baseChange (rootTwist p)) (h.root p) := lift_of ..

lemma root_frobPull (x : WK s) :
    root p s (frobPull p x) = pull (X.rootProjHom p) (Set.Subset.refl _) x := by
  induction x using WK.inductionOn with
  | of =>
    rw [frobPull_of, root_of, pull_of]
    exact of_eq (WPerf.frobPull_baseChange ..)
  | _ => simp [*]

end WK
end OAI.NumberTheory.Langlands.AG
