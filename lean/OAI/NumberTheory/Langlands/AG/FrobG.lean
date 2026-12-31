module

public import OAI.NumberTheory.Langlands.AG.WPerfAbsolute
public import OAI.NumberTheory.Langlands.AG.Groupoid
public import OAI.NumberTheory.Langlands.AG.EQCFrob

/-!
# Absolute Frobenius on equivariant weak perfect complexes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {s : Set X.Pt} {t : Set Y.Pt}

namespace WPerf

section

variable (σ : k →+* k)

def step {A B} {φ : A ⟶ B} {x : X (restrictAlg σ A)} {y : X (restrictAlg σ B)}
    (a : (G.scalarChange σ).Step φ x y) :
    G.Step (restrictMap σ φ) x y := ⟨a.val, a.edge.ofScalarChange σ⟩

def scalar (P : WPerf X G.steps) :
    WPerf (X.baseChange σ) (G.scalarChange σ).steps where
  obj {A} x := @P.obj (restrictAlg σ A) x
  perf _ := P.perf _
  map a := P.map (step σ a)
  cart a := P.cart (step σ a)
  comp a b := P.comp (step σ a) (step σ b)

def Hom.scalar {P Q : WPerf X G.steps} (f : Hom P Q) : Hom (P.scalar σ) (Q.scalar σ) where
  app _ := f.app _
  nat a := f.nat (step σ a)

lemma Triangle.scalar {P Q R : WPerf X G.steps} (h : Triangle P Q R) :
    Triangle (P.scalar σ) (Q.scalar σ) (R.scalar σ) :=
  let ⟨f,g,t,n,h⟩ := h
  ⟨f.scalar σ, g.scalar σ, fun _ => t _, fun a => n (step σ a), fun _ => h _⟩

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobG (P : WPerf X G.steps) : WPerf X G.steps :=
  (P.scalar (pfrob k p)).pullF (G.relFrob p).steps

lemma Triangle.frobG {P Q R : WPerf X G.steps} (h : Triangle P Q R) :
    Triangle (P.frobG p) (Q.frobG p) (R.frobG p) :=
  (h.scalar _).pullF _

lemma Supp.frobG {P : WPerf X G.steps} (h : P.Supp s) : (P.frobG p).Supp s := by
  intro A i x a ha
  let := i.toField
  refine h (A := restrictAlg (pfrob k p) A) i (X.map (relFrobAlg p A) x) a ?_
  erw [point_map, Subsingleton.elim (primeMap (relFrobAlg p A) a) a]
  exact ha

lemma pullG_congr {f f' : X ⟶ Y} (u : G.Map H f) (u' : G.Map H f')
    (e : f = f') (h : u.arr = u'.arr) (P : WPerf Y H.steps) :
    P.pullF u.steps = P.pullF u'.steps := by
  subst f'
  cases u; cases u'; cases h
  rfl

lemma pullG_frobG {f : X ⟶ Y} (u : G.Map H f) (P : WPerf Y H.steps) :
    (P.frobG p).pullF u.steps = (P.pullF u.steps).frobG p :=
  pullG_congr (u.trans (H.relFrob p)) ((G.relFrob p).trans (u.scalarChange _))
    (relFrob_nat p f).symm (relFrob_nat p u.arr).symm (P.scalar (pfrob k p))

lemma forget_frobG (P : WPerf X G.steps) :
    (P.frobG p).pullF G.plainSteps = (P.pullF G.plainSteps).frobPull p := by
  change _ = (P.scalar (pfrob k p)).pullF ((Arrows.plainMap (X.relFrob p)).trans
    (G.scalarChange _).plainSteps)
  have e : G.plainSteps.trans (G.relFrob p).steps =
      (Arrows.plainMap (X.relFrob p)).trans (G.scalarChange _).plainSteps := by
    apply Arrows.Map.ext
    intro _ _ _ _ _ _
    exact GD.Step.ext (G.id.naturality (relFrobAlg p _) _).symm
  rw [← e]; rfl

end WPerf

namespace WK

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobG : WK s G.steps →ₗ[ℚ] WK s G.steps :=
  lift (fun P h => of (P.frobG p) (h.frobG p))
    (fun _ _ _ _ _ _ t => of_triangle _ _ _ (t.frobG p))

@[simp] lemma frobG_of (P : WPerf X G.steps) (h : P.Supp s) :
    frobG p (of P h) = of (P.frobG p) (h.frobG p) := lift_of ..

lemma equal_of_eq {F : Arrows X} {P Q : WPerf X F} {hp : P.Supp s} {hq : Q.Supp s}
    (e : P = Q) : of P hp = of Q hq := by subst Q; rfl

lemma pullG_frobG {f : X ⟶ Y} (u : G.Map H f) (h : ptMap f ⁻¹' t ⊆ s) (x : WK t H.steps) :
    pullG u h (frobG p x) = frobG p (pullG u h x) := by
  induction x using WK.inductionOn with
  | of => rw [frobG_of, pullG_of, pullG_of, frobG_of]; exact equal_of_eq (WPerf.pullG_frobG ..)
  | _ => simp [*]

lemma forget_frobG (x : WK s G.steps) :
    forget (frobG p x) = frobPull p (forget x) := by
  induction x using WK.inductionOn with
  | of =>
    rw [forget, frobG_of, pullF_of, pullF_of, frobPull_of]
    exact equal_of_eq (WPerf.forget_frobG ..)
  | _ => simp [*]

lemma frobG_mul {t u} (h : s ∩ t ⊆ u) (x : WK s G.steps) (y : WK t G.steps) :
    frobG p (mul h x y) = mul h (frobG p x) (frobG p y) := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of => simp; rfl
    | _ => simp [*]
  | _ => simp [*]

lemma frobG_one : frobG p (1 : WK Set.univ G.steps) = 1 := frobG_of ..

end WK
end OAI.NumberTheory.Langlands.AG
