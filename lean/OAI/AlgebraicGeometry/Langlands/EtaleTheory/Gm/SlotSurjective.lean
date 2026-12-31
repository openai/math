module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Slot
public import OAI.NumberTheory.Langlands.AG.Cocycle

/-! # Realizing frame cocycles -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm

open CategoryTheory NumberTheory.Langlands.AG Space QC Function Slot

variable {X : Spc} {P : Family X} {A B : CommAlgCat.{0} ℤ}
variable (z : (Gm X).Cocycle P) {i j : P.I}

def factor (y : P.U i A) (v : P.U j A) (e : (P.u i).app y = (P.u j).app v) : A :=
  (ratio z ⟨j,v,e.symm⟩ ⟨i,y,rfl⟩).toMul.val

lemma factor_eq (y : P.U i A) (v : P.U j A) (e) (x : X A) (g : (P.u i).app y = x) :
    factor z y v e = (ratio z ⟨j,v,e.symm.trans g⟩ ⟨i,y,g⟩).toMul.val := by
  subst x; rfl

def descent : QC.Cocycle P.u (fun i => unit (P.U i)) where
  tr y v e := LinearMap.mulLeft _ (factor z y v e)
  refl y m := by
    change factor z y y rfl * m = m
    rw [factor, Slot.refl]
    exact one_mul _
  trans y v w e e' m := by
    change factor z v w e' * (factor z y v e * m) = factor z y w (e.trans e') * m
    rw [factor_eq z v w e' _ e.symm, factor, factor,
       ← mul_assoc]
    exact congrArg (fun a => a.toMul.val * m) (Slot.trans ..)
  naturality {i j A B y v} φ e m := by
    change φ.hom (factor z y v e * m) = factor z _ _ _ * φ.hom m
    rw [map_mul, factor_eq z _ _ _ _ ((P.u i).naturality φ y)]
    exact congrArg (· * φ.hom m) (Slot.natural z ⟨j,v,e.symm⟩ ⟨i,y,rfl⟩ φ rfl).symm

variable {L : Line X} {x : X A}
variable (a : ∀ i, (QC.pull (P.u i)).obj L.sheaf ≅ unit (P.U i))

def descended : Frames L P := ⟨fun i => Window.ofIso (a i)⟩

lemma coeff (y : P.U i A) (e : (P.u i).app y = x) (m : L.sheaf.obj x) :
    ((Slot.mk i y e).frame (descended a)).coeff m = (a i).hom.app y (L.sheaf.move e.symm m) := by
  subst x; rfl

lemma coord (h : (descent z).Compatible a) (s t : Slot P x) (m : L.sheaf.obj x) :
    (ratio z s t).toMul.val * (t.frame (descended a)).coeff m = (s.frame (descended a)).coeff m := by
  rcases t with ⟨i, y, rfl⟩
  rcases s with ⟨j, v, e⟩
  rw [coeff, coeff]
  exact h i j y v e.symm m

lemma realizes (h : (descent z).Compatible a) : z = (descended a).cocycle := by
  refine determines _ _ (fun s t => ?_)
  rw [value, ← coord z a h s t, Line.Frame.coeff_vec, mul_one]

public lemma exists_frames (h : FpqcJoint P.u)
    (line : ∀ (N : QC X), (∀ i, (QC.pull (P.u i)).obj N ≅ unit (P.U i)) → N.IsLine) :
    ∃ (L : Line X) (E : Frames L P), z = E.cocycle := by
  obtain ⟨N, a, ha⟩ := (descent z).exists_glue h
  exact ⟨⟨N, line N a⟩, _, realizes z a ha⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
