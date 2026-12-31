module

public import OAI.NumberTheory.Langlands.DG.Vec.Ext
public import OAI.NumberTheory.Langlands.DG.Vec.Scalar
public import OAI.NumberTheory.Langlands.DG.Vec.Cone

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

open DGCat Module

variable {m n k : ℤ}

theorem probeExt (e : m+n=k) (X : vec.Obj) :
    Function.Bijective (fun f : vec.Ext (S n) X m => appH f e (unit n)) := by
  let s := vec.shift X m
  have b := (shiftH s e).bijective.comp ((probe_bijective n s.obj).comp
    (s.target (S n)).bijective)
  convert b using 1
  exact funext fun f => (shiftH_target s f e (unit n)).symm

theorem basis_hom {I : ℤ → Type} (b : ∀ n, Basis (I n) ℚ (X.H n)) (Y : vec.Obj) :
    Function.Bijective (fun f : X ⟶ Y => fun i : Sigma I => H i.1 f (b i.1 i.2)) := by
  constructor
  · intro f g e
    exact hom_ext (fun n => (b n).ext (fun i => congrFun e ⟨n,i⟩))
  · intro x
    obtain ⟨f,h⟩ := full (fun n => (b n).constr ℚ (fun i => x ⟨n,i⟩))
    exact ⟨f, funext (fun i => by dsimp only; rw [h, Basis.constr_basis])⟩

theorem basis_ext {I : ℤ → Type} (b : ∀ n, Basis (I n) ℚ (X.H n)) (Y : vec.Obj)
    {d : ℤ → ℤ} (e : ∀ n, m+n=d n) :
    Function.Bijective (fun f : vec.Ext X Y m =>
      fun i : Sigma I => appH f (e i.1) (b i.1 i.2)) := by
  let s := vec.shift Y m
  have h := (Equiv.piCongrRight (fun i : Sigma I => (shiftH s (e i.1)).toEquiv)).bijective.comp
    ((basis_hom b s.obj).comp (s.target X).bijective)
  convert h using 1
  exact funext fun f => funext fun i => (shiftH_target s f (e i.1) (b i.1 i.2)).symm

end Vec
end OAI.NumberTheory.Langlands.DG
