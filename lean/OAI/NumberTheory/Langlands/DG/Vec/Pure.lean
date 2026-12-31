module

public import OAI.NumberTheory.Langlands.DG.Vec.ExtFF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

open DGCat Module

/-- Pure in degree zero. -/
def Pure (X : vec.Obj) : Prop := ∀ n, n ≠ 0 → Subsingleton (X.H n)

variable {I : Type}

theorem Pure.hom (h : Pure X) (b : Basis I ℚ (X.H 0)) (Y : vec.Obj) :
    Function.Bijective (fun f : X ⟶ Y => fun i => H 0 f (b i)) := by
  classical
  constructor
  · intro f g e
    apply hom_ext
    intro n
    by_cases hn : n = 0
    · subst n; exact b.ext (congrFun e)
    · apply LinearMap.ext
      intro x
      rw [(h n hn).elim x 0,map_zero,map_zero]
  · intro x
    let m (n : ℤ) : X.H n →ₗ[ℚ] Y.H n := if e : n = 0 then e.symm ▸ b.constr ℚ x else 0
    obtain ⟨f,h⟩ := full m
    exact ⟨f, funext fun i => by dsimp only; rw [h]; dsimp only [m]; rw [dite_eq_left rfl]; exact b.constr_basis ..⟩

theorem Pure.ext (h : Pure X) (b : Basis I ℚ (X.H 0)) (Y : vec.Obj)
    {m k} (e : m + 0 = k) :
    Function.Bijective (fun f : vec.Ext X Y m => fun i => appH f e (b i)) := by
  let s := vec.shift Y m
  have r := (Equiv.piCongrRight (fun _ : I => (shiftH s e).toEquiv)).bijective.comp
    ((h.hom b s.obj).comp (s.target X).bijective)
  convert r using 1
  exact funext fun f => funext fun i => (shiftH_target s f e (b i)).symm

theorem Pure.sums {K : Type} (x : Pure X) (y : Pure Y)
    (b : Basis K ℚ (X.H 0)) (c : Basis (I × K) ℚ (Y.H 0))
    {j : I → (X ⟶ Y)} (h : ∀ i k, H 0 (j i) (b k) = c (i,k)) :
    Arity.Sums j := by
  intro Z
  constructor
  · intro f g e
    apply (y.hom c Z).injective
    funext ⟨i,k⟩
    have e' := congrArg (fun t : X ⟶ Z => H 0 t (b k)) (congrFun e i)
    dsimp only at *
    rw [H_comp,H_comp,LinearMap.comp_apply,LinearMap.comp_apply,h] at e'
    exact e'
  · intro f
    obtain ⟨g,e⟩ := (y.hom c Z).surjective (fun a => H 0 (f a.1) (b a.2))
    refine ⟨g,funext fun i => (x.hom b Z).injective (funext fun k => ?_)⟩
    dsimp only
    rw [H_comp,LinearMap.comp_apply,h]
    exact congrFun e (i,k)

end Vec
end OAI.NumberTheory.Langlands.DG
