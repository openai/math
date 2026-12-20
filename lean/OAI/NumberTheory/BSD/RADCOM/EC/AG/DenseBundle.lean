module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Dense
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle

/-! Density test for vector bundle morphisms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A}
  {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {V : Bundle X m} {W : Bundle X n} {f g : Matrix n m X.Fn}

namespace Bundle

theorem hom_eq_test (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    {S} (t : X.Test S) :
    f.map t.tgt = g.map t.tgt ↔ f.map t.src = g.map t.src := by
  constructor
  · intro h
    have e := congrArg (· * V.act t) h
    rw [hf t, hg t] at e
    replace e := congrArg ((↑(W.unit t).unit⁻¹ : Matrix n n S) * ·) e
    simpa [← Matrix.mul_assoc, (W.unit t).val_inv_mul] using e
  · intro h
    have e := congrArg (W.act t * ·) h
    rw [← hf t, ← hg t] at e
    replace e := congrArg (· * (↑(V.unit t).unit⁻¹ : Matrix m m S)) e
    simpa [Matrix.mul_assoc, (V.unit t).mul_val_inv] using e

def homEq (hf : f ∈ V.hom W) (hg : g ∈ V.hom W) : X.Sub where
  mem x := f.map (Fn.eval x) = g.map (Fn.eval x)
  map_mem {_ _ _} k {x} h := (hom_eq_test hf hg ⟨k,x⟩).mpr (congrArg k.mat (funext h))

theorem pointClosed_homEq (hf : f ∈ V.hom W) (hg : g ∈ V.hom W) :
    (homEq hf hg).PointClosed := by
  intro R x
  refine ⟨Set.range fun p : n × m => f p.1 p.2 x - g p.1 p.2 x, fun k => ?_⟩
  refine (hom_eq_test hf hg ⟨.one k, fun _ => x⟩).trans ?_
  simp only [← Matrix.ext_iff, Set.forall_mem_range, Prod.forall, map_sub, sub_eq_zero]
  rfl

end Bundle

namespace Space.Dense

variable {T : Set (pt A ⟶ X)}

theorem eq_hom (h : X.Dense T) (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (ht : ∀ p ∈ T, f.map p.comap = g.map p.comap) :
    f = g :=
  Mat.fn_ext (fun x => h.test (Bundle.pointClosed_homEq hf hg)
    (fun p hp S => congrArg (fun a : Matrix n m (pt A).Fn =>
      a.map (Fn.eval (X := pt A) (R := S) ())) (ht p hp)) x)

theorem eq_hom_value [IsLocalRing A] (h : X.Dense T) (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (ht : ∀ p ∈ T, f.map (Fn.eval (value p)) = g.map (Fn.eval (value p))) :
    f = g :=
  Mat.fn_ext (fun x => h.test_value (Bundle.pointClosed_homEq hf hg) ht x)

end Space.Dense
end OAI.NumberTheory.BSD.RADCOM.AG
