module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RCEnd
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Rational sections as nodes for the pilot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open scoped LiftChain

variable (p : ℕ) {R : Type} [Ring R] {S T U : LiftChain R}

abbrev node (S : LiftChain R) := (S.cycles 0).L p

abbrev port (f : S ⟶l T) : node p S →ₗ[R] node p T :=
  (f.cycles 0).L p

abbrev pole (S : LiftChain R) : (S ⟶l S) →+* Module.End R (node p S) :=
  ((S.cycles 0).LRing p).comp (S.cyclesRing 0)

variable {I J : Type} [Fintype J]

def duct (M : Matrix I J (S ⟶l T)) : (J → node p S) →ₗ[R] (I → node p T) where
  toFun v i := ∑ j, port p (M i j) (v j)
  map_add' v w := funext fun _ => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r v := funext fun _ => by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

lemma duct_apply (M : Matrix I J (S ⟶l T)) (v i) :
    duct p M v i = ∑ j, port p (M i j) (v j) := rfl

lemma port_comp (f : T ⟶l U) (g : S ⟶l T) :
    port p (f.comp g) = (port p f).comp (port p g) :=
  Tower.Hom.comp_L (p := p) (f.cycles 0) (g.cycles 0)

lemma pole_apply (f : S ⟶l S) : pole p S f = port p f := rfl

lemma port_square {W : LiftChain R} {f : T ⟶l U} {g : S ⟶l T}
    {f' : W ⟶l U} {g' : S ⟶l W} (h : f.comp g = f'.comp g') (x) :
    port p f (port p g x) = port p f' (port p g' x) :=
  DFunLike.congr_fun ((port_comp p f g).symm.trans
    ((congrArg (port p) h).trans (port_comp p f' g'))) _

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
