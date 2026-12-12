module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operations
import all OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Binary

/-! # Pairs and lattice operations (as FormalFlags.Binary; reusing steps lemmas) -/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

namespace FlagCategory

variable {K : Type} [Field K] (C : FlagCategory K)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {L : Type} [DecidableEq L] [Fintype L]

lemma map_pair {X : C.Obj I} {Y : C.Obj J} {Z : C.Obj L}
    {f g} (hf : C.Map X Y f) (hg : C.Map X Z g) :
    C.Map X (C.sum Y Z) (fromRows f g) := by
  rw [← Matrix.one_mul (fromRows f g), ← matInl_mul_matFst_add,
      Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, matFst_mul_rows, matSnd_mul_rows]
  exact C.map_add_mat (C.map_comp (C.map_inl ..) hf) (C.map_comp (C.map_inr ..) hg)

lemma map_copair {X : C.Obj I} {Y : C.Obj J} {Z : C.Obj L}
    {f g} (hf : C.Map Y X f) (hg : C.Map Z X g) :
    C.Map (C.sum Y Z) X (fromCols f g) := by
  rw [← Matrix.mul_one (fromCols f g), ← matInl_mul_matFst_add,
      Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cols_mul_matInl, cols_mul_matInr]
  exact C.map_add_mat (C.map_comp hf (C.map_fst ..)) (C.map_comp hg (C.map_snd ..))

lemma cr_inf {X : C.Obj I} {F G} (hf : C.CR X F) (hg : C.CR X G) :
    C.CR X (F ⊓ G) := by
  rw [← inter_steps]
  exact C.cr_comap (C.map_pair (C.map_id X) (C.map_id X))
    (minj_of_leftInverse (matFst_mul_rows ..)) (C.cr_plus hf hg)

lemma cr_sup {X : C.Obj I} {F G} (hf : C.CR X F) (hg : C.CR X G) :
    C.CR X (F ⊔ G) := by
  rw [← sum_steps]
  exact C.cr_map (C.map_copair (C.map_id X) (C.map_id X))
    (msurj_of_rightInverse (cols_mul_matInl ..)) (C.cr_plus hf hg)

variable {C} [CharZero K]

namespace FlagObject

lemma Hom.pair {X : C.FlagObject I} {Y : C.FlagObject J} {Z : C.FlagObject L}
    {f g} (hf : X.Hom Y f) (hg : X.Hom Z g) :
    X.Hom (Y.plus Z) (fromRows f g) := by
  rw [← Matrix.one_mul (fromRows f g), ← matInl_mul_matFst_add,
      Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, matFst_mul_rows, matSnd_mul_rows]
  exact ((Y.hom_inl Z).comp hf).add ((Y.hom_inr Z).comp hg)

lemma Test.inf {X : C.FlagObject I} {F G} (hf : X.Test F) (hg : X.Test G) :
    X.Test (F ⊓ G) := by
  have h := (hf.plus hg).comap (X.hom_one.pair X.hom_one)
    (minj_of_leftInverse (matFst_mul_rows ..))
  simpa [castL, fromRows_map, inter_steps] using h

end FlagObject
end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
