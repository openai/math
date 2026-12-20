module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof

/-! # Axes and primitive in SFT terms. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

def left {S : Scheme.{0}} (A : AGp S) : A.alg ⟶ A.alg.prod A.alg :=
  pair (𝟙 _) (A.alg.toBase ≫ A.zeroHom)

def right {S : Scheme.{0}} (A : AGp S) : A.alg ⟶ A.alg.prod A.alg :=
  pair (A.alg.toBase ≫ A.zeroHom) (𝟙 _)

variable {k : Type} [Field k] {A : AGp (Sp k)} [AGp.RigidTheory]

lemma axes (h : A.AbVar) (x : (A.alg.prod A.alg).X.OH 1)
    (l : (left A).hom.pullO 1 x = 0) (r : (right A).hom.pullO 1 x = 0) : x = 0 := by
  have e : (left A) = (A.inl A).alg := by simp [left, AGp.inl, AGp.pair_alg, AGp.zero_alg]
  have f : (right A) = (A.inr A).alg := by simp [right, AGp.inr, AGp.pair_alg, AGp.zero_alg]
  rw [e] at l
  rw [f] at r
  change h.table.L.pullO 1 x = 0 at l
  change h.table.R.pullO 1 x = 0 at r
  exact (h.table.axes x).trans (by rw [l,r,map_zero,map_zero,zero_add]; rfl)

lemma primitive_zero [AVLower] (h : A.AbVar) (x : A.alg.X.OH 2)
    (hx : A.addHom.hom.pullO 2 x =
      (fst _ _).hom.pullO 2 x + (snd _ _).hom.pullO 2 x) :
    x = 0 := by
  apply h.primitive_zero
  have e : A.addHom = (AGp.copair (𝟙 A) (𝟙 A)).alg := by
    simp [AGp.copair,AGp.add_alg,AGp.fst_alg,AGp.snd_alg]
    exact (Category.id_comp A.addHom).symm
  rw [e,← AGp.fst_alg,← AGp.snd_alg] at hx
  exact hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
