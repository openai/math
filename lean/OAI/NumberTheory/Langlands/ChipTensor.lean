module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ChipCore
public import Mathlib.RingTheory.IsTensorProduct
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Tensor chip action

Combine chip scalars with multiplication on any finite module,
to act by the tensor product. Takes alternate models of the tensor
product for convenience (e.g. `AinfOrder`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Socket

open scoped Ac

variable [Env] {G : Geo finiteKit} [Control G] [Split G] (S : Socket G)
variable (R : Type) [CommRing R] (T : Type) [Finite T] [AddCommGroup T] [Module R T]

/-- Action of coefficients, dual to their action on the module. -/
public def cellRing : R →+* Mor (S.cell T) (S.cell T) where
  toFun r := S.castMap (Module.toAddMonoidEnd R T r)
  map_one' := by rw [map_one]; exact S.castMap_id T
  map_zero' := by rw [map_zero]; exact S.castMap.map_zero
  map_add' _ _ := by rw [map_add]; exact map_add S.castMap _ _
  map_mul' r s := by
    erw [mul_comm r, map_mul, Mor.mul_def, ← S.castMap_comp]
    rfl

public theorem cellRing_apply (r : R) :
    S.cellRing R T r = S.castMap (DistribSMul.toAddMonoidHom T r) := by rfl

variable {T} {U : Type} [Finite U] [AddCommGroup U] [Module R U]

public theorem cellRing_natural (f : T →ₗ[R] U) (r : R) :
    S.cellRing R U r ≫ₐ S.castMap f = S.castMap f ≫ₐ S.cellRing R T r := by
  rw [cellRing_apply, cellRing_apply, ← castMap_comp, ← castMap_comp]
  exact congrArg _ (AddMonoidHom.ext fun x => (f.map_smul r x).symm)

end OAI.NumberTheory.Langlands.EN.Socket

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN MT
open scoped Ac

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
variable {p : ℕ} [Fact p.Prime] {m : Mode} {s : ℝ} (C : WChip G p m s)
variable (R P : Type) [CommRing R] [CommRing P] [Algebra (AinfC p) P] [Algebra R P]
variable [ho : Algebra.IsPushout ℤ (AinfC p) R P]
variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T] [Module R T]

local notation "S" => G.socket

private theorem commutes (x : AinfC p) (r : R) :
    (C.act T).toIntAlgHom x * ((S).cellRing R T).toIntAlgHom r =
      ((S).cellRing R T).toIntAlgHom r * (C.act T).toIntAlgHom x := by
  change (S).cellRing R T r ≫ₐ C.act T x = C.act T x ≫ₐ (S).cellRing R T r
  rw [Socket.cellRing_apply, C.act_natural]

opaque data : { φ : P →+* Mor ((S).cell T) ((S).cell T) //
    (∀ x, φ (algebraMap (AinfC p) P x) = C.act T x) ∧
    (∀ r, φ (algebraMap R P r) = (S).cellRing R T r) } :=
  ⟨(Algebra.pushoutDesc P _ _ (C.commutes R T)).toRingHom,
    Algebra.pushoutDesc_left P _ _ _, Algebra.pushoutDesc_right P _ _ _⟩

/-- Action of the tensor product, in any model P. -/
public def tensor : P →+* Mor ((S).cell T) ((S).cell T) := (C.data R P T).1

public section

theorem tensor_left (x : AinfC p) :
    C.tensor R P T (algebraMap (AinfC p) P x) = C.act T x :=
  (C.data R P T).2.1 x

theorem tensor_right_cellRing (r : R) :
    C.tensor R P T (algebraMap R P r) = (S).cellRing R T r :=
  (C.data R P T).2.2 r

theorem tensor_right (r : R) :
    C.tensor R P T (algebraMap R P r) = (S).castMap (DistribSMul.toAddMonoidHom T r) := by
  rw [tensor_right_cellRing, Socket.cellRing_apply]

local notation "E" => G.socket.W.eval

theorem stable_tensor {h f} (hf : Valid p s h f) (x : P) :
    ((E h).map (C.tensor R P T x)).push (C.val T h f) ≤ C.val T h f := by
  refine ho.out.inductionOn x ?_ ?_ ?_
  · intro r
    rw [show (IsScalarTower.toAlgHom ℤ R P).toLinearMap r = algebraMap R P r from rfl]
    rw [tensor_right]
    exact C.push_val_le _ hf
  · intro a y hy
    rw [Algebra.smul_def, map_mul, tensor_left, AF.map_mul, Mor.mul_def, Mor.seq_push]
    exact (Mor.push_mono _ hy).trans (C.stable T hf a)
  · intro y z hy hz
    rw [map_add, AF.map_add]
    rintro _ ⟨v, hv, rfl⟩
    rw [Mor.add_apply]
    exact (C.val T h f).add_mem (hy ⟨_, hv, rfl⟩) (hz ⟨_, hv, rfl⟩)

variable {T} {U : Type} [Finite U] [AddCommGroup U] [PPow p U] [Module R U]

theorem tensor_natural (a : T →ₗ[R] U) (x : P) :
    C.tensor R P U x ≫ₐ (S).castMap a = (S).castMap a ≫ₐ C.tensor R P T x := by
  refine ho.out.inductionOn x ?_ ?_ ?_
  · intro r
    rw [show (IsScalarTower.toAlgHom ℤ R P).toLinearMap r = algebraMap R P r from rfl]
    simp only [tensor_right_cellRing, Socket.cellRing_natural]
  · intro z y hy
    simp only [Algebra.smul_def, map_mul, tensor_left, Mor.mul_def, Mor.seq_assoc,
      C.act_natural]
    rw [← Mor.seq_assoc, hy, Mor.seq_assoc]
  · intro y z hy hz
    simp only [map_add, Mor.add_seq, Mor.seq_add, hy, hz]

end
end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
