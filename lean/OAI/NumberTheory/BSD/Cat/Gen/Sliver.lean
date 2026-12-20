module
public import OAI.NumberTheory.BSD.Cat.Gen.API
public import OAI.NumberTheory.BSD.Cat.Gen.Nat
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# One slot of a monoidal model, and flatness test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

universe u v
variable {S : AddSeed.{u,v}} [S.Tensor] {C : Stage} [C.Tensor]
variable (M : S.Model C) [M.Monoidal]

@[implicit_reducible] def rightExtension (Y : S.Obj) :
    M.Extension (M.pre (S.tensRight Y)) :=
  let i : (M.pre (S.tensRight Y)).NatIso (M.post (M.obj Y).tensRight) :=
    ⟨fun X => M.tensIso X Y, fun f => by
      have h := M.tensIso_nat f (S.id Y)
      rw [M.map_id] at h
      exact h⟩
  .ofIso i.symm

@[implicit_reducible] def leftExtension (X : S.Obj) :
    M.Extension (M.pre (S.tensLeft X)) :=
  let i : (M.pre (S.tensLeft X)).NatIso (M.post (M.obj X).tensLeft) :=
    ⟨M.tensIso X, fun f => by
      have h := M.tensIso_nat (S.id X) f
      rw [M.map_id] at h
      exact h⟩
  .ofIso i.symm

theorem rightExtension_cut (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut) :
    ((M.rightExtension Y).link X).cut U = M.rightCut Y U := rfl

theorem leftExtension_cut (X : S.Obj) {Y : S.Obj} (U : (M.obj Y).Cut) :
    ((M.leftExtension X).link Y).cut U = M.leftCut X U := rfl

instance (Y : S.Obj) : (M.rightExtension Y).F.RExact :=
  inferInstanceAs ((M.obj Y).tensRight.RExact)

instance (X : S.Obj) : (M.leftExtension X).F.RExact :=
  inferInstanceAs ((M.obj X).tensLeft.RExact)

open Stage.Obj

theorem map_rightCut_braid (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut) :
    (M.map (S.braid X Y).hom).map (M.rightCut Y U) = M.leftCut Y U := by
  have s : Stage.Sq (M.tensIso X Y).hom (M.tensIso Y X).hom
      (M.map (S.braid X Y).hom) ((M.obj X).braid (M.obj Y)).hom :=
    ⟨Monoidal.braid X Y⟩
  rw [rightCut, leftCut, s.vinv.flip.w_map]
  congr 1
  change ((M.obj X).braid (M.obj Y)).hom.map (U.incl ⊗ₕ (M.obj Y).id).range = ((M.obj Y).id ⊗ₕ U.incl).range
  rw [← Hom.range_comp, Stage.Obj.braid_nat, Hom.range_comp, Iso.range_hom, Hom.map_top]

theorem map_leftCut_braid (X : S.Obj) {Y : S.Obj} (V : (M.obj Y).Cut) :
    (M.map (S.braid X Y).hom).map (M.leftCut X V) = M.rightCut X V := by
  have e : (S.braid X Y).hom ∘ₚ (S.braid Y X).hom = S.id _ := Tensor.symmetry Y X
  rw [← map_rightCut_braid, ← Hom.comp_map, ← M.map_comp, e, M.map_id, Hom.id_map]

variable [GenAPI.{u,v}]

theorem flat_of_right (Y : S.Obj) (hf : M.Full) (hc : M.Covers)
    (h : M.CommonKernels (M.pre (S.tensRight Y))) :
    (M.obj Y).Flat := by
  have : (M.obj Y).tensRight.Exact := (M.rightExtension Y).exact_of hf hc h
  exact {
    map_lexact := fun {X X' X''} {f g} he =>
      (braid_sq f (M.obj Y).id).flip.lexact (braid_sq g (M.obj Y).id).flip
        ((M.obj Y).tensRight.map_lexact he)
  }

theorem flat_of_left (X : S.Obj) (hf : M.Full) (hc : M.Covers)
    (h : M.CommonKernels (M.pre (S.tensLeft X))) :
    (M.obj X).Flat :=
  (M.leftExtension X).exact_of hf hc h

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
