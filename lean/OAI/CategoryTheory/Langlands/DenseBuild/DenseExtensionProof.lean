module

public import OAI.NumberTheory.Langlands.TensorDense
import OAI.CategoryTheory.Langlands.TensorTransfer.TransferSeed
import OAI.NumberTheory.Langlands.DenseTransport
import OAI.NumberTheory.Langlands.AF.DenseMulti
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# Tensor compatibility of exact extensions
-/

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac
open TensorTransfer

noncomputable section
universe u

variable {C D E : Ac.{u}} [Tensor C] [Tensor D] [Tensor E]
  [Abel D] [Abel E] (F : TFun C D) (G : TFun C E)
  {H : AF D E} (a : AI (F.toAF.seq H) G.toAF)

private def Compat : Prop :=
  ∀ Y {X} (p : Sb (F X)), (a.app (X ⊗ₒ Y)).hom.push (H.sub (F.cylSb Y p)) =
    G.cylSb Y ((a.app X).hom.push (H.sub p))

private def lcylSb (X : C) {Y} (p : Sb (F Y)) :=
  (F.mul X Y).hom.push ((tLeft (F X)).sub p)

private theorem lcyl_eq (X : C) {Y} (p : Sb (F Y)) :
    lcylSb F X p = (F.map (tBraid Y X).hom).push (F.cylSb X p) := by
  let i : AI (tRight (F X)) (tLeft (F X)) :=
    ⟨fun Z => tBraid Z _, fun f => tBraid_nat f (aid _)⟩
  rw [TFun.cylSb, ← Mor.seq_push, F.braid, Mor.seq_push, lcylSb, ← i.push_sub p]

private theorem compat_left (hc : Compat F G a) (e : H.Exact) (X : C) {Y} (p : Sb (F Y)) :
    (a.app (X ⊗ₒ Y)).hom.push (H.sub (lcylSb F X p)) =
      lcylSb G X ((a.app Y).hom.push (H.sub p)) := by
  rw [lcyl_eq, lcyl_eq, e.sub_push, ← Mor.seq_push, ← hc, ← Mor.seq_push]
  exact congrArg (fun f => Mor.push f _) (a.natural _)

private def enter (X Y : C) : IsoA (H (F X) ⊗ₒ H (F Y)) (G (X ⊗ₒ Y)) :=
  ((tensorBi E).iso (a.app X) (a.app Y)).trans (G.mul X Y)

private def leave (X Y : C) : IsoA (H (F X ⊗ₒ F Y)) (G (X ⊗ₒ Y)) :=
  (H.iso (F.mul X Y)).trans (a.app _)

private theorem tensorExact [TensorExact D] : (tensorBi D).Exact :=
  ⟨tLeft_exact, tRight_exact⟩

private theorem lift [TensorExact D] [TensorExact E] (hc : Compat F G a) (e : H.Exact)
    (d : F.toAF.SubquotDense) : Ext₂ (mulSeed F G a) := by
  refine d.lift_bi d ?_ ?_ (mulSeed F G a) ?_ ?_
  · exact ⟨fun x => by rw [BiAF.pre_left]; exact e.seq (tLeft_exact _),
      fun y => by rw [BiAF.pre_right]; exact e.seq (tRight_exact _)⟩
  · exact ⟨fun x => (tLeft_exact x).seq e, fun y => (tRight_exact y).seq e⟩
  · intro X Y p
    apply IsoA.push_conj (enter F G a X Y) (leave F G a X Y)
    rw [(tensorBi E).pre_right_sub e]
    change ((tensorBi E).map (a.app X).hom (a.app Y).hom ≫ₐ (G.mul X Y).hom).push _ =
      (H.map (F.mul X Y).hom ≫ₐ (a.app _).hom).push
        (((tRight (F Y)).seq H).sub p)
    erw [Mor.seq_push, tensorExact.push_sub_right _ _ (a.app Y).hom_epic,
      (tRight_exact _).seq_sub, Mor.seq_push, ← e.sub_push]
    exact (hc Y p).symm
  · intro X Y p
    apply IsoA.push_conj (enter F G a X Y) (leave F G a X Y)
    rw [(tensorBi E).pre_left_sub H e]
    change ((tensorBi E).map (a.app X).hom (a.app Y).hom ≫ₐ (G.mul X Y).hom).push _ =
      (H.map (F.mul X Y).hom ≫ₐ (a.app _).hom).push
        (((tLeft (F X)).seq H).sub p)
    erw [Mor.seq_push, tensorExact.push_sub_left _ _ (a.app X).hom_epic,
      (tLeft_exact _).seq_sub, Mor.seq_push, ← e.sub_push]
    exact (compat_left F G a hc e X p).symm

public theorem extension : TensorExtension.{u} := by
  constructor
  intro C D E _ _ _ _ _ _ _ F G d H e a hc
  obtain ⟨m⟩ := exists_draftLift F G a (lift F G a hc e d)
  exact ⟨m.monoidal (strong e) tensor_strong (dense d), m.mul_compat, m.unit_compat⟩

end
end OAI.CategoryTheory.Langlands.DenseBuild
