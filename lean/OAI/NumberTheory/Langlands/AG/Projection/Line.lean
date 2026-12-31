module

public import OAI.NumberTheory.Langlands.AG.Projection.Sheet
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.Tensor
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Untwist
import OAI.NumberTheory.Langlands.AG.ChartHom
import OAI.NumberTheory.Langlands.AG.StalkDefs

/-!
# Tor commutes with twisting by line bundles
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open Space Function

variable {k : Type} [Field k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {x : X A}

open QC hiding Surjective
variable {P : WPerf X} {i : ℤ} (M N : QC X)

private lemma local_ex {M N L : QC X} (a : M ⟶ N) (b : N ⟶ L)
    (h : ∀ (A : CommAlgCat k) [IsLocalRing A] (x : X A), Flat (ofPoint x) →
      Exact (a.app x) (b.app x))
    (hx : Flat (ofPoint x)) : Exact (a.app x) (b.app x) := by
  refine exact_of_flat_local x fun p =>
    ⟨_, toAt p, _, primeMap_toAt_closed p, flat_toLoc _, h _ _ ?_⟩
  rw [ofPoint_map]
  exact Locally.comp (locally_spec.mpr (flat_toLoc _)) hx

private lemma iso [IsScheme X] {M N : QC X} (a : M ⟶ N)
    (h : ∀ (A : CommAlgCat k) [IsLocalRing A] (x : X A), Flat (ofPoint x) →
      Bijective (a.app x)) : IsIso a := by
  apply isIso_of_chart
  intro A x hx
  constructor
  · have ex := local_ex (0 : M ⟶ M) a (fun B _ y hy z =>
      ⟨fun e => ⟨0, (h B y hy).1 ((map_zero (a.appL y)).trans e.symm)⟩,
        by rintro ⟨_, rfl⟩; exact map_zero (a.appL y)⟩) hx.flat
    refine (injective_iff_map_eq_zero (a.appL x)).mpr ?_
    intro z hz
    obtain ⟨_, rfl⟩ := (ex z).mp hz
    rfl
  · intro v
    exact (local_ex a (0 : N ⟶ N)
      (fun _ _ y hy z => iff_of_true rfl ((h _ y hy).2 z)) hx.flat v).mp rfl

open TensorProduct

private def snoc (x : X A) :
    N.obj x →ₗ[A] M.obj x →ₗ[A] (M.tensor N).obj x :=
  (TensorProduct.mk A _ _).flip

variable {M} (T : Sheet P M i)

private noncomputable def bil (x : X A) :
    (T.obj.tensor N).obj x →ₗ[A] tor (P.obj x) ((M.tensor N).obj x) i :=
  TensorProduct.lift <| LinearMap.flip {
    toFun := fun w => (run i _ (snoc M N x w)).comp (T.ev x)
    map_add' := fun u w => LinearMap.ext fun v => by
      rw [map_add, LinearMap.comp_apply, run_add]
      rfl
    map_smul' := fun r w => LinearMap.ext fun v => by
      rw [map_smul, LinearMap.comp_apply, run_smul]
      rfl }

private lemma tmul (x : X A) (v w) :
    bil N T x (v ⊗ₜ w) = run i _ (snoc M N x w) (T.ev x v) := rfl

private lemma nat (x : X A) (y : X B) (φ : A ⟶ B) (e : X.map φ x = y) (m) :
    bil N T y ((T.obj.tensor N).map φ e m) =
      cross i (P.map ⟨e⟩) ((M.tensor N).mapL φ e) (bil N T x m) := by
  induction m using TensorProduct.inductionOn with
  | add v w p q => rw [(T.obj.tensor N).map_add', map_add, p, q, map_add, map_add]
  | tmul v w =>
    erw [tensor_map_tmul, tmul, tmul, T.nat, run_cross, cross_run]
    exact Sheet.cross_eq (fun v => (tensor_map_tmul φ e v w).symm)

lemma sheet_line [IsScheme X] (L : Line X) (S : Sheet P (M.tensor L.sheaf) i) :
    Nonempty (T.obj.tensor L.sheaf ≅ S.obj) := by
  obtain ⟨a, ha⟩ := S.make (bil L.sheaf T) (nat L.sheaf T)
  suffices IsIso a from ⟨asIso a⟩
  apply iso
  intro A _ x hx
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  have s (M : QC X) : Bijective (snoc M L.sheaf x e.vec) :=
    (e.untwistL M).symm.bijective
  apply ((S.bij hx).of_comp_iff' _).mp
  apply ((s T.obj).of_comp_iff _).mp
  have eq (v) := (ha x hx (snoc T.obj L.sheaf x e.vec v)).trans (tmul _ _ _ _ _)
  exact (congrArg Bijective (funext eq)).mpr
    ((cross_bijective i (BComplex.isEqv_id _).cart (s M)).comp (T.bij hx))

end Projection
end OAI.NumberTheory.Langlands.AG
