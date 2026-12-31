module

public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
public import OAI.NumberTheory.Langlands.AG.QC.ProjectionMap
public import OAI.NumberTheory.Langlands.AG.QC.PushComp
public import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Projection formula with flat factor

On qc separated schemes. Use left exactness and the affine case.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory.Category

private lemma efface_iso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [F.Additive] [G.Additive]
    (α : F ⟶ G) (h : ∀ X, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ IsIso (α.app Y)) (X : C) :
    IsIso (α.app X) := by
  have mono Y : Mono (α.app Y) := by
    obtain ⟨Z, i, _, _⟩ := h Y
    have : Mono (α.app Y ≫ G.map i) := by
      rw [← α.naturality]; infer_instance
    exact mono_of_mono _ (G.map i)
  obtain ⟨Y, i, _, _⟩ := h X
  have s := (ExactPair.cokernel i).map_left_exact F inferInstance
  have e : (G.map i ≫ inv (α.app Y)) ≫ F.map (cokernel.π i) = 0 := by
    rw [← cancel_mono (α.app (cokernel i)), assoc, α.naturality, assoc,
      IsIso.inv_hom_id_assoc, ← G.map_comp, cokernel.condition, G.map_zero, zero_comp]
  have r : s.lift _ e ≫ α.app X = 𝟙 _ := by
    rw [← cancel_mono (G.map i), assoc, ← α.naturality, s.lift_f_assoc, assoc,
      IsIso.inv_hom_id, comp_id, id_comp]
  exact ⟨_, (cancel_mono (α.app X)).mp (by rw [assoc, r, comp_id, id_comp]), r⟩

namespace QC

variable {k : Type} [CommRing k] {X Y Z : Space k}

section
variable (f : X ⟶ Y) (g : Y ⟶ Z) [HasPush f] [HasPush g] [HasPush (f ≫ g)]
  (M : QC X) (N : QC Z)

lemma pushComp_inv_counit :
    (pull (f ≫ g)).map ((pushComp f g).inv.app M) ≫ pushCounit (f ≫ g) M =
      (pull f).map (pushCounit g ((push f).obj M)) ≫ pushCounit f M :=
  ((pullPushAdj g).comp (pullPushAdj f)).rightAdjointUniq_hom_app_counit
    (pullPushAdj (f ≫ g)) M


private abbrev mate {f : X ⟶ Y} [HasPush f] {A : QC Y} {B : QC X}
    (h : A ⟶ (push f).obj B) :=
  (pull f).map h ≫ pushCounit f B

lemma mate_comp {A : QC Z} (h : A ⟶ (push g).obj ((push f).obj M)) :
    (pull (f ≫ g)).map (h ≫ (pushComp f g).inv.app M) ≫ pushCounit (f ≫ g) M =
      (pull f).map ((pull g).map h ≫ pushCounit g ((push f).obj M)) ≫ pushCounit f M := by
  rw [Functor.map_comp, assoc]
  exact (congrArg (_ ≫ ·) (pushComp_inv_counit f g M)).trans (by
    rw [Functor.map_comp, assoc]
    rfl)

private lemma mate_post {f : X ⟶ Y} [HasPush f] {A : QC Y} {B B' : QC X}
    (h : A ⟶ (push f).obj B) (g : B ⟶ B') :
    mate (h ≫ (push f).map g) = mate h ≫ g := by
  rw [mate, Functor.map_comp, assoc, pushCounit_naturality, mate, assoc]

private lemma mate_proj {f : X ⟶ Y} [HasPush f] {A : QC Y} {B : QC X}
    (h : A ⟶ (push f).obj B) (L : QC Y) :
    mate (tensorHom h (𝟙 L) ≫ projectionMap f B L) =
      tensorHom (mate h) (𝟙 ((pull f).obj L)) := by
  rw [mate, Functor.map_comp, assoc, projectionMap_counit]
  exact (tensorHom_comp ((pull f).map h) (𝟙 ((pull f).obj L)) _ (𝟙 _)).symm.trans
    (by rw [id_comp])

lemma projectionMap_comp :
    (projectionMap g ((push f).obj M) N ≫ (push g).map (projectionMap f M ((pull g).obj N))) ≫
      (pushComp f g).inv.app (M.tensor ((pull (f ≫ g)).obj N)) =
    tensorHom ((pushComp f g).inv.app M) (𝟙 N) ≫ projectionMap (f ≫ g) M N := by
  apply push_ext
  refine (mate_comp f g _ _).trans (Eq.trans ?_ (mate_proj ((pushComp f g).inv.app M) N).symm)
  let Mf := (push f).obj M
  let Ng := (pull g).obj N
  have e : mate (projectionMap g Mf N ≫ (push g).map (projectionMap f M Ng)) =
      tensorHom (pushCounit g Mf) (𝟙 Ng) ≫ projectionMap f M Ng :=
    (mate_post _ _).trans (congrArg (· ≫ _) (projectionMap_counit g Mf N))
  exact (congrArg mate e).trans ((mate_proj (pushCounit g Mf) Ng).trans
    (congrArg (tensorHom · (𝟙 _)) (pushComp_inv_counit f g M).symm))

end

private lemma iso_left {C : Type*} [Category* C] {A B C₁ D E : C}
    {a : A ⟶ B} {b : B ⟶ C₁} {c : C₁ ⟶ D} {d : A ⟶ E} {e : E ⟶ D}
    (h : (a ≫ b) ≫ c = d ≫ e)
    (hb : IsIso b) (hc : IsIso c) (hd : IsIso d) (he : IsIso e) : IsIso a := by
  have : IsIso ((a ≫ b) ≫ c) := h ▸ (inferInstance : IsIso (d ≫ e))
  simpa only [isIso_comp_right_iff] using this

variable [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]

private lemma proj_affine {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Affine f) (hfg : Affine (f ≫ g))
    (M : QC X) (N : QC Z) : IsIso (projectionMap g ((push f).obj M) N) := by
  have := hf.isIso_projectionMap M ((pull g).obj N)
  refine iso_left (projectionMap_comp f g M N) (by infer_instance) ?_ ?_
    (hfg.isIso_projectionMap M N)
  · exact (show IsIso ((pushComp f g).inv.app (M.tensor ((pull (f ≫ g)).obj N))) from inferInstance)
  · exact (show IsIso ((tensorRight N).map ((pushComp f g).inv.app M)) from inferInstance)

lemma IsFlat.isIso_projectionMap {N : QC Y} (h : N.IsFlat)
    (f : X ⟶ Y) (M : QC X) : IsIso (projectionMap f M N) := by
  have := h.tensorRight_leftExact
  have := (h.pull f).tensorRight_leftExact
  have := comp_preservesFiniteLimits (push f) (tensorRight N)
  have := comp_preservesFiniteLimits (tensorRight ((QC.pull f).obj N)) (push f)
  refine efface_iso (projectionNat f N) ?_ M
  intro A
  obtain ⟨U, j, hu, -, hj⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hj.pull_faithful
  exact ⟨_, _, (pullPushAdj j).unit_mono_of_L_faithful A,
    proj_affine (hu.affine_to _) (hu.affine_to _) _ _⟩

end QC
end OAI.NumberTheory.Langlands.AG
