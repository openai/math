module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
public import OAI.NumberTheory.Langlands.AG.LES.DimensionShift
import OAI.NumberTheory.Langlands.AG.DeltaBar
import OAI.NumberTheory.Langlands.AG.LES.DeltaAPI
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.Cocycle
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Existence of higher pushforward

Bar construction on an affine flat atlas; vanishing on affine pushes;
comparison criterion for such LES via a common effacement.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Higher

open QC Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
  [QcSepScheme W] [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]

private lemma pushIso (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (e : a ≫ f = b ≫ g) : Nonempty (push a ⋙ push f ≅ push b ⋙ push g) :=
  ⟨(pushComp a f).symm ≪≫ eqToIso (congrArg push e) ≪≫ pushComp b g⟩

/-- Upgrade vanishing for pushes from one atlas. -/
private lemma of_atlas (f : X ⟶ Y) {j : Z ⟶ X} (hj : FpqcSurj j)
    {R : ℕ → QC X ⥤ QC Y}
    (les : LES (prependPush f R))
    (van : ∀ M : QC Z, LES.Acyclic (prependPush f R) ((push j).obj M)) :
    IsHigher f (prependPush f R) where
  les := les
  linear := by
    refine les.linear ?_ k (inferInstance : (push f).Linear k)
    have := hj.pull_faithful
    exact LES.effaceable_of_acyclic _ fun M =>
      ⟨_, (pullPushAdj j).unit.app M, (pullPushAdj j).unit_mono_of_L_faithful M,
        van _⟩
  vanish := by
    -- For affine u with f∘u affine, precompose the LES by u_*.
    -- It is effaceable (embed via base change of j) and exact in
    -- degree zero; hence all higher terms vanish.
    intro U _ u hu huf M
    have := hu.preservesFiniteColimits_push
    apply (les.precomp (push u)).acyclic_of_exact
    · apply LES.effaceable_of_acyclic
      intro A
      let a := pb.fst u j
      let b := pb.snd u j
      have sq : IsPullback a b u j := pb.isPullback _ _
      have := (hj.base sq.flip).pull_faithful
      obtain ⟨e⟩ := pushIso _ _ _ _ sq.w
      refine ⟨_, (pullPushAdj a).unit.app A, (pullPushAdj a).unit_mono_of_L_faithful A, ?_⟩
      exact LES.acyclic_of_iso (H := prependPush f R) (e.app _) (van _)
    · intro A B g hg
      have := huf.preservesFiniteColimits_push
      have : PreservesFiniteColimits (push u ⋙ push f) :=
        preservesFiniteColimits_of_natIso (pushComp u f)
      exact inferInstanceAs (Epi ((push u ⋙ push f).map g))

/-- Higher push exists: bar construction for j_* j^* gives LES,
acyclic on j_* since the unit splits. -/
theorem exists_higher (f : X ⟶ Y) : HasHigher f := by
  obtain ⟨U, j, hu, hflat, hj⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hj.pull_faithful
  have := hflat.leftExact
  have := (hu.affine_to j).preservesFiniteColimits_push
  have := (hu.affine_to (j ≫ f)).preservesFiniteColimits_push
  have : PreservesFiniteColimits (push j ⋙ push f) :=
    preservesFiniteColimits_of_natIso (pushComp j f)
  obtain ⟨H, les, ⟨e⟩, van⟩ := LES.bar (pull j ⋙ push j) (pullPushAdj j).unit.app
    (fun g => (pullPushAdj j).unit.naturality g) (push f)
    ((pullPushAdj j).unit_mono_of_L_faithful)
    (fun s => (s.map (pull j)).map (push j))
    (fun s => (s.map (pull j)).map (push j ⋙ push f))
  refine ⟨fun i => H (i+1), of_atlas f hj ?_ ?_⟩
  · apply les.of_iso
    rintro (_|i)
    · exact e.symm
    · exact Iso.refl _
  · intro M
    exact van _ _ ((pullPushAdj j).right_triangle_components M)

lemma les (f : X ⟶ Y) : LES (rpush f) :=
  (exists_higher f).isHigher.les

lemma vanish (f : X ⟶ Y) (j : Z ⟶ X) (ha : Affine j) (hb : Affine (j ≫ f))
    (M : QC Z) : LES.Acyclic (rpush f) ((push j).obj M) :=
  (exists_higher f).isHigher.vanish j ha hb M

lemma affine (f : X ⟶ Y) (hf : Affine f) (M : QC X) : M.AcyclicOver f :=
  LES.acyclic_of_iso ((pushId X).app M).symm
    (vanish f (𝟙 X) (.of_isIso _) (by rwa [Category.id_comp]) M)

lemma efface (f : X ⟶ Y) (M : QC X) :
    ∃ (B : QC X) (i : M ⟶ B), Mono i ∧ LES.Acyclic (rpush f) B := by
  obtain ⟨U, j, hu, -, hj⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hj.pull_faithful
  exact ⟨_, _, (pullPushAdj j).unit_mono_of_L_faithful M,
    vanish f j (hu.affine_to _) (hu.affine_to _) _⟩

lemma effaceable (f : X ⟶ Y) : LES.Effaceable (rpush f) :=
  LES.effaceable_of_acyclic _ (efface f)

variable {C : Type*} [Category* C] [Abelian C]

/-- Vanishing on pushes of arbitrary modules from affine sources. -/
@[expose] def Vanish (H : ℕ → QC X ⥤ C) : Prop :=
  ∀ ⦃Z : Space k⦄ [QcSepScheme Z] (j : Z ⟶ X),
    IsAffine Z → ∀ M : QC Z, LES.Acyclic H ((push j).obj M)

lemma vanish_affine (f : X ⟶ Y) : Vanish (rpush f) :=
  fun _ _ j h => vanish f j (h.affine_to _) (h.affine_to _)

variable {H K : ℕ → QC X ⥤ C}

omit [QcSepScheme X] in
lemma Vanish.post {D : Type*} [Category* D] [Abelian D]
    (h : Vanish H) (F : C ⥤ D) [F.Additive] :
    Vanish (fun i => H i ⋙ F) :=
  fun _ _ j a M i => F.map_isZero (h j a M i)

omit [Abelian C] in
lemma Vanish.push (h : Vanish H) (f : Y ⟶ X) :
    Vanish (fun i => push f ⋙ H i) :=
  fun _ _ j a M =>
    LES.acyclic_of_iso (H := H) ((pushComp j f).app M).symm (h _ a M)

theorem compare (h : LES H) (k : LES K) (v : Vanish H) (w : Vanish K)
    (e : H 0 ≅ K 0) (i : ℕ) : Nonempty (H i ≅ K i) := by
  obtain ⟨U, j, hu, -, hj⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hj.pull_faithful
  exact h.compare k (pull j ⋙ push j) _
    (fun g => (pullPushAdj j).unit.naturality g)
    ((pullPushAdj j).unit_mono_of_L_faithful)
    (fun _ => v j hu _) (fun _ => w j hu _) e i

theorem leray {f : X ⟶ Y} {M : QC X} (h : M.AcyclicOver f) (g : Y ⟶ Z) (i : ℕ) :
    Nonempty ((rpush (f ≫ g) i).obj M ≅ (rpush g i).obj ((push f).obj M)) := by
  obtain ⟨U, j, hu, -, hj⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hj.pull_faithful
  exact (les (f ≫ g)).leray (les g) (les f) (pull j ⋙ push j) _
    (fun k => (pullPushAdj j).unit.naturality k)
    ((pullPushAdj j).unit_mono_of_L_faithful)
    (fun _ => vanish_affine f j hu _)
    (fun _ => vanish_affine (f ≫ g) j hu _)
    (fun _ => (vanish_affine g).push f j hu _)
    (pushComp f g) h i

end Higher
end OAI.NumberTheory.Langlands.AG
