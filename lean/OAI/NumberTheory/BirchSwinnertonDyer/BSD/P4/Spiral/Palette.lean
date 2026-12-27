module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFace

/-!
# Transfer formal faces to the recurrence test domain

Reduce to shortened monochromatic stars; rename and uncolor.
The essential invariance under changing the palette and the horizon
is provided by the stars extension theory.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open _root_.CategoryTheory CategoryTheory Limits P3.Stars P3.Raw

variable {C : Type*} [Category* C]
  {P : Rope.Config} {e : ℕ ↪o ℝ} {D : Set ℝ} {n : Node}
  {X : Subtype (n.Ok D) ⥤ C}

/-!
There is a small reindexing issue: the shape of an actual raw test
is "rename, then color", while the easiest geometry uses
"color, then rename". These are provably equal. We transfer the
universal property using this equality in `represents` below.
-/

def toPale (a : Rope.Test P) : Subtype (pale P) :=
  ⟨a.1.uniform,pale_uniform a.2⟩

def renamePale (r : Ready P e D n) : Renaming (pale P) (n.Ok D) :=
  ⟨e.toEmbedding,fun _ => r.rename⟩

lemma rename_toPale (r : Ready P e D n) (a : Rope.Test P) :
    (renamePale r).star (toPale a) = r.test a :=
  Subtype.ext (rename_uniform ..)

def uncolor (a : Subtype (pale P)) : Rope.Test P :=
  ⟨a.val.pullColor (fun _ => 1), by
    refine ⟨⟨Set.subset_univ _, fun i => ⟨a.val.wind i 1,rfl⟩⟩,?_⟩
    intro i hi
    obtain ⟨x,y,l,t⟩ := a.2.2 i hi
    exact ⟨x,y,l,fun _ => t 1⟩⟩

lemma pale_uncolor (a : Subtype (pale P)) : toPale (uncolor a) = a := by
  refine Subtype.ext (Aster.ext rfl rfl ?_)
  funext i g
  change a.val.wind i 1 = _
  obtain ⟨_,h⟩ := a.2.1.2 i
  rw [h]

lemma test_uncolor (r : Ready P e D n) (a : Subtype (pale P)) :
    r.test (uncolor a) = (renamePale r).star a := by
  rw [← rename_toPale, pale_uncolor]

lemma test_reflects (r : Ready P e D n) (a b : Rope.Test P) :
    r.test a ≤ r.test b → a ≤ b :=
  (shape_le_iff ..).mp

variable [HasZeroMorphisms C] (r : Ready P e D n) (F : FaceLimit X)


@[expose] public def sequenceCone :
    FaceCone (r.tests ⋙ X) (seqPull e F.diagram) where
  empty := by
    change IsZero (F.diagram.obj (Finset.map e.toEmbedding ∅))
    rw [Finset.map_empty]
    exact F.empty
  proj a h := F.proj (r.test a) (Finset.map_subset_map.mpr h)
  map_proj le a h := F.map_proj (Finset.map_subset_map.mpr le) (r.test a)
    (Finset.map_subset_map.mpr h)
  proj_map f h := F.proj_map (r.tests.map f) (Finset.map_subset_map.mpr h)

lemma rename_complete (sx : Subdivision X) :
    (F.toFaceCone.rename (renamePale r)).Complete := by
  refine F.complete.rename (b := n.base D) (b' := paleBase)
    (renamePale r) ?_ ?_ ?_ sx
  · apply Domain.short
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) P.large)
  · cases n with
    | glob S => exact Domain.short _ (Node.reach_pos _)
    | disc p => exact Domain.short _ ((Real.log_pos (by norm_num)).trans_le (Node.log_two_le p))
    | laur => exact Domain.long _
  · exact Set.Subset.antisymm (fun i _ => r.live i) (Set.subset_univ _)

section

variable (s : Finset ℕ) (q : Finset ℕ → Prop)
  (enough : ∀ t, q t → s ⊆ t)

/-- Here (face equal s), over (face containing s), or similar. -/
def sequenceSection (enough : ∀ t, q t → s ⊆ t) :
    Section (r.tests ⋙ X) (fun a => q a.val.face) (F.diagram.obj (s.map e.toEmbedding)) :=
  ((sequenceCone r F).over s).shrink fun _ => enough _

def renamedSection (enough : ∀ t, q t → s ⊆ t) :
    Section ((renamePale r).stars ⋙ X) (fun a => q a.val.face)
      (F.diagram.obj (s.map e.toEmbedding)) :=
  ((F.toFaceCone.rename (renamePale r)).over s).shrink fun _ => enough _

variable {U : C}
variable (z : Section (r.tests ⋙ X) (fun a => q a.val.face) U)

def rawProjection (a : Rope.Test P) (ha : q a.val.face) :
    U ⟶ X.obj (r.test a) := z.proj _ ha

omit [HasZeroMorphisms C] in
@[reassoc]
lemma rawProjection_map {a b : Rope.Test P} (f : r.test a ⟶ r.test b)
    (ha : q a.val.face) (hb : q b.val.face) :
    rawProjection r q z a ha ≫ X.map f = rawProjection r q z b hb :=
  z.w (homOfLE (test_reflects r a b f.le)) ha hb

def liftSectionProjection (a : Subtype (pale P)) (ha : q a.val.face) :
    U ⟶ X.obj ((renamePale r).star a) :=
  rawProjection r q z (uncolor a) ha ≫ X.map (homOfLE (test_uncolor ..).le)

def liftSection :
    Section ((renamePale r).stars ⋙ X) (fun a => q a.val.face) U where
  proj := liftSectionProjection r q z
  w {a b} f ha hb := by
    let g : (renamePale r).star a ⟶ (renamePale r).star b :=
      (renamePale r).stars.map f
    have h := le_trans (test_uncolor r a).le (le_trans g.le (test_uncolor r b).ge)
    change liftSectionProjection r q z a ha ≫ X.map g =
      liftSectionProjection r q z b hb
    rw [liftSectionProjection,liftSectionProjection,
      ← rawProjection_map r q z (homOfLE h) ha hb, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl

lemma represents (rep : (renamedSection r F s q enough).Represents) :
    (sequenceSection r F s q enough).Represents where
  hom_ext {U} {f g} h := by
    apply rep.hom_ext
    intro a ha
    change f ≫ F.proj ((renamePale r).star a) _ = g ≫ F.proj _ _
    have hz := h (uncolor a) ha
    have he : s.map e.toEmbedding ⊆ (r.test (uncolor a)).val.face :=
      Finset.map_subset_map.mpr (enough _ ha)
    change f ≫ F.proj _ he = g ≫ F.proj _ he at hz
    rw [← F.proj_map (homOfLE (test_uncolor r a).le) he, ← Category.assoc, hz, Category.assoc]
  liftExists z := by
    obtain ⟨f,h⟩ := rep.liftExists (liftSection r q z)
    refine ⟨f, fun a ha => ?_⟩
    have he : s.map e.toEmbedding ⊆ ((renamePale r).star (toPale a)).val.face :=
      Finset.map_subset_map.mpr (enough _ ha)
    have hz : f ≫ F.proj _ he = liftSectionProjection r q z (toPale a) ha :=
      h (toPale a) ha
    change f ≫ F.proj (r.test a) _ = rawProjection r q z a ha
    rw [← F.proj_map (homOfLE (rename_toPale r a).le) he, ← Category.assoc, hz,
      liftSectionProjection, Category.assoc, ← Functor.map_comp]
    exact rawProjection_map ..

end

public theorem sequence_complete (sx : Subdivision X) : (sequenceCone r F).Complete where
  here s := represents r F s (· = s) (fun _ h => h.ge) ((rename_complete r F sx).here s)
  over s hs := represents r F s (s ⊆ ·) (fun _ => id) ((rename_complete r F sx).over s hs)

@[expose] public def sequenceFaces (sx : Subdivision X) : FaceLimit (r.tests ⋙ X) :=
  (sequence_complete r F sx).toFaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
