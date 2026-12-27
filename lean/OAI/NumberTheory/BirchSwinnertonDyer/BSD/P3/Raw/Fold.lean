module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# From short systems to formal faces

Convenience API to globally keep track of
* the push F from actual sections to pro;
* a face limit of such a pushed system;
* node changes.

`Fold` is such a face limit together with subdivision. We use Stars on
palette/horizon invariance to build across-node arrows. One may also take F
identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Stars

variable {n m k : Node} {live : Set ℝ}
  {C D : Type*} [Category* C] [Category* D]

lemma Node.stage (n : Node) (live : Set ℝ) :
    Stage (n.base live) (Real.log 2) (n.Ok live) := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  cases n with
  | laur => exact .inl rfl
  | glob => exact .inr ⟨_, le_reach fun p _ => log_two_le p, rfl⟩
  | disc p => exact .inr ⟨_, log_two_le p, rfl⟩

lemma Node.domain (n : Node) (live : Set ℝ) :
    Domain (n.base live) (n.Ok live) :=
  (n.stage live).domain

lemma Node.valid_mono (h : n ≤ m) :
    (n.base live).Valid ≤ (m.base live).Valid :=
  fun _ e => ⟨e.1, fun i => Node.Hue.mono (e.2 i) h⟩

/-- A formal face limit, with subdivision hypothesis. -/
structure Fold (F : C ⥤ D) (X : n.Site live ⥤ C) where
  subdiv : Subdivision (X ⋙ F)
  limit : FaceLimit (X ⋙ F)

namespace Fold

variable {F : C ⥤ D} {X : n.Site live ⥤ C} {Y : m.Site live ⥤ C}
variable (A : Fold F X) (B : Fold F Y)

/-- Formal faces. -/
abbrev faces := A.limit.diagram

abbrev proj {s} (a) (h : s ⊆ a.val.face) :
    A.faces.obj s ⟶ F.obj (X.obj a) :=
  A.limit.proj a h

lemma hom_ext {s} {T : D} {f g : T ⟶ A.faces.obj s}
    (h : ∀ a (e : a.val.face = s), f ≫ A.proj a e.ge = g ≫ A.proj a e.ge) : f = g :=
  A.limit.hom_ext h

@[reassoc] lemma res_proj {s t} (hst : s ⊆ t) (a) (h : t ⊆ a.val.face) :
    A.faces.map (homOfLE hst) ≫ A.proj a h = A.proj a (hst.trans h) :=
  A.limit.map_proj ..

@[reassoc] lemma proj_res {s} {a b} (u : a ⟶ b) (h : s ⊆ a.val.face) :
    A.proj a h ≫ F.map (X.map u) = A.proj b (h.trans (leOfHom u).1) :=
  A.limit.proj_map ..

variable [HasZeroMorphisms D]

lemma nonempty [HasLimitsOfSize.{0,0} D] (h : Subdivision (X ⋙ F)) :
    Nonempty (Fold F X) :=
  ⟨⟨h, FaceLimit.chosen (n.domain _) h⟩⟩

def choose [HasLimitsOfSize.{0,0} D] (h : Subdivision (X ⋙ F)) : Fold F X :=
  Classical.choice (nonempty h)

/-- Internal: the universal property even on narrower domains. -/
lemma complete_narrow (h : n ≤ m) :
    (B.limit.toFaceCone.reduce (Node.ok_mono h)).Complete :=
  (FaceCone.complete_reduce_iff _ (n.domain _) (m.domain _) _ B.subdiv rfl).mpr
    B.limit.complete

/-- Restrict the stars; exactly the same formal faces and projections. -/
abbrev narrowTo (h : n ≤ m) : Fold F ((narrow h).obj Y) where
  subdiv := {
    empty := fun a => B.subdiv.empty (upSite h a)
    pullback := fun c e => B.subdiv.pullback c
      ⟨e.parent.mono h, e.left.mono h, e.right.mono h, e.meet.mono h⟩
  }
  limit := { (B.complete_narrow h).toFaceLimit with
    diagram := B.faces
    proj := fun a => B.proj (upSite h a)
  }

lemma hom_ext_narrow (h : n ≤ m) {s} {T : D} {f g : T ⟶ B.faces.obj s}
    (e : ∀ a : n.Site live, ∀ h' : a.val.face = s,
      f ≫ B.proj (upSite h a) h'.ge = g ≫ B.proj (upSite h a) h'.ge) : f = g :=
  (B.narrowTo h).hom_ext e

/-- Formal face map, across a node increase. -/
def map (h : n ≤ m) (f : X ⟶ (narrow h).obj Y) : A.faces ⟶ B.faces :=
  A.limit.map (B.narrowTo h).limit (Functor.whiskerRight f F)

@[reassoc]
lemma map_proj (h : n ≤ m) (f : X ⟶ (narrow h).obj Y)
    (s a) (e : s ⊆ a.val.face) :
    (A.map B h f).app s ≫ B.proj (upSite h a) e =
      A.proj a e ≫ F.map (f.app a) :=
  A.limit.map_app_proj (B.narrowTo h).limit _ _ _ _

@[simp] lemma map_id : A.map A le_rfl (𝟙 X) = 𝟙 A.faces := by
  ext s
  refine A.hom_ext_narrow le_rfl ?_
  intro a e
  rw [map_proj, NatTrans.id_app, NatTrans.id_app, F.map_id,
    Category.comp_id, Category.id_comp]

lemma map_comp {Z : k.Site live ⥤ C} (E : Fold F Z)
    (h : n ≤ m) (h' : m ≤ k)
    (f : X ⟶ (narrow h).obj Y) (g : Y ⟶ (narrow h').obj Z) :
    A.map E (h.trans h') (f ≫ (narrow h).map g) = A.map B h f ≫ B.map E h' g := by
  ext s
  refine E.hom_ext_narrow (h.trans h') fun a e => ?_
  rw [map_proj, NatTrans.comp_app, F.map_comp, NatTrans.comp_app, Category.assoc]
  rw [B.map_proj E h' g s (upSite h a), A.map_proj_assoc]

lemma map_narrowTo (i : k ≤ n) (h : n ≤ m)
    (f : X ⟶ (narrow h).obj Y) :
    (A.narrowTo i).map (B.narrowTo (i.trans h)) le_rfl ((narrow i).map f)
      = A.map B h f := by
  ext s
  refine (B.narrowTo (i.trans h)).hom_ext_narrow le_rfl fun a e => ?_
  rw [map_proj]
  exact (A.map_proj _ _ _ _ (upSite i a) e.ge).symm

lemma map_isIso (h : n ≤ m) (f : X ⟶ (narrow h).obj Y)
    (s : Finset ℝ) (hf : ∀ a : n.Site live, a.val.face = s → IsIso (f.app a)) :
    IsIso ((A.map B h f).app s) :=
  A.limit.map_isIso_face _ _ _ fun a e =>
    letI := hf a e; inferInstanceAs <| IsIso (F.map (f.app a))

lemma map_mono (h : n ≤ m) (f : X ⟶ (narrow h).obj Y)
    (s : Finset ℝ) (hf : ∀ a : n.Site live, a.val.face = s → Mono (F.map (f.app a))) :
    Mono ((A.map B h f).app s) :=
  ⟨fun _ _ e => A.hom_ext fun a ha => by
    have := hf a ha
    rw [← cancel_mono (F.map (f.app a)), Category.assoc, Category.assoc,
      ← A.map_proj B h f, ← Category.assoc, e, Category.assoc]⟩

end Fold

section Additive

variable [Preadditive C] [Preadditive D]

namespace Fold

variable {F : C ⥤ D} [F.Additive]
  {X : n.Site live ⥤ C} {Y : m.Site live ⥤ C}
  (A : Fold F X) (B : Fold F Y)

lemma map_zero (h : n ≤ m) : A.map B h 0 = 0 := by
  ext s
  refine B.hom_ext_narrow h fun a e => ?_
  rw [map_proj]
  simp

lemma map_add (h : n ≤ m) (f g : X ⟶ (narrow h).obj Y) :
    A.map B h (f + g) = A.map B h f + A.map B h g := by
  ext s
  refine B.hom_ext_narrow h fun a e => ?_
  rw [map_proj]
  simp [map_proj]

end Fold
end Additive

namespace Fold

section
variable {F : C ⥤ D} {T : Type*} [Category* T]
  (X : T ⥤ n.Site live ⥤ C)
  (A : ∀ t, Fold F (X.obj t))

abbrev functor [HasZeroMorphisms D] : T ⥤ Finset ℝ ⥤ D where
  obj t := (A t).faces
  map f := (A _).map (A _) le_rfl (X.map f)
  map_id t := by rw [X.map_id, map_id]
  map_comp f g := by
    rw [X.map_comp]
    exact (A _).map_comp (A _) (A _) le_rfl le_rfl (X.map f) (X.map g)

lemma functor_additive [Preadditive T] [Preadditive C] [Preadditive D] [F.Additive]
    [X.Additive] :
    (functor X A).Additive where
  map_add {s t} f g := by
    change (A s).map (A t) le_rfl (X.map (f + g)) = _
    rw [X.map_add, map_add]
end
end Fold

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
