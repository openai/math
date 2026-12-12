import OAI.CategoryTheory.DG.PrismExtension
import OAI.Geometry.ExoticSphere.Holonomy.AtlasContexts

/-!
Extension from the disk is compatible with restriction of atlases and can be tested on singleton
surface contexts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] {A : Atlas}

open OAI.CategoryTheory.DG.PrismAction

/-! Restriction properties of `ExtendedFromDisk`. -/

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

lemma morning_first
    {m : PrismAction J} {u : I ⥤ J} {X : I ⥤ C} {Y : J ⥤ C}
    {f : DerivedHom X (u ⋙ Y)} (hf : m.ReflectedLan u f) (i : IsIso f) :
    m.ReflectedLan u (Y := Y) (𝟙 _) := by
  rw [← IsIso.inv_hom_id f]
  exact hf.pre _

namespace ExtendedFromDisk
variable {X Y : ActiveCat (AtlasContexts A.withDisk) ⥤ C}

lemma wireTransport (h : ExtendedFromDisk A X) (f : DerivedHom X Y) [IsIso f] :
    ExtendedFromDisk A Y :=
  morning_first (ReflectedLan.post h f) (by infer_instance)

lemma iso_iff (f : DerivedHom X Y) [IsIso f] :
    ExtendedFromDisk A X ↔ ExtendedFromDisk A Y :=
  ⟨fun h => h.wireTransport f, fun h => h.wireTransport (inv f)⟩

universe z w
lemma send {D : Type z} [Category.{w} D] [Relative D]
    {F : C ⥤ D} {d : Homotopical F} [ExtendsLeft C] [ExtendsLeft D] [PointwiseConservative D]
    (h : ExtendedFromDisk A X) (k : d.KeepsColimits) :
    ExtendedFromDisk A (X ⋙ F) := by
  have := ReflectedLan.whisker h k
  rw [HoAction.id] at this
  exact this

end ExtendedFromDisk

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C]

lemma morning_iso {m : PrismAction I} {n : PrismAction J} {u : I ⥤ J}
    (c : m.Commutes n u) (ff : u.FullyFaithful)
    {X : I ⥤ C} {Y : J ⥤ C} {f : DerivedHom X (u ⋙ Y)}
    (hf : n.ReflectedLan u f) (x : m.IsLocal X) : IsIso f := by
  obtain ⟨_, g, b, hg, hb, rfl⟩ := hf
  have := ff.full
  have := ff.faithful
  have := hg.iso_ff
  exact ((hb.res c).pre g).isIso x

variable [Saturated C]

namespace ExtendedFromDisk
variable {X Y : ActiveCat (AtlasContexts A.withDisk) ⥤ C}

lemma prism_local (h : ExtendedFromDisk A X) : (contextEnvironment A.withDisk).IsLocal X :=
  ReflectedLan.isLocal h (real_contextEnvironment _)

end ExtendedFromDisk

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] {A : Atlas}

variable [MonoidalCategory C] [SymmetricCategory C]
open OAI.CategoryTheory.DG.PrismAction OAI.CategoryTheory.DG.SplitDiagram

lemma segal_dm [RelativeTensor C] [Saturated C]
    {J : Type} [SmallCategory J] [HasProjections J] {X Y : SplitDiagram J C}
    (f : DerivedHom X Y) [IsIso f] :
    X.Segal ↔ Y.Segal :=
  ⟨fun h _ _ _ _ _ c =>
    (Saturated.weakEq_iff _).mpr ((split_isIso_iff c f).mp (h c).isIso),
   fun h _ _ _ _ _ c =>
    (Saturated.weakEq_iff _).mpr ((split_isIso_iff c f).mpr (h c).isIso)⟩

namespace AtlasContexts

section
variable {P : Topology.Prism} {n : ℕ} (l : Fin (n+1) → A.Label) {g : Bool}

abbrev first : list (g:=g) P l ⟶ one P (l 0) :=
  restrictSlots _ (fun _ => 0) (fun _ _ _ => Subsingleton.elim ..)

abbrev rest : list (g := g) P l ⟶ list P (l ∘ Fin.succ) :=
  restrictSlots (list (g := g) P l) (n := n) Fin.succ (Fin.succ_injective n)

lemma front : Cuts (first (P:=P) (g:=g) l) (rest l) where
  fst := projects_pick (list P l) _ (fun i j h => (h.ne (Subsingleton.elim ..)).elim)
  snd := projects_pick (list P l) Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  compl := by
    rw [first,rest,live_pick,live_pick]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · constructor
      · rintro ⟨j, h⟩; exact (Fin.succ_ne_zero j h).elim
      · exact fun h => (h ⟨0, rfl⟩).elim
    · exact iff_of_true ⟨j, rfl⟩ (fun ⟨_, h⟩ => Fin.succ_ne_zero j h.symm)

end

theorem test_spheres [RelativeTensor C] {X Y : SplitDiagram (AtlasContexts A) C} (f : X ⟶ Y)
    (x : (contextEnvironment A).IsLocal X.activeCat) (y : (contextEnvironment A).IsLocal
        Y.activeCat)
    (sx : X.Segal) (sy : Y.Segal)
    (h : ∀ i, WeakEq (f.app (singleContext A i))) : WeakEq f := by
  have part (P : Topology.Prism) (i) : WeakEq (f.app (one P i)) := by
    let a := one (g := false) P i
    let r := Topology.Prism.const Topology.Prism.unit (Topology.Prism.point P)
    apply (WeakEq.left (g := Y.map (active_step a r))
      ((here_iff _).mp y r.op a.fiber)).mp
    rw [← f.natural]
    exact WeakEq.comp ((here_iff _).mp x r.op a.fiber) (h i)
  have allP (P : Topology.Prism) (n) (l : Fin n → A.Label) : WeakEq (f.app (list P l)) := by
    induction n with
    | zero =>
      have e : IsEmpty (Slot (list (g := false) P l)) := inferInstanceAs (IsEmpty (Fin 0))
      apply (WeakEq.left (WeakEq.iso (Y.unit e).hom)).mp
      rw [f.unit]; exact WeakEq.iso _
    | succ n ih =>
      apply (WeakEq.left (sy (front (P := P) l))).mp
      rw [f.split]
      exact (sx _).comp ((part _ _).tensor (ih _))
  exact fun a => allP a.prism _ a.label

end AtlasContexts

structure SegalExtension (C : Type u) [Category.{v} C] [Relative C] [MonoidalCategory C]
    [SymmetricCategory C] (A : Atlas) (k : A.Key)
    extends PrismExtension C (includeDisk A k) (contextEnvironment A.withDisk) where
  segal (X) (x : (contextEnvironment diskAtlas).IsLocal X.activeCat) : X.Segal → (E.obj X).Segal

class AdmitsExtension (C : Type u) [Category.{v} C] [Relative C]
    [MonoidalCategory C] [SymmetricCategory C] : Prop where
  ok : ∀ (A : Atlas) (k : A.Key), Nonempty (SegalExtension C A k)

def segalExtension (C : Type u) [Category.{v} C] [Relative C] [MonoidalCategory C]
    [SymmetricCategory C] [AdmitsExtension C] (A : Atlas) (k : A.Key) : SegalExtension C A k :=
  Classical.choice (AdmitsExtension.ok A k)

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C]

namespace SegalExtension

variable {k : A.Key} (e : SegalExtension C A k)
    {X : SplitDiagram (AtlasContexts diskAtlas) C} {Y : SplitDiagram (AtlasContexts A.withDisk) C}

lemma we_mapLabel (x : (contextEnvironment diskAtlas).IsLocal X.activeCat) :
    WeakEq (e.unitLeg.app X) := by
  apply PreservesCuts.weakEq_iff_underlyingMap _ |>.mpr
  apply morning_iso (includeDisk_commutes A k) (includeDisk_envFF ..) (e.reflectedLan X)
  have := (e.weakEq_replacementMap X).isIso
  exact ((contextEnvironment diskAtlas).isLocal_iso_iff (derivedForget
        (ho (e.replacementMap.app X)))).mpr x

lemma arrow_iso (x : (contextEnvironment diskAtlas).IsLocal X.activeCat) : IsIso (e.arrow X) := by
  have := (e.we_mapLabel x).isIso
  unfold PrismExtension.arrow
  infer_instance

lemma extendedFromDisk (x : (contextEnvironment diskAtlas).IsLocal X.activeCat) :
    ExtendedFromDisk A (e.E.obj X).activeCat := by
  rw [extendedFromDisk_iff k]
  apply morning_first (e.reflectedLan X)
  exact (PreservesCuts.weakEq_iff_underlyingMap _).mp (e.we_mapLabel x)

lemma we_onDisk (y : ExtendedFromDisk A Y.activeCat) : WeakEq (e.counitLeg.app Y) :=
  e.weakEq_counitLeg_of_id _ ((extendedFromDisk_iff k _).mp y)

lemma we_eta (y : (contextEnvironment A.withDisk).IsLocal Y.activeCat) : WeakEq (e.η.app Y) :=
  (e.weakEq_eta_iff _).mpr y

lemma we_disk_restriction (y : (contextEnvironment A.withDisk).IsLocal Y.activeCat) :
    WeakEq (((includeDisk A k).pull C).map (e.counitLeg.app Y)) := by
  have x := y.res (includeDisk_commutes A k)
  apply (WeakEq.right (e.we_mapLabel (X := (includeDisk A k).pullObj Y) x)).mp
  erw [e.compat Y]
  exact WeakEq.comp (e.weakEq_replacementMap _) ((includeDisk A k).homotopical_pull _ (e.we_eta y))

end SegalExtension

def DiskEquivalenceCriterion (A : Atlas) (P : ActiveCat (AtlasContexts A.withDisk) ⥤ C) : Prop :=
  ∀ (X Y : ActiveCat (AtlasContexts A.withDisk) ⥤ C) (f : X ⟶ Y) (a : P ⟶ Y),
    ExtendedFromDisk A X → WeakEq a → WeakEq (Functor.whiskerLeft (DiskInclusion A) f) →
      ∀ i, WeakEq (f.app ⟨AtlasContexts.singleContext A.withDisk i⟩)

theorem DiskEquivalenceCriterion.extendedFromDisk [RelativeTensor C] [AdmitsExtension C]
    (P : SplitDiagram (AtlasContexts A.withDisk) C) (h : DiskEquivalenceCriterion A P.activeCat)
    (p : (contextEnvironment A.withDisk).IsLocal P.activeCat) (s : P.Segal) :
      ExtendedFromDisk A P.activeCat := by
  let e := segalExtension C A A.base
  let t := includeDisk A A.base
  have x : (contextEnvironment diskAtlas).IsLocal (t.pullObj P).activeCat :=
    p.res (includeDisk_commutes A A.base)
  have : WeakEq (e.counitLeg.app P) := by
    apply AtlasContexts.test_spheres (X := e.E.obj (t.pullObj P)) (Y := e.R.obj P)
    · exact e.isLocal_E _
    · exact e.isLocal_R _
    · exact e.segal _ x (s.pull _)
    · have := (e.we_eta p).isIso
      exact (segal_dm (ho (e.η.app P))).mp s
    · exact h _ _ ((SplitDiagram.forget _ _).map (e.counitLeg.app P))
        ((SplitDiagram.forget _ _).map (e.η.app P)) (e.extendedFromDisk x)
        (fun z => e.we_eta p z.underlying)
        (fun z => e.we_disk_restriction p z.underlying)
  have := this.isIso
  have := (e.we_eta p).isIso
  apply (ExtendedFromDisk.iso_iff (derivedForget (ho (e.η.app P)))).mpr
  exact (e.extendedFromDisk x).wireTransport (derivedForget (ho (e.counitLeg.app P)))

end Holonomy

end

end OAI.Geometry.ExoticSphere
