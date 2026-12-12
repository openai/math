import OAI.CategoryTheory.DG.DGCat.CofibrantBaseChange
import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.CategoryTheory.DG.TotalKernel.Gluing

/-!
Forgetting an ambient parameter preserves the module data of a representation diagram and permits
transfer along a resolution of the base.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category MonoidalCategory TotalRepOver

variable {J : Type*} [Category* J] [HasProjections J]
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    {Q : D ⥤ DG.DGCat} [Q.Braided]

section
variable {E : Type*} [Category* E] [MonoidalCategory E] [SymmetricCategory E]
    (F : D ⥤ E) [F.Braided]

def SplitDiagram.Hom.postMap {A B : SplitDiagram J D} (f : A ⟶ B) :
    A.directPost F ⟶ B.directPost F where
  app i := F.map (f.app i)
  natural := ((SplitDiagram.post J F).map f).natural
  unit := ((SplitDiagram.post J F).map f).unit
  split := ((SplitDiagram.post J F).map f).split

end
namespace RepDiagram

omit [MonoidalCategory D] [SymmetricCategory D] [Q.Braided] in
private lemma homOver_iso {X Y : TotalRepOver Q} {e : X.base ≅ Y.base}
    (a : IsoOver X Y e) : IsIso a.hom :=
  ((TotalRepOver.isIso_iff a.toIso.hom).mp (Iso.isIso_hom _)).2

private def toIsoOver {X Y : TotalRepOver Q} {e : X.base ≅ Y.base}
    (a : HomOver X Y e.hom) (ha : IsIso a) : IsoOver X Y e :=
  IsoOver.ofHom _ _
    ((TotalRepOver.isIso_iff _).mpr ⟨Iso.isIso_hom _, ha⟩)

variable {A B : SplitDiagram J D}

private def reduceStructureMaps (X : DG.RepDiagram Q A) :
    StructureMaps (Q := 𝟭 DG.DGCat) (A.directPost Q).splitData X.rep where
  map hf := X.structureMaps.map hf
  unit he := toIsoOver (X.structureMaps.unit he).hom (homOver_iso _)
  split c := X.structureMaps.split c

local notation "red" => TotalRepOver.total Q

private lemma reduceStructureMaps_eq (X : DG.RepDiagram Q A) :
    (reduceStructureMaps X).total = (X.total.postObj red).splitData :=
  SplitData.ext (by intros; rfl) (by intros; rfl) (by intros; rfl)

def reduce (X : DG.RepDiagram Q A) : DG.RepDiagram (𝟭 DG.DGCat) (A.directPost Q) where
  rep := X.rep
  structureMaps := reduceStructureMaps X
  laws := by rw [reduceStructureMaps_eq]; exact SplitDiagram.laws _

def Hom.reduce {X : DG.RepDiagram Q A} {Y : DG.RepDiagram Q B} {f : A ⟶ B} (g : X.Hom Y f) :
    X.reduce.Hom Y.reduce (f.postMap Q) where
  app := g.app
  coherent := by
    change (reduceStructureMaps X).total.Coherent (reduceStructureMaps Y).total _
    rw [reduceStructureMaps_eq, reduceStructureMaps_eq]
    exact ((SplitDiagram.post J red).map g.total).coherent

private def expandStructureMaps (P : DG.RepDiagram (𝟭 DG.DGCat) (A.directPost Q)) :
    StructureMaps (Q := Q) A.splitData P.rep where
  map hf := P.structureMaps.map hf
  unit he := toIsoOver (P.structureMaps.unit he).hom (homOver_iso _)
  split c := P.structureMaps.split c

private lemma project_expand (P : DG.RepDiagram (𝟭 DG.DGCat) (A.directPost Q)) :
    ((expandStructureMaps P).total.project red) = P.structureMaps.total :=
  SplitData.ext (by intros; rfl) (by intros; rfl) (by intros; rfl)

lemma total_injective : Function.Injective (RepDiagram.total (Q := Q) (B := A)) := by
  intro X Y e
  apply eq_of_heq
  change HEq (pack X.total) (pack Y.total)
  rw [e]

private lemma complete_eq {r : J → D} {s t : SplitData r} (e : s = t)
    (L : s.Laws) (L' : t.Laws) :
    s.complete L = t.complete L' := by
  subst t
  rfl

theorem exists_reduce (P : DG.RepDiagram (𝟭 DG.DGCat) (A.directPost Q)) :
    ∃ X : DG.RepDiagram Q A, X.reduce = P := by
  have l := SplitData.along_of_project
    (show ((expandStructureMaps P).total.project red).Laws by rw [project_expand]; exact P.laws)
  have L : (expandStructureMaps P).total.Laws := {
    map_id i := hom_ext_of_total (A.map_id i) (l.map_id i)
    map_comp hf hg := hom_ext_of_total (A.map_comp hf hg) (l.map_comp hf hg)
    unit_natural hf hx hy := hom_ext_of_total (A.unit_natural hf hx hy) (l.unit_natural hf hx hy)
    natural cx cy hf hl hr el er := hom_ext_of_total (A.natural cx cy hf hl hr el er) (l.natural cx cy hf hl hr el er)
    flip c := hom_ext_of_total (A.flip c) (l.flip c)
    cons c eq he := hom_ext_of_total (A.cons c eq he) (l.cons c eq he)
    coassoc d e f g p q r := hom_ext_of_total (A.coassoc d e f g p q r) (l.coassoc d e f g p q r) }
  let X : DG.RepDiagram Q A := ⟨_, _, L⟩
  refine ⟨X, total_injective (complete_eq ?_ X.reduce.laws P.laws)⟩
  exact SplitData.ext (by intros; rfl) (by intros; rfl) (by intros; rfl)

end RepDiagram

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category MonoidalCategory TotalRepOver

open Limits
namespace TotalRepOver
open DGModule
variable {D : Type*} [Category* D] {Q : D ⥤ DG.DGCat} [HasInitial (TotalRepOver Q)]

lemma verticalTrivialFibration_llp_initial (X : TotalRepOver Q) :
    (verticalTrivialFibration Q).llp (initial.to X) ↔ X.rep.ProjectivelyCofibrant := by
  constructor
  · intro h M N p hp f
    let s : CommSq (initial.to _) (initial.to X)
        ((TotalRepOver.fiber Q X.base).map p) ((TotalRepOver.fiber Q X.base).map f) :=
      ⟨initial.hom_ext ..⟩
    have := h _ (verticalTrivialFibration_fiber p ((trivialFib_iff _).mpr hp))
    have e := congrArg Hom.base s.fac_right
    change s.lift.base ≫ 𝟙 _ = 𝟙 _ at e
    rw [comp_id] at e
    obtain ⟨g, eg⟩ := fiber_exists s.lift e
    exact ⟨g, fiber_injective (by dsimp only; rw [map_comp, eg, s.fac_right])⟩
  · rintro h A B p ⟨b, hp⟩
    rw [← pull_factor p]
    have := (cartesian_pullArrow (Q := Q) p.base B.rep).isIso b
    have : HasLiftingProperty (initial.to X) ((TotalRepOver.fiber Q A.base).map p.hom) := by
      constructor
      rintro _ ⟨k, v⟩ _
      let q := (pull (Q.map k)).map p.hom
      obtain ⟨g, e⟩ := h q ((trivialFib_iff _).mp fun a => hp ((Q.map k).obj a)) v
      refine ⟨⟨⟨⟨k, g⟩, initial.hom_ext .., hom_ext_of_total (comp_id _) ?_⟩⟩⟩
      rw [map_comp, total_fiber_map]
      exact TotalRepOver.Hom.ext rfl (heq_of_eq e)
    infer_instance

end TotalRepOver

namespace TotalKernel

lemma free_iff (X : TotalKernel) : Cofibrant X ↔ X.rep.ProjectivelyCofibrant :=
  verticalTrivialFibration_llp_initial X

instance : CofibrantUnit TotalKernel where
  cofibrant := (free_iff _).mpr (DGModule.projCof_restrict
    ((cof DG.DGCat).of_isIso (OplaxMonoidal.η (tensor DG.DGCat)))
    (DGModule.projCof_corep (A := 𝟙_ DG.DGCat) ()))

end TotalKernel

namespace RepDiagram
open BraidedCategory
variable {J : Type} [SmallCategory J] [HasProjections J] {A B : SplitDiagram J DG.DGCat}

private def rightUnit (A : SplitDiagram J DG.DGCat) :
    (A.zip (DGLocalization.unitDiagram J)).directPost (tensor DG.DGCat) ⟶ A where
  app i := (ρ_ (A.obj i)).hom
  natural hf := by
    change (A.map hf ⊗ₘ 𝟙 _) ≫ _ = _
    erw [tensorHom_id, rightUnitor_naturality]
  unit he := by
    change _ = ((A.unit he).hom ⊗ₘ 𝟙 _) ≫ (λ_ _).hom
    have h : (λ_ (𝟙_ DG.DGCat)).hom = (ρ_ _).hom := by monoidal
    erw [tensorHom_id, h, rightUnitor_naturality]
  split c := by
    change _ =
      ((A.split c ⊗ₘ (DGLocalization.unitDiagram J).split c) ≫ tensorδ _ _ _ _) ≫ _
    erw [rightUnitor_monoidal, assoc, tensorδ_tensorμ_assoc,
      tensorHom_comp_whiskerLeft_assoc,
      show (DGLocalization.unitDiagram J).split c ≫ (λ_ _).hom = 𝟙 _ from DGCat.unit_ext rfl,
      tensorHom_id, rightUnitor_naturality]

theorem exists_transfer (X : DG.RepDiagram (𝟭 DG.DGCat) A)
    (hp : ∀ i, (X.rep i).ProjectivelyCofibrant)
    (f : A ⟶ B) (dk : ∀ i, DGCat.DKEquivalence (f.app i)) :
    ∃ Y : DG.RepDiagram (𝟭 DG.DGCat) B, ∃ g : X.Hom Y f, ∀ i, WeakEq (g.app i) :=
  ⟨_, X.liftCo f (fun i => (DGModule.push (f.app i)).obj (X.rep i))
    (fun i => (DGModule.pushPullAdj (f.app i)).unit.app (X.rep i))
    (fun i => cocartesian_pushArrow (f.app i) _), fun i => DGModule.ProjectivelyCofibrant.weakEq_unit _ (dk i).1 (hp i)⟩

def Resolvable (A : SplitDiagram J DG.DGCat) :=
  ∀ P : DG.RepDiagram (𝟭 DG.DGCat) A, ∃ R : DG.RepDiagram (𝟭 DG.DGCat) A,
    (∀ i, (R.rep i).ProjectivelyCofibrant) ∧
    ∃ f : R ⟶ P, ∀ i, WeakEq (f.app i)

lemma Resolvable.transport (h : Resolvable A) (e : A ≅ B) : Resolvable B := by
  intro P
  obtain ⟨R, p, f, w⟩ := h (pull e.hom P)
  let a := pullMap e.hom P
  let b := pullMap e.inv R
  refine ⟨pull e.inv R, ?_, ((b.comp f).comp a).cast ?_, fun i => ?_⟩
  · intro i
    have : IsIso (e.inv.app i) :=
      ⟨e.hom.app i, congrArg (fun k => k.app i) e.inv_hom_id,
        congrArg (fun k => k.app i) e.hom_inv_id⟩
    intro _ _ q
    exact DGModule.projCof_restrict ((cof DG.DGCat).of_isIso (e.inv.app i)) (p i) q
  · simp
  · change FiberQuasi ((Hom.cast _ _).total.app i)
    rw [Hom.cast_total, Hom.comp_total, Hom.comp_total]
    have w' : FiberQuasi (f.total.app i) := w i
    exact ((FiberQuasi.ofCartesian (pull_cart _ _ _)).comp w').comp
      (FiberQuasi.ofCartesian (pull_cart _ _ _))

private lemma resolvable_tensor (A B : SplitDiagram J DG.DGCat) :
    Resolvable ((A.zip B).directPost (tensor DG.DGCat)) := by
  intro P
  obtain ⟨X, rfl⟩ := P.exists_reduce
  obtain ⟨Y, b, n, w⟩ := TotalKernel.replacement X
  refine ⟨Y.reduce, fun i => (TotalKernel.free_iff _).mp (n.cofibrant_obj i),
    b.reduce.cast ?_, fun i => ?_⟩
  · exact SplitDiagram.Hom.ext (funext fun i => (tensor DG.DGCat).map_id ((A.zip B).obj i))
  · change FiberQuasi ((Hom.cast _ _).total.app i)
    rw [Hom.cast_total]
    exact w i

theorem resolves (P : DG.RepDiagram (𝟭 DG.DGCat) A) :
    ∃ R : DG.RepDiagram (𝟭 DG.DGCat) A, (∀ i, (R.rep i).ProjectivelyCofibrant) ∧
      ∃ f : R ⟶ P, ∀ i, WeakEq (f.app i) := by
  have : IsIso (rightUnit A) := SplitDiagram.iso_of_pointwise (fun i => (ρ_ (A.obj i)).isIso_hom)
  exact (resolvable_tensor _ _).transport (asIso (rightUnit A)) P

end RepDiagram

end

end OAI.CategoryTheory.DG
