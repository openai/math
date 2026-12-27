module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarLayout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Bundle
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The diagrams in a scalar system

A `ScalarCore` has the data on a layout of sections and increase
maps, without the external multiplication. It also includes
tameness licenses, making the same diagram available in VP.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}

/-- The diagram part of a scalar system. -/
structure ScalarCore (G : Layout A P S r) (L : Plot R) (M : Support A R)
    extends VPBundle G.toScope (Twist.live r) L M where
  rawMap : ∀ {D E} (hD : G.Good D) (hE : G.Good E), D ≤ E → (raw hD ⟶ raw hE)
  rawMap_id : ∀ {D} (hD : G.Good D), rawMap hD hD le_rfl = 𝟙 _
  rawMap_comp : ∀ {D E F} (hD : G.Good D) (hE : G.Good E) (hF : G.Good F)
    (h : D ≤ E) (k : E ≤ F),
    rawMap hD hE h ≫ rawMap hE hF k = rawMap hD hF (h.trans k)
  lift_map : ∀ {ι : Type} {b : Budget ι} {Ω D E}
    (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (h : D ≤ E),
    VP.LiftWith (toVPBundle.obj hD) (toVPBundle.obj hE)
      (fun i => rawMap (hD.good i) (hE.good i) (h i)) IsSplitMono

variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

/-- Trivial singleton budget. -/
def spotBudget : Budget Unit := ⟨0, 0⟩

omit [PartialOrder P] in
lemma Layout.spot {D} (hD : G.Good D) {s} (hs : D.live r ⊆ s) :
    G.Fits spotBudget (fun _ => s) (fun _ => D) :=
  ⟨G.const _ hD, fun _ => hs⟩

namespace ScalarCore

attribute [reassoc (attr := simp)] rawMap_comp
attribute [simp] rawMap_id

variable (W : ScalarCore G L M)
variable {D E F : ι → Twist A P S}

def map (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (h : D ≤ E) :
    W.obj hD ⟶ W.obj hE :=
  (W.lift_map hD hE h).hom

instance (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (h : D ≤ E) :
    IsSplitMono (W.map hD hE h) :=
  (W.lift_map hD hE h).prop

@[simp] lemma raw_map (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (h : D ≤ E) (i) :
    (W.map hD hE h).raw i = W.rawMap (hD.good i) (hE.good i) (h i) := rfl

@[simp] lemma map_id (hD : G.Fits b Ω D) : W.map hD hD le_rfl = 𝟙 _ := by
  apply VP.Hom.ext
  intro i
  rw [raw_map, VP.Hom.raw_id]
  exact W.rawMap_id _

@[reassoc (attr := simp)]
lemma map_comp (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (hF : G.Fits b Ω F)
    (h : D ≤ E) (k : E ≤ F) :
    W.map hD hE h ≫ W.map hE hF k = W.map hD hF (h.trans k) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp, raw_map, raw_map, raw_map]
  exact W.rawMap_comp ..

lemma rawMap_over {D E} (hD : G.Good D) (hE : G.Good E) (h : D ≤ E) {s}
    (d : D.live r ⊆ s) (e : E.live r ⊆ s) :
    (W.rawMap hD hE h).over (M s) :=
  (W.map (Layout.spot hD d) (Layout.spot hE e) (fun _ => h)).over ()

instance {D E} (hD : G.Good D) (hE : G.Good E) (h : D ≤ E) :
    IsSplitMono (W.rawMap hD hE h) := by
  let f := W.map (Layout.spot hD (Set.subset_univ _))
    (Layout.spot hE (Set.subset_univ _)) (fun _ => h)
  change IsSplitMono ((VP.eval ()).map f)
  infer_instance

@[instance_reducible]
def rawDiagram : G.Point ⥤ Raw R where
  obj D := W.raw D.property
  map {D E} f := W.rawMap D.property E.property (leOfHom f)
  map_id _ := W.rawMap_id _
  map_comp _ _ := (W.rawMap_comp ..).symm

@[instance_reducible]
def diagram (b : Budget ι) (Ω : ι → Set A) :
    G.Window b Ω ⥤ VP L b (fun i => M (Ω i)) where
  obj D := W.obj D.property
  map {D E} f := W.map D.property E.property (leOfHom f)
  map_id _ := W.map_id _
  map_comp _ _ := (W.map_comp ..).symm

instance {D E} (f : D ⟶ E) : IsSplitMono (W.rawDiagram.map f) := by
  change IsSplitMono (W.rawMap _ _ _)
  infer_instance

instance {D E} (f : D ⟶ E) : IsSplitMono ((W.diagram b Ω).map f) := by
  change IsSplitMono (W.map _ _ _)
  infer_instance

/-- Restrict to a sub-layout. -/
@[instance_reducible]
def restrict (h : H ≤ G) : ScalarCore H L M where
  toVPBundle := W.toVPBundle.restrict h
  rawMap hD hE := W.rawMap (h.good hD) (h.good hE)
  rawMap_id _ := W.rawMap_id _
  rawMap_comp _ _ _ := W.rawMap_comp _ _ _
  lift_map hD hE := W.lift_map (h.fits hD) (h.fits hE)

/-- An isomorphism of core systems. -/
structure Eqv (V : ScalarCore G L M) where
  rawApp : ∀ {D} (hD : G.Good D), W.raw hD ⟶ V.raw hD
  naturality : ∀ {D E} (hD : G.Good D) (hE : G.Good E) (h : D ≤ E),
    W.rawMap hD hE h ≫ rawApp hE = rawApp hD ≫ V.rawMap hD hE h
  lift_app : ∀ {ι : Type} {b : Budget ι} {Ω D} (hD : G.Fits b Ω D),
    VP.LiftWith (W.obj hD) (V.obj hD) (fun i => rawApp (hD.good i)) IsIso

namespace Eqv

attribute [reassoc] naturality

def refl : Eqv W W where
  rawApp _ := 𝟙 _
  naturality _ _ _ := by rw [Category.comp_id, Category.id_comp]
  lift_app _ := VP.Hom.liftWith (𝟙 _) inferInstance

variable {W} {V V' : ScalarCore G L M}

@[ext] lemma ext {e f : Eqv W V}
    (h : ∀ D (hD : G.Good D), e.rawApp hD = f.rawApp hD) : e = f := by
  cases e; cases f
  congr; funext D hD
  exact h D hD

variable (e : Eqv W V)

def app (hD : G.Fits b Ω D) : W.obj hD ⟶ V.obj hD :=
  (e.lift_app hD).hom

instance (hD : G.Fits b Ω D) : IsIso (e.app hD) := (e.lift_app hD).prop

@[simp] lemma raw_app (hD : G.Fits b Ω D) (i) :
    (e.app hD).raw i = e.rawApp (hD.good i) := rfl

@[reassoc]
lemma app_naturality (hD : G.Fits b Ω D) (hE : G.Fits b Ω E) (h : D ≤ E) :
    W.map hD hE h ≫ e.app hE = e.app hD ≫ V.map hD hE h := by
  apply VP.Hom.ext
  intro i
  simp only [VP.Hom.raw_comp, raw_map, raw_app]
  exact e.naturality ..

lemma rawApp_over {D} (hD : G.Good D) {s} (d : D.live r ⊆ s) :
    (e.rawApp hD).over (M s) :=
  (e.app (Layout.spot hD d)).over ()

instance {D} (hD : G.Good D) : IsIso (e.rawApp hD) := by
  change IsIso ((VP.eval ()).map (e.app (Layout.spot hD (Set.subset_univ _))))
  infer_instance

def trans (f : Eqv V V') : Eqv W V' where
  rawApp hD := e.rawApp hD ≫ f.rawApp hD
  naturality _ _ _ := by rw [e.naturality_assoc, f.naturality, Category.assoc]
  lift_app hD := VP.Hom.liftWith (e.app hD ≫ f.app hD) inferInstance

def symm : Eqv V W where
  rawApp hD := inv (e.rawApp hD)
  naturality hD hE _ := by
    rw [← cancel_epi (e.rawApp hD), ← e.naturality_assoc, IsIso.hom_inv_id,
      Category.comp_id, IsIso.hom_inv_id_assoc]
  lift_app hD := ⟨inv (e.app hD), fun i => (VP.eval i).map_inv _, inferInstance⟩

@[simp] lemma app_symm (hD : G.Fits b Ω D) :
    e.symm.app hD = inv (e.app hD) :=
  VP.Hom.ext fun i => ((VP.eval i).map_inv (e.app hD)).symm

@[instance_reducible]
def restrict (h : H ≤ G) : Eqv (W.restrict h) (V.restrict h) where
  rawApp hD := e.rawApp (h.good hD)
  naturality hD hE := e.naturality (h.good hD) (h.good hE)
  lift_app hD := e.lift_app (h.fits hD)

def rawDiagramIso : W.rawDiagram ≅ V.rawDiagram :=
  NatIso.ofComponents (fun D => asIso (e.rawApp D.property)) (fun _ => e.naturality ..)

def diagramIso (b : Budget ι) (Ω : ι → Set A) : W.diagram b Ω ≅ V.diagram b Ω :=
  NatIso.ofComponents (fun D => asIso (e.app D.property)) (fun _ => e.app_naturality ..)

end Eqv

end ScalarCore

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
