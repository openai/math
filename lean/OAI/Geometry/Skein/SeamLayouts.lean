import OAI.CategoryTheory.DG.SplitSeam
import OAI.Geometry.Skein.CollarWindows
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.SeamGrammar.EdgeSchedules

/-!
Incidence data at a seam determine the elementary placements for stacking, attaching and closing.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function _root_.Topology
open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.SplitSeam.Slot

variable {h : PhaseMode} {Y : Geometry.Manifold.Collars.OrientedManifold 2}
  {P Q : Geometry.Skein.SeamAction.BoundaryPiece Y} {d : SplitSeam.{0}}

namespace CategoryTheory.DG.SplitSeam

def anchorSystem (d : SplitSeam.{0}) : AnchorSystem d.Slot where
  flag
    | .left _ => some false
    | .right _ => some true
    | .node _ => none
  points := by
    rintro (_|_|_|_) e (_|_) i h <;> cases h <;> rfl
  single := by intros; exact Subsingleton.elim _ _

abbrev Slot.uniqueEdge (c : d.Slot) : Edge c := ()

abbrev Slot.anchor (c : d.Slot) := d.anchorSystem.Anchor c.uniqueEdge

end CategoryTheory.DG.SplitSeam

namespace Geometry.Skein.SeamAction

structure IncidenceData (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2)
    (d : SplitSeam.{0}) where
  eye : d.Node → SurfacePoints h Y
  west : d.West → BoundaryPiece Y
  east : d.East → BoundaryPiece Y
  cutting {i j} : d.canJoin i j → Cutting (west i) (east j)

private structure BoundaryCollar (Y : OpenManifold 2) where
  m : Manifold.Collars.CollaredPiece 2
  slot : Y.X × Band → m.inside.X
  smoothAt_slot (z) : LocalDiffeoAt (Y.prod openBand) (Inner m) slot z
  inj : Injective slot
  anchor : Y.X → Bool → Prop
  proper (d : Half) : IsClosed (slot '' freeInterior anchor d)
  sep : T2Space Y.X

private def BoundaryCollar.toWindow {Y : OpenManifold 2} (F : BoundaryCollar Y) : CollaredRegion :=
  ⟨F.m, Y, F.slot, F.smoothAt_slot, F.inj, F.anchor, F.proper, F.sep⟩

private def boundaryCollar (W : CollaredRegion) : BoundaryCollar W.surface :=
  ⟨W.chamber, W.slot, W.localDiffeo, W.inj, W.anchor, W.proper, W.sep⟩

namespace IncidenceData

variable (R : IncidenceData h Y d)

private def boundaryCollar : d.Slot → BoundaryCollar Y.toOpenManifold
  | .arrow _ _ => SeamAction.boundaryCollar (bandRegion Y)
  | .west i _ => SeamAction.boundaryCollar ((R.west i).window false)
  | .east j _ => SeamAction.boundaryCollar ((R.east j).window true)
  | .join _ _ a => SeamAction.boundaryCollar (R.cutting a).window

def window (c : d.Slot) := (R.boundaryCollar c).toWindow

def boundaryData : (c : d.Slot) → BoundaryData h (R.window c)
  | .arrow p q => intervalLabels (R.eye p) (R.eye q)
  | .west i p => (R.west i).boundaryData false (R.eye p)
  | .east j p => (R.east j).boundaryData true (R.eye p)
  | .join _ _ _ => 0

def markedBoundary (c : d.Slot) : BoundaryColor h :=
  ⟨_, R.boundaryData c⟩

def node : d.Vertex → SurfacePoints h Y
  | .left _ | .right _ => 0
  | .node p => R.eye p

theorem pos_slot (c : d.Slot) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
      (R.window c).chamber.inside.orientation (R.window c).slot := by
  cases c with
  | arrow => exact .identity _
  | west i => exact (R.west i).pos_slot false
  | east j => exact (R.east j).pos_slot true
  | join _ _ a => exact (R.cutting a).pos_slot

theorem foot (c : d.Slot) (b) :
    (R.boundaryData c).sideLabels b = R.node (endAt c.uniqueEdge b) := by
  cases c <;> cases b <;> rfl

theorem anchor (c : d.Slot) (x : Y.X) (b) :
    (R.window c).anchor x b ↔ c.anchor b := by
  cases c
  · cases b <;> exact ⟨fun h => False.elim h, fun h => by cases h⟩
  · cases b
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · constructor <;> intro h <;> cases h
  · cases b
    · constructor <;> intro h <;> cases h
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · cases b <;> exact ⟨fun _ => rfl, fun _ => trivial⟩

end IncidenceData

namespace Cutting

variable (S : Cutting P Q)

def insertCore (b) (x : ((S.boundaryPiece b).window b).core) : S.window.core :=
  ⟨(S.insert b).f x.val, S.insert_core b x.2⟩

private theorem insertCoverCore (z : S.window.core) :
    ∃ b, z ∈ range (S.insertCore b) := by
  obtain ⟨z, h⟩ := z
  rcases S.cover z with ⟨x,rfl⟩ | ⟨b,y,rfl⟩
  · have e : contractProfile.bandMap 0 = 0 := Subtype.ext (mul_zero _)
    exact (h ⟨(x, 0), by rw [S.slot, e]; rfl⟩).elim
  · refine ⟨b, ⟨y, ?_⟩, rfl⟩
    rintro ⟨⟨x, t⟩, rfl⟩
    exact h ⟨_, (S.insert_slot b x t).symm⟩

private theorem insertCore_inj (b) : Injective (S.insertCore b) :=
  fun _ _ h => Subtype.ext ((S.insert b).inj (congrArg Subtype.val h))

private theorem insertCore_ne (x y) : S.insertCore false x ≠ S.insertCore true y :=
  fun h => Bool.false_ne_true (S.same_side (congrArg Subtype.val h))

def embedSideCore :
    ((P.window false).core ⊕ (Q.window true).core) ≃ S.window.core :=
  Equiv.ofBijective (Sum.elim (S.insertCore false) (S.insertCore true)) <| by
    constructor
    · rintro (x|x) (y|y) e
      · exact congrArg _ (S.insertCore_inj false e)
      · exact (S.insertCore_ne x y e).elim
      · exact (S.insertCore_ne y x e.symm).elim
      · exact congrArg _ (S.insertCore_inj true e)
    · intro z
      obtain ⟨_|_,x,rfl⟩ := S.insertCoverCore z
      · exact ⟨.inl x, rfl⟩
      · exact ⟨.inr x, rfl⟩

end Cutting

namespace IncidenceData

variable (R : IncidenceData h Y d)

abbrev CorePoint : Type :=
  (Σ i, ((R.west i).window false).core) ⊕
    (Σ j, ((R.east j).window true).core)

private theorem cylinder_core {p q} (x : (R.window (arrow p q)).core) : False :=
  x.property ⟨_, rfl⟩

def corePoint : (c : d.Slot) → (R.window c).core → R.CorePoint
  | .arrow _ _, x => (R.cylinder_core x).elim
  | .west i _, x => .inl ⟨i,x⟩
  | .east j _, x => .inr ⟨j,x⟩
  | .join i j a, x =>
      Sum.map (Sigma.mk i) (Sigma.mk j) ((R.cutting a).embedSideCore.symm x)

theorem corePointL {i j} (a : d.canJoin i j) (x) :
    R.corePoint (Slot.join i j a) ((R.cutting a).insertCore false x) = .inl ⟨i, x⟩ := by
  rw [corePoint]
  rw [show (R.cutting a).insertCore false x = (R.cutting a).embedSideCore (.inl x) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem corePointR {i j} (a : d.canJoin i j) (x) :
    R.corePoint (Slot.join i j a) ((R.cutting a).insertCore true x) = .inr ⟨j, x⟩ := by
  rw [corePoint]
  rw [show (R.cutting a).insertCore true x = (R.cutting a).embedSideCore (.inr x) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem corePoint_inj (c : d.Slot) : Injective (R.corePoint c) := by
  cases c with
  | arrow => intro x; exact (R.cylinder_core x).elim
  | west =>
    intro x y
    rw [corePoint, corePoint]
    exact fun h => by cases h; rfl
  | east =>
    intro x y
    rw [corePoint, corePoint]
    exact fun h => by cases h; rfl
  | join i j a =>
    intro x y
    rw [corePoint, corePoint]
    intro h
    have e := (Injective.sumMap sigma_mk_injective sigma_mk_injective) h
    exact (R.cutting a).embedSideCore.symm.injective e

def corePointTag : R.CorePoint → d.Vertex
  | .inl z => .left z.1
  | .inr z => .right z.1

theorem corePoint_tag (c : d.Slot) (x : (R.window c).core) :
    ∃ b, c.anchor b ∧
      endAt c.uniqueEdge b = R.corePointTag (R.corePoint c x) := by
  cases c with
  | arrow => exact (R.cylinder_core x).elim
  | west => exact ⟨false,rfl,rfl⟩
  | east => exact ⟨true,rfl,rfl⟩
  | join i j a =>
    rw [corePoint]
    cases (R.cutting a).embedSideCore.symm x
    · exact ⟨false, rfl, rfl⟩
    · exact ⟨true, rfl, rfl⟩

theorem share {c c'} {x : (R.window c).core} {x' : (R.window c').core}
    (e : R.corePoint c x = R.corePoint c' x') :
    d.anchorSystem.Shared c c' := by
  obtain ⟨b, h, he⟩ := R.corePoint_tag c x
  obtain ⟨b', h', he'⟩ := R.corePoint_tag c' x'
  have eq : endAt c.uniqueEdge b = endAt c'.uniqueEdge b' := by rw [he,e,he']
  have hb : b = b' := d.anchorSystem.points _ ((congrArg d.anchorSystem.flag eq).trans h')
  subst b'
  exact ⟨_, _, _, h, eq⟩

def ground : SeamGrammar.Background (C := d.Slot) where
  Y := Y
  B := .empty 2
  CoreAddress := R.CorePoint
  vertexField v := labelField (R.node v)
  auxiliaryField _ := 0
  anchorAux _ _ := False

def slotData (c : d.Slot) : ColorModel d.anchorSystem R.ground h c where
  toBoundaryColor := R.markedBoundary c
  port _ := ⟨id, injective_id, fun _ => localDiffeoAt_id⟩
  aux _ := ⟨(fun x => nomatch x), (fun x => nomatch x), fun x => nomatch x⟩
  positive _ := R.pos_slot c
  cover x := .inl ⟨(), x, rfl⟩
  disj := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  disjAux _ _ := by rw [disjoint_left]; rintro _ _ ⟨x,_⟩; exact nomatch x
  anchor _ x b := R.anchor c x b
  anchorAux _ x := nomatch x
  field_port e y b := by
    change labelField ((R.boundaryData c).sideLabels b) y =
      send (localDiffeoAt_id (A := Y.toOpenManifold) (x := y)) _
    rw [send_id, R.foot]
    rfl
  field_aux _ y := nomatch y
  coreAddress := R.corePoint c
  inj := R.corePoint_inj c

private theorem nonempty_bridge_of_embedding {c c'}
    (p : Manifold.Collars.OrientedEmbedding (R.window c).chamber.inside
        (R.window c').chamber.inside)
    (h : ∀ x : (R.window c).core, ∃ y : (R.window c').core,
      R.corePoint c x = R.corePoint c' y ∧ p.f x.val = y.val)
    (g : CollarProfile)
    (slot : ∀ x t, p.f ((R.window c).slot (x, t)) = (R.window c').slot (x, g.bandMap t))
    (aff : ∀ b, c.anchor b → ∀ t : Band,
      g t.val - endpoint b =
      d.anchorSystem.scale c.uniqueEdge / d.anchorSystem.scale c'.uniqueEdge * (t.val - endpoint b)) :
    Nonempty (Bridge (R.slotData c) (R.slotData c')) := by
  refine ⟨⟨p, h, (fun _ _ z => nomatch z.1), ?_⟩⟩
  intro e e' b _ hb
  refine .of_forall (fun t v hv x => ?_)
  have ev : v = g.bandMap t := Subtype.ext
    (sub_left_inj.mp (hv.trans (aff b hb t).symm))
  subst v
  exact slot x t

private theorem affine_id (c c' : d.Slot)
    (hs : d.anchorSystem.scale c.uniqueEdge = d.anchorSystem.scale c'.uniqueEdge)
    (b : Bool) (_ : c.anchor b) (t : Band) :
    (1 : CollarProfile) t.val - endpoint b =
      d.anchorSystem.scale c.uniqueEdge / d.anchorSystem.scale c'.uniqueEdge *
        (t.val - endpoint b) := by
  rw [hs, div_self (d.anchorSystem.scale_pos c'.uniqueEdge).ne', one_mul]
  rfl

private theorem nonempty_bridge_of_liftsEdges {c c'} (hc : d.anchorSystem.Anchored c)
    (h : d.anchorSystem.LiftsEdges c c') :
    Nonempty (Bridge (R.slotData c) (R.slotData c')) := by
  have hk : d.anchorSystem.Keeps c.uniqueEdge c'.uniqueEdge :=
    let ⟨_, h⟩ := h c.uniqueEdge
    h
  cases c with
  | arrow => obtain ⟨_,(_|_),e⟩ := hc <;> cases e
  | west i q =>
    have e := hk false rfl
    cases c' with
    | arrow => cases e
    | east => cases e
    | west =>
      cases e
      exact R.nonempty_bridge_of_embedding (.refl _) (fun x => ⟨x, rfl, rfl⟩) 1 (fun _ _ => rfl) (affine_id _ _ rfl)
    | join _ _ a =>
      cases e
      refine R.nonempty_bridge_of_embedding ((R.cutting a).insert false) ?_ (halfProfile false)
        ((R.cutting a).insert_slot false) ?_
      · exact fun x => ⟨_, (R.corePointL a x).symm, rfl⟩
      · rintro (_|_) hb t
        · rw [halfProfile_apply]
          change _ = ((1/2)/1 : ℝ) * _
          ring
        · cases hb
  | east j p =>
    have e := hk true rfl
    cases c' with
    | arrow => cases e
    | west => cases e
    | east =>
      cases e
      exact R.nonempty_bridge_of_embedding (.refl _) (fun x => ⟨x, rfl, rfl⟩) 1 (fun _ _ => rfl) (affine_id _ _ rfl)
    | join _ _ a =>
      cases e
      refine R.nonempty_bridge_of_embedding ((R.cutting a).insert true) ?_ (halfProfile true)
        ((R.cutting a).insert_slot true) ?_
      · exact fun x => ⟨_, (R.corePointR a x).symm, rfl⟩
      · rintro (_|_) hb t
        · cases hb
        · rw [halfProfile_apply]
          change _ = ((1/2)/1 : ℝ) * _
          ring
  | join =>
    have l := hk false rfl
    have r := hk true rfl
    cases c' with
    | arrow => cases l
    | west => cases r
    | east => cases l
    | join =>
      cases l; cases r
      exact R.nonempty_bridge_of_embedding (.refl _) (fun x => ⟨x, rfl, rfl⟩) 1 (fun _ _ => rfl) (affine_id _ _ rfl)

def placementSystem : Realization d.anchorSystem h where
  toBackground := R.ground
  colorModel := R.slotData
  share := R.share
  hasBridge := R.nonempty_bridge_of_liftsEdges

end IncidenceData
end Geometry.Skein.SeamAction

end

end OAI

namespace OAI.Geometry.Skein.SeamAction.ElementaryLayouts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar OAI.CategoryTheory.DG.SplitSeam
  OAI.CategoryTheory.DG.SplitSeam.Slot
open SeamGrammar

variable {d : SplitSeam.{0}} {x : TermContext d.Slot} {c : d.Slot}

/-- Layout for an active arrow to one output. -/
abbrev Layout (f : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧) :=
  Schedule (c := c) d.anchorSystem (f.underlying.term 0)

def ofOrderedList {f : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧}
    (lane : List x.Pos) (p : ∀ i : x.Pos, EdgeLayout d.anchorSystem (x.color i) c)
    (word : (f.underlying.term 0).word () = lane.map fun i => Letter.var i ())
    (order : lane.Pairwise fun i j => ((p i).profiles ()).Before ((p j).profiles ())) :
    Layout f where
  keyFree := by
    intro e L h
    cases e
    rw [word] at h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨i, (), rfl⟩
  edgeLayout i _ := p i
  routed := by intros; exact Subsingleton.elim _ _
  order := by
    intro e
    cases e
    rw [word, List.pairwise_map]
    apply order.imp
    intro i j hij i' h₁ e₁ j' h₂ e₂ eq₁ eq₂
    cases eq₁
    cases eq₂
    exact hij

def line {c c' : d.Slot} (s : CollarProfile)
    (k : d.anchorSystem.Keeps c.uniqueEdge c'.uniqueEdge)
    (h : ∀ b, c.anchor b → s.FixesEnd b (d.anchorSystem.scale c.uniqueEdge / d.anchorSystem.scale
          c'.uniqueEdge)) :
    EdgeLayout d.anchorSystem c c' where
  dest _ := ()
  profiles _ := s
  keeps _ := k
  fixesEnd _ := h
  separated := fun ne => (ne (Subsingleton.elim _ _)).elim

variable {p q : d.Node} {i : d.West} {j : d.East}

def cylinder (s : CollarProfile) : EdgeLayout d.anchorSystem (arrow p q) c :=
  line s (by rintro (_|_) h <;> cases h) (by rintro (_|_) h <;> cases h)

def west (s : CollarProfile) (h : s.FixesEnd false 1) :
    EdgeLayout d.anchorSystem (Slot.west i p) (Slot.west i q) :=
  line s (by
    rintro (_|_) e
    · rfl
    · cases e) (by
      rintro (_|_) e
      · change s.FixesEnd false ((1/2) / (1/2))
        rw [div_self (by norm_num)]
        exact h
      · cases e)

def east (s : CollarProfile) (h : s.FixesEnd true 1) :
    EdgeLayout d.anchorSystem (Slot.east j p) (Slot.east j q) :=
  line s (by
    rintro (_|_) e
    · cases e
    · rfl) (by
      rintro (_|_) e
      · cases e
      · change s.FixesEnd true ((1/2) / (1/2))
        rw [div_self (by norm_num)]
        exact h)

def westIntoWhole {a : d.canJoin i j} (s : CollarProfile) (h : s.FixesEnd false (1/2)) :
    EdgeLayout d.anchorSystem (Slot.west i p) (Slot.join i j a) :=
  line s (by
    rintro (_|_) e
    · rfl
    · cases e) (by
      rintro (_|_) e
      · change s.FixesEnd false ((1/2) / 1)
        rw [div_one]
        exact h
      · cases e)

def eastIntoWhole {a : d.canJoin i j} (s : CollarProfile) (h : s.FixesEnd true (1/2)) :
    EdgeLayout d.anchorSystem (Slot.east j p) (Slot.join i j a) :=
  line s (by
    rintro (_|_) e
    · cases e
    · rfl) (by
      rintro (_|_) e
      · cases e
      · change s.FixesEnd true ((1/2) / 1)
        rw [div_one]
        exact h)

variable (p q)

def through : Layout (entry p) :=
  ofOrderedList [] (fun i => Fin.elim0 i) rfl List.Pairwise.nil

private def cons {x : TermContext d.Slot} {c c' : d.Slot}
    (p : EdgeLayout d.anchorSystem c' c)
    (ps : ∀ i : x.Pos, EdgeLayout d.anchorSystem (x.color i) c) :
    ∀ i : (x.cons c').Pos, EdgeLayout d.anchorSystem ((x.cons c').color i) c :=
  Fin.cons p ps

def stack (r : d.Node) (s t : CollarProfile) (h : s.Before t) :
    Layout (composeArrows p q r) :=
  ofOrderedList [0, 1] (cons (cylinder s) (cons (cylinder t) (fun i => Fin.elim0 i))) rfl (by simp; exact h)

def attachWest (i : d.West) (u : SideAttachment false) : Layout (actWest i p q) :=
  ofOrderedList [1, 0] (cons (cylinder u.intervalProfile) (cons (west u.profile u.fixesEnd)
        (fun i => Fin.elim0 i))) rfl
    (by simp; exact u.west)

def attachEast (j : d.East) (u : SideAttachment true) : Layout (actEast j p q) :=
  ofOrderedList [0, 1] (cons (cylinder u.intervalProfile) (cons (east u.profile u.fixesEnd)
        (fun i => Fin.elim0 i))) rfl
    (by simp; exact u.east)

def close (a : d.canJoin i j)
    (s t : CollarProfile) (hs : s.FixesEnd false (1/2)) (ht : t.FixesEnd true (1/2))
      (h : s.Before t) :
    Layout (join p a) :=
  ofOrderedList [0, 1] (cons (westIntoWhole s hs) (cons (eastIntoWhole t ht) (fun i => Fin.elim0 i))) rfl (by simp; exact h)

def direct (a : d.canJoin i j) : Layout (join p a) :=
  close p a _ _ (halfProfile_fixesEnd false) (halfProfile_fixesEnd true) halfProfile_before

def attachAndGlue (a : d.canJoin i j) :
    ActiveCat.mk ctx⟦arrow p q, Slot.west i p, Slot.east j q⟧ ⟶ ActiveCat.mk ctx⟦Slot.join i j a⟧ :=
  contextHom⟦_,_ | .join (.actWest (.var _ 1) (.var _ 0)) (.var _ 2) _⟧

def collarWidth (a : d.canJoin i j) (u : ClosingLayout) : Layout (attachAndGlue p q a) :=
  ofOrderedList [1, 0, 2] (cons (cylinder u.intervalProfile)
    (cons (westIntoWhole _ (u.fixesEnd false))
      (cons (eastIntoWhole _ (u.fixesEnd true)) (fun i => Fin.elim0 i)))) rfl (by
        simp
        exact ⟨⟨u.west, u.before⟩, u.east⟩)

end

end OAI.Geometry.Skein.SeamAction.ElementaryLayouts
