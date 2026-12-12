import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.SeamClosure
import OAI.Geometry.Skein.SeamGrammar.AttachmentProfiles

/-!
A split seam gives canonical left and right placements and a gluing operation.
-/

/-! Canonical placement operations on a split seam (`gluing`). -/

namespace OAI.Geometry.Skein.EnhancedSewing.Seam.Split

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Set Function

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)

open SeamGrammar.AttachmentProfiles

private abbrev inlet (b : Bool) : Y.X × OpenUnit → c.cutPiece.inside.X :=
  c.cutPiece.body.innerCollar ∘ Prod.map (face w b) id

private lemma slot_eq_collar (b y t) :
    c.slot b (y, t) = c.inlet b (y, deep b t) :=
  c.face_slot ..

variable {c} {b : Bool}

lemma InsertsCylinder.inlet {f g} (h : c.InsertsCylinder (sideAttachment b) f g) (y t) :
    g (c.cutPiece.body.innerCollar (face w b y, t)) =
      c.cutPiece.body.innerCollar (face w b y, depth t) := by
  rcases lt_or_ge t.val (3/4) with lt|le
  · obtain ⟨u, rfl⟩ := show t ∈ range (deep b) from range_deep b ▸ lt
    change g (c.inlet b (y, deep b u)) = c.inlet b (y, depth (deep b u))
    rw [← c.slot_eq_collar, h.reparametrization.slot, c.slot_eq_collar, depth_deep,
        SideAttachment.profiles_self]
  · rw [depth_high t le]
    apply h.fixes
    rintro ⟨⟨x, u⟩, e⟩
    rw [c.slot_eq_collar] at e
    have : deep b u = t := (Prod.mk.inj (c.cutPiece.innerCollar_embedding.injective e)).2
    exact (deep_lt b u).not_ge (this.symm ▸ le)

lemma attach
    {x y i j k l : SurfacePoints h Y}
    (s : BinaryExpression (intervalColor x y) (c.cutColor i j) (c.cutColor k l))
    (hs : c.InsertsCylinder (sideAttachment b) s.two.leftEmbedding.f s.two.rightEmbedding.f)
    (p : SurfacePoints h Y) (hp : GapLabels s.expression (c.slot b) p (contact b)) :
    AttachesCylinder (M := c.cutPiece) b (face w b) p s.two := by
  refine ⟨?_, ?_, ⟨depth, depth_strict, depth_range, funext fun _ => hs.inlet ..⟩, ?_⟩
  · rw [hs.slot_eq_reparametrized]
    funext ⟨x, t⟩
    exact (c.slot_eq_collar b x _).trans (by rw [intervalColor_deep]; rfl)
  · intro z hz
    apply hs.fixes
    rintro ⟨⟨y, t⟩, rfl⟩
    exact hz ⟨_, (c.slot_eq_collar b y t).symm⟩
  · intro a m x
    change c.inlet b (x, halfDepth) ∈ _ ↔ _
    rw [← AttachmentProfiles.boundary b, ← c.slot_eq_collar]
    exact hp.two_supp ..

variable (c)

abbrev insertLeft (p q : SurfacePoints h Y) := c.leftOperation p q p (sideAttachment true)

abbrev insertRight (p q : SurfacePoints h Y) := c.rightOperation q p q (sideAttachment false)

def gluing : Join σ Cylinder.labelOperations where
  toSplit := c
  close p := (c.closeOperation p).uno
  map := c.closeOperation_leg
  meets p a x := by
    rw [← σ.narrowBand_zero x]
    exact (c.closeOperation_read p).uno_supp a x
  source p q := (c.insertLeft p q).two
  target p q := (c.insertRight p q).two
  source_attaches p q := attach (c.insertLeft p q) (c.leftOperation_insertsCylinder ..) q
    (c.leftOperation_read p q p (sideAttachment true) _ east_contact.1 east_contact.2)
  target_attaches p q := attach (c.insertRight p q) (c.rightOperation_insertsCylinder ..) p
    (c.rightOperation_read q p q (sideAttachment false) _ west_contact.1 west_contact.2)

end

end OAI.Geometry.Skein.EnhancedSewing.Seam.Split
