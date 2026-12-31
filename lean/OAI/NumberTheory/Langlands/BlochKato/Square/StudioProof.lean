module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
public import OAI.NumberTheory.Langlands.SeamTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Amplification
public import OAI.NumberTheory.Langlands.BlochKato.Square.StudioTheory
import OAI.NumberTheory.Langlands.BlochKato.Square.Launch
import OAI.NumberTheory.Langlands.BlochKato.Square.Facets
import OAI.NumberTheory.Langlands.BlochKato.Square.PureAll

/-!
# Proof of the studio theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Mark

section
set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {K K' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}
variable {B : Surface G}
variable {p : Nat.Primes} {T : Source A B}
variable {α : Actuator S} {L : Grove T.orchard} {F : Fam B.D}

private theorem auto_int (σ : F.Aut) {x} (hx : x ≤ F.scalar 0) : σ x ≤ F.scalar 0 :=
  (σ.iso.monotone hx).trans (σ.scalar 0).le

namespace Portal

variable [Scene F] (r : Portal T p)
variable {W : Fam (B.corner p).D} [Scene W]
variable (k : Switchboard α L F)

theorem equips (j : Switchboard (α.map r.link.e) r.src.orchard.allNatural W)
    (lifts : HasExtLifts) (exts : ∀ x ∈ L.sub, r.mirror.Extends x) :
    ∃ e : Extension (B.pushP p) F W, ∀ x, r.mirror.rel (k.Z.view x) (j.Z.view (e.hom x)) := by
  obtain ⟨i,h⟩ := r.mirror.extension k.Z.harvest j.Z.harvest exts (B.pushP p) (fun _ => r.ink)
  obtain ⟨e,t⟩ := lifts k.Z.hull j.Z.hull (B.pushP_mono p) (B.pushP_exists_le p)
    (fun _ => B.deg_push p _) i
  refine ⟨e,fun x => ?_⟩
  have z : j.Z.hull.clip (e.hom x) = i.hom (k.Z.hull.clip x) := by
    apply j.Z.hull.inc.injective
    rw [Hull.inc_clip,← t,Hull.inc_clip,map_inf,e.free]
  rw [Station.view,Station.view,z]
  exact @h (k.Z.hull.clip x)

theorem over (j : Switchboard (α.map r.link.e) r.src.orchard.allNatural W)
    (e : Extension (B.pushP p) F W)
    (rel : ∀ x, r.mirror.rel (k.Z.view x) (j.Z.view (e.hom x))) (σ : F.Aut) (τ : W.Aut)
    (h : ∀ x y, r.mirror.rel (k.Z.view x) (j.Z.view y) →
      r.mirror.rel (k.Z.view (σ x)) (j.Z.view (τ y))) :
    ∀ x, e.hom (σ x) = τ (e.hom x) := by
  have inc {x} (hx : x ≤ F.scalar 0) : e.hom x ≤ W.scalar 0 :=
    (e.le_iff.mpr hx).trans e.free.le
  refine build_from_integral F _ (fun x hx => ?_) ?_ ?_
  · exact j.Z.eq_of_view (inc (auto_int σ hx)) ((τ.iso.monotone (inc hx)).trans (τ.scalar 0).le)
      (r.mirror.unique (rel _) (h _ _ (rel x)))
  · intro d x t; rw [σ.cut,e.cut,e.cut,τ.cut,t]
  · intro _ x t
    rw [map_iSup,map_iSup,map_iSup,map_iSup]
    simp_rw [t]

include r k in
theorem corner (hu : HasHulls) (hs : HasSymLifts) (he : HasExtLifts)
    (exts : ∀ x ∈ L.sub, r.mirror.Extends x) :
    ∃ c : Corner F p,
      (∀ g, ∃ τ, c.Over (F.ren g) τ) ∧ (∀ g, ∃ τ, c.Over (k.f g) τ) := by
  obtain ⟨W',_,⟨j⟩⟩ := (ready_all (α.map r.link.e) r.src).launch hu hs
  obtain ⟨e,t⟩ := r.equips k j he exts
  refine ⟨⟨_,j.valid,e,r.split j.Z⟩,
    fun g => ⟨W'.ren g,r.over k j e t _ _ ?_⟩, fun g => ⟨j.f g,r.over k j e t _ _ ?_⟩⟩
  · intro x y h
    change r.mirror.rel (k.Z.view (g • x)) (j.Z.view (g • y))
    rw [k.nominal,j.nominal]
    exact r.link.smul g h
  · intro x y h
    rw [k.clicks,j.clicks]
    exact r.link.click_rel _ _ h

end Portal

theorem Album.studio (r : Album T) (hu : HasHulls) (hs : HasSymLifts)
    (he : HasExtLifts) (a : α.Exact) :
    ∃ F : Fam B.D, ∃ _ : Scene F, ∃ _ : Gates F,
      letI := α.gated a
      Nonempty (Studio A T.sp.axis F) := by
  have h := r.ready α
  obtain ⟨W',_,⟨k⟩⟩ := h.launch hu hs
  choose c hr hf using fun p => (r p).corner k hu hs he (fun _ t => t.2 p)
  let := α.gated a
  let := k.gates a
  have z := k.console a h
  exact ⟨W',_,_,⟨⟨k.valid,k.loc,k.swept,⟨k.scalar,c⟩,
    fun g p => hr p g,fun g p => hf p g,z.viewer,z.fits,z.compatible a,z.pure⟩⟩⟩

end

public theorem studioProof [DivisorTheory] [GeometryTheory]
    [Zoom] [ZoomGeometry] [SeamTheory] [Amplification]
    (hu : HasHulls) (hs : HasSymLifts) (he : HasExtLifts) : StudioTheory := by
  constructor
  intro G ι _ _ _ _ _ _ _ _ _ S A B h P k α a
  let := h.setup
  let T : Source A B := ⟨P,h⟩
  have ep (p : B.good) : Nonempty (Portal T p) := Portal.exists_portal (k p).some
  let r : Album T := fun p => (ep p).some
  exact r.studio hu hs he a

end OAI.NumberTheory.Langlands.BlochKato.Square
