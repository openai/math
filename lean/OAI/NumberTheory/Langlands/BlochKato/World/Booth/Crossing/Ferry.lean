module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Channel
public import OAI.NumberTheory.Langlands.RepEmbed
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Far hull stabilization: embedding, evaluation, and projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open MarkerBridge EN Lab

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

variable [Fam.BasicAPI] {U V : Lab finiteKit}

namespace Crossing

variable [StabilizeAPI] (d : Crossing b i p h R)
include d

theorem shuttle_isometry : Isometry (d.shuttle (U := U)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place U))
  exact isometry_iff_dist_eq.mpr (fun x y => d.aligned_dist (d.aligned w x) (d.aligned w y))

theorem shuttle_zero : d.shuttle (U := U) 0 = 0 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place U))
  apply d.shuttle_eq w
  rw [AlignedAt, Kit.far, d.site.zero, d.spec.zero]
  exact d.moored_zero

theorem shuttle_push (f : Gate U V) (x) :
    d.shuttle (push f x) = push f (d.shuttle x) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place V))
  apply d.shuttle_eq w
  rw [AlignedAt, Kit.far, d.site.push, d.spec.push]
  exact d.aligned _ _

theorem shuttle_tens (x : State (b.portside i p h) U) (y : State (b.portside i p h) V) :
    d.shuttle (x ⊗ₑ y) = d.shuttle x ⊗ₑ d.shuttle y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place U))
  obtain ⟨q,hq⟩ := Mark.Place.exists_disjoint V (Local.of_finite w.finite)
  apply d.shuttle_eq (w.prod q hq.symm)
  constructor
  · rw [← d.horn_eq]
    exact d.site.mem _ _
  · rw [Kit.far, d.site.tens, d.spec.tens]
    exact d.spring.tensor (d.site.mem w x) (d.site.mem q y) (d.aligned w x).2 (d.aligned q y).2
      ⟨_, _, Local.of_finite w.finite, Local.of_finite q.finite,
       (d.site.on w x).2.1, (d.site.on q y).2.1, hq.symm⟩

def ferry : (b.portside i p h).Embed (W.outer h p.val) where
  app := d.shuttle
  map_zero _ := d.shuttle_zero
  map_push := d.shuttle_push
  map_tens := d.shuttle_tens
  isometry _ := d.shuttle_isometry

theorem eval_ferry (w : Mark.Place U) (x) :
    R ((b.kit h).far i p w x)
      ((W.atmosphere h p.val).eval w (d.ferry x)).ref :=
  (d.aligned w x).2

theorem eval_ferry_water (w : Mark.Place U) (x) :
    (W.atmosphere h p.val).eval w (d.ferry x) ∈ b.water i p R :=
  ⟨_, d.site.mem w x, d.eval_ferry w x⟩

theorem projected (w : Mark.Place U) (y) :
    (W.atmosphere h p.val).eval w (d.ferry (d.ferry.project y)) =
      geoProj (b.water i p R) ((W.atmosphere h p.val).eval w y) := by
  obtain ⟨x,_,e⟩ := d.projected_right w y
  have miss := (d.sim.eq_iff (d.eval_ferry w x) e).mpr rfl
  suffices d.ferry.project y = x by rwa [this]
  apply d.ferry.project_eq
  rw [← d.spec.dist_eval w, miss, ← d.spec.dist_eval w y]
  exact (d.spring.isGeoProj _).min (d.eval_ferry_water _ _)

theorem anchor_ferry [Fam.SweepAPI] (t) :
    d.ferry (anchor _ U t) = anchor _ U t := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place U))
  apply d.shuttle_eq w
  rw [AlignedAt, Kit.far, d.spec.anchor]
  have e := d.site.tone w (.full U t)
  simp only [Tone.state_full] at e
  have cv : (b.kit h).toCart.Valid := b.valid_cart d.l.heat
  rw [e, cv.draw_anchor]
  exact d.sails _ (d.site.on w 0).1 t

end Crossing

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
