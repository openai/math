import OAI.Geometry.ExoticSphere.Sweep.AnnularSlots
import OAI.Geometry.ExoticSphere.Sweep.FramedRings
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.FramedCurve.Pushforward

/-!
Compute how translations and reversals of the ambient coordinates act on framed rings.
-/

/-! Spatial placements acting on ring wires. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin spin_positive)

namespace FramedRing

open Sweep
open Skein.FramedCurve (pushFrame zero_of_off PushesFrame)
open Skein.EnhancedSewing

lemma negative_neg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation.neg Neg.neg :=
  Manifold.Orientation.negative_real contDiff_id.neg (by intro x; rw [deriv_neg, neg_lt_zero]; exact zero_lt_one)

lemma negative_bounce :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation.neg reverseBand :=
  Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp negative_neg)

lemma invol_bounce : Involutive reverseBand :=
  fun _ => Subtype.ext (neg_neg _)

private lemma positive_quarter {D : OpenManifold 1} (w : Orientation.Field D) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst ann.orientation w)
      (Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation w) Manifold.Orientation.bandOrientation)
      (fun z => ((z.1.1, z.2), reverseBand z.1.2)) := by
  have p :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.bandOrientation w) (Manifold.Orientation.rightFirst w
          Manifold.Orientation.bandOrientation).neg Prod.swap := by
    have h := Manifold.Orientation.positive_swap Manifold.Orientation.bandOrientation w
    simp only [mul_one, Nat.not_even_one, ↓reduceIte] at h
    exact h
  have b := (Manifold.Orientation.PreservesOrientation.identity w).prod negative_bounce.negL
  rw [Manifold.Orientation.rightFirst_neg_right] at b
  apply (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation w
      Manifold.Orientation.bandOrientation).of_comp_left (Equiv.prodAssoc ..).injective
  exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation w).comp
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (p.comp b))

def exchangeAxes : StripPlacement ann ann.cylinder where
  f z := ((z.1.1, z.2), reverseBand z.1.2)
  preservesOrientation := by rw [cylinder_inside_orientation]; exact positive_quarter Manifold.Orientation.bandOrientation
  inj := by
    intro _ _ e
    rw [Prod.mk.injEq, Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.1.1 (invol_bounce.injective e.2)) e.1.2

lemma exchangeAxes_surj : Surjective exchangeAxes.f :=
  fun z => ⟨((z.1.1, reverseBand z.2), z.1.2), Prod.ext (Prod.ext rfl rfl) (invol_bounce _)⟩

def chartAt (i : Interval) : Manifold.Collars.OrientedEmbedding ann tor where
  f := Prod.map id (fun b : Band => spin (i.clip.f b))
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod
    ((Manifold.Orientation.positive_band_val.comp i.clip.positive).comp spin_positive)
  inj := injective_id.prodMap i.clip_short.spin

def torusChart : AnnularChart ann tor.cylinder where
  f z := ((z.1.1, z.2), reverseBand z.1.2)
  pos := by rw [cylinder_inside_orientation]; exact positive_quarter Manifold.Orientation.circleOrientation
  inj := by
    intro _ _ e
    rw [Prod.mk.injEq, Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.1.1 (invol_bounce.injective e.2)) e.1.2

lemma slot (i : Interval) :
    torusChart.slot i = exchangeAxes.comp (chartAt i).onCylinder := rfl

variable {g : FramedRing} {i : Interval}

lemma chartAt_f (h : i.Short) (z) :
    (chartAt i).f z = (z.1, spin (i.f z.2)) := by
  change (z.1, spin (i.clip.f z.2)) = _
  rw [h.clip]

lemma zone (i : Interval) :
    torusChart.slots.zone i = range (chartAt i).onCylinder.f :=
  exchangeAxes_surj.range_comp (chartAt i).onCylinder.f

lemma cancel_f (i : Interval) (x : ℝ) : i.f ((i⁻¹).f x) = x := by
  rw [← Interval.mul_f, mul_inv_cancel, Interval.one_f]

lemma inv_f_band {x : ℝ} (hx : x ∈ i.openBall) : (i⁻¹).f x ∈ Band := by
  rw [i.openBall_real] at hx
  exact ⟨i.mono.lt_iff_lt.mp (by rw [cancel_f]; exact hx.1),
    i.mono.lt_iff_lt.mp (by rw [cancel_f]; exact hx.2)⟩

lemma mem_zone (h : i.Short) (z : T.X) :
    z ∈ torusChart.slots.zone i ↔ z.1.2 ∈ spin '' i.openBall := by
  rw [zone]
  constructor
  · rintro ⟨w, rfl⟩
    change ((chartAt i).f w.1).2 ∈ _
    rw [chartAt_f h]
    exact ⟨_, i.band_mem w.1.2, rfl⟩
  · rintro ⟨x, hx, e⟩
    refine ⟨((z.1.1, ⟨_, inv_f_band hx⟩), z.2), Prod.ext ?_ rfl⟩
    change (chartAt i).f (z.1.1, ⟨_, inv_f_band hx⟩) = _
    rw [chartAt_f h, cancel_f, e]
    rfl

section
variable {n : ℕ} {M N : Manifold.Collars.OrientedManifold n}

private lemma move (f : Manifold.Collars.OrientedEmbedding M N)
    {a : Frame M.toOpenManifold} {b : Frame N.toOpenManifold}
    {x : Circle → M.X} {y : Circle → N.X}
    (s : TangleCategory.support a = range x) (t : TangleCategory.support b = range y)
    {r : Circle → Circle} (hr : Surjective r)
    (h : ∀ u, f.f (x u) = y (r u))
    (hb : ∀ u v, b (y (r u)) (derivAt M.toOpenManifold N.toOpenManifold f.f (x u) v) = a (x u) v) :
    pushFrame f a = b := by
  have pre : ∀ z ∈ TangleCategory.support b, ∃ u, f.f (x u) = z := by
    rw [t]
    rintro _ ⟨p, rfl⟩
    obtain ⟨u, rfl⟩ := hr p
    exact ⟨u, h u⟩
  refine (PushesFrame.eq ⟨?_, fun z hz => zero_of_off fun e =>
    let ⟨u, h⟩ := pre z e; hz ⟨_, h⟩⟩).symm
  funext z
  by_cases hz : z ∈ TangleCategory.support a
  · obtain ⟨u, rfl⟩ := s ▸ hz
    exact ContinuousLinearMap.ext fun v => by
      change b (f.f _) _ = _
      rw [h]
      exact hb u v
  rw [zero_of_off hz]
  refine pullFrame_mono (b' := 0) (zero_of_off fun e => ?_)
  obtain ⟨u, h⟩ := pre _ e
  exact hz (s.symm ▸ ⟨_, f.inj h⟩)

private lemma velocity (f : Manifold.Collars.OrientedEmbedding M N) (z : M.X)
    (v : ModelSpace M.toOpenManifold) :
    TangentMap M.toOpenManifold N.toOpenManifold f.f z v
      (derivAt M.toOpenManifold N.toOpenManifold f.f z v) :=
  TangentMap.of (v := v) (LocalDiffeoAt.smoothAt (f.preservesOrientation.regular z))

private lemma vel_bounce (z : Band) (v : ℝ) :
    TangentMap openBand openBand reverseBand z v (-v) := by
  have j := TangentMap.of (v := v) (LocalDiffeoAt.smoothAt (negative_bounce.regular z))
  exact j.eq (j.scalar.uniq (TangentMap.band z v).neg)

private lemma velocity_rescale (h : i ≤ 1) (z : Band) (v : ℝ) :
    TangentMap openBand openBand i.restrictToBand z v (i.r * v) := by
  have j := TangentMap.of (v := v) (LocalDiffeoAt.smoothAt (i.positive_restrictToBand.regular z))
  exact j.eq (j.scalar.uniq
    ((((TangentMap.rc i.c).add ((TangentMap.band z v).scale i.r)).eq (zero_add _)).germ
      (.of_forall fun t => (Interval.restrictToBand_val h t).symm)))

end

private lemma neg_band {x : ℝ} (hx : x ∈ Band) : -x ∈ Band :=
  (reverseBand ⟨x, hx⟩).property

def quarterTurn (g : FramedRing) : FramedRing := ⟨g.s, -g.x, g.q, -g.p⟩

lemma quarterTurn_det (g : FramedRing) : g.quarterTurn.det = g.det := by
  simp [det, quarterTurn]
  ring

lemma Annular.quarterTurn (a : g.Annular) : g.quarterTurn.Annular :=
  ⟨a.s, neg_band a.x, (quarterTurn_det g).trans_ne a.det⟩

lemma carry_exchangeAxes (a : g.Annular) :
    pushFrame exchangeAxes g.annularFrame = g.quarterTurn.annularFrame :=
  move exchangeAxes a.supp a.quarterTurn.supp surjective_id (fun _ => rfl) (by
    intro u v
    have z := velocity exchangeAxes (a.pos u) v
    have w := TangentMap.self (A := A) (a.pos u) v
    erw [evalA (a.quarterTurn.hit _), evalA (a.hit _), z.fst.snd.uniq w.snd,
      z.snd.uniq (w.fst.snd.outgoingResolution (vel_bounce _ _))]
    dsimp only [quarterTurn]
    erw [neg_smul, smul_neg, neg_neg, add_comm])

/-! ## Horizontal and vertical -/

def inset (g : FramedRing) (i : Interval) : FramedRing :=
  ⟨i.f g.x, g.s, i.r⁻¹ • g.p, g.q⟩

def rescaleHeight (g : FramedRing) (i : Interval) : FramedRing :=
  ⟨g.x, i.f g.s, g.p, i.r⁻¹ • g.q⟩

lemma inset_det (g : FramedRing) (i : Interval) : (g.inset i).det = i.r⁻¹ * g.det := by
  simp [inset, det]
  ring

lemma rescaleHeight_det (g : FramedRing) (i : Interval) :
    (g.rescaleHeight i).det = i.r⁻¹ * g.det := by
  simp [rescaleHeight, det]
  ring

lemma Annular.inset (a : g.Annular) (i : Interval) : (g.inset i).Toroidal :=
  ⟨a.s, (inset_det ..).trans_ne (mul_ne_zero (inv_ne_zero i.pos.ne') a.det)⟩

private lemma cancel_rate (i : Interval) (v : ℝ) (p : Skein.Euclidean 2) :
    (i.r * v) • i.r⁻¹ • p = v • p := by
  rw [smul_smul, mul_comm i.r, mul_assoc, mul_inv_cancel₀ i.pos.ne', mul_one]

lemma carry_chartAt (a : g.Annular) (h : i.Short) :
    pushFrame (chartAt i).onCylinder g.annularFrame = (g.inset i).torusFrame := by
  refine move _ a.supp (a.inset i).supp surjective_id ?_ ?_
  · intro u
    refine Prod.ext ?_ rfl
    exact chartAt_f h (a.pos u).1
  intro u v
  have z := velocity (chartAt i).onCylinder (a.pos u) v
  have w := TangentMap.self (A := A) (a.pos u) v
  have lift : TangentMap A R (fun z => i.f z.1.2) (a.pos u) v (i.r * (show ℝ from v.1.2)) :=
    ((TangentMap.rc i.c).add (w.fst.snd.scalar.scale i.r)).eq (zero_add _)
  have d := z.fst.snd.uniq ((lift.outgoingResolution (TangentMap.of (smoothAt_spin _))).germ
      (.of_forall fun y => congrArg Prod.snd (chartAt_f h y.1).symm))
  erw [evalT ((a.inset i).hit _), evalA (a.hit _), d, z.snd.uniq w.snd]
  dsimp only [Annular.pos, Toroidal.pos, inset]
  erw [angularCoord_d_spin, cancel_rate]

private lemma rescaleHeight_band {x : ℝ} (hx : x ∈ Band) (h : i ≤ 1) : i.f x ∈ Band :=
  (Interval.restrictToBand_val h ⟨x, hx⟩) ▸ (i.restrictToBand ⟨x, hx⟩).property

lemma Annular.rescaleHeight (a : g.Annular) (h : i ≤ 1) : (g.rescaleHeight i).Annular :=
  ⟨a.x, rescaleHeight_band a.s h, (rescaleHeight_det ..).trans_ne
      (mul_ne_zero (inv_ne_zero i.pos.ne') a.det)⟩

lemma carry_tuckA (a : g.Annular) (h : i ≤ 1) :
    pushFrame (rescaleSlot ann i) g.annularFrame = (g.rescaleHeight i).annularFrame := by
  refine move _ a.supp (a.rescaleHeight h).supp surjective_id
    (fun _ => Prod.ext rfl (Subtype.ext (rescaleSlot_snd _ h _))) ?_
  intro u v
  have z := velocity (rescaleSlot ann i) (a.pos u) v
  have w := TangentMap.self (A := A) (a.pos u) v
  erw [evalA ((a.rescaleHeight h).hit _), evalA (a.hit _), z.fst.snd.uniq w.fst.snd,
    z.snd.uniq (w.snd.outgoingResolution (velocity_rescale h _ _))]
  dsimp only [rescaleHeight]
  erw [cancel_rate]

lemma Toroidal.rescaleHeight (a : g.Toroidal) (h : i ≤ 1) : (g.rescaleHeight i).Toroidal :=
  ⟨rescaleHeight_band a.s h, (rescaleHeight_det ..).trans_ne
      (mul_ne_zero (inv_ne_zero i.pos.ne') a.det)⟩

lemma carry_tuckT (a : g.Toroidal) (h : i ≤ 1) :
    pushFrame (rescaleSlot tor i) g.torusFrame = (g.rescaleHeight i).torusFrame := by
  refine move _ a.supp (a.rescaleHeight h).supp surjective_id
    (fun _ => Prod.ext rfl (Subtype.ext (rescaleSlot_snd _ h _))) ?_
  intro u v
  have z := velocity (rescaleSlot tor i) (a.pos u) v
  have w := TangentMap.self (A := T) (a.pos u) v
  erw [evalT ((a.rescaleHeight h).hit _), evalT (a.hit _), z.fst.snd.uniq w.fst.snd,
    z.snd.uniq (w.snd.outgoingResolution (velocity_rescale h _ _))]
  dsimp only [rescaleHeight, Toroidal.pos]
  erw [cancel_rate]

lemma carry_slot (a : g.Annular) (h : i.Short) :
    pushFrame (torusChart.slot i) g.annularFrame = (g.quarterTurn.inset i).torusFrame := by
  rw [slot, Skein.FramedCurve.pushesFrame_then, carry_exchangeAxes a, carry_chartAt a.quarterTurn h]

/-- Coordinates of a torus ring in a chosen slot (requires x in lifted core). -/
def inside (g : FramedRing) (i : Interval) : FramedRing :=
  ⟨-g.s, (i⁻¹).f g.x, -g.q, i.r • g.p⟩

lemma inside_det (g : FramedRing) (i : Interval) : (g.inside i).det = i.r * g.det := by
  simp [inside, det]; ring

lemma Toroidal.inside (a : g.Toroidal) (h : g.x ∈ i.openBall) : (g.inside i).Annular :=
  ⟨neg_band a.s, inv_f_band h, (inside_det ..).trans_ne (mul_ne_zero i.pos.ne' a.det)⟩

lemma inside_cancel (g : FramedRing) (i : Interval) : (g.inside i).quarterTurn.inset i = g :=
  ext (cancel_f i g.x) (neg_neg _) (inv_smul_smul₀ i.pos.ne' _) (neg_neg _)

lemma carry_inside (a : g.Toroidal) (h : i.Short) (m : g.x ∈ i.openBall) :
    pushFrame (torusChart.slot i) (g.inside i).annularFrame = g.torusFrame := by
  rw [carry_slot (a.inside m) h, inside_cancel]

def flip (g : FramedRing) : FramedRing := ⟨g.x, -g.s, g.p, -g.q⟩

lemma flip_det (g : FramedRing) : g.flip.det = -g.det := by
  simp [det, flip]; ring

def turn (g : FramedRing) : FramedRing := ⟨-g.x, g.s, -g.p, g.q⟩

lemma turn_det (g : FramedRing) : g.turn.det = -g.det := by
  simp [det, turn]; ring

def rev (g : FramedRing) : FramedRing := g.flip.turn

open Skein.Cylinder

lemma Annular.flip (a : g.Annular) : g.flip.Annular :=
  ⟨a.x, neg_band a.s, (flip_det g).trans_ne (neg_ne_zero.mpr a.det)⟩

lemma Annular.turn (a : g.Annular) : g.turn.Annular :=
  ⟨neg_band a.x, a.s, (turn_det g).trans_ne (neg_ne_zero.mpr a.det)⟩

lemma carry_flipA (a : g.Annular) :
    pushFrame (flipPlacement ann) g.annularFrame = g.flip.annularFrame := by
  refine move (flipPlacement _) a.supp a.flip.supp surjective_id (fun _ => rfl) ?_
  intro u v
  have z := velocity (flipPlacement ann) (a.pos u) v
  have w := TangentMap.self (A := A) (a.pos u) v
  erw [evalA (a.flip.hit _), evalA (a.hit _), z.fst.snd.uniq w.fst.snd,
    z.snd.uniq (w.snd.outgoingResolution (vel_bounce _ _))]
  dsimp only [flip]
  erw [neg_smul, smul_neg, neg_neg]

lemma Toroidal.flip (a : g.Toroidal) : g.flip.Toroidal :=
  ⟨neg_band a.s, (flip_det g).trans_ne (neg_ne_zero.mpr a.det)⟩

lemma Toroidal.turn (a : g.Toroidal) : g.turn.Toroidal :=
  ⟨a.s, (turn_det g).trans_ne (neg_ne_zero.mpr a.det)⟩

lemma carry_flipT (a : g.Toroidal) :
    pushFrame (flipPlacement tor) g.torusFrame = g.flip.torusFrame := by
  refine move (flipPlacement _) a.supp a.flip.supp surjective_id (fun _ => rfl) ?_
  intro u v
  have z := velocity (flipPlacement tor) (a.pos u) v
  have w := TangentMap.self (A := T) (a.pos u) v
  erw [evalT (a.flip.hit _), evalT (a.hit _), z.fst.snd.uniq w.fst.snd,
    z.snd.uniq (w.snd.outgoingResolution (vel_bounce _ _))]
  dsimp only [flip]
  erw [neg_smul, smul_neg, neg_neg]
  rfl

def halfA : Manifold.Collars.OrientedEmbedding ann ann where
  f := Prod.map Inv.inv reverseBand
  inj := inv_injective.prodMap invol_bounce.injective
  preservesOrientation := by
    have h := Manifold.Orientation.negative_reflect_circ.prod negative_bounce
    rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
    exact h

def halfT : Manifold.Collars.OrientedEmbedding tor tor where
  f := Prod.map Inv.inv Inv.inv
  inj := inv_injective.prodMap inv_injective
  preservesOrientation := by
    have h :=
      Manifold.Orientation.negative_reflect_circ.prod Manifold.Orientation.negative_reflect_circ
    rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
    exact h

lemma carry_halfA (a : g.Annular) :
    pushFrame halfA.onCylinder g.annularFrame = g.turn.annularFrame := by
  refine move _ a.supp a.turn.supp inv_surjective (fun _ => rfl) ?_
  intro u v
  have z := velocity halfA.onCylinder (a.pos u) v
  have w := TangentMap.self (A := A) (a.pos u) v
  erw [evalA (a.turn.hit _), evalA (a.hit _),
    z.fst.snd.uniq (w.fst.snd.outgoingResolution (vel_bounce _ _)), z.snd.uniq w.snd]
  dsimp only [turn]
  erw [neg_smul, smul_neg, neg_neg]

lemma carry_halfT (a : g.Toroidal) :
    pushFrame halfT.onCylinder g.torusFrame = g.turn.torusFrame := by
  have h (u) : halfT.onCylinder.f (a.pos u) = a.turn.pos u⁻¹ :=
    Prod.ext (Prod.ext rfl (Manifold.PlanarIsotopy.spin_neg _).symm) rfl
  refine move _ a.supp a.turn.supp inv_surjective h ?_
  intro u v
  have z := velocity halfT.onCylinder (a.pos u) v
  have w := TangentMap.self (A := T) (a.pos u) v
  erw [evalT (a.turn.hit _), evalT (a.hit _), z.snd.uniq w.snd, ← h]
  have t := DFunLike.congr_fun w.fst.snd.smooth.dθ_inv v
  change angularCoord _ (derivAt T smoothCircle (fun y => (halfT.onCylinder.f y).1.2) _ _) =
    -(angularCoord _ (derivAt T smoothCircle _ _ _)) at t
  erw [z.fst.snd.speed, w.fst.snd.speed] at t
  erw [t]
  dsimp only [turn]
  erw [neg_smul, smul_neg, neg_neg]
  rfl

def reverseA : Manifold.Collars.OrientedEmbedding ann.cylinder.neg.inside ann.cylinder.inside :=
  (flipPlacement _).comp halfA.onCylinder

lemma carry_reverseA (a : g.Annular) :
    pushFrame reverseA g.annularFrame = g.rev.annularFrame := by
  erw [reverseA, Skein.FramedCurve.pushesFrame_then, carry_flipA a, carry_halfA a.flip]
  rfl

def reverseT : Manifold.Collars.OrientedEmbedding tor.cylinder.neg.inside tor.cylinder.inside :=
  (flipPlacement _).comp halfT.onCylinder

lemma carry_reverseT (a : g.Toroidal) :
    pushFrame reverseT g.torusFrame = g.rev.torusFrame := by
  erw [reverseT, Skein.FramedCurve.pushesFrame_then, carry_flipT a, carry_halfT a.flip]
  rfl

end FramedRing
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
