module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Shared hypotheses for pulse-array estimates

We recall the setting in the deep regime; use a `Spot` at a single set
of parameters, or a `Sweep` to track continuous families.

* `PairAPI`: interface to the adjacent and transverse pair estimates of
  Ml3 (with cone clipping as in Xj). Stated for encounters in `Window`,
  so as to include in particular the reference-ray encounters in Mm1.
* Interior shape (`StrongInset`, `WeakInset`) near the pulse sites —
  shared between the pulse construction and shell estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Dome
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Cyl SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

variable [Zoom] [Depth] [Bench]

/-! ## Chart hypotheses -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spot.venue [Early] [Brief] {d : Hy Kit} (hd : Spot d) :
    Venue d where
  prism := hd.prism
  ready := hd.ready
  period_eq := hd.period_eq
  count := by
    cases hw : weak
    · simpa only [countCost, hw, Bool.false_eq_true, ↓reduceIte] using hd.count
    · simpa only [countCost, hw, ↓reduceIte] using (hd.weakBase hw).count.mono mac_subp
  spaced := hd.spaced

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Sweep.stage [Early] [Brief] {a : Hy Lot} (ha : Sweep a) :
    Stage a :=
  ⟨fun hp => (ha.spot hp).venue, ha.steady 0, ha.thread⟩

/-! ## Pair estimates -/

/-- Encounter in the (width 7/2) charts with negligible labels. -/
structure Encounter (d : Hy Kit) (i j : Hy Lift) (x : Hy (V 4)) : Prop where
  left : Ev (Window d i x)
  right : Ev (Window d j x)
  thin_left : thin d i x ≺[poly] 1
  thin_right : thin d j x ≺[poly] 1

/-- Cone normals pair transversally. -/
structure Across (d : Hy Kit) (i j : Hy Lift) (x : Hy (V 4)) : Prop where
  left : age d i x ≐[poly] 1
  right : age d j x ≐[poly] 1
  cross {h k : Hy Half} (hi : Ev (Cone d i h x)) (hj : Ev (Cone d j k x)) :
    bil (met d.g x)⁻¹ (reed d i h x) (reed d j k x) ≐[poly] 1

/-- Quantitative near alignment. Here i is F, j is N. The F pulse
has ordinary radius and encounters along its aiming half. -/
structure AlignedPair (d : Hy Kit) (i j : Hy Lift) (x : Hy (V 4)) : Prop where
  adj : Ev (Adj d i j)
  cone : Ev (AimCone d i j x)
  ord : age d i x ≐[poly] 1
  thin_age : thin d i x ≲[poly] age d j x
  sky : angle d i j x ^ 2 ≲[poly] age d j x * (thin d i x + thin d j x)
  error {k : Hy Half} (hj : Ev (Cone d j k x)) :
    ∃ c : Hy ℝ, c ≐[poly] 1 ∧
      ‖reed d i (aim d i j).half x - c • reed d j k x‖ ^ 2 ≲[poly]
        (thin d i x + thin d j x) / age d j x

omit [Zoom] [Depth] [Bench] in
class PairAPI : Prop where
  across [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief]
      {d : Hy Kit} (hd : Spot d) {i j : Hy Lift} {x : Hy (V 4)}
      (h : Encounter d i j x) (ho : Ev (Off d i j)) :
    Across d i j x
  aligned [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief]
      {d : Hy Kit} (hd : Spot d) {i j : Hy Lift} {x : Hy (V 4)}
      (h : Encounter d i j x) (ha : Ev (Adj d i j)) :
    AlignedPair d i j x ∨ AlignedPair d j i x

/-! ## The field in the small site charts -/

local notation "H" => EAlg.Ten ℝ

/-- Frame-slot error relative to the slot model at exact synthetic
coordinates of the point in the chart. -/
def inset : Hy (Kit → Lift → Fabric → Fabric → Fabric) :=
  fun d i f w x => readout d i x *ᵥ f x - w (r⁻¹ • Bench.back d i x)

/-- Measured near strong sites ≲ r. -/
def StrongInset (d : Hy Kit) (f : Hy (Fans H)) (w : Hy (ℕ → Fabric)) : Prop :=
  ∀ {i : Hy Lift} {x : Hy (V 4)}, Ev (View d i x) → age d i x ≲[poly] r →
    Optic.RawJet poly r r (inset d i (f i) (w i.1)) x

/-- Just the linear profile. -/
def tinyKey : Hy (Kit → ℕ → Fabric) :=
  fun d j => d.weakAmp r j • Profile.wave (d.profile j)

/-- Larger flattening region near big weak sites. -/
structure WeakInset (d : Hy Kit) (f : Hy (Fans H)) (w : Hy (ℕ → Fabric)) : Prop where
  big {i : Hy Lift} {x : Hy (V 4)} (hb : Ev (d.big i))
      (hi : Ev (View d i x)) (hx : age d i x ≲[poly] r ^ (0.30 : ℝ)) :
    Optic.RawJet poly (r ^ (1.5 : ℝ) * age d i x + r ^ 2) r
      (inset d i (f i) (w i.1)) x
  tiny {i : Hy Lift} {x : Hy (V 4)} (ht : Ev (i.1 ∈ d.tiny))
      (hi : Ev (View d i x)) (hx : age d i x ≲[poly] r) :
    Optic.RawJet poly (r ^ 2) r (inset d i (f i) (tinyKey d i.1)) x

/-! ## Splitting tiny sites -/

/-- Slots of the indicated type only. -/
def sectionOf {E : Type*} [Zero E] (tiny : Bool) (d : Kit) (f : Fans E) : Fans E :=
  fun i => if decide (i.1 ∈ d.tiny) = tiny then f i else 0

abbrev smallSlots {E : Type*} [Zero E] := sectionOf (E := E) true
abbrev largeSlots {E : Type*} [Zero E] := sectionOf (E := E) false

variable {d : Hy Kit}

protected lemma Plays.sectionOf {E : Type*} [Zero E] {f : Hy (Fans E)}
    (hf : Plays d f) (t : Bool) : Plays d (sectionOf t d f) :=
  hf.mono fun h i x hx => (h i x hx).mono fun _ hy => by
    dsimp only [sectionOf]; split
    · exact hy
    · rfl

lemma Plays.chorus_slots [Early] [Slow] [Brief] {E : Type*} [AddCommMonoid E]
    {f : Hy (Fans E)} (hf : Plays d f) (hd : Venue d) :
    Ev (chorus f = chorus (largeSlots d f) + chorus (smallSlots d f)) := by
  filter_upwards [(hf.sectionOf false).chorus_add hd (hf.sectionOf true)] with _ h
  dsimp only [largeSlots, smallSlots]; rw [← h]
  apply congrArg chorus; funext i x
  by_cases hi : i.1 ∈ d.tiny <;> simp [sectionOf, hi]

variable {f : Hy (Fans H)} {A : Hy ℝ}

protected lemma Mold.sectionOf_intro (t : Bool) (hf : Plays d f)
    (h : ∀ {i : Hy Lift} {x : Hy (V 4)}, Ev (decide (i.1 ∈ d.tiny) = t) → Ev (View d i x) →
      Fluted d i x (A * r / age d i x) (fun _ => f i)) :
    Mold d A (sectionOf t d f) where
  plays := (hf.sectionOf t).nil
  slot {i x} hi := by
    by_cases ht : Ev (decide (i.1 ∈ d.tiny) = t)
    · apply (h ht hi).congr
      filter_upwards [ht] with _ ht
      exact .of_forall (fun _ => by dsimp only [sectionOf]; rw [ite_eq_left ht])
    · apply Fluted.zero.congr
      filter_upwards [ev_not.mpr ht] with _ ht
      exact .of_forall (fun _ => by dsimp only [sectionOf]; rw [ite_eq_right ht]; rfl)

protected lemma Mold.slots (hf : Mold d A f) (t : Bool) :
    Mold d A (sectionOf t d f) :=
  Mold.sectionOf_intro t hf.support fun _ => hf.slot

/-- weak slot sizes and shape -/
structure WeakMold (d : Hy Kit) (f : Hy (Fans H)) : Prop where
  mold : Mold d √r f
  small : Mold d (r ^ (1.463 : ℝ)) (smallSlots d f)

lemma WeakMold.large (hf : WeakMold d f) :
    Mold d √r (largeSlots d f) :=
  hf.mold.slots false

variable [Early] [Slow] [Brief]

lemma Mold.off_sites (hf : Mold d A f) (hd : Venue d) {x : Hy (V 4)} (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (d.has i) → rad x ≲[poly] ‖x - (d.vertex i).x‖) :
    Optic.RawJet poly (A * r) r (chorus f) x := by
  apply (hf.plays.joint_poly hd hx _).solo
  intro i hi
  have p := hd.sight hi
  exact (p.thin_boost subp_poly (hf.slot hi).size_poly).mono
    (by ugrow [p.ticks, p.displacement_age, subp_poly, h i p.has])

end Dome

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
