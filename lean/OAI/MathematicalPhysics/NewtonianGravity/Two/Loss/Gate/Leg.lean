module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Domain
public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Slice
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.MiddleSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Odd
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt

/-!
# Continuing collinear passages

A leg is the section-change germ between two slices around a collinear
passage. This includes reflection symmetry; along the collinear plane
there is zero yaw. It has

* its even part (the map along that plane);
* its odd matrix on the normal bundle (`odd` from `Hol`), special affine
  when canonical forms on both slices are the standard ones.

Here we give an interface; in `Shore` we build the legs. There we'll
use as analytic launching slice one of

* the middle slice (`middle`),
* an Euler cut;

and as target slice a port shore. The latter can have less regularity at
the parabolic seam, but even there we can get a quasianalytic property
for the inverse leg (`ParaLeg.qa`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Filter Set Triple Euler Hol
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox
open Symp

structure Leg where
  f : JSect → Sect
  fee : JSect → Plane

namespace Leg

def even (L : Leg) (p : Plane) : Plane := (L.f (onCol p)).2
def time (L : Leg) (p : Plane) : ℝ := (L.fee (onCol p)).1

/-- Reflection through the axis. -/
def mirror (x : JSect) : JSect := (-x.1, -x.2.1, x.2.2)

lemma mirror_col (p : Plane) : mirror (onCol p) = onCol p := by simp [mirror, onCol_apply]

end Leg

abbrev Deck := JSect → RPt 2

structure IsLeg (m : M) (h : ℝ) (A B : Deck) (L : Leg) (p : Plane) : Prop where
  smooth : CAt ∞ L.f (onCol p)
  smoothFee : CAt ∞ L.fee (onCol p)
  hop : ∀ᶠ x in 𝓝 (onCol p), Hop m h (A x) (B (keepSpin L.f x)) (L.fee x)
  reflection : ∀ᶠ x in 𝓝 (onCol p), L.f (Leg.mirror x) = (-(L.f x).1, (L.f x).2)
  yaw : ∀ᶠ q in 𝓝 p, (L.fee (onCol q)).2 = 0

abbrev shore (H : Harbor) (m : M) (h : ℝ) := H.shore 2 .future m h

/-- Leg to a future shore and its inverse. -/
structure ToShore (m : M) (h : ℝ) (A : Deck) (H : Harbor) (L K : Leg) (p : Plane) :
    Prop where
  leg : IsLeg m h A (shore H m h) L p
  back : IsLeg m h (shore H m h) A K (L.even p)
  safe : ∀ᶠ x in 𝓝 (onCol p), H.safe 2 m h (keepSpin L.f x)
  left : ∀ᶠ x in 𝓝 (onCol p), K.f (keepSpin L.f x) = x.2 ∧ K.fee (keepSpin L.f x) = -L.fee x
  right : ∀ᶠ x in 𝓝 (onCol (L.even p)), L.f (keepSpin K.f x) = x.2

variable {m : M} {h : ℝ} {A B : Deck} {H : Harbor} {L K : Leg} {p : Plane}

namespace IsLeg

variable (l : IsLeg m h A B L p)
include l

lemma axis : (L.f (onCol p)).1 = 0 := by
  have e := l.reflection.self_of_nhds
  rw [Leg.mirror_col] at e
  vector [e]

lemma col : L.f (onCol p) = (0, L.even p) := Prod.ext l.axis rfl

lemma keep : keepSpin L.f (onCol p) = onCol (L.even p) := Prod.ext rfl l.col

lemma pass : Pass m h (A (onCol p)) (B (onCol (L.even p))) (L.time p) := by
  have g := l.hop.self_of_nhds
  rw [l.keep, show L.fee (onCol p) = (L.time p, 0) from Prod.ext rfl l.yaw.self_of_nhds] at g
  exact hop_zero_iff.mp g

lemma even : CAt ∞ L.even p := by
  unfold Leg.even; cd [l.smooth]

lemma time : CAt ∞ L.time p := by
  unfold Leg.time; cd [l.smoothFee]

lemma spin : CAt ∞ (keepSpin L.f) (onCol p) := by unfold keepSpin; cd [l.smooth]

lemma diff : DifferentiableAt ℝ L.f (onCol p) := l.smooth.differentiableAt (by decide)

lemma tendsto : Tendsto (keepSpin L.f) (𝓝 (onCol p)) (𝓝 (onCol (L.even p))) :=
  l.keep ▸ l.spin.continuousAt

lemma eventually : ∀ᶠ q in 𝓝 p, IsLeg m h A B L q := by
  have t := onCol.continuous.continuousAt (x := p)
  filter_upwards [t.eventually l.smooth.eventually, t.eventually l.smoothFee.eventually,
    t.eventually l.hop.eventually_nhds, t.eventually l.reflection.eventually_nhds,
    l.yaw.eventually_nhds] with q a b c d e
  exact ⟨a, b, c, d, e⟩

lemma collinear : ∀ᶠ q in 𝓝 p, (L.f (onCol q)).1 = 0 := l.eventually.mono fun _ x => x.axis

variable {n k : ℕ∞ω} (a : SliceAt n m h (portForm 2) A (onCol p))
  (b : SliceAt k m h (portForm 2) B (onCol (L.even p)))
include a b

lemma preserves : ∀ᶠ x in 𝓝 (onCol p),
    Preserves (portForm 2) (portForm 2) (leafD L.f x) := by
  filter_upwards [a.eventually, l.tendsto.eventually b.eventually, l.smooth, l.smoothFee,
    l.hop.eventually_nhds] with x a b f g s
  have t : ContinuousAt (fun y => (x.1, y)) x.2 := continuousAt_const.prodMk continuousAt_id
  exact a.preserves (f.continuousAt.comp t) b (g.continuousAt.comp t) (t.eventually s)

lemma special : Special (odd L.f p) :=
  special_odd l.diff l.collinear (l.preserves a b).self_of_nhds

end IsLeg

namespace ToShore

variable (l : ToShore m h A H L K p)
include l

lemma safeCol : H.safe 2 m h (onCol (L.even p)) :=
  l.leg.keep ▸ l.safe.self_of_nhds

lemma eventually : ∀ᶠ q in 𝓝 p, ToShore m h A H L K q := by
  have t := onCol.continuous.continuousAt (x := p)
  have e := l.leg.even.continuousAt
  filter_upwards [l.leg.eventually, e.eventually l.back.eventually,
    t.eventually l.safe.eventually_nhds, t.eventually l.left.eventually_nhds,
    (onCol.continuous.continuousAt.comp e).eventually l.right.eventually_nhds]
    with q a b c d e
  exact ⟨a, b, c, d, e⟩

lemma back_even : K.even (L.even p) = p ∧ K.time (L.even p) = -L.time p := by
  have t := l.left.self_of_nhds
  rw [l.leg.keep] at t
  exact ⟨congrArg Prod.snd t.1, congrArg Prod.fst t.2⟩

lemma right_even : ∀ᶠ q in 𝓝 (L.even p), L.even (K.even q) = q := by
  filter_upwards [l.back.eventually, onCol.continuous.continuousAt.eventually l.right]
    with q k e
  rw [k.keep] at e
  exact congrArg Prod.snd e

lemma odd_back : odd K.f (L.even p) * odd L.f p = 1 := by
  rw [← odd_comp l.leg.diff l.leg.col l.back.diff l.back.collinear]
  exact odd_eq_one ((show DifferentiableAt ℝ K.f (keepSpin L.f (onCol p)) from
    l.leg.keep.symm ▸ l.back.diff).comp _ (diff_keepSpin l.leg.diff))
    (l.left.mono fun _ e => congrArg Prod.fst e.1)

end ToShore

/-! ## Interface: legs from middle slices -/

/-- At a parabolic half-gate. -/
structure ParaLeg (m : Wedge) (D M : Wall) (h : ℝ) (H : Harbor) (L K : Leg)
    (p : Plane) : Prop extends ToShore m h (m.middle M h) H L K p where
  binding : (L.even p).1 = 0
  pos : 0 < L.time p
  classify : ∀ᶠ q in 𝓝 p,
    (Marked m D M h q ↔ (L.even q).1 ≤ 0) ∧
    (HalfPara m D M h q ↔ (L.even q).1 = 0) ∧
    ((L.even q).1 < 0 →
      Hyper m D M h q ∧ action m D M h q = (L.even q).1 + binaryAction D.split m h 0)
  qa (r : Harbor.Relabel) : H.FromEnd m h .future r →
    QA 3 (keepSpin K.f ∘ r.label) (0, 0, (L.even p).2)

/-- This interface includes discreteness of double-parabolic gates. -/
structure ShoreSpec : Prop where
  hyper {m : Wedge} {D M h p} (hm : m.Pos) (g : Hyper m D M h p) :
    ∃ (H : Harbor) (L : ℝ → Leg), H.split = D.split ∧ H.IsWave ∧
      AnalyticAt ℝ (fun u : ℝ × JSect => (L u.1).f u.2) (h, onCol p) ∧
      ∀ᶠ x in 𝓝 (h, p),
        IsLeg m x.1 (m.middle M x.1) (shore H m x.1) (L x.1) x.2 ∧
        (∀ᶠ y in 𝓝 (onCol x.2), H.safe 2 m x.1 (keepSpin (L x.1).f y)) ∧
        ((L x.1).even x.2).1 = action m D M x.1 x.2
  para {m : Wedge} {D M h p} (hm : m.Pos) (hh : h < 0)
    {H : Harbor} (hs : H.split = D.split) (hp : H.ParaAt m h)
    (g : HalfPara m D M h p) :
    ∃ L K, ParaLeg m D M h H L K p
  isolated {m : Wedge} {D M h p} (hm : m.Pos) (hh : h < 0)
    (hc : IsCompact (doubles m D M h)) (g : p ∈ doubles m D M h) :
    ∀ᶠ q in 𝓝 p, q ∈ doubles m D M h → q = p

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
