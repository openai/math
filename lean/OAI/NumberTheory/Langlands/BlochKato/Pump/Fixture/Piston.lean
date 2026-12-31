module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Rebate
import Mathlib.Tactic.LinearCombination

/-!
# Activation to concavity

A `Piston` assigns an activation to a port (band, state and gate field),
realizing its pairing contribution to the station potential. We zoom
to translate stationarity to the quantitative regime appropriate for
joint activations (transfer). The bias is needed to employ activations
by positive score thresholds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A A' : Lab finiteKit} {P : Spool B}

namespace Fixture

variable {X : Type*} [PseudoMetricSpace X]
variable {R : Fixture P X} {s : Scale} {k : Patrol B A} {δ : ℝ}
  {p : R.Frame A} {z x : State P.Y A} {f : Concave X}

structure Piston (R : Fixture P X) where
  zoom : Scale → X → X
  bias : Scale → X → ℝ
  fire {A : _} : R.Frame A → Scale → (b : Band B) → State P.Y A →
    (b.Cell → Gate A A) → Pulse X

/-- Exponent of the activation rate. -/
def tempo (i : Bool) : ℤ := if i then -100 else -10

def axis (D : DegreePair X) (i : Bool) : Concave X := if i then D.v else D.h

namespace Piston
variable [Zero X] (L : Piston R)

/-- Zoom amounts to adding a constant and then scaling by `s (-10)`. -/
structure Zoom : Prop where
  center {A : _} (p : R.Frame A) (s x) : L.bias s (R.draw p x) = 0
  continuous (s : Scale) : Continuous fun y => -(s (-10) * L.bias s y)
  affine (s : Scale) : GeoConcaveOn Set.univ (fun y => -(s (-10) * L.bias s y))
  surj s : Function.Surjective (L.zoom s)
  zoom_norm s y :
    dist 0 (L.zoom s y)^2 =
      s (-10)^2 * (dist 0 y ^ 2 + 2 * L.bias s y + (s 2/2)^2)
  value s y :
    L.bias s (L.zoom s y) = s (-10) * (L.bias s y + (s 2/2)^2)
  zoom_dom s y : L.zoom s y ∈ R.free.dom ↔ y ∈ R.free.dom
  h s y : y ∈ R.free.dom → R.free.h (L.zoom s y) = s (-10) * R.free.h y
  v s y : y ∈ R.free.dom → R.free.v (L.zoom s y) = s (-10) * R.free.v y
  pair {A : _} (p : R.Frame A) (s i d y x) :
    R.pair i d (L.zoom s y) (R.draw p x) = s (-10) * R.pair i d y (R.draw p x)

structure Fires (p : R.Frame A) (s : Scale) (i : Bool)
    (b : Band B) (x : State P.Y A) (g : b.Cell → Gate A A) : Prop where
  test : (L.fire p s b x g).Test (axis R.free i) (s (tempo i+2)) (s (-1000))
  signal y : (L.fire p s b x g).signal y =
    s (tempo i) * (R.focus p b x g y + L.bias s y)

/-- The activation works at any one port. -/
structure Working : Prop extends R.Basis, L.Zoom where
  nonpos (i y) : y ∈ R.free.dom → axis R.free i y ≤ 0
  fires {A : _} (p : R.Frame A) {s i} {b : Band B} (hot : b.Hot s i)
    {x} (hx : P.Fine x (2*s 1)) (g) : L.Fires p s i b x g

/-! ## Average input activation -/

def shot (p : R.Frame A) (s : Scale) (k : Patrol B A) (z x : State P.Y A)
    (a : k.I × Option Bool) : Pulse X :=
  L.fire p s (k.band a.1) (pick z x a.2) (k.fire a.1 a.2)

def signal (p : R.Frame A) (s : Scale) (k : Patrol B A) (δ : ℝ)
    (z x : State P.Y A) (y : X) : ℝ :=
  (k.law δ).expect fun a => (L.shot p s k z x a).signal y

structure Current (p : R.Frame A) (s : Scale) (k : Patrol B A) (δ : ℝ)
    (z x : State P.Y A) (H : Concave X) : Prop where
  input a : (L.shot p s k z x a).Test R.free.h (s (-8)) (s (-1000))
  avg : Adds R.free.h (L.signal p s k δ z x) H
  val y : L.signal p s k δ z x y = s (-10) * (R.aim p k δ z x y + L.bias s y)

variable {L} {H : Concave X}

lemma Working.current (h : L.Working) (k0 : k.Ready s δ)
    (hz : P.Fine z (2*s 1)) (hx : P.Fine x (2*s 1)) (p) :
    ∃ H, L.Current p s k δ z x H := by
  have fine (o) : P.Fine (pick z x o) (2*s 1) := by cases o <;> assumption
  have t (a : k.I × Option Bool) :=
    h.fires p (k0.hot a.1) (fine a.2) (k.fire a.1 a.2)
  refine ⟨_,fun a => (t a).test,Pulse.average (k.law δ) (fun a => (t a).test),?_⟩
  intro y
  have w := (k.law δ).expect_congr fun a _ => (t a).signal y
  rw [expect_const_mul,expect_add,expect_const] at w
  exact w

lemma Working.creates (h : L.Working) : R.Creates := by
  intro s A k δ k0 z x hz hx p
  obtain ⟨_,c⟩ := h.current k0 hz hx p
  exact c.avg.spring (s.pos _) (h.continuous _) (h.affine _) (fun y => by rw [c.val]; ring)

lemma Zoom.focus (h : L.Zoom) (p : R.Frame A) (s b x g y) :
    R.focus p b x g (L.zoom s y) = s (-10) * R.focus p b x g y := by
  simp only [Fixture.focus,h.pair,expect_const_mul]

lemma Fires.value {i b x g}
    (e : L.Fires p s i b x g) (h : L.Zoom) (y : State P.Y A) :
    (L.fire p s b x g).signal (L.zoom s (R.draw p y)) =
      s (tempo i) * s (-10) * (R.focus p b x g (R.draw p y) + (s 2/2)^2) := by
  rw [e.signal,h.focus,h.value,h.center]
  ring

lemma Current.zoom (c : L.Current p s k δ z x H) (h : L.Zoom)
    (w : R.Pot p s k δ z x f) {y} (hy : y ∈ R.free.dom) :
    H (L.zoom s y) + R.free.v (L.zoom s y) =
      s (-10)^2 * (f y + L.bias s y + (s 2/2)^2) := by
  rw [c.avg.val _ (c.avg.dom.symm ▸ ((h.zoom_dom ..).mpr hy).1), c.val,
    w.val _ (w.dom.symm ▸ hy),h.h _ _ hy,h.v _ _ hy,h.value]
  simp only [aim,h.focus,expect_const_mul]
  have t := s.pos (-10)
  field_simp
  ring

/-! ## Zooming a hit -/

/-- After zooming, stationarity transfers to the sum with the activated
horizontal potential; also the radial estimate transfers (using centering). -/
lemma Current.settle [CAT0 X] [CompleteSpace X]
    (c : L.Current p s k δ z x H) (h : L.Working)
    (a : R.Hit s k δ z x (s (-1000))) :
    let y := L.zoom s (R.draw p x)
    Settled H R.free.v y (s (-900)) ∧
    dist 0 y ^ 2 ≤ H y + R.free.v y + s (-300) ∧
    dist 0 y ≤ s 2 := by
  have m := h.dom p a.fine
  have n := (h.zoom_dom s _).mpr m
  have d : s.Cap 2 (dist 0 (R.draw p x)) := by
    rw [h.norm_draw,dist_comm]
    exact (s.two.mul (s.cap _)).lower (h.norm a.fine) dist_nonneg
  have t := (s.cap (-10)).sq
  obtain ⟨f,w,r⟩ := a.root p
  refine ⟨⟨c.avg.dom.symm ▸ n.1,n.2,?_⟩,?_,?_⟩
  · rw [show H.dom ∩ R.free.v.dom = R.free.dom by rw [c.avg.dom]; rfl]
    intro y hy
    obtain ⟨u,rfl⟩ := h.surj s y
    replace hy := (h.zoom_dom ..).mp hy
    rw [c.zoom h.toZoom w hy,c.zoom h.toZoom w m,h.zoom_norm,h.zoom_norm]
    have b := (t.mul (s.cap (-1000))).atMost (-900)
    linear_combination s (-10)^2 * r.bound (w.dom.symm ▸ hy) + b
  · have zero := w.mem h.toBasis (h.zero _)
    rw [h.origin] at zero
    rw [c.zoom h.toZoom w m,h.zoom_norm,h.center]
    have b := (t.mul (s.cap (-400))).atMost (-300)
    linear_combination s (-10)^2 * (r.lower zero (w.zero h.toBasis) + error (d.widen _)) + b
  · refine s.sqrt_le (n := 4) ?_ _
    rw [h.zoom_norm,h.center,mul_zero,add_zero]
    exact (t.mul (d.sq.add (s.cap _).half.sq)).atMost _

end Piston
end Fixture
end OAI.NumberTheory.Langlands.BlochKato.Pump
