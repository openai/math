module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Cloth
public import OAI.NumberTheory.Langlands.SeamRecovery
public import OAI.NumberTheory.Langlands.LabelCat.LabelSensor
public import OAI.NumberTheory.Langlands.LMS.Section
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Point realization in recovered film geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Patchwork ProbabilityTheory Epoch
open Filter
open scoped SG

section

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf D)} [L.Law]

namespace Stand

variable (w : Stand L r) (k : w.film.price.Recovery)

def point (A : Row L.cat) (x : r.Clip A.lLab.flat) : k.S A :=
  k.map (w.scan A x)

def mark (S : Shelf D) (x : r.Clip S.flat) : k.S (L.sensorRow S) :=
  w.point k _ x

structure Scans : Prop where
  admissible (A : Row L.cat) {x : r.Clip A.lLab.flat} (hx : r.Tame norming x) :
    (w.slate A x).Admissible
  bound (A : Row L.cat) {x y : r.Clip A.lLab.flat} {v} (hx : r.Tame norming x)
      (hy : r.Tame norming y) (h : r.Curve norming x y v)
      (J : ℝ) (hJ : 0 < J) :
    w.film.price.Q (w.scan A x) (w.scan A y) J = Real.exp (v / (2 * J ^ 2))
  blank (A : Row L.cat) :
    w.point k A r.blank = 0
  rank (A : Row L.cat) {x : r.Clip A.lLab.flat} (hx : r.Tame norming x)
      :
    rk (w.point k A x) = 0
  dist_sq (A : Row L.cat) {x y : r.Clip A.lLab.flat} {v} (hx : r.Tame norming x)
      (hy : r.Tame norming y) (h : r.Curve norming x y v) :
    dist (w.point k A x) (w.point k A y) ^ 2 = v
  prod (S T : Shelf D) {x : r.Clip S.flat} {y : r.Clip T.flat}
      (hx : r.Tame norming x) (hy : r.Tame norming y) :
    k.S.act (L.sensorMul S T) (k.S.mul (w.mark k S x) (w.mark k T y)) =
      w.mark k (S ⋄₉ T) (bothClip x y)
  gate {S T : Shelf D} (g : GA S T) {x : r.Clip S.flat} {y : r.Clip T.flat}
      (hx : r.Tame norming x) (hy : r.Tame norming y)
      (e : ∀ᶠ s in haze.f, (y s).pull (g.rep s) = x s) :
    k.S.act (L.sensorMap g) (w.mark k S x) = w.mark k T y
  hearth (t : D → ℝ) (ht : 0 ≤ t) :
    ∃ z : k.S.Section, ∀ A, z A = w.point k A (r.oven A.lLab t)
  gauss (B : Belt D) (X : Lab finiteKit) {x y : D → r.Clip (fun _ => X)} {v : D → ℝ}
      (hx : ∀ d, r.Tame (fun _ => 1) (x d)) (hy : ∀ d, r.Tame (fun _ => 1) (y d))
      (h : ∀ d, r.Curve (fun _ => 1) (x d) (y d) (v d))
      (h' : ∀ d, r.Curve (fun _ => 1) (y d) (x d) (v d)) :
    let a := w.mark k (B.register X) (belt B X x)
    let b := w.mark k (B.register X) (belt B X y)
    displacement a b = gaussianReal 0 (dist a b ^ 2).toNNReal

end Stand

end

class ScanAPI : Prop where
  scans {rawFog : UFrame ℕ} [RawFree rawFog]
      {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D] {r : Epoch p N}
      {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
      (tame : ∀ S : Shelf D, ∀ t : D → ℝ, 0 ≤ t → r.Tame norming (r.oven S t))
      (w : Stand L r) (valid : w.Valid) (lawful : w.film.Lawful)
      (res : w.film.Results) (k : w.film.price.Recovery) :
    w.Scans k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
