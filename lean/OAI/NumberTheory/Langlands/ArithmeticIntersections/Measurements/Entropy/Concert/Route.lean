module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Books
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Arithmetic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Port background and record walls for N
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Concert

set_option autoImplicit false

open PF Arith Thin _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped PrimeCentral Ac
open Real (log)

open Rail Wide Horiz
open scoped NNReal

variable {N L : Type} [Nontrivial N] [Finite L]
  [VerticalSystem]

theorem add_score (B : Samples N) (r : Cluster N L)
    (z : r.Param) (hz : z.2 = 0) :
    r.support B z = r.grow B 1 * B.score (higher r.c 0) r.symbol z.1 := by
  unfold Cluster.support Cluster.grow Cluster.readAt
  rw [one_mul,one_smul,hz]
  rw [show r.s + z.1 = (fun i => r.s i + z.1 i) by rfl, B.score_add,
    ← mul_assoc, B.vert_mul, B.pull_mul, B.vert_score, B.pull_score]
  rfl


variable {R : Base} [SlopeTensor R.R] [∀ v : R.ground, v.val.Central]
  {r₀ : Roster R N} {S : Station r₀}
  {ap : Apt N} {I : Type} {r : I → Request}

namespace Route

variable (d : Input S ap r)

def scores (z : d.b.Param) :=
  ∏ g, S.samples.score (higher (d.b.r g).c 0) (d.b.r g).symbol (z g).1

theorem stats (z : d.b.Param) (hz : ∀ g, (z g).2 = 0) :
    d.stats z =
      S.samples.price ((d.left 1 * walls S.samples ap d.requests 1) *
        (∏ᶠ i, (d.requests i).record S.samples ap 1) * scores d z) := by
  unfold Input.stats Batch.price Batch.support
  congr 1
  rw [Finset.prod_congr rfl (fun g _ => add_score S.samples (d.b.r g) (z g) (hz g)),
    Finset.prod_mul_distrib]
  simp only [Input.left,Batch.grow,Input.enhanced,extensions,scores]
  ac_rfl

variable [Finite I]

theorem wall_supporting (t) :
    d.supporting t =
      (d.left t * walls S.samples ap d.requests t) *
        ∏ᶠ i, (d.requests i).test S.samples ap t := by
  let := Fintype.ofFinite I
  simp only [Input.supporting,Thin.read,finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,
    walls,mul_assoc]

theorem wall_measured :
    d.measured =
      (d.right 1 * walls S.samples ap d.requests 1) *
        ∏ᶠ i, (d.requests i).test S.samples ap 1 := by
  let := Fintype.ofFinite I
  simp only [Input.measured,Thin.read,finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,
    walls,mul_assoc]

/-- If wall records are already in the backgrounds,
these formulas simplify. -/
theorem absorb (h : Inscribed d.left ap d.requests)
    (k : Inscribed d.right ap d.requests) {t} (ht : 0 < t) :
    d.left t * walls S.samples ap d.requests t = d.left t ∧
    d.right t * walls S.samples ap d.requests t = d.right t :=
  ⟨h.absorb ht,k.absorb ht⟩

end Route


open Clips

/-- Backgrounds with split shifts for N. Together with ordinary
sensors and request letters, before imposing statistical budget. -/
structure Trains (R : Base) (ap : Apt N) (r : I → Request) where
  L : Type
  J : Type
  [l : Finite L]
  [j : Finite J]
  src : Shape
  tgt : Shape
  x : Car R L J src tgt
  y : Car R L J src tgt
  m : x.Seat N
  n : y.Seat N
  left : x.Valid m
  right : y.Valid n
  b : Batch N L
  requests : ∀ i, Signal (r i) L

attribute [instance] Trains.l Trains.j

namespace Trains

variable (z : Trains R ap r) (S : Station r₀)

def input : Input S ap r :=
  ⟨z.L,z.left.play,z.right.play,z.b,z.requests⟩

omit [Nontrivial N] [VerticalSystem] in
theorem valid [Compatible R.R] (w : Shelf r₀) {E : Finset Nat.Primes}
    (lx : z.x.Funded 0) (ly : z.y.Funded 0) (b : z.b.Valid)
    (g : Car.Link z.x z.y z.m z.n)
    (hg : g.toll w 0 ((E.card : ℝ)⁻¹).toNNReal ≤ 0) :
    (z.input S).Valid E := by
  refine ⟨z.left.integral lx,z.right.integral ly,?_,b⟩
  simpa using! g.restrict w _ _ z.left z.right 0 hg


theorem encode_left (t : ℝ) :
    (z.input S).left t =
      z.b.grow S.samples (fun a p i => z.x.localTag r₀ p i (z.x.scale z.m a)) t := by
  change z.b.grow _ (S.play z.left.play) t = _
  congr 2
  funext a p i
  apply Car.scale_localTag

theorem encode_right (t : ℝ) :
    (z.input S).right t =
      z.b.grow S.samples (fun a p i => z.y.localTag r₀ p i (z.y.scale z.n a)) t := by
  change z.b.grow _ (S.play z.right.play) t = _
  congr 2
  funext a p i
  apply Car.scale_localTag


end Trains

omit [Finite L] [Nontrivial N] [VerticalSystem] [SlopeTensor R.R]
    [∀ v : R.ground, v.val.Central] in
theorem unit_seat {J : Type} {α β : Shape} (x : Car R L J α β) (e : x.Seat N) :
    x.scale e 1 = e := by
  have h : e.format.map (Book.dilate 1) = e.format := by
    apply Tensor.Format.ext
    simp [Tensor.Format.map_eqAt,Book.dilate_one]
  simp [Car.scale,h]

end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
