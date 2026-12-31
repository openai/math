module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Rainbow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Shine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CellAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! Simultaneous deck extraction core.
Generic motor-data including Sky (pigment) and Sun (recovered charges with opposition).
`Skipper.deck`: generic deck. For its laws and the existence of
the data from realization and recovery, see Dawn.
For the local decks use also the **dry** pigment (vertical zero).
Here we establish that, for any choices of apartments on each horizontal
leaf, this gives a Canvas: on each such leaf a linear parameter on
a clear axis. Thus also paintable, also any two placements on a
single canvas. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

/-- The generic data used to extract a Mix: motor, pigments and cleared sun-rays. -/
structure Skipper [Full A] [Full S] [BandAPI A]
    (b : Spring J p F) (W : Set A.Place) (N : Type) where
  ribbon : J.Valid
  twin : Twin A
  neutral (x : PureWire c) : Bundle.Neutral (F x)
  gush : Gush W b.brook
  sound : b.Sound gush
  day : Day b.brook
  sun : Sun (F.push S.genT) N
  clear (n : N) (x : PureWire c) (r : ℝ) :
    Bundle.Clear (F x) (((sun.unit n).flag x).ge r)

namespace Skipper

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}
variable (s : Skipper b W N)

abbrev ink := s.sun.shine (s.day.sky s.gush)
abbrev deck := s.ink.deck (Spring.obs c W)

theorem mass (X) : len S.G (s.gush.motor.obj X) = X.mass :=
  s.gush.mass s.ribbon (fun _ _ => rfl) X

end Skipper

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}

namespace Skipper

open scoped NNReal

variable (s : Skipper b W N)

abbrev bearing (y : RayStar N) (X : PureWire c) : Score (Bundle.Cut (F X)) :=
  ((s.sun.put y).flag X).toScore

def mast (a : Apt N) (X : PureWire c) : Bundle.ClearAxis (F X) where
  pos := ((s.sun.unit a.pos).flag X).toScore
  neg := ((s.sun.unit a.neg).flag X).toScore
  opp := congrArg (fun j => (Assignment.flag j X).toScore) (s.sun.opp a.ne.symm)
  neutral := s.neutral X
  pos_L1 := ((s.sun.unit _).flag X).l2.l1
  neg_L1 := ((s.sun.unit _).flag X).l2.l1
  pos_clear := s.clear _ _
  neg_clear := s.clear _ _

theorem bearing_star (a : Apt N) (r) (X) :
    s.bearing (a.star r) X = (s.mast a X).point r := by
  unfold bearing Bundle.ClearAxis.point
  split_ifs with h
  · rw [Apt.star_of_nonneg _ h, s.sun.ray _ h]
    rfl
  · have k := le_of_not_ge h
    rw [Apt.star_of_nonpos _ k, s.sun.ray _ (neg_nonneg.mpr k)]
    rfl

theorem bearing_zero (X) : s.bearing 0 X = 0 := by
  rw [bearing, s.sun.zero]
  rfl

variable {K : Type}

local notation "Rk" => Rack I (A.boundCat W)

abbrev berth (_ : Skipper b W N) (x : Rk K) (hx : x.Valid c.timer (genKit W)) : S.Bundle :=
  b.bed (node x hx)

abbrev dry (x : Rk K) (hx : x.Valid c.timer (genKit W)) (y : K → RayStar N) :
    Score (s.berth x hx).Cut :=
  ((s.ink.pull (fun _ => 0) y).paint x hx).toScore

abbrev dry0 (x : Rk (RayStar N)) (hx : x.Valid c.timer (genKit W)) :=
  s.dry x hx id

theorem dry_place (x : Rk K) (hx : x.Valid c.timer (genKit W)) (q : ℝ≥0 → ℝ≥0) (y) :
    s.dry0 (x.place q y) hx = s.dry x hx y :=
  congrArg Score2.toScore ((s.ink.pull (fun _ => 0) id).paint_place q y x hx)

private theorem dust_leaf (y : K → RayStar N) (v) (c) :
    (s.ink.pull (fun _ => 0) y).vert v c = 0 := by
  apply Score2.ext
  change ((s.day.hour v).toScore.scale ↑(0 : ℝ≥0)).ge = _
  rw [NNReal.coe_zero, Score.scale_zero]
  rfl

theorem dry_flat (x : Rk (RayStar N)) (hx : x.Valid c.timer (genKit W)) (f : x.Flat) :
    s.dry0 x hx = 0 := by
  unfold dry0 dry
  rw [Ink.paint_flat _ 0 _ _ _ _ f, Ink.paint_zero]
  · rfl
  · funext v c; exact s.dust_leaf ..
  · exact s.sun.zero

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem canvas (y : V → K → RayStar N)
    (hy : ∀ k X, Bundle.Canvas (F X) (fun z => s.bearing (y z k) X))
    (x : Rk K) (hx : x.Valid c.timer (genKit W)) :
    (s.berth x hx).Canvas (fun z => s.dry x hx (y z)) := by
  induction x using Rack.ind with
  | one => exact Bundle.Canvas.zero _
  | hor _ _ k => exact hy k (Cable.wire ⟨_, _, hx⟩)
  | vert x e r =>
    let v : Jug (marks c (genKit W)) := ⟨x, e, hx⟩
    have j (z : V) : s.dry (.vert x e r) hx (y z) = 0 :=
      congrArg Score2.toScore (s.dust_leaf (y z) v r)
    rw [funext j]
    exact Bundle.Canvas.zero _
  | pair _ _ l r =>
    exact Bundle.Canvas.tensor (l hx.fst) (r hx.snd)

abbrev lay (a : K → Apt N) (z : K → ℝ) :=
  Deck.parking (fun i => (a i).star (z i))

theorem canvas_lay (x : Rk (Option K)) (hx : x.Valid c.timer (genKit W)) (a : K → Apt N) :
    (s.berth x hx).Canvas (fun z => s.dry x hx (lay a z)) := by
  apply s.canvas (lay a)
  rintro (_|k) X
  · change Bundle.Canvas _ (fun _ => s.bearing 0 X)
    rw [bearing_zero]
    exact .zero _
  · change Bundle.Canvas _ (fun z : K → ℝ => s.bearing ((a k).star (z k)) X)
    simp only [bearing_star]
    exact .axis _ (LinearMap.proj k : (K → ℝ) →ₗ[ℝ] ℝ)

variable [Nontrivial N]

theorem canvas_two (x : Rk K) (hx : x.Valid c.timer (genKit W)) (y y' : K → RayStar N) :
    ∃ F : (K → ℝ) → Score (s.berth x hx).Cut, (s.berth x hx).Canvas F ∧
      s.dry x hx y ∈ Set.range F ∧ s.dry x hx y' ∈ Set.range F := by
  choose a l r using fun k => RayStar.exists_apt (y k) (y' k)
  choose z l using l
  choose z' r using r
  let seat (z : K → ℝ) (k : K) := (a k).star (z k)
  refine ⟨_, s.canvas seat ?_ x hx, ⟨z, congrArg _ (funext l)⟩, ⟨z', congrArg _ (funext r)⟩⟩
  intro k X
  simp only [seat, bearing_star]
  exact .axis _ (LinearMap.proj k : (K → ℝ) →ₗ[ℝ] ℝ)

theorem paintable (x : Rk K) (hx : x.Valid c.timer (genKit W)) (y) :
    (s.berth x hx).Paintable (s.dry x hx y) := by
  obtain ⟨_, h, ⟨z, e⟩, -⟩ := s.canvas_two x hx y y
  exact e ▸ h.paintable z

omit [Nontrivial N] in
theorem bare (x : Rk K) (hx : x.Valid c.timer (genKit W)) (f : x.Bare) :
    (s.berth x hx).Neutral := by
  induction x using Rack.ind with
  | one => exact NeutralTensor.unit (R := S)
  | vert => exact False.elim f
  | hor => exact s.neutral (Cable.wire ⟨_, _, hx⟩)
  | pair _ _ l r => exact (l hx.fst f.1).tensor (r hx.snd f.2)

end Skipper

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
