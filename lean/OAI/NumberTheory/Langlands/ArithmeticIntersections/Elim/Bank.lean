module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Cash
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Refresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeCriterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub.Packed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.HNMatch

/-!
# Conditioning step one: prepare the bank

First annex the pivot wire. Then refresh to make the tilt real,
getting ready for local conditioning.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith
open scoped Ac

variable {O : Arith} [Spectator.PriceAPI] [Trust O]
variable {I : O.B → Type} {x : Run I} {A B C : O.B}

/-- Refresh after annexing B. -/
structure Stage (b : Pivot x.trial B) (k : Hub O) (Q : k.R.Bundle) where
  ι : Type
  U : UFrame ι
  ci : U.CI
  f : Hub.Fresh U x.toHub (x.box B) b.tilt k Q

theorem stage_exists {Z : Zone O} (h : Z.Refresh) (hx : Z x.toHub)
    (b : Pivot x.trial B) :
    ∃ k : Hub O, Z k ∧ ∃ Q, Nonempty (Stage b k Q) := by
  have u : b.tilt.Uses (x.box B).Rational :=
    fun i hi => (Bundle.d_ne_bot ..).mp (x.trial.rational (b.uses i hi))
  obtain ⟨ι, U, hc, k, hk, Q, ⟨f⟩⟩ := h _ hx (x.box B) b.tilt u
  exact ⟨k, hk, Q, ⟨ι, U, hc, f⟩⟩

namespace Stage

variable {b : Pivot x.trial B} {k : Hub O} {Q : k.R.Bundle}
variable (s : Stage b k Q)

/-- Place an old cut (including the pivot wire) at the bank. -/
def place (z : x.W.pred (B ⊗ₒ A)) : k.Cut Q.gen A :=
  s.f.lift ((Tile.pack x.F x.gen B A).symm z)

/-- Transfer from the original trial to the bank. -/
@[expose] def move (p : x.W.pred A) : k.Cut Q.gen A :=
  s.place (x.W.ten.lcyl B p)

/-- Seeds at the bank. -/
@[expose] def seeds : Tile.Sheet k.F I Q.gen :=
  fun i => s.move (x.seed i)

theorem slope_ge (r : EReal) : Q.hn.geE r = s.f.bare (b.slope.geE r) := by
  induction r with
  | bot => rw [Score.geE_bot, Score.geE_bot, s.f.bare_top]
  | top => rw [Score.geE_top, Score.geE_top, s.f.bare_bot]
  | coe t =>
    rw [Score.geE_coe, Score.geE_coe]
    apply Degree.match_ge s.f.profit (s.f.rank _)
    rw [Degree.add_apply, CutTilt.degree_apply]
    exact s.f.d_bare _

include s in
theorem mass (v : Slab) : k.mass Q v = b.mass v := by
  simp only [Hub.mass, Pivot.mass, s.slope_ge, s.f.rank]

theorem cyl (A : O.B) (r : EReal) :
    s.place (x.W.ten.cyl A (b.slope.geE r)) = k.high Q A r := by
  have e : x.W.ten.cyl A (b.slope.geE r) = _ :=
    x.cyl_pack (B := B) (K := x.gen) A (b.slope.geE r)
  rw [place, Hub.high, s.slope_ge, e, OrderIso.symm_apply_apply]
  exact s.f.cyl_bare ..

theorem pass_place (z : x.W.pred (B ⊗ₒ A)) :
    s.f.L.rel (fun _ => (Tile.pack x.F x.gen B A).symm z) (s.place z) :=
  s.f.pass _

theorem pass_move (p : x.W.pred A) :
    s.f.L.rel (fun _ => Tile.annex x.F B p) (s.move p) :=
  s.pass_place _

theorem pass_seed :
    s.f.L.Pass (fun _ => fun i => Tile.annex x.F B (x.seed i)) s.seeds :=
  fun i => s.pass_move (x.seed i)

theorem mono {z z' : x.W.pred (B ⊗ₒ A)} (le : z ≤ z') : s.place z ≤ s.place z' :=
  s.f.L.mono (s.pass_place _) (s.pass_place _) (fun _ => (OrderIso.monotone _) le)

theorem sends (g : Mor A C) (p : x.W.pred A) (q : x.W.pred C)
    (hp : x.W.map g p ≤ q) :
    (k.plates Q.gen).map g (s.move p) ≤ s.move q :=
  s.f.L.mono (s.f.L.map g (s.pass_move p)) (s.pass_move q)
    (fun _ => (Tile.regular_annex ..).sends g hp)

theorem move_cyl (C : O.B) (p : x.W.pred A) :
    s.move (x.W.ten.cyl C p) = (k.ten Q.gen).cyl C (s.move p) :=
  s.f.L.eq (s.pass_move _) (s.f.L.cyl C (s.pass_move p))
    (fun _ => (Tile.regular_annex ..).cyl C p)

theorem fits {p : x.W.pred A} (hp : x.Fits p) :
    Tile.Fits k.F x.plan s.seeds (s.move p) :=
  s.f.L.fits s.pass_seed (s.pass_move p) (fun _ => hp.annex B)

variable (z : x.W.pred (B ⊗ₒ A))

theorem tail (r : EReal) :
    k.tail Q (s.place z) r = b.tail z r := by
  rw [Hub.tail, ← s.cyl]
  have hz := s.f.L.rank (s.f.L.inf (s.pass_place z) (s.pass_place (x.W.ten.cyl A (b.slope.geE r))))
  rw [tendsto_nhds_unique hz tendsto_const_nhds]
  rw [← Tile.rk_pack x.F _, OrderIso.map_inf, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  rfl

theorem rank : rk (s.place z) = rk z := by
  rw [tendsto_nhds_unique (s.f.L.rank (s.pass_place z)) tendsto_const_nhds,
    ← Tile.rk_pack x.F _, OrderIso.apply_symm_apply]

theorem pair : k.pair Q (s.place z) = b.pair z := by
  simp only [Hub.pair, Pivot.pair, s.tail, s.rank]

theorem cells (v : Slab) : k.cells Q v (s.place z) = b.bin v z := by
  rw [Hub.cells, funext (s.tail z), Pivot.bin]

theorem d (a : (Symbols.trivial O.B).sym A) :
    b.cylDegree a z ≤ k.d Q (s.place z) := by
  let e := Tile.pack x.F x.gen B A
  let p := e.symm z
  apply le_trans _ (s.f.d_lift p)
  have he : z = Tile.pack x.F x.gen B A p := (e.apply_symm_apply z).symm
  rw [Pivot.cylDegree, Pricing.tilt, Degree.add_apply, CutTilt.degree_apply, he]
  exact Eq.le (congrArg₂ (· + ·) (x.d_pack x.H.obj p)
    (congrArg _ (x.bonus_pack b.tilt p)))

theorem finite (a : (Symbols.trivial O.B).sym A) (hz : x.price.Rational z) :
    b.cylDegree a z ≠ ⊥ :=
  (x.price.rational_iff_tilt_ne_bot _ _ _).mp hz

theorem rat (hz : x.price.Rational z) : k.Rat Q (s.place z) := by
  let a := (Symbols.trivial O.B).base A
  exact ((bot_lt_iff_ne_bot.mpr (finite (b := b) z a hz)).trans_le (s.d z a)).ne'

theorem d_real (a : (Symbols.trivial O.B).sym A) (hz : x.price.Rational z) :
    (b.cylDegree a z).toReal ≤ (k.d Q (s.place z)).toReal :=
  EReal.toReal_le_toReal (s.d z a) (finite z a hz)
    ((k.obj Q A).degree.ne_top _)

private theorem seed_gain (i : I A) :
    0 ≤ b.gain (x.seed i) := by
  apply sub_nonneg.mpr
  have e : x.W.tiltCorrection (x.seed i) b.tilt = 0 :=
    x.W.tiltCorrection_zero _ _ (fun j hj =>
      (x.W.discrepancy_comm ..).trans
        (x.trial.discrepancy_seed (b.uses j hj) i))
  rw [e]
  exact x.W.flagCorrection_nonpos _ (fun _ =>
    le_trans (x.W.discrepancy_comm ..).le (x.valid.flat i _))

theorem bankable : k.Bankable Q x s.seeds where
  reach := by
    let := s.ci
    exact Reach.limit s.f.L (fun _ => (Reach.start (x := x)).annex B) s.pass_seed
  fits A r := by
    rw [← s.cyl]
    refine s.f.L.fits s.pass_seed (s.pass_place _) (fun _ => ?_)
    rw [Tile.fits_annex_iff, OrderIso.apply_symm_apply]
    exact (x.mem_compat.mp (x.trial.compat.cyl A (b.mem_geE r))).2
  pair_le {A} i := by
    let a := (Symbols.trivial O.B).base A
    have e : x.trial.price.degree a (x.seed i) = 0 := x.valid.clear i
    have h := b.gain_le a (x.seed i) (x.rational_seed i)
    rw [e, EReal.toReal_zero, mul_zero, zero_add] at h
    let zi := x.W.ten.lcyl B (x.seed i)
    change ↑(k.pair Q (s.place zi)) ≤ k.d Q (s.place zi)
    rw [s.pair]
    apply le_trans _ (s.d zi a)
    rw [← EReal.coe_toReal ((b.cylDegree a).ne_top zi)
      (finite zi a ((x.rational_seed i).lcyl B)), EReal.coe_le_coe_iff]
    exact sub_nonneg.mp ((seed_gain i).trans h)

end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end
end

/-!
# Conditioning step two: cash the account

Invoke local conditioning, obtaining the required children and estimates.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith
open scoped Ac

variable {O : Arith} [Spectator.PriceAPI] [Trust O]
variable {I : O.B → Type} {x : Run I} {A B : O.B} {b : Pivot x.trial B}

namespace Stage

variable {k : Hub O} {Q : k.R.Bundle} (s : Stage b k Q)

/-- Use a stage's account as a budget for the pivot. -/
def budget (c : k.Account Q) : b.Budget where
  reserve _ z := c.reserve (s.place z)
  total a z hz := le_trans (sub_le_sub (s.d_real z a hz) (s.pair z).le)
    (c.total _ (s.rat z hz))
  null v hv _ z hz := c.null v ((s.mass _).trans hv) _ (s.rat z hz)

private theorem rat_move {p : x.W.pred A} (hp : x.compat.mem p) :
    k.Rat Q (s.move p) :=
  s.rat _ ((x.mem_compat.mp hp).1.lcyl B)

variable {c : k.Account Q} {v : Slab} {y : Run I}
  (g : Hub.Payment c x s.seeds v y.toHub y.H)
  (ey : ∀ {A} (i : I A), g.grade (s.seeds i) = y.seed i)
include ey

private theorem seed_eq :
    Eq (α := Tile.Sheet y.F I y.gen) (fun i => g.grade (s.seeds i)) y.seed := by
  funext _ i
  exact ey i

private theorem reached : x.To y := by
  unfold Run.To
  rw [← s.seed_eq g ey]
  exact g.reach

/-- A payment is a child trial. -/
def child : Pivot.Child (s.budget c) v y.trial where
  grade z := g.grade (s.place z)
  rational z hz := g.rat _ (s.rat z hz)
  mono {A z z'} hz hz' le := by
    simpa only [PP.map_aid] using
      g.sends (aid A) (s.rat _ hz) (s.rat _ hz') (by
        rw [PP.map_aid]
        exact s.mono le)
  pay a z hz := by
    rw [← s.mass]
    exact g.paid _ (s.rat _ hz)
  rank z hz := by
    rw [← s.mass, ← s.cells]
    exact g.rank _ (s.rat _ hz)
  mem hp := by
    apply y.mem_compat.mpr
    refine ⟨g.rat _ (s.rat_move hp), ?_⟩
    unfold Run.Fits
    rw [← s.seed_eq g ey, (s.reached g ey).plan_eq]
    exact g.fits _ (s.rat_move hp) (s.fits (x.mem_compat.mp hp).2)
  seed i := (ey i).le
  pre f p hp :=
    y.W.map_le_iff.mp
      (g.sends f (s.rat_move (x.compat.pre f hp)) (s.rat_move hp)
        (s.sends f _ _ (x.W.map_le_iff.mpr le_rfl)))
  cyl C p hp := by
    change g.grade (s.move _) ≤ (y.ten y.gen).cyl C (g.grade (s.move p))
    have hr := s.rat_move (x.compat.cyl C hp)
    rw [s.move_cyl] at hr ⊢
    exact (g.cyl C _ (s.rat_move hp) hr).le

end Stage

theorem Zone.condition {Z : Zone O} (hr : Z.Refresh) (hc : Z.Cash) :
    Z.Condition := by
  intro I x hx B b
  obtain ⟨k, hk, Q, ⟨s⟩⟩ := stage_exists hr hx b
  obtain ⟨c, h⟩ := hc x k hk Q s.seeds s.bankable
  refine ⟨s.budget c, fun v hv => ?_⟩
  obtain ⟨y, hy, g, ey⟩ := h v (by rwa [s.mass])
  exact ⟨y, hy, s.reached g ey, ⟨s.child g ey⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
