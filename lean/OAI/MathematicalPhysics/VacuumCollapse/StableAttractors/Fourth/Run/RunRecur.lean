module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Scaling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunRead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Local

/-!
# Recurrence through many crossings

The iteration argument of ERun (ERun.3), here formulated as running from
a seam atom up to specified stops.

* `glue`: get an internal stepper from sorting and local transfers.
* `stepping`: iterate this stepper to get solutions. Exact internal
  identities of currents and norm budget; also asymptotic estimates,
  in particular quality of the solution in terms of vacuum accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

noncomputable section

open scoped EvRW Tactic.Generic

open Ep (K)
variable [Epoch] {R : Region} {k : Shape}

/-!
## Gluing transfer matrices

Group all bins for a given time pair, using exact orthogonality on inputs and outputs.

### Line estimates and currents
-/

section
variable [Cur]

/-- Support condition on a finitely supported vector over tiles. -/
def On (s : Finset R.Tile) (v : Line R k) := ∀ ⦃i⦄, v i ≠ 0 → i ∈ s

variable {s t : Finset R.Tile} {v w : Line R k}

theorem On.off (h : On s v) {i : R.Tile} (hi : i ∉ s) : v i = 0 :=
  not_not.mp (fun g => hi (h g))

theorem size_nonneg (s : Finset R.Tile) (v : Line R k) : 0 ≤ size s v :=
  Real.sqrt_nonneg _

theorem size_sq (s : Finset R.Tile) (v : Line R k) :
    size s v ^ 2 = ∑ i ∈ s, ‖v i‖^2 :=
  Real.sq_sqrt (by positivity)

private def packLine (s : Finset R.Tile) : Line R k →ₗ[ℂ] PiLp 2 (fun _ : s => Vec k) where
  toFun v := WithLp.toLp _ (fun i => v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pack_norm (s : Finset R.Tile) (v : Line R k) :
    ‖packLine s v‖ = size s v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (size_nonneg _ _)).mp
  rw [size_sq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_attach s (fun i => ‖v i‖^2)

theorem size_sum {ι : Type*} (s : Finset R.Tile) (z : Finset ι) (u : ι → Line R k) :
    size s (∑ j ∈ z, u j) ≤ ∑ j ∈ z, size s (u j) := by
  simp only [← pack_norm, map_sum]
  exact norm_sum_le ..

theorem component_le {i : R.Tile} (hi : i ∈ s) (v : Line R k) (f : Fiber k) :
    ‖v i f‖ ≤ size s v := by
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [← pack_norm]
  exact PiLp.norm_apply_le (packLine s v) ⟨i, hi⟩

theorem On.size_le (h : On t v) (s : Finset R.Tile) : size s v ≤ size t v := by
  classical
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := t))
    (by intros; positivity)).trans_eq ?_
  exact (Finset.sum_subset Finset.subset_union_right (fun i _ g => by simp [h.off g])).symm

theorem size_le_mul {a : ℝ} (ha : 0 ≤ a) (sub : s ⊆ t)
    (h : ∀ i ∈ s, ‖v i‖ ≤ a * ‖w i‖) : size s v ≤ a * size t w := by
  apply le_of_sq_le_sq _ (mul_nonneg ha (size_nonneg _ _))
  rw [mul_pow, size_sq, size_sq, Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum (fun i hi => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i hi) _))
    (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))

theorem Book.change {s t : Finset R.Tile} (B : Book R k) (C : Coupler k) (x u : ℝ)
    (hs : On s v) (ht : On t v) :
    B.curr C x u s v = B.curr C x u t v := by
  unfold Book.curr
  exact Finset.sum_congr_of_eq_on_inter
    (fun i _ h => by simp [ht.off h]) (fun i _ h => by simp [hs.off h]) (fun _ _ _ => rfl)

/-- Current as linear map on tile lines. -/
def Book.current (B : Book R k) (C : Coupler k) (x u : ℝ)
    (s : Finset R.Tile) : Line R k →ₗ[ℂ] k.Field where
  toFun := B.curr C x u s
  map_add' v w := by
    simp only [Book.curr, Pi.add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Book.curr, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply]

/-- If a push has a nonzero coefficient, find an input source. -/
theorem Transfer.source {T : Transfer R k} {j : R.Tile} {e : Bool}
    (h : T.push s e v j ≠ 0) :
    ∃ i ∈ s, ∃ f, T.col e i f j ≠ 0 := by
  contrapose! h
  simp only [Transfer.push, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero (fun f _ => ?_)
  rw [h i hi f, smul_zero]

variable {T : Transfer R k} {d g r : ℝ}

theorem Transfer.Bound.on_out (h : T.Bound d g r s) (e : Bool) (v : Line R k) :
    On T.outTiles (T.push s e v) := by
  intro j n
  obtain ⟨i, hi, f, m⟩ := Transfer.source n
  exact h.out i hi f _ j m

theorem Transfer.rate_nonneg (R : Region) (k : Shape) (s t : ℝ) (e : Bool) :
    0 ≤ rate R k s t e := by
  have := K.pos
  unfold rate
  split <;> positivity

end

namespace Glue

variable {c : Clock}

/-! ### Uniform choice

Choose one transfer per bin by saturation. The desired properties are Sat:
ordinary internal conditions, plus tame bounds (using the clipped magnitude
exponent of the marker for the frequency slot), plus error estimates (it
suffices to use rational vacuum accuracy parameters).
-/

section
open scoped Sat.Tactic
open Scaling

@[local sat_rule]
theorem sat_error {Z : ℋ (Type*)} {E : Type} [Norm E] (r : ℋ ℝ) (b : ℝ)
    {x : (ℋ Z) → ℋ (X 4)} {y : (ℋ Z) → ℋ E}
    (hx : Ptwise x) (hy : Ptwise y) :
    Sat fun z : ℋ Z => ∀ q : ℝ,
      Ev (R = .interior ∨ R.Vac R.actual (x z) r q) → K.Bd (q+b) (y z) := by
  have : Sat fun z : ℋ Z => ∀ q : ℚ,
      Ev (R = .interior ∨ R.Vac R.actual (x z) r q) → K.Bd (q+b) (y z) := by sati
  refine this.iff fun z => ⟨?_, fun h q => h q⟩
  intro h q g u hu
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hu)
  refine h s ?_ u (lt_sub_iff_add_lt.mp hs')
  evt [g]
  have le := Real.rpow_le_rpow_of_exponent_le K.one_lt.le hs.le
  exact g.imp_right (fun v y hy => (v y hy).imp (·.trans le) (·.trans le))

attribute [local sat_rule] satTame

theorem sat (c : Clock) (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x : ℝ) :
    Sat fun z : ℋ (Bin R × Transfer R k) =>
      Transfer.Fit c B C x (clipped K (R.base/2) x z.1.M) z.1 z.2 := by sati

theorem select {B : ℋ (Book R k)} {C : ℋ (Coupler k)} {x : ℝ}
    (hl : Local c B C x) :
    ∃ f : ℋ (Bin R → Transfer R k),
      ∀ b : ℋ (Bin R), ∀ m ∈ Set.Icc (R.base/2) x, Bin.Valid c m b →
        Transfer.Fit c B C x m b (f b) := by
  have : ∀ [Cur], Nonempty (Transfer R k) := fun [_] => ⟨⟨∅, 0, 0⟩⟩
  obtain ⟨f, hf⟩ := Sat.selector (R := fun (b : ℋ (Bin R)) (T : ℋ (Transfer R k)) =>
    Transfer.Fit c B C x (clipped K (R.base/2) x b.M) b T) (sat c B C x)
  refine ⟨f, fun b m hm hb => ?_⟩
  have ex := hl m hm b hb
  rw [← clipped_eq K _ _ hm hb.freq] at ex ⊢
  exact hf b ex

end

section
variable [Cur]

/-! ### Joining the bins of a partition -/

open Classical in
def get (P : Finset (Bin R)) (F : Bin R → Transfer R k) (i : R.Tile) : Transfer R k :=
  if h : ∃ b ∈ P, i ∈ b.tiles then F h.choose else ⟨∅, 0, 0⟩

def join (P : Finset (Bin R)) (F : Bin R → Transfer R k) : Transfer R k where
  outTiles := P.biUnion fun b => (F b).outTiles
  col e i := (get P F i).col e i
  body i := (get P F i).body i

/-- Internal part of `Transfer.Fit`. -/
structure Uniform (c : Clock) (B : Book R k) (x : ℝ) (b : Bin R) (T : Transfer R k) :
    Prop where
  bound : T.Bound c.d b.s b.t b.tiles
  exit : ∀ i ∈ b.tiles, ∀ f e j, T.col e i f j ≠ 0 → ∃ q, b.Exit c.S e i j q
  body : R = .interior → b.free → ∀ i ∈ b.tiles, ∀ f,
    T.body i f = price x f • B.leg ⟨b.s, i, f⟩ b.t

structure Partition (c : Clock) (reach : Reach) (B : Book R k) (x s t : ℝ)
    (P : Finset (Bin R)) (F : Bin R → Transfer R k) : Prop
    extends Sorter.Works c reach s t P where
  each : ∀ b ∈ P, Uniform c B x b (F b)

namespace Partition
open Sorter
variable {reach : Reach} {B : Book R k} {x s t : ℝ}
    {P : Finset (Bin R)} {F : Bin R → Transfer R k}
    {b : Bin R} {i : R.Tile}
    (h : Partition c reach B x s t P F)
include h

theorem bound_st (b : Bin R) (hb : b ∈ P) :
    (F b).Bound c.d s t b.tiles := by
  rw [← (h.times b hb).1, ← (h.times b hb).2]
  exact (h.each b hb).bound

theorem disj : (P : Set (Bin R)).PairwiseDisjoint Bin.tiles :=
  fun a ha b hb n => Finset.disjoint_left.mpr fun i hi hj => n (h.unique a ha b hb i hi hj)

theorem get_eq (hb : b ∈ P) (hi : i ∈ b.tiles) :
    get P F i = F b := by
  have ex : ∃ b ∈ P, i ∈ b.tiles := ⟨b, hb, hi⟩
  rw [get, dite_eq_left ex, h.unique _ ex.choose_spec.1 b hb i ex.choose_spec.2 hi]

theorem col (hb : b ∈ P) (hi : i ∈ b.tiles) (e : Bool) :
    (join P F).col e i = (F b).col e i := by
  simp only [join, h.get_eq hb hi]

theorem body_eq (hb : b ∈ P) (hi : i ∈ b.tiles) :
    (join P F).body i = (F b).body i := by
  simp only [join, h.get_eq hb hi]

theorem push (e : Bool) (v : Line R k) :
    (join P F).push (domain P) e v = ∑ b ∈ P, (F b).push b.tiles e v := by
  unfold Transfer.push domain
  rw [Finset.sum_biUnion h.disj]
  exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun i hi => by rw [h.col hb hi]

variable (e : Bool) (v : Line R k)

theorem overlap {a : Bin R} (ha : a ∈ P) (hb : b ∈ P) {j : R.Tile}
    (ha' : (F a).push a.tiles e v j ≠ 0) (hb' : (F b).push b.tiles e v j ≠ 0) : a = b := by
  obtain ⟨i, hi, f, n⟩ := Transfer.source ha'
  obtain ⟨l, hl, g, m⟩ := Transfer.source hb'
  obtain ⟨q, hq⟩ := (h.each a ha).exit i hi f e j n
  obtain ⟨p, hp⟩ := (h.each b hb).exit l hl g e j m
  exact h.recovery a ha b hb i hi l hl e j q p hq hp

theorem orthogonal (s : Finset R.Tile) :
    size s ((join P F).push (domain P) e v) ^ 2 =
      ∑ b ∈ P, size s ((F b).push b.tiles e v)^2 := by
  rw [h.push]
  simp only [size_sq, Finset.sum_apply]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : ∀ b ∈ P, (F b).push b.tiles e v j = 0
  · rw [Finset.sum_eq_zero hz]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact (Finset.sum_eq_zero (fun b hb => by simp [hz b hb])).symm
  push Not at hz
  obtain ⟨a, ha, n⟩ := hz
  have z (b : Bin R) (hb : b ∈ P) (ne : b ≠ a) : (F b).push b.tiles e v j = 0 :=
    not_not.mp fun m => ne (h.overlap e v hb ha m n)
  rw [Finset.sum_eq_single_of_mem a ha z, Finset.sum_eq_single_of_mem a ha]
  exact fun b hb ne => by simp [z b hb ne]

theorem norm (r : Finset R.Tile) :
    size r ((join P F).push (domain P) e v) ≤
      Transfer.rate R k s t e * size (domain P) v := by
  apply le_of_sq_le_sq _ (mul_nonneg (Transfer.rate_nonneg ..) (size_nonneg _ _))
  rw [h.orthogonal, mul_pow, size_sq, domain, Finset.sum_biUnion h.disj, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← size_sq, ← mul_pow]
  have bd := h.bound_st b hb
  exact pow_le_pow_left₀ (size_nonneg ..) (((bd.on_out e v).size_le _).trans (bd.norm e v)) _

theorem works :
    (join P F).Bound c.d s t (domain P) := by
  refine ⟨?_, fun e v => h.norm e v _, ?_⟩
  · intro i hi f e j n
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
    rw [h.col hb hi] at n
    exact Finset.mem_biUnion.mpr ⟨b, hb, (h.each b hb).bound.out i hi f e j n⟩
  · intro i hi f p n
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
    rw [h.body_eq hb hi] at n
    exact (h.bound_st b hb).support i hi f p n

theorem step (hi : i ∈ domain P) {e : Bool} {f : Fiber k} {j : R.Tile}
    (n : (join P F).col e i f j ≠ 0) :
    Accepts R c.d reach e (pose s i) (pose t j) := by
  obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
  rw [h.col hb hi] at n
  obtain ⟨q, hq⟩ := (h.each b hb).exit i hi f e j n
  exact h.clear b hb i hi e j q hq

theorem uncut (r : R = .interior) (hi : i ∈ domain P)
    (a : Away R.rulings (c.d ^ (0.2 : ℝ)) (pose s i).pt) (f : Fiber k) :
    (join P F).body i f = price x f • B.leg ⟨s, i, f⟩ t := by
  obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
  rw [h.body_eq hb hi, (h.each b hb).body r (h.free b hb i hi a) i hi f,
    (h.times b hb).1, (h.times b hb).2]

theorem residual (C : Coupler k) (hb : b ∈ P) (hi : i ∈ b.tiles) (f : Fiber k) :
    (join P F).residual B C x s t i f = (F b).residual B C x b.s b.t i f := by
  rw [(h.times b hb).1, (h.times b hb).2]
  unfold Transfer.residual
  rw [h.body_eq hb hi]
  apply add_left_cancel_iff.mpr
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h.col hb hi]
  have a : On (F b).outTiles ((F b).col e i f) :=
    fun j => (h.each b hb).bound.out i hi f e j
  exact B.change C x _ (fun _ n => Finset.mem_biUnion.mpr ⟨b, hb, a n⟩) a

end Partition

def make (S : Sorter R) (F : Bin R → Transfer R k) (p : Board R) : Round R k where
  win j := Sorter.domain (S p j)
  T j := join (S p j) F

end

local instance [Cur] : Nonempty (Bin R) :=
  ⟨⟨0, 0, ∅, true, default, default, default⟩⟩

variable {reach : ℋ Reach} {B : ℋ (Book R k)} {C : ℋ (Coupler k)} {x : ℝ}
  {S : ℋ (Sorter R)} {F : ℋ (Bin R → Transfer R k)} {p : ℋ (Board R)}
  (hs : Sorter.Fit c reach x p S)
  (hf : ∀ b : ℋ (Bin R), ∀ m ∈ Set.Icc (R.base/2) x, Bin.Valid c m b →
    Transfer.Fit c B C x m b (F b))
include hs hf

theorem partition :
    Ev (∀ j ∈ options c, Partition c reach B x p.s (p.t j) (S p j) F) := by
  refine Ev.forall_iff.mpr fun j => Ev.imp_iff.mpr fun hj => ?_
  have each : Ev (∀ b ∈ S p j, Uniform c B x b (F b)) := by
    refine Ev.forall_dep.mpr fun b => Ev.imp_iff.mpr fun hb => ?_
    obtain ⟨m, hm, v, _⟩ := hs.valid j hj b hb
    have a := hf b m hm v
    evt [a.bound, a.exit, a.clear] with b e c
    exact ⟨b, e, c⟩
  evt [hs.works, hj, each] with w hj each
  exact ⟨w j hj, each⟩

theorem works : Ev ((make S F p).Works c reach B x p) := by
  evt [partition hs hf, hs.coverage] with g t
  exact ⟨t, fun j h => (g j h).works,
    fun j h _ hi _ _ _ => (g j h).step hi,
    fun r j h _ hi => (g j h).uncut r hi⟩

theorem fit : Round.Fit c reach B C x p (make S F p) := by
  refine ⟨works hs hf, ?_⟩
  intro j hj i hi m hm f
  have mem : Ev (∃ b ∈ S p j, i ∈ b.tiles) := hi.mono Finset.mem_biUnion.mp
  obtain ⟨b, mem⟩ := Ev.exists_dep.mp mem
  obtain ⟨hb, hb'⟩ := Ev.and_iff.mp mem
  obtain ⟨m', hm', v, u⟩ := hs.valid j hj b hb
  have col := (hf b m' hm' v).ok i hb' f
  have g := ((partition hs hf).and hj).mono fun g => g.1 j g.2
  obtain rfl := hm.unique (u i hb')
  constructor
  · have eq : Ev (((make S F p).T j).body i = (F b).body i) := by
      evt [g, hb, hb']
      exact g.body_eq hb hb'
    intro z
    evrw [eq]
    exact col.tame z
  · intro z q hq
    refine (col.error z q hq).congr ?_
    evt [g, hb, hb']
    exact congrFun (g.residual C hb hb' f).symm z

end Glue

/-- Local transfers and sorting yield an internal stepper. -/
public theorem glue {c : Clock} {reach : ℋ Reach}
    {B : ℋ (Book R k)} {C : ℋ (Coupler k)} {x : ℝ}
    (hs : Sorting R c reach x) (hl : Local c B C x) :
    ∃ w : ℋ (Stepper R k), Stepper.Good c reach B C x w := by
  obtain ⟨S, hs⟩ := hs
  obtain ⟨F, hf⟩ := Glue.select hl
  exact ⟨Glue.make S F, fun p hp => Glue.fit (hs p hp) hf⟩

open Scan

/-!
## Iteration of a stepper

We use a finite space-time graph. Vertices ("sites") index seam time, step
count and spill count, **not** tile: each holds a vector over potentially
many tiles. There are up to N incoming edges per spill flag.

On each edge we apply the following linear operation:

* Mask the input to the tiles participating in this candidate step;
  divide each by its own number of participating steps in this round.
* Apply the whole transfer matrix (for this spill flag).

The shares partition inputs additively over candidate options at the seam,
except tiles to be released immediately. The norm bound uses only that this
operation has norm ≤ 1/(N-20), separately for each edge. Thus the triangle
inequality over incoming edges gives an affordable O(1/N) relative overhead
per step (with the spill part already much smaller). This handles the very
nonuniform accept/release and participation conditions without having to
track pathwise products of operators.
-/

namespace Engine

structure Site where
  n : ℕ
  h : ℕ
  l : ℕ
deriving DecidableEq, Inhabited

def origin : Site := ⟨0, 0, 0⟩

/-- Target of step out of p with candidate index j, spill flag e. -/
def dst (p : Site) (j : ℕ) (e : Bool) : Site :=
  ⟨p.n + 1, j, p.l + e.toNat⟩

end Engine

variable {c : Clock} {x : ℝ}

/-- Data for iteration. For sequences of engines, we want the
external parameters (including x) fixed, so these are parameters, not fields. -/
structure Engine [Cur] (R : Region) (k : Shape) (_c : Clock) (_x : ℝ) where
  reach : Reach
  B : Book R k
  C : Coupler k
  w : Stepper R k
  I : Input R k

namespace Engine
open scoped Price

section
variable [Cur] (A : Engine R k c x)

/-! ### Graph topology -/

def sites : Finset Site :=
  let u := Finset.range (A.I.steps + 1)
  (u ×ˢ options c ×ˢ u).image fun z => ⟨z.1, z.2.1, z.2.2⟩

theorem sites_card : A.sites.card ≤ (A.I.steps + 1) * (count c * (A.I.steps + 1)) :=
  Finset.card_image_le.trans (by
    simp only [Finset.card_product, options, Finset.card_range, le_refl])

theorem site_mem {p : Site} :
    p ∈ A.sites ↔ p.n ≤ A.I.steps ∧ p.h ∈ options c ∧ p.l ≤ A.I.steps := by
  cases p
  simp [sites]

def inbox (q : Site) (e : Bool) :=
  A.sites.filter fun p => dst p q.h e = q

theorem incoming {p q : Site} {e : Bool} (m : p ∈ A.inbox q e) :
    p ∈ A.sites ∧ dst p q.h e = q ∧ p.n < q.n := by
  obtain ⟨a, b⟩ := Finset.mem_filter.mp m
  exact ⟨a, b, congrArg Site.n b ▸ (Nat.lt_succ_self p.n)⟩

theorem inbox_card (q : Site) (e : Bool) : (A.inbox q e).card ≤ count c := by
  rw [← Finset.card_range (count c)]
  apply Finset.card_le_card_of_injOn Site.h
  · exact fun _ m => (A.site_mem.mp (A.incoming m).1).2.1
  · rintro ⟨n, h, l⟩ m ⟨n', h', l'⟩ m' hh
    have := (A.incoming m).2.1.trans (A.incoming m').2.1.symm
    simp only [dst, Site.mk.injEq, Nat.add_right_cancel_iff, true_and] at this
    exact Site.mk.injEq .. |>.mpr ⟨this.1, hh, this.2⟩

/-- Sum over incoming edges by destination, versus by source.
Can allow edges going off the site grid if their contributions are zero. -/
theorem exchange {V : Type*} [AddCommMonoid V] (F : Site → ℕ → Bool → Site → V)
    (z : ∀ p ∈ A.sites, ∀ j ∈ options c, ∀ e, dst p j e ∉ A.sites → F p j e (dst p j e) = 0) :
    ∑ q ∈ A.sites, ∑ e, ∑ p ∈ A.inbox q e, F p q.h e q =
      ∑ p ∈ A.sites, ∑ j ∈ options c, ∑ e, F p j e (dst p j e) := by
  rw [Finset.sum_comm]
  simp only [inbox, Finset.sum_filter]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm (s := options c)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_subset
    (Finset.filter_subset (fun j => dst p j e ∈ A.sites) (options c))
    (fun j hj n => z p hp j hj e (fun h => n (Finset.mem_filter.mpr ⟨hj, h⟩)))]
  refine Finset.sum_bij' (fun q _ => q.h) (fun j _ => dst p j e) ?_ ?_
    (fun q m => (Finset.mem_filter.mp m).2) (fun _ _ => rfl) ?_
  · intro q m
    obtain ⟨a, b⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨(A.site_mem.mp a).2.1, b.symm ▸ a⟩
  · exact fun j m => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).2, rfl⟩
  · exact fun q m => congrArg _ (Finset.mem_filter.mp m).2.symm

/-! ### Active tiles and boards on the time grid -/

def time (p : Site) : ℝ := A.I.start.s + p.n * c.d + p.h * (c.d^3/10)

def next (p : Site) (j : ℕ) := A.time (dst p j false)

theorem time_origin : A.time origin = A.I.start.s := by simp [time, origin]

def point (p : Site) (i : R.Tile) : Point :=
  ⟨p.n, p.l, pose (A.time p) i⟩

def allTiles (R : Region) (x : ℝ) := R.grid.through (K.val ^ (2*x))

open Classical

def active (p : Site) : Finset R.Tile :=
  {i ∈ allTiles R x | A.I.Reaches c.d A.reach (A.point p i) ∧
    Away R.rulings (c.d^8) (A.point p i).node.pt}

theorem active_info {p : Site} {i : R.Tile} (hi : i ∈ A.active p) :
    A.I.Reaches c.d A.reach (A.point p i) ∧
    Away R.rulings (c.d^8) (A.point p i).node.pt :=
  (Finset.mem_filter.mp hi).2

def board (p : Site) : Board R :=
  ⟨A.time p, A.next p, {i ∈ A.active p | A.I.Can (A.point p i)}⟩

theorem pass {p : Site} {i : R.Tile} :
    i ∈ (A.board p).tiles ↔ i ∈ A.active p ∧ A.I.Can (A.point p i) :=
  Finset.mem_filter

def round (p : Site) := A.w (A.board p)

def T (p : Site) := (A.round p).T
def win (p : Site) := (A.round p).win

omit [Epoch] in
theorem width {j : ℕ} (hj : j ∈ options c) :
    0 ≤ j * (c.d^3/10) ∧ j * (c.d^3/10) ≤ c.d/10 := by
  have lt : (j : ℝ) < c.D.val^2 := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
  unfold Clock.d
  price only [lt, c.D.pos]

theorem grid {p : Site} (hp : p ∈ A.sites) : (A.board p).Grid c := by
  constructor
  · intro j hj
    change Sep c.d (A.time p) (A.next p j)
    simp only [next, time, dst, Sep]
    price only [width hj, width (A.site_mem.mp hp).2.1]
  · intro i _ j _ h
    change _ ≤ |A.next p i - A.next p j|
    simp only [next, time, dst]
    price only [h, c.pos]

/-- Internal conditions; the analytic column properties will be imposed later. -/
structure OK : Prop where
  xpos : 0 < x
  large : (100 : ℝ) ≤ count c
  short : A.I.steps ≤ count c
  small : K.val ^ (-spillGain) * count c ≤ Real.exp (-100)
  slack : Real.exp 100 ≤ K.val ^ Ep.a
  start : A.I.start.Start
  away : Away R.rulings (c.d^8) A.I.start.pt
  finite : ∀ p, A.I.Reaches c.d A.reach p → p.node.freq ≤ K.val ^ (2*x)
  works : ∀ p ∈ A.sites, (A.round p).Works c A.reach A.B x (A.board p)

/-! ### Propagation of active sets -/

namespace OK

variable {A} (h : A.OK)
include h

theorem first : origin ∈ A.sites := by
  refine A.site_mem.mpr ⟨Nat.zero_le _, Finset.mem_range.mpr ?_, Nat.zero_le _⟩
  change 0 < count c
  price only [h.large]

variable {p : Site} {j : ℕ} {i : R.Tile}

theorem active_of (r : A.I.Reaches c.d A.reach (A.point p i))
    (a : Away R.rulings (c.d^8) (A.point p i).node.pt) :
    i ∈ A.active p := by
  refine Finset.mem_filter.mpr ⟨(R.grid.mem_through i _).mpr ?_, r, a⟩
  exact h.finite (A.point p i) r

theorem root : A.I.start.tile ∈ A.active origin := by
  have e : A.point origin A.I.start.tile = ⟨0, 0, A.I.start.node⟩ := by
    rw [point, time_origin]
    rfl
  apply h.active_of <;> rw [e]
  · exact .start
  · exact h.away

theorem bound (hp : p ∈ A.sites) (hj : j ∈ options c) :
    (A.T p j).Bound c.d (A.time p) (A.next p j) (A.win p j) :=
  (h.works p hp).bound j hj

theorem sub (hp : p ∈ A.sites) (hj : j ∈ options c) :
    A.win p j ⊆ (A.board p).tiles :=
  (h.works p hp).coverage.sub j hj

theorem pass (hp : p ∈ A.sites) (hj : j ∈ options c) (hi : i ∈ A.win p j) :
    i ∈ A.active p ∧ A.I.Can (A.point p i) :=
  A.pass.mp (h.sub hp hj hi)

theorem dest (hp : p ∈ A.sites) (hj : j ∈ options c) (hi : i ∈ A.win p j) (e : Bool) :
    dst p j e ∈ A.sites := by
  obtain ⟨a, b⟩ := h.pass hp hj hi
  have le : p.l ≤ p.n := (A.active_info a).1.count.2.2
  exact A.site_mem.mpr ⟨b.1, hj, (Nat.add_le_add le (Bool.toNat_le e)).trans b.1⟩

theorem flow (hp : p ∈ A.sites) (hj : j ∈ options c) (hi : i ∈ A.win p j)
    (e : Bool) (f : Fiber k) :
    On (A.active (dst p j e)) ((A.T p j).col e i f) := by
  intro u n
  obtain ⟨a, b⟩ := h.pass hp hj hi
  obtain ⟨move, away⟩ := (h.works p hp).step j hj i hi e f u n
  exact h.active_of ((A.active_info a).1.step
    ⟨b, rfl, (A.grid hp).sep j hj, e, move, rfl⟩) away

end OK

/-! ### The recurrence -/

def wins (p : Site) (i : R.Tile) : ℝ :=
  ({j ∈ options c | i ∈ A.win p j}).card

def split (p : Site) (v : Line R k) : Line R k :=
  fun i => (A.wins p i)⁻¹ • v i

/-- Send one share of each winning tile's vector over an edge. -/
def send (p : Site) (j : ℕ) (e : Bool) (v : Line R k) : Line R k :=
  (A.T p j).push (A.win p j) e (A.split p v)

def seed : Line R k :=
  Pi.single A.I.start.tile (PiLp.single 2 A.I.start.fiber (1 : ℂ))

/-- Vector at a site. We are only interested in components over active tiles. -/
def vec : Site → Line R k := (measure Site.n).wf.fix fun q rec =>
  (if q = origin then A.seed else 0) +
  ∑ e, ∑ p ∈ (A.inbox q e).attach, A.send p q.h e (rec p (A.incoming p.property).2.2)

theorem recurrence (q : Site) :
    A.vec q = (if q = origin then A.seed else 0) +
      ∑ e, ∑ p ∈ A.inbox q e, A.send p q.h e (A.vec p) := by
  conv => lhs; rw [vec, WellFounded.fix_eq]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact Finset.sum_attach _ (fun p => A.send p q.h e (A.vec p))

theorem injected : A.vec origin = A.seed := by
  rw [A.recurrence, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
  exact fun e _ => Finset.sum_eq_zero fun p m =>
    (Nat.not_lt_zero _ (A.incoming m).2.2).elim

def share (p : Site) := A.split p (A.vec p)

namespace OK

variable {A} (h : A.OK) {p : Site} {j : ℕ} {i : R.Tile}
include h

theorem seed_size : size (A.active origin) A.seed = 1 := by
  apply (sq_eq_sq₀ (size_nonneg ..) zero_le_one).mp
  rw [size_sq, Finset.sum_eq_single_of_mem _ h.root]
  · rw [seed, Pi.single_eq_same, PiLp.norm_single, norm_one]
  · intro i _ n; rw [seed, Pi.single_eq_of_ne n]; simp

theorem many (hp : p ∈ A.sites) (hi : i ∈ (A.board p).tiles) :
    count c - (20 : ℝ) ≤ A.wins p i :=
  sub_le_iff_le_add.mpr (by unfold wins; exact_mod_cast (h.works p hp).coverage.many i hi)

theorem wins_ge (hp : p ∈ A.sites) (hi : i ∈ (A.board p).tiles) : 1 ≤ A.wins p i :=
  (h.many hp hi).trans' (by price only [h.large])

theorem split_norm (hp : p ∈ A.sites) (hj : j ∈ options c) (v : Line R k) :
    size (A.win p j) (A.split p v) ≤
      (count c - (20 : ℝ))⁻¹ * size (A.active p) v := by
  refine size_le_mul (by price only [h.large]) (fun i hi => (h.pass hp hj hi).1) ?_
  intro i hi
  rw [split, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  price only [h.many hp (h.sub hp hj hi), h.large]

end OK

/-! ### Budget

A per-site budget for the ℓ² norm. The sharp growth exponent is paid
on actual elapsed time; the fixed overhead per step is paid on step count.
The budget shrinks for each spill.
-/

def cash (q : Site) :=
  Real.exp (k.rate R * (A.time q - A.I.start.s)) *
  Real.exp (100*q.n / count c) * (K.val ^ (-spillGain)) ^ q.l

theorem cash_nonneg (q : Site) : 0 ≤ A.cash q := by
  have := K.pos
  unfold cash
  positivity

theorem cash_origin : A.cash origin = 1 := by
  rw [cash, time_origin]
  simp [origin]

theorem cash_ratio (p : Site) (j : ℕ) (e : Bool) :
    A.cash (dst p j e) =
      Real.exp (k.rate R * (A.next p j - A.time p)) *
      Real.exp (100 / count c) * (K.val ^ (-spillGain)) ^ e.toNat * A.cash p := by
  have : A.time (dst p j e) = A.next p j := rfl
  unfold cash
  rw [this, ← sub_add_sub_cancel _ (A.time p) _, mul_add, Real.exp_add]
  simp only [dst, Nat.cast_add, Nat.cast_one, pow_add]
  rw [mul_add, mul_one, add_div, Real.exp_add]
  ring

/-- Share of budget available for all incoming edges of a flag. -/
def fraction (N : ℝ) (e : Bool) := (if e then 1 else N+1) / (N+2)

omit [Epoch] [Cur] in
private theorem budget_math {G r N : ℝ} (hn : 100 ≤ N) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (small : r * N ≤ G) (e : Bool) :
    ((if e then 0 else G) + r^2) * (N-20)⁻¹ ≤
      fraction N e / N * (G * Real.exp (100/N) * r ^ e.toNat) := by
  let b := if e then 1 else N+1
  have h₁ : 0 < N-20 := by price only [hn]
  have h₂ : 0 < N := by price only [hn]
  have h₃ : 0 < N+2 := by price only [hn]
  have cost : (N-20)⁻¹ ≤ (N+2)⁻¹ * Real.exp (100/N) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (inv_nonneg.mpr h₃.le)).trans'
    field_simp
    price only [hn]
  have loss : (if e then 0 else G) + r^2 ≤ (b/N) * G * r^e.toNat := by
    cases e <;> simp only [b, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte,
        pow_zero, pow_one] <;>
      field_simp <;> price only [hn, hr, hr', small]
  refine (mul_le_mul loss cost (by price only [hn]) ?_).trans_eq ?_
  · refine le_trans ?_ loss
    split <;> price only [hn, hr, small]
  · change _ = b / _ / _ * _
    ring

omit [Epoch] in
theorem rate_floor {s t : ℝ} (h : Sep c.d s t) :
    Real.exp (-100) ≤ Real.exp (k.rate R * (t-s)) := by
  have low : -49 ≤ k.rate R := by unfold Shape.rate; split <;> (try split) <;> norm_num
  apply Real.exp_le_exp.mpr
  price only [low, c.lt_one, c.pos, h.1, h.2]

theorem cheap : K.val ^ (-spillGain) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le
    (neg_nonpos.mpr (mul_nonneg Ep.a_pos.le (Epoch.tiny_pos _).le))

namespace OK
variable {A} (h : A.OK) {p : Site} {j : ℕ}
include h

theorem step_cost (hp : p ∈ A.sites) (hj : j ∈ options c) (e : Bool) :
    Transfer.rate R k (A.time p) (A.next p j) e *
      ((count c - (20 : ℝ))⁻¹ * A.cash p) ≤
      fraction (count c) e / count c * A.cash (dst p j e) := by
  rw [A.cash_ratio, ← mul_assoc, ← mul_assoc (_ / _)]
  apply mul_le_mul_of_nonneg_right _ (A.cash_nonneg p)
  rw [Transfer.rate, show -2 * spillGain = -spillGain + -spillGain by ring,
    Real.rpow_add K.pos, ← sq]
  exact budget_math h.large (Real.rpow_nonneg K.pos.le _) cheap
    (h.small.trans (rate_floor ((A.grid hp).sep _ hj))) e

theorem send_cost (hp : p ∈ A.sites) (hj : j ∈ options c) (e : Bool) (v : Line R k)
    (hv : size (A.active p) v ≤ A.cash p) (s : Finset R.Tile) :
    size s (A.send p j e v) ≤ fraction (count c) e / count c * A.cash (dst p j e) := by
  have b := h.bound hp hj
  refine ((b.on_out e _).size_le s).trans ((b.norm e _).trans ?_)
  refine le_trans ?_ (h.step_cost hp hj e)
  apply mul_le_mul_of_nonneg_left _ (Transfer.rate_nonneg ..)
  exact (h.split_norm hp hj v).trans
    (mul_le_mul_of_nonneg_left hv (by price only [h.large]))

/-- The principal estimate. -/
theorem budget {q : Site} (hq : q ∈ A.sites) :
    size (A.active q) (A.vec q) ≤ A.cash q := by
  induction q using (measure Site.n).wf.induction with
  | h q ih =>
    by_cases ho : q = origin
    · rw [ho, A.injected, h.seed_size, cash_origin]
    rw [A.recurrence, ite_eq_right ho, zero_add]
    have hn : (0 : ℝ) < count c := by price only [h.large]
    refine (size_sum ..).trans ?_
    calc
      _ ≤ ∑ e, fraction (count c) e * A.cash q := Finset.sum_le_sum fun e _ => by
        refine (size_sum ..).trans ?_
        calc
          _ ≤ (A.inbox q e).card • (fraction (count c) e / count c * A.cash q) := by
            refine Finset.sum_le_card_nsmul _ _ _ fun p m => ?_
            obtain ⟨hp, dst_eq, lt⟩ := A.incoming m
            exact (h.send_cost hp (A.site_mem.mp hq).2.1 e _ (ih p lt hp) _).trans_eq
              (by rw [dst_eq])
          _ ≤ _ := by
            rw [nsmul_eq_mul]
            have f : 0 ≤ fraction (count c) e := by unfold fraction; split <;> positivity
            price only [hn, f, A.cash_nonneg q, A.inbox_card q e]
      _ = _ := by
        rw [← Finset.sum_mul, Fintype.sum_bool, fraction, fraction, ← add_div]
        change (1 + ((count c : ℝ)+1)) / _ * _ = _
        price only [hn]

theorem component (hp : p ∈ A.sites) {i : R.Tile} (hi : i ∈ A.active p) (f : Fiber k) :
    ‖A.vec p i f‖ ≤ A.cash p :=
  (component_le hi _ f).trans (h.budget hp)

theorem shared (hp : p ∈ A.sites) {i : R.Tile} (hi : i ∈ (A.board p).tiles) (f : Fiber k) :
    ‖A.share p i f‖ ≤ A.cash p := by
  rw [share, split, PiLp.smul_apply, norm_smul, Real.norm_eq_abs]
  refine le_trans ?_ (h.component hp (A.pass.mp hi).1 f)
  exact mul_le_of_le_one_left (norm_nonneg _) (by price only [h.wins_ge hp hi])

end OK

/-! ### Collecting pieces and terminal currents

We work over finite sets of indices, flattening them to the simple
list exposed by Solution.
-/

section
omit [Epoch] [Cur]
variable {α : Type*} [Nonempty α] (s : Finset α)

def item (n : ℕ) : α :=
  if h : n < s.card then (s.equivFin.symm ⟨n, h⟩).1 else Classical.ofNonempty

theorem item_mem {n : ℕ} (hn : n < s.card) : item s n ∈ s := by
  rw [item, dite_eq_left hn]
  exact (s.equivFin.symm _).property

theorem sum_item {M : Type*} [AddCommMonoid M] (f : α → M) :
    ∑ n ∈ Finset.range s.card, f (item s n) = ∑ i ∈ s, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (Finset.sum_attach s f)
  exact Fintype.sum_equiv s.equivFin.symm _ _ (fun i => by rw [item, dite_eq_left i.isLt])

end

/-- Piece index: site, candidate, tile, fiber. -/
abbrev Row (R : Region) (k : Shape) :=
  (_ : Site) × (_ : ℕ) × R.Tile × Fiber k

namespace Row
abbrev p (r : Row R k) := r.1
abbrev j (r : Row R k) := r.2.1
abbrev i (r : Row R k) := r.2.2.1
abbrev f (r : Row R k) := r.2.2.2
end Row

def rows : Finset (Row R k) :=
  A.sites.sigma fun p => (options c).sigma fun j => A.win p j ×ˢ Finset.univ

theorem row {r : Row R k} (hr : r ∈ A.rows) :
    r.p ∈ A.sites ∧ r.j ∈ options c ∧ r.i ∈ A.win r.p r.j := by
  simpa [rows] using hr

def leave (p : Site) := A.active p \ (A.board p).tiles

def ends : Finset ((_ : Site) × R.Tile × Fiber k) :=
  A.sites.sigma fun p => A.leave p ×ˢ Finset.univ

def term (p : Site) (i : R.Tile) (f : Fiber k) (a : ℂ) : Term R k :=
  ⟨p.n, p.l, ⟨A.time p, i, f⟩, a * price x f⟩

def stop (z : (_ : Site) × R.Tile × Fiber k) :=
  A.term z.1 z.2.1 z.2.2 (A.vec z.1 z.2.1 z.2.2)

def coef (r : Row R k) := A.share r.p r.i r.f

def body (r : Row R k) := (A.T r.p r.j).body r.i r.f

def piece (r : Row R k) : Piece R k :=
  ⟨A.term r.p r.i r.f (A.coef r), A.next r.p r.j, (price x r.f)⁻¹ • A.body r⟩

def sol : Solution R k where
  pieces := A.rows.card
  piece n := A.piece (item A.rows n)
  stops := A.ends.card
  stop n := A.stop (item A.ends n)

/-! ### Piece properties -/

theorem prices [Ladder] (hx : 0 < x) (f : Fiber k) :
    1 ≤ price x f ∧ price x f ≤ K.val ^ (ticket * (Ep.a + x)) := by
  rcases f with i | i
  · exact ⟨le_rfl, Real.one_le_rpow K.one_lt.le (by price only [hx])⟩
  · have pos : 0 < surge * (Ep.a + x) := by price only [hx]
    refine ⟨Real.one_le_rpow K.one_lt.le (mul_nonneg pos.le (Nat.cast_nonneg _)),
      Real.rpow_le_rpow_of_exponent_le K.one_lt.le ?_⟩
    have top (k : Shape) : ∀ b : k.Pair, level b ≤ 6 := by cases k <;> decide
    have le : (level i.1 : ℝ) ≤ 6 := by exact_mod_cast top k i.1
    refine (mul_le_mul_of_nonneg_left le pos.le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by price only) (add_nonneg Ep.a_pos.le hx.le)

namespace OK

variable {A} (h : A.OK) {p : Site} {i : R.Tile}
include h

theorem cash_le (hp : p ∈ A.sites) :
    A.cash p ≤ Real.exp (k.rate R * (A.time p - A.I.start.s)) *
      K.val ^ (Ep.a - spillGain * p.l) := by
  rw [cash, sub_eq_add_neg Ep.a, Real.rpow_add K.pos, ← neg_mul,
    Real.rpow_mul_natCast K.pos.le, ← mul_assoc]
  have := K.pos
  gcongr
  exact le_trans (Real.exp_le_exp.mpr
    (by price only [h.large, (A.site_mem.mp hp).1.trans h.short])) h.slack

variable [Ladder]

theorem paid (hp : p ∈ A.sites) (hi : i ∈ A.active p) (f : Fiber k)
    {a : ℂ} (ha : ‖a‖ ≤ A.cash p) :
    (A.term p i f a).Paid c.d A.reach x A.I := by
  obtain ⟨r, s⟩ := A.active_info hi
  refine ⟨r, s, ?_⟩
  obtain ⟨lo, high⟩ := prices h.xpos f
  have hz : 0 ≤ price x f := zero_le_one.trans lo
  dsimp only [term]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz]
  have := K.pos
  refine (mul_le_mul (ha.trans (h.cash_le hp)) high hz (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_add K.pos]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only [h.xpos])

theorem stopped {z : (_ : Site) × R.Tile × Fiber k} (hz : z ∈ A.ends) :
    (A.stop z).Paid c.d A.reach x A.I ∧ ¬A.I.Can (A.stop z).point := by
  obtain ⟨p, i, f⟩ := z
  obtain ⟨hp, hi⟩ : p ∈ A.sites ∧ i ∈ A.leave p := by simpa [ends] using hz
  obtain ⟨ha, s⟩ := Finset.mem_sdiff.mp hi
  exact ⟨h.paid hp ha f (h.component hp ha f), fun m => s (A.pass.mpr ⟨ha, m⟩)⟩

theorem piece_info {r : Row R k} (hr : r ∈ A.rows) :
    (A.piece r).Paid c.d A.reach x A.I ∧ A.I.Can (A.piece r).point ∧
    (A.piece r).Fits c.d A.B := by
  obtain ⟨hp, hj, hi⟩ := A.row hr
  obtain ⟨a, b⟩ := h.pass hp hj hi
  refine ⟨h.paid hp a _ (h.shared hp (h.sub hp hj hi) _), b, (A.grid hp).sep _ hj, ?_, ?_⟩
  · intro z n
    exact (h.bound hp hj).support _ hi _ z fun hz =>
      n (show (price x r.f)⁻¹ • A.body r z = 0 from smul_eq_zero_of_right _ hz)
  · intro i away
    have e : A.body r = price x r.f • A.B.leg (A.piece r).atom (A.piece r).t :=
      (h.works _ hp).clear i _ hj _ hi away r.f
    change _ • A.body r = _
    rw [e, inv_smul_smul₀ (one_pos.trans_le (prices h.xpos _).1).ne']

end OK

/-! ### Cancellation

Think of each vector as generating current, a field over space-time.
Sum the currents at the sites.

* Partitioning by inputs of outgoing steps: this is the sum over piece
  slots of their input currents (weighted by the coefficient), plus
  the terminal currents.
* Partitioning by incoming edges and using the recurrence: this is the
  start current plus the sum over piece slots of their outputs
  (also weighted).

These are exact identities. So we can replace the source minus terminal
by the sum of (input minus output), exposing a sum of individual residuals.
-/

def entry (p : Site) :=
  A.B.current A.C x (A.time p) (A.active p)

def total : k.Field := ∑ p ∈ A.sites, A.entry p (A.vec p)

def input (p : Site) (i : R.Tile) (f : Fiber k) :=
  price x f • A.B.J A.C ⟨A.time p, i, f⟩

def output (p : Site) (j : ℕ) (e : Bool) (i : R.Tile) (f : Fiber k) :=
  A.B.curr A.C x (A.next p j) (A.T p j).outTiles ((A.T p j).col e i f)

theorem sum_rows {M : Type*} [AddCommMonoid M] (F : Row R k → M) :
    ∑ r ∈ A.rows, F r =
      ∑ p ∈ A.sites, ∑ j ∈ options c, ∑ i ∈ A.win p j, ∑ f, F ⟨p, j, i, f⟩ := by
  simp only [rows, Finset.sum_sigma, Finset.sum_product]

theorem terminal :
    A.sol.terminal A.C A.B =
      ∑ p ∈ A.sites, ∑ i ∈ A.leave p, ∑ f, A.vec p i f • A.input p i f := by
  refine (sum_item A.ends (fun z => (A.stop z).weight • A.B.J A.C (A.stop z).atom)).trans ?_
  simp only [ends, Finset.sum_sigma, Finset.sum_product, stop, term, mul_smul, input,
    Complex.coe_smul]

namespace OK
variable {A} (h : A.OK) {p : Site}
include h

theorem split_sum (hp : p ∈ A.sites) :
    ∑ j ∈ options c, ∑ i ∈ A.win p j, ∑ f, A.share p i f • A.input p i f =
      ∑ i ∈ (A.board p).tiles, ∑ f, A.vec p i f • A.input p i f := by
  rw [Finset.sum_comm' (s' := fun i => {j ∈ options c | i ∈ A.win p j})
    (t' := (A.board p).tiles)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    change (A.wins p i • A.share p i f) • _ = _
    rw [share, split, PiLp.smul_apply, smul_inv_smul₀ (one_pos.trans_le (h.wins_ge hp hi)).ne']
  · intro j i
    rw [Finset.mem_filter]
    exact (and_iff_left_of_imp fun m => h.sub hp m.1 m.2).symm

theorem inputs :
    A.total = A.sol.terminal A.C A.B + ∑ r ∈ A.rows, A.coef r • A.input r.p r.i r.f := by
  rw [A.terminal, A.sum_rows, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [coef, Row.p, Row.i, Row.f]
  rw [h.split_sum hp, leave, Finset.sum_sdiff (fun i m => (A.pass.mp m).1)]
  rfl

theorem start_current : A.entry origin A.seed = A.B.J A.C A.I.start := by
  change ∑ i ∈ A.active origin, ∑ f, A.seed i f • A.input origin i f = _
  rw [Finset.sum_eq_single_of_mem _ h.root]
  · have one : price x A.I.start.fiber = 1 := by
      obtain ⟨i, e⟩ := h.start
      rw [e]; rfl
    simp only [seed, Pi.single_eq_same, PiLp.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [input, one, one_smul, time_origin]
  · intro i _ n
    simp [seed, n]

theorem offsite (hp : p ∈ A.sites) {j : ℕ} (hj : j ∈ options c) (e : Bool)
    (m : dst p j e ∉ A.sites) (v : Line R k) : A.send p j e v = 0 :=
  Finset.sum_eq_zero fun _ hi => (m (h.dest hp hj hi e)).elim

theorem target (hp : p ∈ A.sites) {j : ℕ} (hj : j ∈ options c) (e : Bool) :
    A.entry (dst p j e) (A.send p j e (A.vec p)) =
      ∑ i ∈ A.win p j, ∑ f, A.share p i f • A.output p j e i f := by
  simp only [send, Transfer.push, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun f _ => ?_
  exact congrArg (A.share p i f • ·)
    (A.B.change _ _ _ (h.flow hp hj hi e f) (fun u => (h.bound hp hj).out i hi f e u))

theorem outputs :
    A.total = A.B.J A.C A.I.start +
      ∑ r ∈ A.rows, A.coef r • ∑ e, A.output r.p r.j e r.i r.f := by
  unfold total
  conv => lhs; arg 2; ext; rw [A.recurrence]
  simp only [map_add, map_sum, apply_ite (⇑(A.entry _)), map_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left h.first, h.start_current]
  rw [A.exchange (fun p j e q => A.entry q (A.send p j e (A.vec p)))]
  · rw [A.sum_rows]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j hj => ?_)
    simp only [h.target hp hj, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · intro p hp j hj e m
    rw [h.offsite hp hj e m, map_zero]

end OK

def error (r : Row R k) :=
  (A.T r.p r.j).residual A.B A.C x (A.time r.p) (A.next r.p r.j) r.i r.f

theorem error_def (r : Row R k) :
    A.error r = (A.C.op R).act (A.body r) - A.input r.p r.i r.f +
      ∑ e, A.output r.p r.j e r.i r.f := rfl

namespace OK
variable [Ladder] {A} (h : A.OK)
include h

theorem body_sum :
    A.sol.body = ∑ r ∈ A.rows, A.coef r • A.body r := by
  refine (sum_item A.rows (fun r => (A.piece r).weight • (A.piece r).u)).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [piece, term]
  rw [mul_smul, Complex.coe_smul, smul_inv_smul₀ (one_pos.trans_le (prices h.xpos _).1).ne']

theorem action {z : X 4} (g : ∀ r ∈ A.rows, CAt 2 (A.body r) z) :
    (A.C.op R).act A.sol.body z =
      (∑ r ∈ A.rows, A.coef r • (A.C.op R).act (A.body r)) z := by
  rw [h.body_sum, Twin.act_sum, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun r hr => Twin.act_smul _ _ (g r hr)
  · exact fun r hr => (g r hr).const_smul (A.coef r)

theorem equation {z : X 4} (g : ∀ r ∈ A.rows, CAt 2 (A.body r) z) :
    A.sol.residual A.C A.B A.I z = ∑ r ∈ A.rows, A.coef r • A.error r z := by
  trans (∑ r ∈ A.rows, A.coef r • A.error r) z
  · have eq := eq_sub_of_add_eq (h.outputs.symm.trans h.inputs)
    simp only [error_def, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Solution.residual, eq, Pi.add_apply, Pi.sub_apply, h.action g]
    abel
  · rw [Finset.sum_apply]
    rfl

end OK

/-! ### Global totals -/

def growth := Real.exp (max (k.rate R) 0 * (A.I.steps * (3*c.d/2)))

theorem growth_pos : 0 < A.growth := Real.exp_pos _

variable {A}

theorem OK.coeff (h : A.OK) {r : Row R k} (hr : r ∈ A.rows) :
    ‖A.coef r‖ ≤ A.growth * K.val ^ Ep.a := by
  obtain ⟨hp, hj, hi⟩ := A.row hr
  have l := (A.site_mem.mp hp).1
  have elapsed := (A.active_info (h.pass hp hj hi).1).1.elapsed
  simp only [point, pose, Node.t] at elapsed
  refine (h.shared hp (h.sub hp hj hi) _).trans ((h.cash_le hp).trans ?_)
  apply mul_le_mul _ _ (Real.rpow_nonneg K.pos.le _) A.growth_pos.le
  · apply Real.exp_le_exp.mpr
    price only [l, Nat.zero_le r.p.n, elapsed, c.pos]
  · exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le
      (sub_le_self _ (mul_nonneg spill_pos.le (Nat.cast_nonneg _)))

theorem OK.volume (h : A.OK) :
    A.rows.card + A.ends.card ≤
      A.sites.card * ((count c + 1) * ((allTiles R x).card * Fintype.card (Fiber k))) := by
  simp only [rows, ends, Finset.card_sigma, Finset.card_product, Finset.card_univ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  have b : (A.active p).card ≤ (allTiles R x).card :=
    Finset.card_le_card (Finset.filter_subset ..)
  rw [add_mul, one_mul]
  apply Nat.add_le_add
  · have : count c = (options c).card := (Finset.card_range _).symm
    rw [this]
    refine Finset.sum_le_card_nsmul _ _ _ fun j hj => Nat.mul_le_mul_right _ (le_trans ?_ b)
    exact Finset.card_le_card (fun i hi => (h.pass hp hj hi).1)
  · exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans b)

end

/-! ### Verification over an episode -/

structure Ready (A : ℋ (Engine R k c x)) : Prop where
  clock : c.Good R
  cap : R.base ≤ x
  input : Input.Valid c A.reach x A.I
  step : Stepper.Good c A.reach A.B A.C x A.w

namespace Ready
open scoped Dominance

variable {A : ℋ (Engine R k c x)} (h : Ready A)
include h

theorem xpos : 0 < x := R.base_pos.trans_le h.cap

theorem boarding {p : ℋ Site} {i : ℋ R.Tile} (hi : Ev (i ∈ (A.board p).tiles)) :
    SetUp R c (A.point p i).node ∧
    ∃ m ∈ Set.Icc (R.base/2) x, K.Mag m (A.point p i).node.freq := by
  obtain ⟨a, can⟩ := Ev.and_iff.mp (hi.mono fun hi => A.pass.mp hi)
  obtain ⟨r, b⟩ := Ev.and_iff.mp (a.mono fun a => A.active_info a)
  refine ⟨⟨h.clock, ?_, ?_, ?_, b⟩, h.input.scale _ r⟩
  · have lo := (h.input.freq _ r).1
    exact lo.ne_zero.mono fun n => (Real.sqrt_nonneg _).lt_of_ne n.symm
  · evt [h.input.safe, r] with s r; exact s _ r
  · evt [h.input.gap, r, can] with g r can; exact g _ r can

theorem fit {p : ℋ Site} (hp : Ev (p ∈ A.sites)) :
    Round.Fit c A.reach A.B A.C x (A.board p) (A.round p) :=
  h.step _ ⟨hp.mono A.grid, fun _ hi => (h.boarding hi).1, fun _ hi => (h.boarding hi).2⟩

theorem finite : Ev (∀ p, A.I.Reaches c.d A.reach p → p.node.freq ≤ K.val ^ (2*x)) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun r => ?_
  exact ((h.input.freq p r).2 _ (by price only [h.xpos])).mono
    (fun g => (le_abs_self _).trans g)

theorem count_bd : K.Bd 0 (Nat.cast (count c) : ℋ ℝ) := by
  have pos : Ev (0 ≤ (count c : ℝ)) := .all (Nat.cast_nonneg _)
  have hi : Ev ((count c : ℝ) ≤ c.D.val^2 + 1) :=
    .all (Nat.ceil_lt_add_one (sq_nonneg _)).le
  dominance only [pos, hi, h.clock.sub]

theorem ok : Ev A.OK := by
  have lg : Ev ((100 : ℝ) ≤ count c) := by
    have a : Ev (c.D.val^2 ≤ (count c : ℝ)) := .all (Nat.le_ceil _)
    dominance only [a, c.D.val_mag]
  have sm : Ev (K.val ^ (-spillGain) * count c ≤ Real.exp (-100)) := by
    dominance only [spill_pos, h.count_bd, Real.exp_pos (-100)]
  have slack : Ev (Real.exp 100 ≤ K.val ^ Ep.a) := by dominance only [Ep.a_pos]
  have works : Ev (∀ p ∈ A.sites, (A.round p).Works c A.reach A.B x (A.board p)) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => (h.fit hp).works
  evt [lg, sm, slack, h.input.start, h.input.away, h.finite, works, h.input.length] with
    lg sm sl st away fin w l
  exact ⟨h.xpos, lg, Nat.cast_le.mp (l.trans (Nat.le_ceil _)), sm, sl, st, away, fin, w⟩

theorem site_bd : K.Bd 0 (Nat.cast A.sites.card : ℋ ℝ) := by
  have pos : Ev (0 ≤ (A.sites.card : ℝ)) := .all (Nat.cast_nonneg _)
  have le : Ev ((A.sites.card : ℝ) ≤
      ((count c : ℝ) + 1) * (count c * (count c + 1))) := by
    evt [h.ok] with a
    exact_mod_cast (A.sites_card.trans
      (Nat.mul_le_mul (Nat.succ_le_succ a.short)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ a.short))))
  dominance only [le, pos, h.count_bd]

theorem volume :
    K.Bd (10*x) ((A.rows.card : ℝ) + A.ends.card) := by
  have t : K.Bd (3 * (R.mesh + 2*x)) (Nat.cast (allTiles R x).card : ℋ ℝ) := by
    simpa only [allTiles, Nat.cast_ofNat] using Grid.card_through_bd R.grid
      (fun i => (R.grid_mag i).bd) (by price only [h.xpos]) (K.pow_mag (2*x)).bd
  have pos : Ev (0 ≤ (A.rows.card : ℝ) + A.ends.card) :=
    .all (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have le : Ev ((A.rows.card : ℝ) + A.ends.card ≤
      A.sites.card * ((count c + (1 : ℝ)) *
        ((allTiles R x).card * (Fintype.card (Fiber k) : ℝ)))) := by
    evt [h.ok] with a
    exact_mod_cast a.volume
  dominance only [t, pos, le, h.site_bd, h.count_bd, h.cap, h.xpos]

structure Fine (A : ℋ (Engine R k c x)) (r : ℋ (Row R k)) (m : ℝ) : Prop where
  mag : K.Mag m (A.piece r).atom.M
  tame (z : ℋ (X 4)) : K.Tame z (m + ticket * Ep.a) (ticket * (Ep.a+x)) (A.body r)
  error (z : ℋ (X 4)) (q : ℝ) :
    Ev (R = .interior ∨ R.Vac R.actual z (K.val ^ (-R.soft)) q) →
    K.Bd (q + ticket * (Ep.a+x)) (A.error r z)

theorem fine {r : ℋ (Row R k)} (hr : Ev (r ∈ A.rows)) :
    ∃ m, Fine A r m := by
  obtain ⟨hp, o⟩ := Ev.and_iff.mp (hr.mono A.row)
  obtain ⟨hj, hi⟩ := Ev.and_iff.mp o
  have pass : Ev (r.i ∈ (A.board r.p).tiles) := by
    evt [h.ok, hp, hj, hi] with a hp hj hi
    exact a.sub hp hj hi
  obtain ⟨m, _, hm⟩ := (h.boarding pass).2
  obtain ⟨f, ef⟩ := Ev.exists_const r.f
  have col := (h.fit hp).column r.j hj r.i hi m hm f
  refine ⟨m, hm, ?_, ?_⟩
  · intro z
    unfold body
    evrw [ef]
    exact col.tame z
  · intro z q hz
    unfold error
    evrw [ef]
    exact col.error z q hz

theorem smooth (z : ℋ (X 4)) : Ev (∀ r ∈ A.rows, CAt 2 (A.body r) z) := by
  rw [Ev.forall_dep]
  refine fun r => Ev.imp_iff.mpr fun hr => ?_
  obtain ⟨m, g⟩ := h.fine hr
  exact (g.tame z).smooth.mono fun b => b.of_le (by exact_mod_cast le_top)

variable [Ladder]

theorem wave (r : ℋ (Row R k)) (hr : Ev (r ∈ A.rows)) (m : ℝ)
    (hm : K.Mag m (A.piece r).atom.M) (z : ℋ (X 4)) :
    K.Tame z (m + fee * Ep.a) (fee * (Ep.a + x)) (A.piece r).u := by
  obtain ⟨m', g⟩ := h.fine hr
  obtain rfl := hm.unique g.mag
  have b : K.Bd 0 (price x r.f)⁻¹ := by
    refine .of_le (.all fun [_] => ?_)
    rw [Real.norm_eq_abs, Real.rpow_zero]
    price only [(prices h.xpos r.f).1]
  exact ((Scale.Tame.const b).smul (g.tame z)).weaken
    (by price only) (by price only [h.xpos])

theorem equation (z : ℋ (X 4)) (q : ℝ)
    (hz : Ev (R = .interior ∨ R.Vac R.actual z (K.val ^ (-R.soft)) q)) :
    K.g.Dom (A.sol.residual A.C A.B A.I z) (A.growth * K.val ^ (q + fee * (Ep.a + x))) := by
  let b := q + ticket * (Ep.a + x) + x
  have e : Ev (∀ r ∈ A.rows, ‖A.error r z‖ ≤ K.val ^ b) := by
    rw [Ev.forall_dep]
    refine fun r => Ev.imp_iff.mpr fun hr => ?_
    obtain ⟨m, g⟩ := h.fine hr
    exact g.error z q hz b (lt_add_of_pos_right _ h.xpos)
  -- Can now afford counts.
  have est : Ev (‖A.sol.residual A.C A.B A.I z‖ ≤
      (A.rows.card + (A.ends.card : ℝ)) * ((A.growth * K.val ^ Ep.a) * K.val ^ b)) := by
    evt [h.ok, h.smooth z, e] with a s e
    have Kpos := K.pos
    have growth := A.growth_pos
    rw [a.equation s, add_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine norm_sum_le_of_le _ (fun r hr => ?_)
    rw [norm_smul]
    exact mul_le_mul (a.coeff hr) (e r hr) (norm_nonneg _) (by positivity)
  let target := q + fee * (Ep.a + x)
  have pay : 10*x + Ep.a + b ≤ target := by
    unfold b target
    price only [h.xpos]
  change K.g.Dom _ (A.growth * K.val ^ target)
  dominance only [est, h.volume, pay]

theorem good : Solution.Good c A.reach x A.C A.B A.I A.sol := by
  refine ⟨?_, ?_, ?_, ?_, h.equation⟩
  · exact (h.volume _ (by price only [h.xpos])).mono (fun m => (le_abs_self _).trans m)
  · exact h.ok.mono fun a i hi => a.stopped (item_mem _ hi)
  · exact h.ok.mono fun a i hi => a.piece_info (item_mem _ hi)
  · exact fun i hi => h.wave (item A.rows i) (hi.mono (item_mem _))

end Ready
end Engine

omit [Epoch] in
/-- A stepper yields an internal solution family meeting all run specifications. -/
public theorem stepping : Usually (∀ {R : Region} {c : Clock} {reach : ℋ Reach}
    {k : Shape} {B : ℋ (Book R k)} {C : ℋ (Coupler k)} {x : ℝ}
    {w : ℋ (Stepper R k)}, c.Good R → R.base ≤ x → Stepper.Good c reach B C x w →
    ∃ solve : ℋ (Input R k → Solution R k),
      ∀ I : ℋ (Input R k), Input.Valid c reach x I →
        Solution.Good c reach x C B I (solve I)) := by
  generic e =>
    have : Ladder := demand% ladder
    intro R c reach k B C x w hc hx hw
    let build : ℋ (Input R k → Engine R k c x) := fun I => ⟨reach, B, C, w, I⟩
    refine ⟨fun I => (build I).sol, fun I hI => ?_⟩
    exact Engine.Ready.good (A := build I) ⟨hc, hx, hI, hw⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
