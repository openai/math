module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Twig

/-!
# Playing the chimes: Latin campaigns

ADS, "Sampling on a level cube", "Recovering the test from the
measurements".

We use Latin squares of experiments to cancel various per-leg
nuisances. For readout we want:

* a full cube of experiments varying the actions and macroscopic
  data over a neighborhood;
* a further cube of chirps inside each cell of that cube.

The `Campaign` condition describes what suffices for this purpose.
It can be verified with just approximate coverage. Also, we needn't
hit all points of the chirp cubes (they can be expensive in the
layout); it's enough that every chirp with pings good for given cuts
is represented.

This file:

* the condition, on an abstract predicate of a tuple of matched
  experiments;
* rules for playing, chirping, and stability under small
  perturbations;
* `Campaign.quiet`, invoking chime readout.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section
variable [Request] [Design] [Forecast] [Zoom] [Stencil] [Chime]

/-- A campaign for Latin readout. For each square in a certain stack
of panels, we have nearby pre-chirp scores and cuts. For every good
chirp of these (meaning pings at the cuts have price at most zero),
we have actual scores of matched experiments, within order n⁻². -/
def Campaign (s : Stage) (Pair : ∀ N, (Line → Score N) → Prop) : Prop :=
  Panels s fun N _ _ u =>
    ∃ (a : Line → Score N) (c : Line → K),
      (∀ l, (a l).Plays s (c l)) ∧
      (∀ l, Price (s.ny 0.1) ((a l).shape s - u l)) ∧
      ∀ v : Cell → K, (∀ j, Step s (v j)) →
        let d := fun l => (a l).chirp (v ∘ l.cell)
        (∀ l, Low 0 (ping s (d l) (c l))) →
        ∃ b, Pair N b ∧ (∀ l, (b l).Playable s) ∧
          (∀ l, Price (s.ny 2) (b l - d l))

end

/-! ## Latin squares -/

namespace Cell

/-- There is one row (and one column) containing each cell. -/
def line (c : Cell) (b : Bool) : Line :=
  (b, if b then c.2 - c.1 else c.2)

theorem line_cell (c : Cell) (b : Bool) : (line c b).cell c.1 = c := by
  cases b <;> simp [line, Line.cell]

end Cell

namespace Line

theorem cell_line (l : Line) (i : Fin 5) : (l.cell i).line l.1 = l := by
  obtain ⟨_ | _, _⟩ := l <;> simp [cell, Cell.line]

theorem injective (l : Line) : Function.Injective l.cell :=
  fun _ _ h => congrArg Prod.fst h

/-- A pair of cells occurs on at most one line. -/
theorem unique {l m : Line} {i j : Fin 5} (hne : i ≠ j)
    (hi : l.cell i = m.cell i) (hj : l.cell j = m.cell j) : l = m := by
  by_cases h : l.1 = m.1
  · exact (l.cell_line i).symm.trans (by rw [hi, h, cell_line])
  have g := congrArg Prod.snd hi
  have k := congrArg Prod.snd hj
  exfalso
  apply hne
  obtain ⟨_ | _, _⟩ := l <;> obtain ⟨_ | _, _⟩ := m
  · exact (h rfl).elim
  · exact add_left_cancel (g.symm.trans k)
  · exact add_left_cancel (g.trans k.symm)
  · exact (h rfl).elim

end Line

section

variable {A : Type} [AddCommGroup A] (f g : Line → A)

theorem alternating_const (c : A) : alternating (fun _ => c) = 0 := sub_self _

theorem alternating_add :
    alternating (fun l => f l + g l) = alternating f + alternating g := by
  rw [alternating, alternating, alternating, Finset.sum_add_distrib,
    Finset.sum_add_distrib, add_sub_add_comm]

theorem alternating_sub :
    alternating (fun l => f l - g l) = alternating f - alternating g := by
  rw [alternating, alternating, alternating, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sub_sub_sub_comm]

theorem alternating_smul {R : Type} [Monoid R] [DistribMulAction R A] (r : R) :
    alternating (fun l => r • f l) = r • alternating f := by
  simp only [alternating, Finset.smul_sum, smul_sub]

theorem alternating_mul {R : Type} [Ring R] (r : R) (x : Line → R) :
    alternating (fun l => r * x l) = r * alternating x :=
  alternating_smul x r

theorem alternating_sum {ι : Type} (s : Finset ι) (x : ι → Line → A) :
    alternating (fun l => ∑ i ∈ s, x i l) = ∑ i ∈ s, alternating (x i) := by
  simp only [alternating, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- A term depending only on one cell drops out. -/
theorem alternating_cell (i : Fin 5) (x : Cell → A) :
    alternating (fun l => x (l.cell i)) = 0 :=
  sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight i) (fun j => x (i, j))).symm

theorem alternating_cells (x : Cell → A) :
    alternating (fun l => ∑ i, x (l.cell i)) = 0 := by
  rw [alternating_sum _ (fun i l => x (l.cell i))]
  exact Finset.sum_eq_zero fun i _ => alternating_cell i x

theorem price_alternating [Prices A] [PriceGroup A] {p : ℝ} {x : Line → A}
    (h : ∀ l, Price p (x l)) : Price p (alternating x) :=
  (Price.sum fun _ _ => h _).sub (Price.sum fun _ _ => h _)

end

/-! ## Price helpers -/

section
variable {p q m : ℝ}

section
variable {A : Type} [AddCommGroup A] [Prices A] {x y : A}

theorem price_carry [PriceGroup A] (h : Price p x) (g : Price p (y-x)) : Price p y :=
  sub_add_cancel y x ▸ g.add h

theorem low_carry [PriceGroup A] (h : Low p x) (g : High p (y-x)) : Low p y := by
  rw [← sub_add_cancel y x, add_comm]
  exact h.add g

theorem shadows_carry {B : Type} [AddCommGroup B] [TopologicalSpace B]
    [Reps A B] [RepsGroup A B] [IsTopologicalAddGroup B] [ShadowReps A B]
    [ShadowPrice A B] {b : B} (h : Shadows x b) (g : High 0 (y-x)) :
    Shadows y b := by
  simpa only [sub_add_cancel, zero_add] using g.shadows.add h

end

/-- Price of the change in a ratio. `m` success threshold,
`q` denominator cost, `p` price for the ratio. -/
theorem ratio_change {A : Type} [Field A] [Prices A] [PriceGroup A] [PriceMul A]
    [PriceInv A] {a b a' b' : A}
    (hab : Price p (a/b)) (hb : Low q b) (hb' : Low q b')
    (ha : Price (m+q) (a'-a)) (hg : Price (m+q-p) (b'-b)) :
    Price m (a'/b' - a/b) := by
  have i : a'/b' - a/b = ((a'-a) - (b'-b) * (a/b)) / b' := by
    rw [sub_mul, mul_div_cancel₀ _ hb.ne_zero, sub_sub_sub_cancel_right, sub_div,
      mul_div_cancel_left₀ _ hb'.ne_zero]
  have j := hg.mul hab
  rw [sub_add_cancel] at j
  rw [i]
  simpa only [add_sub_cancel_right] using (ha.sub j).div hb'

end

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {p : ℝ}

section
variable (s)

private theorem beta_pos : 0 < s.β :=
  inv_pos.mpr (Nat.cast_pos.mpr (s.m.pos (by decide +kernel)))

theorem ny_pos (hp : 0 < p) : 0 < s.ny p :=
  mul_pos s.weight_pos (mul_pos (beta_pos s) hp)

theorem ny_mono : StrictMono s.ny :=
  (strictMono_id.const_mul (beta_pos s)).const_mul s.weight_pos

theorem ny_add (x y : ℝ) : s.ny (x+y) = s.ny x + s.ny y := by
  simp only [Params.ny, Params.fy, mul_add]

theorem ny_sub (x y : ℝ) : s.ny (x-y) = s.ny x - s.ny y := by
  simp only [Params.ny, Params.fy, mul_sub]

theorem ny_neg (x : ℝ) : s.ny (-x) = -(s.ny x) := by
  simp only [Params.ny, Params.fy, mul_neg]

theorem n_pos : 0 < s.n := mon_pos _

theorem n_price : ExactPrice (s.ny (-1)) s.n := by
  unfold Params.ny
  rw [mul_neg_one]
  exact ExactPrice.mon _

theorem ny_neg_one : s.ny (-1) < 0 :=
  ny_neg s 1 ▸ neg_lt_zero.mpr (ny_pos s zero_lt_one)

end

theorem Step.int {u : K} (h : Step s u) (hs : s.Valid) : IntK u := by
  rw [← div_mul_cancel₀ u hs.Q_pos.ne']
  exact h.1.mul hs.int_Q

theorem Step.price {u : K} (h : Step s u) : Price (s.ny (-0.5)) u := by
  rw [show s.ny (-0.5) = s.ny (-1)/2 by unfold Params.ny Params.fy; ring]
  exact (n_price s).price.sqrt.of_abs_le (h.2.trans (le_abs_self _))

/-! ## Tall reeds -/

/-- Macroscopic parameters in the limited range with appreciable
charge and positive appreciable action. -/
def Tall (s : Stage) (r : Reed) : Prop :=
  ∃ a : Leg ℝ, Shadows (asLeg s r) a ∧ a.q ≠ 0 ∧ 0 < a.I

variable {r r' : Reed}

namespace Tall

theorem limited (h : Tall s r) : Limited (asLeg s r) := h.choose_spec.1.limited

theorem asLeg_price (h : Tall s r) : Price 0 (asLeg s r) := h.limited.price

theorem q_price (h : Tall s r) : ExactPrice (s.ny (-1)) r.q := by
  obtain ⟨a, ha, hq, _⟩ := h
  have i : ExactPrice 0 (r.q / s.n) := ha.fst.fst.exactPrice hq
  have j := i.mul (n_price s)
  rw [zero_add, div_mul_cancel₀ _ (n_pos s).ne'] at j
  exact j

theorem q_ne (h : Tall s r) : r.q ≠ 0 := h.q_price.ne_zero

theorem spin_price (h : Tall s r) : Price 0 r.spin := h.asLeg_price.fst.snd.snd

theorem B_price (h : Tall s r) : Price (s.ny (-1)) r.B := by
  have i : Price 0 (r.B / r.q) := h.asLeg_price.fst.snd.fst
  simpa only [zero_add, div_mul_cancel₀ _ h.q_ne] using i.mul h.q_price.price

theorem half_level_price (h : Tall s r) : ExactPrice (s.ny (-1)) (r.level + 1/2) := by
  obtain ⟨a, ha, _, hi⟩ := id h
  have i : ExactPrice 0 ((r.level + 1/2) / |r.q|) := ha.snd.exactPrice hi.ne'
  simpa only [zero_add, div_mul_cancel₀ _ (abs_ne_zero.mpr h.q_ne)]
    using i.mul h.q_price.abs

private theorem half : High (s.ny (-1)) (1/2 : K) :=
  (Shadows.one.div (.ofNat 2) two_ne_zero).price.high (ny_neg_one s)

theorem level_price (h : Tall s r) : ExactPrice (s.ny (-1)) r.level := by
  simpa only [add_sub_cancel_right] using h.half_level_price.sub half

theorem level_pos (h : Tall s r) : 0 < r.level := by
  obtain ⟨a, ha, _, hi⟩ := id h
  have i : 0 < (r.level + 1/2) / |r.q| := ha.snd.pos hi
  have j := half.abs_lt h.half_level_price.low
  rw [abs_of_pos ((div_pos_iff_of_pos_right (abs_pos.mpr h.q_ne)).mp i)] at j
  exact pos_of_lt_add_left ((le_abs_self _).trans_lt j)

theorem price (h : Tall s r) : Price (s.ny (-1)) r :=
  ⟨⟨h.B_price, h.q_price.price⟩, h.spin_price.mono (ny_neg_one s).le, h.level_price.price⟩

theorem change (h : Tall s r) (g : High 0 (asLeg s r' - asLeg s r)) : Tall s r' :=
  let ⟨a, ha, i⟩ := h
  ⟨a, shadows_carry ha g, i⟩

theorem lip (h : Tall s r) (hp : 0 < p)
    (g : Price (p+s.ny (-1)) (r'-r)) (g' : Price p (r'.spin - r.spin)) :
    Price p (asLeg s r' - asLeg s r) := by
  have e : Price (p+s.ny (-1)) (r'.q-r.q) := g.fst.snd
  have e₀ := e.high (lt_add_of_pos_left (s.ny (-1)) hp)
  have q := h.q_price.low
  have q' := low_carry q e₀
  refine ⟨⟨?_, ?_, g'⟩, ?_⟩
  · change Price p (r'.q/s.n-r.q/s.n)
    simpa only [sub_div, add_sub_cancel_right] using e.div (n_price s).low
  · change Price p (r'.B/r'.q-r.B/r.q)
    refine ratio_change (p := 0) ?_ q q' g.fst.fst ?_
    · exact h.asLeg_price.fst.snd.fst
    · rwa [sub_zero]
  · change Price p ((r'.level+1/2)/|r'.q|-(r.level+1/2)/|r.q|)
    refine ratio_change (p := 0) ?_ q.abs q'.abs ?_ ?_
    · exact h.asLeg_price.snd
    · rw [add_sub_add_right_eq_sub]
      exact g.snd.snd
    · rw [sub_zero]
      exact e.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)

theorem lip' (h : Tall s r) (hp : 0 < p) (g : Price p (r'-r)) :
    Price p (asLeg s r' - asLeg s r) :=
  h.lip hp (g.mono (add_le_of_nonpos_right (ny_neg_one s).le)) g.snd.fst

theorem chirp {u : K} (h : Tall s r) (hu : Step s u) :
    Price (s.ny 0.5) (asLeg s (r + (0, 0, u)) - asLeg s r) := by
  refine h.lip (ny_pos s (by norm_num)) ?_ ?_
  · rw [← ny_add, show (0.5:ℝ) + -1 = -0.5 by norm_num, add_sub_cancel_left]
    exact ⟨.zero, .zero, hu.price⟩
  change Price _ (r.spin + 0 - r.spin)
  rw [add_sub_cancel_left]
  exact .zero

theorem chirp_valid {u : K} (h : Tall s r) (hs : s.Valid) (hr : r.Valid) (hu : Step s u) :
    Reed.Valid (r + (0, 0, u)) := by
  refine ⟨?_, hr.int.add (hu.int hs), ?_⟩
  · change r.spin + 0 = 1 ∨ r.spin + 0 = -1
    rw [add_zero]
    exact hr.spin
  · exact (h.change ((h.chirp hu).high (ny_pos s (by norm_num)))).level_pos.le

end Tall

theorem asLeg_opp (s : Stage) (r : Reed) : asLeg s r.opp = (asLeg s r).opp := by
  change ((-r.q/s.n, -r.B / -r.q, -r.spin), (r.level+1/2)/|-r.q|) = _
  rw [neg_div_neg_eq, neg_div, abs_neg]
  rfl

theorem Tall.opp (h : Tall s r) : Tall s r.opp := by
  obtain ⟨a, ha, q, i⟩ := h
  refine ⟨a.opp, ?_, neg_ne_zero.mpr q, i⟩
  rw [asLeg_opp]
  exact (ha.fst.fst.neg.pair (ha.fst.snd.fst.pair ha.fst.snd.snd.neg)).pair ha.snd

/-! ## Playing scores -/

variable [Stencil] {N : ℕ} {a b : Score N} {c : K}

namespace Score

theorem Playable.change (h : a.Playable s) (hb : ∀ i, (b i).Valid)
    (g : High 0 (b.shape s - a.shape s)) : b.Playable s :=
  let ⟨w, h₁, h₂⟩ := h.2
  ⟨hb, w, h₁, shadows_carry h₂ g⟩

theorem Plays.change (h : a.Plays s c) (hb : ∀ i, (b i).Valid)
    (g : High 0 (b.shape s - a.shape s)) : b.Plays s c :=
  let ⟨w, d, i, j⟩ := h.cut
  ⟨h.playable.change hb g, w, d, shadows_carry i g, j⟩

theorem Plays.exists_shadows (h : a.Plays s c) :
    ∃ w d, Template s.model w ∧ Shadows (a.shape s) w ∧ Shadows c d ∧ Cut s.model w d := by
  obtain ⟨w, hw, iw⟩ := h.playable.2
  obtain ⟨v, d, i, j⟩ := h.cut
  obtain rfl := iw.uniq i
  exact ⟨w, d, hw, iw, j⟩

end Score

variable [StencilLaw]

theorem patterns (hs : s.Valid) : PatternKit s.model :=
  StencilLaw.kit hs.frame.plane.model_jcond

variable {u : Fin 5 → K}

namespace Score

namespace Playable

theorem plays (h : a.Playable s) (hs : s.Valid) : ∃ c, a.Plays s c := by
  obtain ⟨w, hw, iw⟩ := h.2
  obtain ⟨c, hc⟩ := ((patterns hs).cut_dense hw).nonempty
  exact ⟨_, h, w, c, iw, .real c, hc⟩

theorem tall (h : a.Playable s) (hs : s.Valid) (i : Quire N) : Tall s (a i) := by
  obtain ⟨w, hw, iw⟩ := h.2
  have g := (patterns hs).arranged hw
  exact ⟨_, iw.apply i, g.charge i, g.action i⟩

theorem price (h : a.Playable s) (hs : s.Valid) : Price (s.ny (-1)) a :=
  fun i => (h.tall hs i).price

theorem shape_lip (h : a.Playable s) (hs : s.Valid) (hp : 0 < p)
    (g : Price p (b - a)) : Price p (b.shape s - a.shape s) :=
  fun i => (h.tall hs i).lip' hp (g.apply i)

theorem shape_high (h : a.Playable s) (hs : s.Valid) (g : High 0 (b - a)) :
    High 0 (b.shape s - a.shape s) :=
  let ⟨_, hp, i⟩ := g
  (h.shape_lip hs hp i).high hp

theorem move (h : a.Playable s) (hs : s.Valid) (hb : ∀ i, (b i).Valid)
    (g : High 0 (b - a)) : b.Playable s :=
  h.change hb (h.shape_high hs g)

theorem shape_chirp (h : a.Playable s) (hs : s.Valid) (hu : ∀ i, Step s (u i)) :
    Price (s.ny 0.5) ((a.chirp u).shape s - a.shape s) := by
  rintro (i | i)
  · exact (h.tall hs _).chirp (hu i)
  · change Price _ (shape a s _ - shape a s _)
    rw [sub_self]
    exact .zero

theorem chirp (h : a.Playable s) (hs : s.Valid) (hu : ∀ i, Step s (u i)) :
    (a.chirp u).Playable s := by
  refine h.change ?_ ((h.shape_chirp hs hu).high (ny_pos s (by norm_num)))
  rintro (i | i)
  · exact (h.tall hs _).chirp_valid hs (h.1 _) (hu i)
  · exact h.1 _

end Playable

theorem Plays.move (h : a.Plays s c) (hs : s.Valid) (hb : ∀ i, (b i).Valid)
    (g : High 0 (b - a)) : b.Plays s c :=
  h.change hb (h.playable.shape_high hs g)

theorem Plays.chirp (h : a.Plays s c) (hs : s.Valid) (hu : ∀ i, Step s (u i)) :
    (a.chirp u).Plays s c :=
  h.change (h.playable.chirp hs hu).1
    ((h.playable.shape_chirp hs hu).high (ny_pos s (by norm_num)))

end Score

/-! ## Noncancellation -/

variable [Chime]

namespace Score

/-- Witnessing noncancellation at a cut. -/
def Rings (a : Score N) (s : Stage) (c : K) : Prop :=
  a.Plays s c ∧ Low (s.ny 0.0001) (ping s a c)

section
omit [StencilLaw]

theorem Sounded.rings (h : a.Sounded s) : ∃ c, a.Rings s c := h

theorem Rings.sounded (h : a.Rings s c) : a.Sounded s := ⟨_, h⟩

theorem Rings.plays (h : a.Rings s c) : a.Plays s c := h.1

theorem Rings.low (h : a.Rings s c) : Low (s.ny 0.0001) (ping s a c) := h.2

theorem Sounded.playable (h : a.Sounded s) : a.Playable s :=
  let ⟨_, g⟩ := h.rings
  g.plays.playable

theorem Plays.rings (h : a.Plays s c) (g : Low 0 (ping s a c)) :
    a.Rings s c :=
  ⟨h, g.mono (ny_pos s (by norm_num)).le⟩

end

end Score

variable [ChimeLaw]

namespace Score

theorem Rings.move (h : a.Rings s c) (hs : s.Valid) (hb : ∀ i, (b i).Valid)
    (g : Price (s.ny 2) (b - a)) : b.Rings s c := by
  have i := h.plays.move hs hb (g.high (ny_pos s (by norm_num)))
  have j := (ChimeLaw.kit hs).ping_close i h.plays g
  exact ⟨i, low_carry h.low (j.high (ny_mono s (by norm_num)))⟩

theorem Sounded.move (h : a.Sounded s) (hs : s.Valid) (hb : ∀ i, (b i).Valid)
    (g : Price (s.ny 2) (b - a)) : b.Sounded s :=
  let ⟨_, i⟩ := h.rings
  (i.move hs hb g).sounded

end Score

/-- Sound any finite family at once, using shared chirp variables. -/
theorem sound (hs : s.Valid)
    {ι J : Type} [Finite ι] [Finite J] {n : ι → ℕ}
    (a : ∀ i, Score (n i)) (idx : ι → Fin 5 → J)
    (ha : ∀ i, (a i).Playable s) (hi : ∀ i, Function.Injective (idx i)) :
    ∃ u : J → K, (∀ j, Step s (u j)) ∧
      ∀ i, ((a i).chirp (u ∘ idx i)).Sounded s := by
  choose c hc using fun i => (ha i).plays hs
  obtain ⟨u, hu, h⟩ := (ChimeLaw.kit hs).sound a c idx hc hi
  exact ⟨u, hu, fun i => (((hc i).chirp hs (fun _ => hu _)).rings (h i)).sounded⟩

variable {R : Response}

namespace Score.Rings

omit [StencilLaw]

theorem ratio_price (h : a.Rings s c) (hs : s.Valid) (hR : Gentle s R) :
    Price (s.ny (-0.0002)) (ratio s R a c) := by
  have i := ((ChimeLaw.kit hs).echo_price hR h.plays).div h.low
  rw [← ny_sub, show (-0.0001:ℝ) - 0.0001 = -0.0002 by norm_num] at i
  exact i

theorem ratio_close (ha : a.Rings s c) (hb : b.Rings s c)
    (hs : s.Valid) (hR : Gentle s R) (g : Price (s.ny 2) (b - a)) :
    Price (s.ny 0.09) (ratio s R b c - ratio s R a c) := by
  refine ratio_change (ha.ratio_price hs hR) ha.low hb.low ?_ ?_
  · refine ((ChimeLaw.kit hs).echo_close hR hb.plays ha.plays g).mono ?_
    rw [← ny_add]
    exact (ny_mono s (by norm_num)).le
  · refine ((ChimeLaw.kit hs).ping_close hb.plays ha.plays g).mono ?_
    rw [← ny_add, ← ny_sub]
    exact (ny_mono s (by norm_num)).le

end Score.Rings

/-! ## Readout -/

namespace Shape

section
omit [Request] [Design] [Forecast] [Zoom] [Stencil] [StencilLaw] [Chime] [ChimeLaw]

variable {F : Type} (w : Shape F N) (I : Fin 5 → F)

theorem setI_fst (i : Quire N) : (w.setI I i).1 = (w i).1 := by cases i <;> rfl

theorem Balanced.setI [Field F] {v : Shape F N} (h : v.Balanced)
    (I : Fin 5 → F) : (v.setI I).Balanced where
  spin i := by simpa only [Leg.spin, setI_fst] using h.spin i
  charge := by simpa only [Leg.q, setI_fst] using h.charge
  pitch := by simpa only [Leg.q, Leg.y, setI_fst] using h.pitch

end

omit [Request] [Design] [Forecast] [Stencil] [StencilLaw] [Chime] [ChimeLaw] in
theorem setI_shadows {v : Shape K N} {w : Shape ℝ N} {I : Fin 5 → K}
    (h : Shadows v w) (g : ∀ i, Shadows (I i) (w (.inl i)).I) :
    Shadows (v.setI I) w := by
  apply Shadows.pi
  rintro (i | i)
  · exact (h.apply _).fst.pair (g i)
  · exact h.apply _

end Shape

namespace Panels

omit [StencilLaw] [Chime] [ChimeLaw]

variable {P Q : ∀ N, Shape ℝ N → Event ℝ N → (Line → Shape K N) → Prop}

theorem mono (h : Panels s P)
    (g : ∀ N w e u, Target s.model w e → (∀ l, Shadows (u l) w) →
      P N w e u → Q N w e u) : Panels s Q := by
  intro t
  obtain ⟨N, w, e, v₀, he, ht, hv, hw, h⟩ := h t
  refine ⟨N, w, e, v₀, he, ht, hv, hw, ?_⟩
  intro v I hv' hw' hex hI
  refine g _ _ _ _ he ?_ (h v I hv' hw' hex hI)
  exact fun l => Shape.setI_shadows hw' fun i => hI (l.cell i)

theorem nonempty (h : Panels s P) : ∃ N w e u, P N w e u := by
  obtain ⟨_, _, _, v, _, _, hv, hw, h⟩ := h 0
  refine ⟨_, _, _, _, h v (fun c => (v (.inl c.1)).I) hv hw (fun _ => rfl)
    (fun _ => (hw.apply _).snd)⟩

end Panels

namespace Campaign

variable {Pair More : ∀ N, (Line → Score N) → Prop}

omit [StencilLaw] [ChimeLaw] in
theorem mono (h : Campaign s Pair) (g : ∀ N b, Pair N b → More N b) :
    Campaign s More := by
  refine Panels.mono h ?_
  rintro _ _ _ _ _ _ ⟨a, c, i, j, h⟩
  refine ⟨a, c, i, j, fun v hv k => ?_⟩
  obtain ⟨b, hb, j⟩ := h v hv k
  exact ⟨b, g _ b hb, j⟩

/-- In particular there is at least one experiment, with noncancellation. -/
theorem exists_pair (h : Campaign s Pair) (hs : s.Valid) :
    ∃ N b, Pair N b ∧ ∀ l, (b l).Sounded s := by
  obtain ⟨N, _, _, _, a, c, ha, _, h⟩ := Panels.nonempty h
  obtain ⟨v, hv, i⟩ := (ChimeLaw.kit hs).sound a c Line.cell ha Line.injective
  obtain ⟨b, hb, j, k⟩ := h v hv i
  refine ⟨N, b, hb, ?_⟩
  intro l
  have hc := ((ha l).chirp hs (fun _ => hv _)).rings (i l)
  exact (hc.move hs (j l).1 (k l)).sounded

/-- Measurements to event responses.

Suppose that in any matched tuple of experiments (`Pair`), we
can bound the Latin combination of echo ratios, at whatever cuts
we like so long as they're ringing. Then we obtain panels covering
the circuit, with control of the Latin combination of event
responses.
-/
theorem quiet (h : Campaign s Pair) (hs : s.Valid) (hR : Gentle s R)
    (g : ∀ N b (c : Line → K), Pair N b → (∀ l, (b l).Rings s (c l)) →
      Price (s.ny 0.02) (alternating (fun l => ratio s R (b l) (c l)))) :
    QuietPanels s R := by
  refine Panels.mono h ?_
  rintro N w e u he hu ⟨a, c, ha, ia, h⟩ f hf hfe
  -- Choose a cut for the target.
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ :=
    ((patterns hs).cut_dense ⟨_, he⟩).inter_open_nonempty
      (Set.Ioo (e.s - 2 * Real.pi) e.s) isOpen_Ioo
      (Set.nonempty_Ioo.mpr (sub_lt_self _ (mul_pos zero_lt_two Real.pi_pos)))
  let k : K := K.real r
  have sk : Shadows k r := .real r
  have i (l) : (a l).Plays s k :=
    ⟨(ha l).playable, w, r,
      shadows_carry (hu l) ((ia l).high (ny_pos s (by norm_num))), sk, hr⟩
  have j (l) : k < (f l).s ∧ (f l).s < k + 2*K.pi := by
    have sh := (hfe l).fst.snd
    refine ⟨sk.lt sh hr₂, ?_⟩
    exact sh.lt (sk.add ((Shadows.ofNat 2).mul .pi_const)) (sub_lt_iff_lt_add.mp hr₁)
  refine (ChimeLaw.kit hs).latin a (fun _ => k) c u f hR i ha ia hf
    (fun l => ⟨w, e, he, hu l, hfe l⟩) j ?_
  -- Chirps good at both cuts. The campaign supplies a nearby
  -- tuple of experiments; transfer the bound.
  intro v hv d hd hd'
  have rd (l) : (d l).Rings s k := ((i l).chirp hs (fun _ => hv _)).rings (hd l)
  obtain ⟨b, hb, vb, pb⟩ := h v hv hd'
  have rb (l) := (rd l).move hs (vb l).1 (pb l)
  refine price_carry (g _ _ _ hb rb) ?_
  rw [← alternating_sub]
  refine price_alternating fun l => ?_
  exact ((rd l).ratio_close (rb l) hs hR (pb l)).sub_symm.mono
    (ny_mono s (by norm_num)).le

end Campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
