module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawSplice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool.PoolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitMaps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

/-!
# Applying the deep estimate

On cold spots (see Pool):

* the stripe and shell geometry;
* vertical segment to strictly below the lower graph (still at the same
  price); Taylor estimates for any regular-flat term;
* `Scene.boost`: feeding this and the PDE-specific inputs to Deep;
* passing the boosted bound to the boundary at the upper graph.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW Source.Config

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

variable {c : Config} {B : Loft c}

variable {G : Gauge} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {R : ℋ ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : ℋ (X 4)}

abbrev Below (B : Loft c) (y : ℋ (X 4)) := Ev (B.D.v y ≤ B.D.lo (B.D.θ y))
abbrev Under (B : Loft c) (y : ℋ (X 4)) := Ev (B.D.v y < B.D.lo (B.D.θ y))

lemma Under.below (hl : B.Under y) : B.Below y := hl.mono fun g => g.le

open DataJet (Slice)

def high (c : Config) : ℕ := c.r + 500

def auxHigh (c : Config) := 40 * c.r / 100

/-- What is known even before applying the deep estimate.
`n` is the available order of spatial contact.
`w` is the input envelope; we allow a first `R ^ r` expense. -/
structure Prep (B : Loft c) (I : ℋ (Set ℝ)) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ)) (n : ℕ)
    (f : ℋ (X 4 → E)) : Prop where
  under (y : ℋ (X 4)) : B.Open I y → B.Under y → Ev (f =ᶠ[𝓝 y] 0)
  rough (y : ℋ (X 4)) : B.Open I y →
    B.G.Sym ⊤ f y (fun _ => R / B.bad y) (w (y 0) * R ^ c.r)
  slice (y : ℋ (X 4)) : B.Open I y →
    Slice B.G n f y R (w (y 0) * R ^ c.r)

/-- Stripe parameters for local deep estimates.
Keeping the same drum and playing with different prices; see also `plain`.
The stripe function gives local width. -/
structure Room (B : Loft c) where
  I : ℋ (Set ℝ)
  radi : ℋ ℝ
  R : ℋ ℝ
  stripe : ℋ (ℝ → X 2 → ℝ)

abbrev Room.S (P : Room B) : ℋ Wedge.Slow :=
  ⟨B.D, P.radi, P.R, P.stripe⟩

def Room.pool (P : Room B) : Pool :=
  ⟨B.G, c, B.b, P.S, P.I⟩

/-- A good Loft together with a Room conforming to `GoodSlow`. -/
structure Scene {B : Loft c} (P : Room B) : Prop extends B.Good where
  slow : GoodSlow B.G P.S
  time : Ev (Past P.I)

def plain (B : Loft c) (I : ℋ (Set ℝ)) : Room B :=
  ⟨I, B.D.tail, 1, 1⟩

def unit (B : Loft c) : Room B := plain B univ

lemma Good.plain_scene (h : B.Good) (ht : Ev (Past I)) : Scene (plain B I) where
  toGood := h
  slow := {
    toTidy := h.tidy
    one_le := Ev.all le_rfl
    pos := Ev.all (fun _ _ => one_pos)
    small := by intro t θ; change B.G.Dom ((1 : ℝ) * 1) _; simp only [mul_one]; exact .refl
    comparable := by intros; exact .refl
    fixed := ⟨_, h.base⟩
    radi := Ev.all rfl }
  time := ht

lemma Good.unit_scene (h : B.Good) : Scene B.unit :=
  h.plain_scene (Ev.all ⟨isOpen_univ, fun _ _ _ _ => trivial⟩)

variable {P : Room B}

/-- Forget the stripe. -/
def back (z : P.pool.Spot) : B.unit.pool.Spot :=
  ⟨z.ref, z.x, z.pos, z.lit, z.cold, Ev.all trivial⟩

lemma inside (z : P.pool.Spot) (hz : z.Open) : B.Open P.I z.y := z.time.and hz
lemma incl (z : P.pool.Spot) (hz : z.Open) : z.Closed := hz.mono fun g => interior_subset g

-- Restated at B.G for dominance tactics.

lemma d_small (z : P.pool.Spot) : B.G.Dom z.d 1 := z.d_bound

variable {f g : ℋ (X 4 → E)}

lemma tend_map (z : P.pool.Spot) : Ev (Tendsto z.map (𝓝 z.x) (𝓝 z.y)) := by
  evt []; exact (com_reg _ _ _ _).continuousAt

lemma spot_congr {z : P.pool.Spot} {k : ℕ∞} {s : ℋ ℝ}
    (hf : z.At k f s) (e : Ev (g =ᶠ[𝓝 z.y] f)) : z.At k g s :=
  Sym.congr hf (by evt [e, tend_map z] with e t; exact e.comp_tendsto t)

lemma unit_twoCap {b : ℋ Rates} {d : ℋ ℝ} (hd : Ev (0 < d)) (i : Fin 4) :
    G.Dom (twoCap b d 1 1 i) 1 := by
  apply Dom.refl.mono_left
  evt [hd]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
  refine Fin.cases (by simp) (fun j => ?_) i
  refine Fin.cases (by change |twoCap b d 1 1 1| ≤ 1; simp) (fun a => ?_) j
  rw [twoCap_succ_succ, inv_one]
  unfold tVec
  rw [abs_of_nonneg (by positivity)]
  exact min_le_right _ _

lemma unit_cap (z : B.unit.pool.Spot) (i : Fin 4) : B.G.Dom (z.cap i) 1 :=
  unit_twoCap z.d_pos i

namespace Scene
open scoped VDom
variable (h : Scene P)
include h

lemma large : Ev (1 ≤ P.R) := h.slow.one_le
lemma pay : B.G.Dom (1 : ℋ ℝ) P.R := by dominance only [h.large]

lemma bad_active (hy : Ev (y ∈ P.S.active)) :
    Ev (B.bad y = B.D.ρ y) := by
  evrw [h.slow.active] at hy
  exact hy.mono fun g => depthBand g

lemma bad_other (hy : Ev (y ∉ P.S.active)) : Ev (B.bad y = 1) := by
  evrw [h.slow.active] at hy
  exact hy.mono fun g => depthOff g

lemma envelope_bump (hw : Envelope B.G B.b.κ P.I w) (n : ℕ) :
    Envelope B.G B.b.κ P.I (fun t => w t * P.R ^ n) where
  nonneg := by
    evt [hw.nonneg, h.large] with g a
    exact fun t ht => mul_nonneg (g t ht) (pow_nonneg (zero_le_one.trans a) _)
  past {s t} hi := by vdom [hw.past hi]

variable [c.Ready]

lemma pool : P.pool.Good := ⟨h.station.source, h.slow, h.base, h.time⟩

variable (z : P.pool.Spot)

lemma focus_cv : Cv (X.tail z.y) focus := by
  have q : Cv (X.tail z.y - focus) 0 :=
    cv_zero_iff.mpr (fun g => z.spot_cold h.pool g.of_ordinary)
  simpa using q.add (cv_const (a := focus))

lemma cove : Ev (z.y ∈ B.D.cove B.D.tail ∧ z.y ∈ B.D.punct) := z.cove h.pool

lemma zone : Ev (z.y ∈ P.S.zone) := by
  evrw [h.slow.zone]
  exact (h.cove z).mono fun g => g.1

lemma rho_hi : B.G.Dom (B.D.ρ z.y) z.d := (z.depth h.pool).2
lemma rho_lo : B.G.Dom z.d (B.D.ρ z.y) := (z.depth h.pool).1
lemma vertical : B.G.Dom (B.D.v z.y) z.d := z.vertical h.pool

lemma closed (hz : z.Closed) : B.Closed P.I z.y := by
  evt [h.cove z, z.time, hz] with g ht hz
  exact ⟨ht, hz, g.2⟩

lemma is_active (hz : z.Closed) (hl : ¬ B.Under z.y) :
    Ev (z.y ∈ P.S.active ∩ P.S.punct) := by
  evt [h.zone z, h.cove z, (z.closed_iff h.pool).mp hz, Ev.not_iff.mpr hl] with g f hi lo
  exact ⟨⟨g, le_of_not_gt lo, hi⟩, f.2⟩

lemma bad_lo : B.G.Dom z.d (B.bad z.y) := by
  by_cases ha : Ev (z.y ∈ P.S.active)
  · evrw [h.bad_active ha]
    exact h.rho_lo z
  · evrw [h.bad_other (Ev.not_iff.mpr ha)]
    exact z.d_bound

lemma graph_dom : B.G.Dom (B.D.lo (B.D.θ z.y)) z.d :=
  (h.tidy.lo_dom ((h.cove z).mono (·.1))).trans (h.rho_hi z)

end Scene

variable [c.Ready]

/-! ## The vertical segment -/

namespace Scene
variable (h : Scene P)
include h

omit h in
private lemma dom_between {a b v d : ℋ ℝ}
    (ha : G.Dom a d) (hb : G.Dom b d) (hv : Ev (v ∈ segment ℝ a b)) : G.Dom v d := by
  simpa using ((hb.sub ha).segment_left hv).add ha

private lemma slide_open (z : P.pool.Spot) {v : ℋ ℝ} (hv : B.G.Dom v z.d)
    (hi : Ev (v < B.D.hi (B.D.θ z.y))) :
    ∃ r : P.pool.Spot, r.Open ∧ Ev (r.t = z.t) ∧ Ev (r.ref = z.ref) ∧
      Ev (r.y = B.D.pt (z.y 0) v (B.D.θ z.y)) := by
  obtain ⟨r, t, e, y⟩ := z.shift h.pool hv
  refine ⟨r, (r.open_iff h.pool).mpr ?_, Ev.all (congrFun t _), Ev.all (congrFun e _), y⟩
  evt [y, hi]; rw [y]; simpa using! hi

/-- Taylor flatness from strictly below, along the vertical. -/
lemma flat (z : P.pool.Spot) (hz : z.Open)
    {k : ℕ∞} {J : ℕ} {s : ℋ ℝ} {f : ℋ (X 4 → E)}
    (hs : ∀ r : P.pool.Spot, r.Open → Ev (r.t = z.t) →
      B.G.Sym (k + J) f r.y (fun _ => R) s)
    (he : ∀ r : P.pool.Spot, r.Open → Ev (r.t = z.t) → B.Under r.y →
      Ev (f =ᶠ[𝓝 r.y] 0)) :
    B.G.Sym k f z.y (fun _ => R) (s * (R * z.d) ^ J) := by
  let u : ℋ ℝ := B.D.lo (B.D.θ z.y) - z.d
  have low : Ev (u < B.D.hi (B.D.θ z.y)) := by
    evt [h.sound, z.d_pos] with g hp
    exact (sub_lt_self _ hp).trans_le (g.lo_le_hi _)
  have hd : B.G.Dom u z.d := (h.graph_dom z).sub .refl
  have hi := (z.open_iff h.pool).mp hz
  refine sym_flat_vertical B.D z.y u ?_ ?_ ((h.vertical z).sub hd)
  · intro v hv
    obtain ⟨r, hr, ht, _, ey⟩ := h.slide_open z (dom_between hd (h.vertical z) hv) (by
      evt [hv, hi, low]; exact (convex_Iio _).segment_subset low hi hv)
    evrw [← ey]; exact hs r hr ht
  · obtain ⟨r, hr, ht, _, ey⟩ := h.slide_open z hd low
    have hu : B.Under r.y := by
      evt [ey, z.d_pos] with ey hp
      rw [ey, Drum.v_pt, Drum.θ_pt]
      exact sub_lt_self _ hp
    evt [ey, he r hr ht hu] with ey e
    rw [← ey]; exact subset_closure (mem_interior_iff_mem_nhds.mpr e)

/-- Apply Taylor flatness to the spatial slice. -/
lemma low (z : P.pool.Spot) (hz : z.Open) {J : ℕ} {f : ℋ (X 4 → E)}
    (hf : B.Prep P.I P.R w J f) :
    B.G.Dom (f z.y) (w z.t * P.R ^ c.r * (P.R * z.d) ^ J) := by
  have q := h.flat z hz (R := P.R) (k := 0) (J := J) (s := w z.t * P.R ^ c.r)
    (f := fun y => f (X.cons z.t (X.tail y)))
  have e : Ev (X.cons z.t (X.tail z.y) = z.y) := Ev.all (X.cons_tail z.y)
  refine (q ?_ ?_).val.congr (e.mono fun g => congrArg _ g)
  · intro r hr e
    rw [zero_add]
    evrw [← e]
    exact Sym.comp (f := X.tail) (g := fun z => f (X.cons (r.y 0) z))
      (hf.slice _ (inside r hr)) (Fits.xtail Fits.id)
  · intro r hr e hu
    evt [e, hf.under _ (inside r hr) hu] with t g
    have c : Tendsto (fun y => X.cons z.t (X.tail y)) (𝓝 r.y) (𝓝 r.y) := by
      rw [← t]
      exact (DataJet.pass _).comp (by apply Continuous.tendsto; fun_prop)
    exact c.eventually g

/-- Vertical approach from the interior. Neither the time envelope
nor stripe price has to be continuous: they are unchanged. -/
lemma boundary (z : P.pool.Spot) (hz : z.Closed) {f : ℋ (X 4 → E)} {s : ℋ ℝ}
    (hf : UCAt ⊤ f z.y)
    (hs : ∀ r : P.pool.Spot, r.Open → Ev (r.t = z.t) → Ev (r.d = z.d) → r.At ⊤ f s) :
    z.At ⊤ f s := by
  have uc : UCAt ⊤ (f ∘ z.map) z.x :=
    UCAt.comp hf (.of_ev (Ev.all (com_reg _ _ _ _)))
  -- Approach vertically from below; in the x coordinates of z this is...
  let line : ℋ (ℝ → X 4) :=
    fun v => uncom focus B.b z.ref (B.D.pt (z.y 0) v (B.D.θ z.y))
  -- So, enough to take x slightly down.
  refine Sym.of_closure (u := line '' Ico (B.D.v z.y - z.d) (B.D.v z.y)) ?_ uc ?_
  · evt [z.d_pos] with hd
    have t : ContinuousAt line (B.D.v z.y) := by
      unfold line
      refine (uncom_reg _ _ _ _).continuousAt.comp ?_
      unfold Drum.pt
      fun_prop
    have e : line (B.D.v z.y) = z.x := by unfold line; rw [Drum.pt_proj]; exact uncom_com ..
    have c : B.D.v z.y ∈ closure (Ico (B.D.v z.y - z.d) (B.D.v z.y)) := by
      rw [closure_Ico (sub_lt_self _ hd).ne]; exact right_mem_Icc.mpr (sub_lt_self _ hd).le
    exact e ▸ mem_closure_image t c
  intro x hx
  obtain ⟨v, e⟩ := Ev.exists_iff.mp hx
  have hv : B.G.Dom v z.d :=
    dom_between ((h.vertical z).sub .refl) (h.vertical z) (e.mono fun hv => by
      rw [segment_eq_Icc (hv.1.1.trans hv.1.2.le)]
      exact ⟨hv.1.1, hv.1.2.le⟩)
  have hi : Ev (v < B.D.hi (B.D.θ z.y)) := by
    evt [e, (z.closed_iff h.pool).mp hz] with e g; exact e.1.2.trans_le g
  -- This is a new spot r, with same depth, cap and shell map.
  obtain ⟨r, hr, ht, ref, y⟩ := h.slide_open z hv hi
  have d : Ev (r.d = z.d) := by
    unfold Pool.Spot.d; evrw [ht, ref]; exact Ev.all rfl
  have cap : Ev (r.cap = z.cap) := by
    evt [y, d]
    have w : P.pool.S.wid r.y = P.pool.S.wid z.y := by
      change P.stripe _ (B.D.θ _) = P.stripe _ (B.D.θ _)
      rw [y]; simp
    unfold Pool.Spot.cap; rw [w, d]
  have eq : Ev (r.x = x) := by
    evt [e, y, ref]; rw [← e.2]
    unfold line
    rw [← y, ← ref]
    exact (uncom_com ..).symm
  unfold Pool.Spot.map
  evrw [← eq, ← cap, ← ref]
  exact hs r hr ht d

end Scene

/-! ## Sharp output -/

/-- Target bound for high contact. -/
def Sharp (P : Room B) (w : ℋ (ℝ → ℝ)) (n : ℝ) (f : ℋ (X 4 → E)) :=
  ∀ z : P.pool.Spot, z.Open →
    z.At ⊤ f (w z.t * P.R ^ (7 * c.r) * z.d ^ n)

structure Range (c : Config) (J : ℕ) (N n : ℝ) : Prop where
  positive : 0 < N
  target : N + 30 ≤ n
  initial : N + 30 ≤ J
  cheap : J ≤ 2 * c.r

open Wave

lemma r_big : (10 : ℝ) ^ 18 ≤ c.r := by budget c []

/-- Feed the prepared remainder into Pool.Deep, using `low` as starter.
The model, growth, and rhs hypotheses are the remaining inputs
specific to each equation.

Price accounting (in addition to the envelope): starter value
bound losses fit within `R^(3r)`; model residual cost can be charged
up to `R^(6r)`. Also spending depth from `J` down to `N+30`.
Final cost fits within `R^(7r)`. -/
lemma Scene.boost (h : Scene P) {ι : Type} [Fintype ι] [DecidableEq ι]
    {J : ℕ} {N n : ℝ} {f : ℋ (X 4 → ι → ℝ)}
    {L : ℋ (LinearEq ι)} {axis : ℋ (ℝ → Coeff ι)}
    (hr : Range c J N n) (hw : Envelope B.G B.b.κ P.I w) (hp : B.Prep P.I P.R w J f)
    (hm : ∀ z : P.pool.Spot, z.Open → z.Models L axis)
    (hg : P.pool.Growth axis ((N - 1) * B.b.κ))
    (rhs : ∀ z : P.pool.Spot, z.Open → ∀ k : ℕ,
      z.At (k + 2) f (w z.t * P.R ^ (6 * c.r) * P.R ^ 4 * z.d ^ (N + 5)) →
      z.At k (Pool.lhs L f) (w z.t * P.R ^ (6 * c.r) * z.d ^ (n - 1))) :
    Sharp P w n f := by
  have d : P.pool.Deep f L axis (fun t => w t * P.R ^ (6 * c.r)) N n :=
    { range := ⟨hr.positive, hr.target⟩
      envelope := h.envelope_bump hw _
      model := hm
      growth := hg
      vanishes z hz hl := hp.under _ (inside z hz) hl
      low z hz := (h.low z hz hp).trans (by
        dominance! only [h.large, d_small z, z.d_pos, hr.initial, hr.cheap])
      crude z hz := by
        have hy := h.open_closed (inside z hz)
        have q := hp.rough _ (inside z hz)
        evrw [show Ev (z.y 0 = z.t) from Ev.all rfl] at q
        exact (q.mono (by dominance! only [h.large])).cost fun _ => by
          change B.G.Dom (P.R / B.bad z.y) (P.R / z.d)
          dominance only [h.bad_lo z, z.d_pos, (h.bad_mem hy).mono (·.1)]
      rhs := rhs }
  intro z hz
  apply Sym.mono (d.energy h.pool z hz)
  change B.G.Dom (w z.t * P.R ^ (6 * c.r) * P.R ^ 4 * z.d ^ n) (w z.t * P.R ^ (7 * c.r) * z.d ^ n)
  dominance only [h.large, r_big (c := c)]

/-! ### Choices of orders -/

def contactN (c : Config) : ℝ := c.r + 300
def auxN (c : Config) : ℝ := 0.35 * c.r
def auxOrder (c : Config) : ℝ := 0.8 * c.r

lemma W_small : (c.W : ℝ) ≤ 0.0001 * c.r := by
  budget c []

lemma surplus :
    c.α * c.D ∈ Icc (10 ^ 18) (0.001 * (c.r : ℝ)) := by
  unfold Config.α
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    budget c []
  · rw [inv_mul_eq_div]
    refine (div_le_self (by positivity) (by budget c [])).trans (by budget c [])

lemma order_lo : (c.r : ℝ) + 10000 ≤ order c := by
  unfold order; linarith [(surplus (c := c)).1]

lemma order_hi : order c ≤ 1.001 * (c.r : ℝ) := by
  unfold order; linarith [(surplus (c := c)).2]

lemma range : Range c (high c) (contactN c) (order c) := by
  constructor <;> budget c [order_lo (c := c)] [high, contactN]

lemma aux_range : Range c (auxHigh c) (auxN c) (auxOrder c) := by
  constructor <;> budget c [] [auxHigh, auxN, auxOrder]

/-! ## Regular terms -/

namespace Scene
variable (h : Scene P) (z : P.pool.Spot)
include h

lemma cheap (i : Fin 4) : B.G.Dom (1 : ℋ ℝ) (z.cap i) :=
  h.pay.trans ((z.hard_cradle h.pool 1).bound i)

lemma regular_at {f : ℋ (X 4 → E)} {s : ℋ ℝ}
    (hf : B.G.Sym ⊤ f z.y (fun _ => P.R) s) :
    z.At ⊤ f s :=
  hf.comp (f := z.map) (z.hard_cradle h.pool 1).map_fits

lemma flat_at (hz : z.Open) {s : ℋ ℝ} {f : ℋ (X 4 → E)}
    (hs : ∀ r : P.pool.Spot, r.Open → Ev (r.t = z.t) →
      B.G.Sym ⊤ f r.y (fun _ => P.R) s)
    (he : ∀ r : P.pool.Spot, r.Open → Ev (r.t = z.t) → B.Under r.y →
      Ev (f =ᶠ[𝓝 r.y] 0)) :
    z.At ⊤ f (s * P.R ^ (2 * c.r) * z.d ^ order c) := by
  apply h.regular_at
  apply (h.flat z hz (J := 2 * c.r) (R := P.R) (s := s)
    (fun r hr et => (hs r hr et).lower le_top) he).mono
  dominance only [order_hi (c := c), z.d_pos, d_small z]

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
