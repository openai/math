module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Program
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentRecenter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PDEKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Picard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Broadcast from one seat

The complex wave for a whole song at a single spot, including
Cauchy data. This carries out the physical broadcast of the
`Program`. In `Broadcast` we sum over seats and return to the
priced real wave, and identify Cauchy data with calibrated symbols.

Construction in `Palette`; `response_eq` here summarizes it. All the
wave and data statements below are modulo negligible errors.

* `solution`: the sum of modes `U` in centered coordinates. Cauchy data:
  a sum with the amplitudes from Packet reconstruction. Satisfies the
  equation `plate` on `Slab` with source the sum of tones.
* `trim`: extend to global symbol estimates, with support on the
  flight scale (modulo negligible). Negligible change on the slab up
  through the slicing time.
* `response`: back to Eulerian and subtract the bound-field displacement
  to turn the source into the signed emission.
* `Seated.response_eqn`: equation with signed source.
* `Seated.response_data`: reconstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped Dominance EvRW Price VDom

open ER Canon
open scoped Accelerate
open Wave Ret
open ShortWave (P)
open Ep (K l workV metric frozen toPrint fromPrint centerCT)
open Ep.Wider

/-! ## Preliminaries -/

public theorem P_finset {J : Type} (a : LinearEq IdS) (x : X 4) (s : Finset J)
    (u : J → CT) (h : ∀ j ∈ s, CAt 2 (u j) x) :
    P a (∑ j ∈ s, u j) x = ∑ j ∈ s, P a (u j) x := by
  simpa only [one_smul] using P_sum a x s (fun _ => 1) u h

public theorem pds_finset {J : Type} (w : List (Fin 4)) (x : X 4)
    (t : Finset J) (f : J → CT) (h : ∀ j ∈ t, CAt w.length (f j) x) :
    pds w (∑ j ∈ t, f j) x = ∑ j ∈ t, pds w (f j) x := by
  rw [Finset.sum_fn]
  exact pds_sum w h

theorem P_small {x : ℋ (X 4)} {d b : ℝ} {a : ℋ (LinearEq IdS)} (ha : K.Sym d b a x)
    (hd : 0 ≤ d) {u : ℋ CT} (h : ∀ t : ℝ, K.Sym d t u x) :
    K.Negl (P a u x) := by
  intro t
  refine Scale.Bd.sub ((((h (t-2*d)).kpd 0).kpd 0).kval.mono (by price)) ?_
  exact (acc_sym ha (h (t-2*d-b)) hd).kval.mono (by price)

/-! ## Setup -/

variable [Epoch]
  {c : Tint} {q : ℋ (Seat c)} {s : ℋ Song} {x : ℋ (X 4)}
  {v v' : ℋ Low}
  {y : ℋ (X 3)}

/-- Index the two data by a bit. -/
@[expose] public def word : Bool → List (Fin 4)
  | false => []
  | true => [0]

namespace Seat

variable [Cur] (q : Seat c) (n : Term) (v : Low) (i : ℤ)

/-- Expected displacement & velocity amplitudes; synthesizing with
the song will give both Cauchy data on the slice. -/
@[expose] public def amplitude : Bool → X 3 → Ten ℂ
  | false => q.lifted n.k (q.payload n.k n.2) v i
  | true => play c n.k (velocity c v i) (q.lifted n.k (q.payload n.k n.2) v i)

end Seat

theorem Here.slab (hy : Here y) : Slab (X.cons 0 y) :=
  ⟨Scale.Bd.cons .zero hy, .zero⟩

section
variable [Cur]

/-- Centered equation. -/
abbrev plate (c : Tint) (v : Low) (i : ℤ) : LinearEq IdS := (Ep.printBase c.sender i v.lf).p

/-- Eulerian. -/
public abbrev lab (v : Low) : LinearEq IdS := (frozen v.lf).eWave (metric v.lf)

theorem center_sub (a : Bool) (i : ℤ) (u w : CT) :
    centerCT a i (u - w) = centerCT a i u - centerCT a i w :=
  funext fun _ => by simp only [Pi.sub_apply, Ep.centerCT_eq, map_sub]

public theorem center_sum (a : Bool) (i : ℤ) {J : Type} (T : Finset J) (u : J → CT) :
    centerCT a i (∑ j ∈ T, u j) = ∑ j ∈ T, centerCT a i (u j) :=
  funext fun _ => by simp only [Finset.sum_apply, Ep.centerCT_eq, map_sum]

/-- Complex emission with price still removed: the source (`false`)
or bound field (`true`), summed over signs. -/
@[expose] public def emit (d : Bool) (t : Spot) (v : Low) (i : ℤ) : CT :=
  ∑ σ, Ep.gleamField d v t i σ

theorem response_eq (q : Seat c) (s : Song) (v : Low) (i : ℤ) :
    q.response s v i =
      translate c.sender i (trim (q.solution s v i)) - emit true (q.spot s) v i :=
  rfl

end

theorem center_response [Ep.Photo] (q : ℋ (Seat c)) (s : ℋ Song) (v : ℋ Low) (i : ℋ ℤ) :
    Ev (centerCT c.sender i (q.response s v i) =
      (fun y => trim (q.solution s v i) y - centerCT c.sender i (emit true (q.spot s) v i) y)) := by
  evt [center_translate c.sender i (trim (q.solution s v i))] with h
  rw [response_eq, center_sub, h]
  rfl

/-! ## Cutoff -/

section
open scoped Topology

def cutoff [Cur] (x : X 4) : ℝ :=
  shutter (K.val ^ l * x 0) * mask (0.9 * l) 0 (X.tail x)

theorem cutoff_sym (x : ℋ (X 4)) : K.Sym l 0 cutoff x := by
  have t : K.Wander l 0 (fun y => K.val ^ l * y 0) x :=
    (((Gauge.Drift.kid x).apply 0).ksmul (K.pow_mag l).1).kmono (by price)
  have y : K.Wander l (-(0.9*l)) X.tail x :=
    Gauge.Drift.pi fun i => ((Gauge.Drift.kid x).apply i.succ).kmono (by price only [Ret.lp])
  exact (t.kcutoff shutter.hasCompactSupport shutter.contDiff).kmul₀
    (y.kthen (mask_cap _ _ _))

theorem cutoff_zero (hx : ¬ Slab x) : Ev (cutoff x = 0) := by
  by_cases ht : K.Bd (-l) (x 0)
  · have hy : ¬ K.Bd (-(0.9*l)) (X.tail x - 0) := by
      intro hy
      simp only [sub_zero] at hy
      refine hx ⟨?_, ht⟩
      exact ((ht.cons_max hy).mono (by price only [Ret.lp])).congr (.all (X.cons_tail _))
    exact (mask_zero hy).mono fun h => mul_eq_zero_of_right _ h
  · have ht' : Ev (4 ≤ ‖K.val ^ l * x 0‖) := by dominance only [ht]
    evt [ht']
    apply mul_eq_zero_of_left
    apply shutter.zero_of_le_dist
    rwa [dist_zero_right]

theorem cutoff_one (hx : K.Bd (-l) x)
    (lo : Ev (-2 * flight < x 0)) (hi : Ev (x 0 ≤ flight)) :
    Ev (cutoff x = 1) := by
  have hy : K.Fine (0.9*l) (X.tail x - 0) := by
    simp only [sub_zero]
    dominance only [hx.tail, Ret.lp]
  evt [lo, hi, mask_one hy] with lo hi hy
  unfold cutoff
  rw [hy, mul_one]
  apply shutter.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change |K.val ^ l * x 0| ≤ 3
  have e : K.val ^ l * flight = 1 := by
    rw [flight, ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]
  price only [e, lo, hi, Real.rpow_pos_of_pos K.pos l]

theorem cutoff_germ (hx : ¬ Slab x) :
    Ev (∀ᶠ y in 𝓝 x, cutoff y = 0) := by
  refine germ_of_bd (-l) (fun y hy => cutoff_zero ?_)
  exact fun hy' => hx (hy'.near le_rfl (by vdom [hy]))

theorem cutoff_negl {u : ℋ (Ten ℂ)} (hu : Slab x → K.Negl u) : K.Negl (cutoff x • u) := by
  by_cases hx : Slab x
  · exact (cutoff_sym x).kval.modt.smul_negl (hu hx)
  evrw [cutoff_zero hx]
  simp only [zero_smul]
  exact .zero

end

/-! ## Waves: superposing hyperfinitely many frequencies -/

theorem subflight {y : ℋ (X 4)} {d : ℝ}
    (hy : K.Bd d (y - x)) (hd : d < -l) : Ev (10 * |y 0 - x 0| < flight) := by
  have h : K.Bd d (y 0 - x 0) := hy.coord 0
  unfold flight
  dominance only [h, hd]

variable [Ladder]

theorem cap_x (c : Tint) : l < c.x := by price [gaps c]

public theorem chart_cost (c : Tint) : Ep.z ≤ c.x := by price [cap_x c]

theorem plate_sym [Ep.PrintKit] (hv : Low.Good v) (i : ℋ ℤ) (hx : Slab x) :
    K.Sym c.x 0 (plate c v i) x :=
  ((Ep.PrintKit.regular _ i hv.lf).good.sym _ hx.1).kcost (cap_x c).le

theorem lab_sym [Ep.PDEKit] (hv : Low.Good v) (hx : (workV 55).has x) :
    K.Sym c.x (4 * Ep.z) (lab v) x :=
  (View.Band.bare_sym (d := workV 55) (Ep.PDEKit.actual hv.lf).1 (by price) x hx).kcost
    (chart_cost c)

namespace Seated

variable [Ep.PrismWindow] [PlateKit]
variable (hq : Seated q) (hs : Book q.page s)
include hq hs

theorem term {n : ℋ Term} (hn : Ev (n ∈ terms s)) :
    Mode q n.k (q.payload n.k n.2) :=
  hq.payload_mode (hq.pitch hs hn).wide _

variable (hv : Low.Good v) (i : ℋ ℤ)
include hv

theorem solution_sym (hx : Slab x) :
    K.Sym c.x 5200 (q.solution s v i) x := by
  unfold Seat.solution
  simp only [Finset.sum_fn (α := X 4)]
  refine (Gauge.Sym.hsum_card fun n hn =>
    (Gauge.Sym.kconst (hq.pitch hs hn).amount).ksmul
      (((hq.term hs hn).wave hv i).reg _ hx)).mono ?_
  dominance only [hs.card]

theorem solution_compact : Ret.Compact (q.solution s v i) := by
  intro x hx h
  by_contra far
  apply h
  simp only [Seat.solution, Finset.sum_apply, Pi.smul_apply]
  refine .hsum hs.card.modt fun n hn => (hq.pitch hs hn).amount.modt.smul_negl ?_
  exact not_not.mp (mt (((hq.term hs hn).wave hv i).sol.comp x hx) far)

theorem term_reg (hx : Slab x) (m : ℕ) :
    Ev (∀ n ∈ terms s, CAt m (q.U n.k (q.payload n.k n.2) v i) x) :=
  UCAt.summands (fun _ hn => (((hq.term hs hn).wave hv i).reg _ hx).uc) _ le_top

/-! ### Solution Cauchy data -/

theorem amplitude {n : ℋ Term} (hn : Ev (n ∈ terms s)) (hy : Here y) (b : Bool) :
    K.Negl (factor n.k • pds (word b) (q.U n.k (q.payload n.k n.2) v i) (X.cons 0 y) -
      ex (y ⬝ᵥ n.k) • q.amplitude n v i b y) := by
  have hw := (hq.term hs hn).wave hv i
  cases b
  · exact hw.val hy
  · exact hw.vel hy

theorem solution_data (hy : Here y) (b : Bool) :
    K.Negl (pds (word b) (q.solution s v i) (X.cons 0 y) -
      ∑ n ∈ terms s, n.coeff • ex (y ⬝ᵥ n.k) • q.amplitude n v i b y) := by
  have e : Ev (pds (word b) (q.solution s v i) (X.cons 0 y) =
      ∑ n ∈ terms s, n.coeff • factor n.k •
        pds (word b) (q.U n.k (q.payload n.k n.2) v i) (X.cons 0 y)) := by
    evt [hq.term_reg hs hv i hy.slab (word b).length] with h
    unfold Seat.solution
    rw [pds_finset]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [smul_comm n.coeff, ← smul_assoc]
      exact pds_clm (ContinuousLinearMap.lsmul ℝ ℂ n.amount) (word b) (h n hn)
    · exact fun n hn => (h n hn).clm (ContinuousLinearMap.lsmul ℝ ℂ n.amount)
  evrw [e]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  exact .hsum hs.card.modt fun n hn =>
    (hq.pitch hs hn).coeff.modt.smul_negl (hq.amplitude hs hv i hn hy b)

/-! ### Trimming -/

theorem trim_sym (x : ℋ (X 4)) :
    K.Sym c.x 5200 (trim (q.solution s v i)) x := by
  by_cases hx : Slab x
  · exact ((cutoff_sym x).kcost (cap_x c).le).ksmul₀ (hq.solution_sym hs hv i hx)
  refine Gauge.Sym.zero.congr ((cutoff_germ hx).mono fun h => h.mono fun y hy => ?_)
  change cutoff y • _ = 0
  rw [hy, zero_smul]

theorem trim_support (hx : ¬ K.Bd (-l) x) :
    K.Negl (trim (q.solution s v i) x) := by
  refine cutoff_negl fun h => ?_
  by_contra h'
  exact hx (hq.solution_compact hs hv i x h h').1

/-- Through the slice, cutoff does not affect the solution (in jets). -/
theorem trim_cheap (hx : Slab x) (ht : Ev (x 0 ≤ 0)) (a : ℝ) :
    K.Sym c.x a (trim (q.solution s v i) - q.solution s v i) x := by
  refine Ret.renew_sub (fun y _ => hq.trim_sym hs hv i y)
    (fun y hy => hq.solution_sym hs hv i (hx.near (cap_x c).le hy)) (fun y hy => ?_)
  change K.Bd a (cutoff y • q.solution s v i y - q.solution s v i y)
  by_cases h : K.Negl (q.solution s v i y)
  · exact (cutoff_negl (fun _ => h) a).sub (h a)
  obtain ⟨h1, h2⟩ := hq.solution_compact hs hv i y (hx.near (cap_x c).le hy) h
  have hi : Ev (y 0 ≤ flight) := by
    evt [ht, subflight hy (neg_lt_neg (cap_x c))] with ht h
    price only [ht, h]
  evrw [cutoff_one h1 h2 hi]
  simp only [one_smul, sub_self]
  exact .zero

/-! ### Centered wave equation -/

variable [Ep.ToneKit]

theorem solution_eqn (hx : Slab x) :
    K.Negl (P (plate c v i) (q.solution s v i) x -
      ∑ σ, Ep.tone c.sender i v (q.spot s) σ x) := by
  refine Scale.Negl.trans ?_ (hq.tone_blend hv i hs hx.1).symm
  have e : Ev (P (plate c v i) (q.solution s v i) x =
      ∑ n ∈ terms s, n.amount • P (plate c v i)
        (q.U n.k (q.payload n.k n.2) v i) x) := by
    evt [hq.term_reg hs hv i hx 2] with h
    exact P_sum _ _ _ _ _ h
  evrw [e]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  exact .hsum hs.card.modt fun n hn => (hq.pitch hs hn).amount.modt.smul_negl
    (((hq.term hs hn).wave hv i).sol.wave x hx)

theorem trim_plate [Ep.PrintKit] (hx : Slab x) (ht : Ev (x 0 ≤ 0)) :
    K.Negl (P (plate c v i) (trim (q.solution s v i)) x -
      ∑ σ, Ep.tone c.sender i v (q.spot s) σ x) := by
  refine Scale.Negl.trans ?_ (hq.solution_eqn hs hv i hx)
  evrw [← P_sub (plate c v i) (hq.trim_sym hs hv i x).uc (hq.solution_sym hs hv i hx).uc]
  exact P_small (plate_sym hv i hx) (by price [cap_x c]) (hq.trim_cheap hs hv i hx ht)

end Seated

/-! ## Signed emissions -/

variable [Ep.GleamKit]

section
variable (d : Bool) {t : ℋ Spot} (ht : Spot.Ready c t) (hv : Low.Good v) (i : ℋ ℤ)
include ht hv

omit [Ladder] in
theorem emit_sym (x : ℋ (X 4)) :
    K.Sym c.x 8500 (emit d t v i) x := by
  simp only [emit, Finset.sum_fn (α := X 4)]
  exact .sum _ fun σ _ => (Ep.GleamKit.law d ht i σ).sym hv x

public theorem emit_hit (x : ℋ (X 4))
    (hit : ¬ K.Negl (emit d t v i x)) :
    K.Bd (-l) (toPrint c.sender i x) ∧ Ev (toPrint c.sender i x 0 < -0.1 * flight) := by
  have near : K.Bd (-1.5 * Ep.r) (toPrint c.sender i x - t.center) := by
    by_contra far
    apply hit
    simp only [emit, Finset.sum_apply]
    exact negl_slots fun σ _ => not_not.mp (mt ((Ep.GleamKit.law d ht i σ).support hv x) far)
  constructor
  · vdom [near, ht.center_bd]
  · evt [ht.time_range, subflight near (by price)] with time dt
    unfold flight at dt ⊢
    price only [time, dt]

theorem emit_far (hx : ¬ K.Bd (-l) (toPrint c.sender i x)) :
    K.Negl (emit d t v i x) := by
  by_contra hit
  exact hx (emit_hit d ht hv i x hit).1

variable [Ep.Photo]

theorem centered_sym (x : ℋ (X 4)) :
    K.Sym c.x 8500 (centerCT c.sender i (emit d t v i)) x :=
  pull_sym _ _ (chart_cost c) (emit_sym d ht hv i _)

theorem centered_edge (hx₀ : Ev (x 0 = 0)) (a : ℝ) :
    K.Sym c.x a (centerCT c.sender i (emit d t v i)) x := by
  refine Ret.renew (fun y _ => centered_sym d ht hv i y) (fun y hy => ?_)
  refine ((Ep.Wider.negl _ _ y _).mpr ?_) a
  by_contra hit
  have e := (emit_hit d ht hv i (fromPrint c.sender i y) hit).2
  refine (Ev.not_iff.mp ?_) e
  evt [Ep.Photo.data, hx₀, subflight hy (neg_lt_neg (cap_x c))] with h hx₀ dt
  rw [h.to_from]
  price only [hx₀, dt]

/-- The tone force includes the effect of the bound field `gleamD`.
Accordingly the displacement solving with source the emission itself
must subtract that bound field. -/
theorem emit_plate (x : ℋ (X 4)) :
    Ev (centerCT c.sender i (emit false t v i) x +
      P (plate c v i) (centerCT c.sender i (emit true t v i)) x =
      ∑ σ, Ep.tone c.sender i v t σ x) := by
  have reg : Ev (∀ σ : Bool, CAt 2 (centerCT c.sender i (Ep.gleamD v t i σ)) x) :=
    Ev.forall_iff.mpr fun σ =>
      (pull_sym _ _ (chart_cost c)
        ((Ep.GleamKit.law true ht i σ).sym hv _)).uc _ le_top
  evt [reg]
  simp only [emit, center_sum]
  rw [P_finset _ _ _ _ (fun σ _ => reg σ), Finset.sum_apply, ← Finset.sum_add_distrib]
  rfl

end

/-! ## Eulerian response -/

namespace Seated

variable [Ep.Photo] [PlateKit]
variable (hq : Seated q) (hs : Book q.page s)
include hq hs

section
variable (hv : Low.Good v) (i : ℋ ℤ)
include hv

public theorem response_sym (x : ℋ (X 4)) :
    K.Sym c.x 8500 (q.response s v i) x :=
  .sub ((translate_sym _ _ (chart_cost c) (hq.trim_sym hs hv i _)).kmono (by price))
    (emit_sym true (hq.spot_ready hs) hv i x)

public theorem response_far (hx : ¬ K.Bd (-l) (toPrint c.sender i x)) :
    K.Negl (q.response s v i x) := by
  simp only [response_eq, Pi.sub_apply]
  exact (translate_negl _ _ (hq.trim_support hs hv i hx)).sub
    (emit_far true (hq.spot_ready hs) hv i hx)

/-- Back in centered coordinates at the slice, we have the original
solution (trimming doesn't matter there, and the bound-field adjustment
is absent). -/
theorem response_edge (hx : Slab x) (hx₀ : Ev (x 0 = 0)) (a : ℝ) :
    K.Sym c.x a (centerCT c.sender i (q.response s v i) - q.solution s v i) x := by
  evrw [center_response q s v i]
  exact ((hq.trim_cheap hs hv i hx (hx₀.mono fun e => e.le) a).sub
    (centered_edge true (hq.spot_ready hs) hv i hx₀ a)).congr
    (.all (Filter.Eventually.of_forall fun _ => sub_right_comm ..))

public theorem center_reg (x : ℋ (X 4)) :
    UCAt ⊤ (centerCT c.sender i (q.response s v i)) x :=
  (pull_sym _ _ (chart_cost c) (hq.response_sym hs hv i _)).uc

/-- Slice data recovered by synthesis. -/
public theorem response_data (hy : Here y) (b : Bool) :
    K.Negl (pds (word b) (centerCT c.sender i (q.response s v i)) (X.cons 0 y) -
      ∑ n ∈ terms s, n.coeff • ex (y ⬝ᵥ n.k) • q.amplitude n v i b y) := by
  refine Scale.Negl.trans ?_ (hq.solution_data hs hv i hy b)
  intro a
  have h := hq.response_edge hs hv i hy.slab (.all rfl) (a - c.x * (word b).length)
  refine ((h.kword (word b)).mono (by price)).congr ?_
  evt [hq.center_reg hs hv i (X.cons 0 y) (word b).length le_top,
    (hq.solution_sym hs hv i hy.slab).uc (word b).length le_top] with h₁ h₂
  exact pds_sub (word b) h₁ h₂

/-! ### Response equation -/

theorem response_cheap (hx : ¬ K.Bd (-l) (toPrint c.sender i x)) (a : ℝ) :
    K.Sym c.x a (q.response s v i) x := by
  refine Ret.renew (fun y _ => hq.response_sym hs hv i y) (fun y hy => ?_)
  have ha : Around x y := hy.mono (by price [cap_x c])
  have shift : K.Bd (-c.x) (toPrint c.sender i y - toPrint c.sender i x) :=
    .of_dom ((glide_lip (fun w _ => Ep.Photo.to_reg _ i w) ha .refl).trans hy.dom.norm)
  exact hq.response_far hs hv i (by vdom [shift, hx, cap_x c]) a

variable [Ep.ToneKit] [Ep.PrintKit]

theorem response_plate (hx : Slab x) (ht : Ev (x 0 ≤ 0)) :
    K.Negl (P (plate c v i) (centerCT c.sender i (q.response s v i)) x -
      centerCT c.sender i (emit false (q.spot s) v i) x) := by
  evrw [center_response q s v i,
    P_sub (plate c v i) (hq.trim_sym hs hv i x).uc
      (centered_sym true (hq.spot_ready hs) hv i x).uc]
  refine (hq.trim_plate hs hv i hx ht).congr ?_
  evt [emit_plate (hq.spot_ready hs) hv i x] with e
  rw [← e, add_comm, sub_add_eq_sub_sub]

variable [Ep.Recenter]

theorem response_here (hx : Slab x) (ht : Ev (x 0 ≤ 0)) :
    K.Negl (P (lab v) (q.response s v i) (fromPrint c.sender i x) -
      emit false (q.spot s) v i (fromPrint c.sender i x)) := by
  apply (Ep.Wider.negl _ _ x (P (lab v) _ - _)).mp
  simp only [center_sub, Pi.sub_apply]
  evrw [Ep.Recenter.pull_P _ _ hx.1 hv.lf
    ((hq.response_sym hs hv i (fromPrint c.sender i x)).uc 2 le_top)]
  exact hq.response_plate hs hv i hx ht

/-- Complex equation per seat: displacement without conjugate
and with the spot price still removed. `response_here` is this
identification in the centered print slab, through nonpositive slice
time. That's enough (`response_cheap` and `emit_far`). -/
public theorem response_eqn [Ep.PDEKit] (hx : (workV 55).has x)
    (ht : Ev (x 0 ≤ Ep.printTime c.sender + Ep.mark i)) :
    K.Negl (P (lab v) (q.response s v i) x - emit false (q.spot s) v i x) := by
  by_cases near : K.Bd (-l) (toPrint c.sender i x)
  · have h : Slab (toPrint c.sender i x) := ⟨near.mono (by price), near.coord 0⟩
    have ht' : Ev (toPrint c.sender i x 0 ≤ 0) := by
      evt [Ep.Photo.data, ht] with h t
      rwa [h.to_time, sub_nonpos]
    exact (hq.response_here hs hv i h ht').congr
      (Ep.Photo.data.mono fun h => by rw [h.from_to])
  · exact (P_small (lab_sym hv hx) (by price [cap_x c]) (hq.response_cheap hs hv i near)).sub
      (emit_far false (hq.spot_ready hs) hv i near)

end

/-! ### Plot and synchronization -/

public theorem response_plot {v : ℋ (ℝ → Low)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
    (hp' : Low.Plots .arc v) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.Plot .arc (fun t => q.response s (v t) i x) := by
  simp only [response_eq, Pi.sub_apply]
  refine .sub (translate_plot _ _ ?_) ?_
  · -- trimmed solution at the corresponding point
    let y : ℋ (X 4) := toPrint c.sender i x
    change K.Plot _ (fun t => cutoff y • _)
    by_cases hy : Slab y
    · refine .smul (.const_bd (cutoff_sym y).kval) ?_
      simp only [Seat.solution, Finset.sum_apply, Pi.smul_apply]
      exact .hsum hs.card fun n hn =>
        .smul (.const_bd (hq.pitch hs hn).amount) (((hq.term hs hn).plot hv hp' i).1 y hy)
    · evrw [cutoff_zero hy]
      simp only [zero_smul]
      exact .const ⟨0, .zero⟩
  · simp only [emit, Finset.sum_apply]
    exact plot_slots fun σ _ =>
      (Ep.GleamKit.law true (hq.spot_ready hs) i σ).plots (k := .arc) hv hp' x

public theorem response_sync (hv : Low.Good v) (hv' : Low.Good v') {τ : Ep.RefTime}
    (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) (x : ℋ (X 4)) :
    K.Negl (q.response s v i x - q.response s v' (i + τ.epochs) (x + τ.offset)) := by
  simp only [response_eq, Pi.sub_apply]
  refine ((translate_sync _ _ τ ?_).sub ?_).congr (.all (sub_sub_sub_comm ..))
  · -- trimmed solution
    let y : ℋ (X 4) := toPrint c.sender i x
    change K.Negl (cutoff y • _ - cutoff y • _)
    simp only [← smul_sub]
    refine cutoff_negl fun hy => ?_
    simp only [Seat.solution, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib,
      ← smul_sub]
    exact .hsum hs.card.modt fun n hn => (hq.pitch hs hn).amount.modt.smul_negl
      (((hq.term hs hn).sync hv hv' lf drive hi).1 y hy)
  · simp only [emit, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact negl_slots fun σ _ =>
      (Ep.GleamKit.law true (hq.spot_ready hs) i σ).sync hv hv' hi lf drive x

end Seated

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
