module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Assay
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Calendar Set
open scoped FastVector

/-!
## Instantaneous operations

Year-internal payment at the repeat steps (Paper IV GV, Paper V
§14), from the marking identities of the play. No chamber propagation
is needed here, but we need **two** prices for a donation edit: from
the whole ball for ordinary pricing, and from the excised rim to
preserve a better clean price after the edit. We also preserve a
protected price where those edits are absent.
-/

namespace Score

open Prober

/-! ### Accounting -/

public lemma charge {x y : R3} {B : ℝ} (h : ‖x - y‖ ≤ B) : ‖x‖ ≤ ‖y‖ + B :=
  (norm_le_norm_add_norm_sub' ..).trans (add_le_add le_rfl h)

variable [Scale] [P : Params] {d : Plan} {i s : ℕ}

/-- Margin for low charges on a base-price episode. -/
public abbrev buffer (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-3 * yFund i) (-0.02 * xFund i))

public lemma base_nonneg : 0 ≤ basePrice d i s := (Real.exp_pos _).le.trans (base_lo d ..)

public lemma base_pay [Separated P] [Funded i] :
    inkGain i * basePrice d i s + buffer d i ≤ basePrice d i (s + 1) := by
  have growth : 1 ≤ stride i ^ s := one_le_pow₀ (Real.one_le_exp (scalePower_pos ..).le)
  unfold basePrice
  rw [pow_succ]
  cases d <;> bank [growth]

/-! ### Disjoint edits -/

variable [Markers] {x : R3}

@[expose] public def giftEdit (i : ℕ) (e : Flow) (x : R3) :=
  ∑ b ∈ Markers.donors i, b.read e x

section
variable {e : Flow} {b : Mark} [Laid i]

lemma unique {c : Mark} (hb : b ∈ Markers.donors i) (hc : c ∈ Markers.donors i)
    (hx : x ∈ b.cover) (hy : x ∈ c.cover) : b = c :=
  by_contra fun h => Set.disjoint_left.mp (Laid.separate hb hc h) hx hy

lemma gift_cover (hb : b ∈ Markers.donors i) (hx : x ∈ b.cover) : giftEdit i e x = b.read e x :=
  Finset.sum_eq_single_of_mem b hb
    (fun _ hc hne => read_off (Laid.width hc) _ (fun hy => hne (unique hc hb hy hx)))

lemma gift_eclipse (hx : x ∈ eclipse i) : giftEdit i e x = e x := by
  obtain ⟨c, hc, hd⟩ := hx
  have hd' : x ∈ c.core := hd.le
  have hw := Laid.width hc
  exact (gift_cover hc (core_cover hw hd')).trans (read_core hw _ hd')

lemma gift_off (hx : ∀ c ∈ Markers.donors i, x ∉ c.cover) : giftEdit i e x = 0 :=
  Finset.sum_eq_zero (fun _ hc => read_off (Laid.width hc) _ (hx _ hc))

public lemma gift_safe (hx : x ∈ protectedBall i 0.009) : giftEdit i e x = 0 :=
  gift_off (fun _ hc hy => Set.disjoint_left.mp (Laid.safe hc) hy hx)

lemma gift_small {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ c ∈ Markers.donors i, ‖c.read e x‖ ≤ A) : ‖giftEdit i e x‖ ≤ A := by
  by_cases hx : ∃ c ∈ Markers.donors i, x ∈ c.cover
  · obtain ⟨c, hc, hx⟩ := hx
    rw [gift_cover hc hx]
    exact hf c hc
  rw [gift_off (fun _ hc hy => hx ⟨_, hc, hy⟩), norm_zero]; exact hA

/-- Through-edit gain, from off-eclipse cost only. -/
public lemma gift_bound [Separated P] [Funded i] {A : ℝ} (hA : 0 ≤ A) (he : Continuous e)
    (hf : ∀ y ∈ clean i 0.19 \ eclipse i, ‖e y‖ ≤ A)
    (hx : x ∈ clean i 0.19) :
    ‖e x - giftEdit i e x‖ ≤ A + vpow 20 i * A := by
  by_cases dark : x ∈ eclipse i
  · rw [gift_eclipse dark, sub_self, norm_zero]
    exact add_nonneg hA (mul_nonneg (scalePower_pos ..).le hA)
  apply norm_sub_le_of_le (hf _ ⟨hx, dark⟩)
  refine gift_small (mul_nonneg (scalePower_pos ..).le hA) (fun b hb => ?_)
  have hw := Laid.width hb
  refine read_rim hw he hA ?_ (fun ht => dark ⟨b, hb, ht⟩)
  intro y hy
  refine hf y ⟨Laid.placed hb (cover_band hw hy.1), ?_⟩
  rintro ⟨c, hc, hd⟩
  have : b = c := unique hb hc hy.1 (core_cover (Laid.width hc) hd.le)
  subst c
  exact hy.2 hd

end

/-! ### Repeat bills -/

variable [Almanac]

section
omit [Markers]
variable {r : ℝ} [Reserves i]

public lemma clean_high (le : r ≤ 0.48) (hx : x ∈ clean i r) :
    0.65 ≤ S i 0 x :=
  le_trans (by norm_num) (Reserves.minus _ (clean_mono le hx))

public lemma protected_high (le : r ≤ 0.010) (hx : x ∈ protectedBall i r) :
    0.65 ≤ S i 0 x :=
  clean_high le_rfl (Reserves.includes (protected_mono le hx))

end

variable [Calendar] [Cinema]
variable {j : ℕ} {p : GeoBudget} {f : Film} {u y : ℕ → Flow}

namespace Play

variable (h : Play d i p 0 f (j + 1) u y)

include h in
lemma donate (e : j = dona i) (hx : x ∈ Lens.arena i 0 j) :
    ‖y (j + 1) x‖ ≤ ‖y j x - giftEdit i (y j) x‖ + cutFee i :=
  charge ((h.marked (Nat.lt_succ_self j) rfl).donation e x hx)

include h in
lemma abandon (e : j = leave i) (hx : x ∈ Lens.arena i 0 j) :
    ‖y (j + 1) x‖ ≤ ‖y j x‖ + cutFee i :=
  charge ((h.marked (Nat.lt_succ_self j) rfl).cut e x hx)

variable [sep : Separated P] [Stamped i] [Reserves i] [Funded i]

/-- Assignment clears the deep seal. -/
public lemma deep_mark (h : Play d i p 0 f (assign i + 1) u y)
    (hx : depth d 8 ≤ Almanac.D i (time i 0 (assign i + 1)) x) :
    ‖y (assign i + 1) x‖ ≤ deepPrice d i 8 := by
  have high := (depth_lo d).trans hx
  rw [time_assign_succ] at high
  have bay := bay_of_d (a := 0) (x := x) (.inr (land_lt i).le)
    (by rw [time_assign]; exact le_trans (by norm_num) high)
  rw [(h.marked (Nat.lt_succ_self _) rfl).assignment rfl x
      (Lens.bay_arena (bay_mono (by norm_num) bay)),
    read_core Reserves.assist_width _ (Reserves.reaches (le_trans (by norm_num) high)),
    sub_self, norm_zero]
  exact (Real.exp_pos _).le.trans (deep_lo d ..)

omit [Markers] [Cinema] [Reserves i] in
lemma minus_arena (high : 0.65 ≤ S i 0 x) :
    x ∈ Lens.arena i 0 j :=
  Lens.bay_arena (bay_mono (by norm_num) (bay_of_s (le_trans (by norm_num) high)))

public lemma cutP (h : Play d i p 0 f (leave i + 1) u y)
    (hx : x ∈ protectedBall i 0.003) :
    ‖y (leave i + 1) x‖ ≤ protectedPrice d i 5 := by
  apply (h.abandon rfl (minus_arena (protected_high (by norm_num) hx))).trans
  have old := h.prior (.operation (not_positive_leave i))
    x (.special (.leaveP (protected_mono (by norm_num) hx)))
  cases d <;> bank [old]

public lemma cutC (h : Play d i p 0 f (leave i + 1) u y)
    (hx : x ∈ clean i 0.14) :
    ‖y (leave i + 1) x‖ ≤ cleanPrice d i 5 := by
  apply (h.abandon rfl (minus_arena (clean_high (by norm_num) hx))).trans
  have old := h.prior (.operation (not_positive_leave i))
    x (.special (.leaveC (clean_mono (by norm_num) hx)))
  cases d <;> bank [old]

variable [Laid i]

public lemma markP (h : Play d i p 0 f (dona i + 1) u y)
    (hx : x ∈ protectedBall i 0.009) :
    ‖y (dona i + 1) x‖ ≤ protectedPrice d i 3 := by
  apply (h.donate rfl (minus_arena (protected_high (by norm_num) hx))).trans
  rw [gift_safe hx, sub_zero]
  have old := h.prior (.operation (not_positive_dona i))
    x (.special (.donaP (protected_mono (by norm_num) hx)))
  cases d <;> bank [old]

public lemma markC (h : Play d i p 0 f (dona i + 1) u y)
    (hx : x ∈ clean i 0.18) :
    ‖y (dona i + 1) x‖ ≤ cleanPrice d i 3 := by
  have lt := Nat.lt_succ_self (dona i)
  have old : ∀ z ∈ clean i 0.19 \ eclipse i, ‖y (dona i) z‖ ≤ cleanPrice d i 2 :=
    fun _ hz => h.prior (.operation (not_positive_dona i)) _ (.special (.donaC hz))
  apply (h.donate rfl (minus_arena (clean_high (by norm_num) hx))).trans
  have through := gift_bound (by bank []) (h.ready lt).smooth.continuous old
    (clean_mono (by norm_num) hx)
  cases d <;> bank [through]

include h

/-- Ordinary price survives each repeat. -/
public lemma punch [Snapshots i] (np : ¬ Positive i j)
    (st : Stage i 0 j s)
    (hx : x ∈ bay i 0 (j + 1) (width d (s + 1))) :
    ‖y (j + 1) x‖ ≤ basePrice d i (s + 1) := by
  have lt := Nat.lt_succ_self j
  have reading : Reading i p 0 j f (u j) :=
    ⟨h.cost, h.roll, lt.le.trans h.knot, h.observe lt⟩
  rw [bay, time_next np] at hx
  have hit : x ∈ bay i 0 j (width d s) :=
    bay_mono ((le_add_of_nonneg_right pad_pos.le).trans erode_step) hx
  have bay := Lens.bay_arena
    (bay_mono (le_trans (by norm_num : (0.04 : ℝ) ≤ 0.08) (width_lo d)) hit)
  have before := h.prior (.operation np) x (.usual st (.base (Nat.zero_le _) hit))
  have hb : 0 ≤ basePrice d i s := base_nonneg
  have hg : 0 ≤ vpow 20 i * basePrice d i s := mul_nonneg (scalePower_pos ..).le hb
  have edit {b} (port : Port i j f b) : ‖b.read (y j) x‖ ≤ vpow 20 i * basePrice d i s :=
    read_bound port.width (h.ready lt).smooth.continuous hb
      (fun _ hz => (h.prior (.operation np) _).base h.roll.age (Nat.zero_le _) st
        (port.band (cover_band port.width hz))) x
  apply le_trans (b := basePrice d i s + vpow 20 i * basePrice d i s + cutFee i)
  swap
  · rw [← one_add_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right (by bank []) hb)
      (by cases d <;> bank [])).trans base_pay
  have cases' : j = dona i ∨ j = leave i ∨ j = assign i := by
    have := h.knot
    rw [positive_iff] at np
    omega
  rcases cases' with rfl | rfl | rfl
  · exact (h.donate rfl bay).trans (add_le_add (norm_sub_le_of_le before
      (gift_small hg (fun _ hy => edit (reading.donor hy)))) le_rfl)
  · exact (h.abandon rfl bay).trans (add_le_add
      (before.trans (le_add_of_nonneg_right hg)) le_rfl)
  · rw [(h.marked lt rfl).assignment rfl x bay]
    exact (norm_sub_le_of_le before (edit reading.main)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

end Play
end Score

/-!
## Billing an ink stretch

Pose a trimmed passive datum; read back through the chamber reservoir.
The one-step estimates are from velocity calibration, while the guards
(when nontrivial) are on arcs with stationary pose and fulfilled directly.

* `Ink.Test`: what we get for propagation.
* `Ink.fill`: available for arbitrary sufficiently regular and small
  input. May start inside the stretch. Controlled on **any** observation.
-/

namespace Ink

open Metric Ribbon Score Prober Lens

/-! ### Test -/

variable [Scale] [p : Params] [Calendar]
variable {i : ℕ} {c : Ink}

/-- The available passive comparison. -/
public structure Test [Almanac] [Markers] [Cinema] (c : Ink) (i : ℕ) (g : GeoBudget)
    (f : Film) (r : ℕ) (input : Flow) (B : ℝ) (T : ℕ → Flow) : Prop where
  contact {x} : 0.4 ≤ c.chamber.level i 0 r x → T r x = input x
  step {j u x} : j ∈ Ico r (c.act.last i) → Observation i g 0 j f u →
    x ∈ arena i 0 j → 0.4 ≤ c.chamber.level i 0 j x →
    ‖Cubature.defect g.ν (f 0 j).duration u (T j) (T (j + 1)) x‖ ≤
      (f 0 j).duration * chilly 0.008 i
  stock {j} : j ∈ Icc r (c.act.last i) →
    JetBoundOn 3 1 1 (T j) (arena i 0 j) (stow i)
  sup {j} : j ∈ Icc r (c.act.last i) →
    ∀ x, ‖T j x‖ ≤ inkGain i * B
  guards : r = c.act.first i → c.guards i (T r) (T (c.act.last i))

/-! ### Feeding a well -/

section
omit [Calendar]

variable [sep : Separated p] [Funded i] {x : R3}
include sep

variable {seat : Seat} {w : Flow} {σ : ℝ}

lemma home_small (hp : seat.Bounds 10) (hx : x ∈ cabin i) :
    ‖seat.home x‖ ≤ cash 218 i / 4 :=
  (hp.home x).trans (by change ‖x‖ ≤ acr 1068 i at hx; bank [hx])

lemma load (hp : seat.Bounds 10) (hs : Safe w) (hc : Function.support w ⊆ cabin i)
    (hj : JetBoundOn 4 1 1 w univ (high 951.9995 i))
    (hw : ∀ x, ‖w x‖ ≤ σ) :
    ∃ d, Well.Feed i d (10 ^ 4 * σ) ∧ EqOn (seat.push d) w (cabin i) := by
  have hL : 0 < cash 218 i := scalePower_pos ..
  have hr : cash 218 i / 4 < cash 218 i / 2 := by linarith only [hL]
  have ht : Function.support (seat.pull w) ⊆ closedBall 0 (cash 218 i / 4) := by
    intro y hy
    have hm : seat.place y ∈ cabin i :=
      hc (fun he => hy (by rw [Seat.pull, he, map_zero]))
    rw [mem_closedBall, dist_zero_right]
    simpa only [Seat.home_place] using home_small hp hm
  refine ⟨periodize _ _, ⟨⟨contDiff_periodize hL hr ht (seat.pull_smooth hs.smooth),
    isPer_periodize _ _⟩, ?_, ?_, ?_⟩, ?_⟩
  · have hd : coordDivergence (seat.pull w) = 0 := by
      funext y
      rw [seat.divg_pull (hs.diff _), hs.sol, Pi.zero_apply, mul_zero, Pi.zero_apply]
    rw [coordDivergence_periodize hL hr ht, hd, periodize_zero]
  · exact JetBoundOn.periodize hL hr ht (fun _ _ =>
      (hp.pull_jet zero_le_one (hj _ trivial)).weaken (by bank []))
  · intro y
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
    rw [(periodize_eventuallyEq_shift hL hr hk ht).eq_of_nhds, Seat.pull]
    exact ((seat.det • seat.inv).le_opNorm _).trans
      (mul_le_mul hp.coeff' (hw _) (norm_nonneg _) (by norm_num))
  · intro x hx
    rw [Seat.push, periodize_of_norm hL ht ((home_small hp hx).trans_lt (by linarith only [hL]))]
    exact congrFun (seat.push_pull w) x

end

variable [sep : Separated p] [Funded i]
variable {B : ℝ} {j : ℕ}
include sep

-- Feed budget after trimming and posing.
abbrev sigma (i : ℕ) (B : ℝ) := 10 ^ 4 * (vpow 20 i * B)

omit [Calendar] in
lemma room (hB : 0 ≤ B) :
    10 ^ 4 * (Well.gain i * sigma i B) ≤ inkGain i * B := by
  rw [Well.gain, xpow_eq]
  bank [hB]

variable [Almanac] [Stamped i] {x : R3}

lemma charge {w} (ok : Imprimatur i 0 j w)
    (hB : 0 ≤ B) (size : ∀ x ∈ bay i 0 j 0.2, ‖w x‖ ≤ B)
    (r : ℕ) {q : Seat} (hq : q.Bounds 10) :
    ∃ d, Well.Feed i d (sigma i B) ∧ EqOn (q.push d) w (fit i 0 r) := by
  have hy : (gate i).cover ⊆ bay i 0 j 0.2 :=
    fun _ hx => ⟨le_trans (by norm_num) (cabin_q (gate_cabin hx)), fun hn => (hn rfl).elim⟩
  have hw : (gate i).Width i := gate_width
  have hj := ok.jet.subset ((hy.trans (bay_mono (by norm_num))).trans bay_arena)
  obtain ⟨d, hd, he⟩ := load hq (ok.toSafe.read hw)
    ((read_cover hw _).trans gate_cabin)
    ((jet_read (by decide) hw hj).weaken (by bank []))
    (read_bound hw ok.smooth.continuous hB (fun _ hx => size _ (hy hx)))
  exact ⟨d, hd, fun _ hx => (he (fit_work hx).1).trans (read_core hw _ (core_gate hx).le)⟩

/-! ### Reading back -/

lemma wet_fit (hj : c.act.first i ≤ j)
    (hx : 0.4 ≤ c.chamber.stamp i (time i 0 j) x) :
    x ∈ fit i 0 j := by
  have h := le_trans (by norm_num : (0.001 : ℝ) ≤ 0.4) hx
  cases c
  · exact fit_s h
  exact fit_d (time_wakes (Or.inr hj)) h

variable [Markers] [Cinema] [Snapshots i] [PaidUp i] [Profile i]

/-- Fill a passive test to the end of an ink arc; for later entry,
leave some nominal time for the reservoir. Field `w` is judged at
its own knot `j`, not necessarily the entry knot `r`. -/
public theorem fill {g : GeoBudget} {f : Film} (cost : Cost i g) (roll : Roll i 0 f)
    {w} (ok : Imprimatur i 0 j w)
    (hB : 0 ≤ B) (cap : inkGain i * B ≤ 1)
    (size : ∀ x ∈ bay i 0 j 0.2, ‖w x‖ ≤ B)
    {r} (hr : r ∈ Icc (c.act.first i) (c.act.last i))
    (run : r = c.act.first i ∨ (vpow 1 i)⁻¹ ≤ time i 0 (c.act.last i) - time i 0 r) :
    ∃ T, c.Test i g f r w B T := by
  obtain ⟨s, still, hs⟩ := PaidUp.reservoir roll c
  have t0 := time_mono i 0 hr.1
  obtain ⟨d, hd, he⟩ := Ink.charge ok hB size r (hs.pose _ ⟨t0, time_mono _ _ hr.2⟩)
  have hσ : sigma i B ∈ Icc (0 : ℝ) 1 :=
    ⟨by bank [hB], le_trans (by bank [hB]) cap⟩
  obtain ⟨y, hy, hg⟩ := hs.well _ t0 (run.imp (congrArg _) id) d _ hσ hd

  have times {k} (hk : k ∈ Icc r (c.act.last i)) :
      time i 0 k ∈ Icc (time i 0 r) (time i 0 (c.act.last i)) :=
    ⟨time_mono _ _ hk.1, time_mono _ _ hk.2⟩
  have pose {k} (hk : k ∈ Icc r (c.act.last i)) :=
    hs.pose _ ⟨t0.trans (times hk).1, (times hk).2⟩
  exact ⟨s.response i y, {
    contact hx := by
      rw [Reservoir.response, hy.init]
      exact he (wet_fit hr.1 hx)
    step := by
      intro k v x hk ho hx ht
      have h₀ : k ∈ Ico (c.act.first i) (c.act.last i) := ⟨hr.1.trans hk.1, hk.2⟩
      have hp := Act.wet c.year h₀
      have hm : Reading i g 0 k f v := ⟨cost, roll, hp.lt.le, ho⟩
      rw [cost.ν]
      exact hs.charged (time_mono _ _ hk.1) hy (hm.exposure hp hx) h₀ ht (wet_fit h₀.1 ht)
    stock hk _ _ := (((pose hk).push_jet zero_le_one
      (hy.jet _ (times hk) _ trivial)).order (by decide)).weaken (by bank [])
    sup hk _ := (ContinuousLinearMap.le_opNorm ..).trans
      ((mul_le_mul (pose hk).coeff (hy.sup _ (times hk) _)
        (norm_nonneg _) (by norm_num)).trans (Ink.room hB))
    guards := by
      intro first
      by_cases hn : c = .main
      · subst c; exact True.intro
      simp only [Reservoir.response, still hn, hy.init, Ride.refl, Ride.still, Seat.refl_push]
      exact hg (congrArg _ first)
  }⟩

end Ink

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
