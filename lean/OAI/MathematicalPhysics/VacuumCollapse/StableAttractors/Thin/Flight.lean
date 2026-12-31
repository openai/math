module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocalDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The thin period return

See Frame for the setup and internal solution criterion. Here we prove
`Scheme.solve`, supplying that criterion's external inputs:

* Safe and Launch: finite-time Cauchy existence near the template, with
  high-norm bounds on the solution.
* Beats: secant linearization and high-frequency propagation.
  Every normalized Twin input is weakly zero in this thin regime
  (`Scheme.weak`), yielding a contraction after projection.

Internal module; users import Fill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology
open scoped Accelerate FastAdditive

noncomputable section

open StableAttractors.Extensions
open scoped EO

open Wave Torus

variable {ι : Type}

/-! ## Period reductions -/

@[expose] public def cell (a b : ℝ) : Set (X 4) :=
  X.consEquiv 3 '' (Icc a b ×ˢ Metric.closedBall 0 Real.pi)

public lemma cell_compact {a b} : IsCompact (cell a b) :=
  (isCompact_Icc.prod (isCompact_closedBall ..)).image (X.consEquiv 3).continuous

lemma cell_space {a b t} (ht : t ∈ Icc a b) (x : X 3) :
    ∃ k, X.cons t (x + step k) ∈ cell a b := by
  obtain ⟨k, h, _⟩ := existsUnique_cube x
  exact ⟨k, (t, x+step k), ⟨ht, cube_subset_ball _ h⟩, rfl⟩

public lemma Both.cell {E : Type} {f : X 4 → E} {L} (h : Both L f) (hL : 0 < L) (x : X 4) :
    ∃ d, Function.Periodic f d ∧ x + d ∈ Thin.cell 0 L := by
  obtain ⟨n, hn⟩ := wrap hL x
  let d : X 4 := X.cons (n * L) 0
  obtain ⟨k, hk⟩ := cell_space (t := (x+d) 0) hn (X.tail (x+d))
  rw [cons_step, X.cons_tail] at hk
  refine ⟨d + offset k, fun y => ?_, (add_assoc x d (offset k)) ▸ hk⟩
  rw [← add_assoc, h.space.offset_period k]
  exact h.time.int_mul n y

variable [Fintype ι] {F : Frame ι}

lemma Frame.qper (F : Frame ι) (I : Set ℝ) : QPer I F.Q where
  wp t _ z x k := congrArg (fun q : QSym ι Unit => q.wp ((), z)) (F.repeatQ.space t x k)
  low t _ z x k := congrArg (fun q : QSym ι Unit => q.low ((), z)) (F.repeatQ.space t x k)

/-! ## Uniform regularity -/

namespace Scheme

variable {p : ℋ (Pack ι)} (h : Scheme F p)
include h

lemma range : ∃ M, ∃ K : Set (ι → ℝ), IsCompact K ∧ K ⊆ F.V ∧ ∃ r > 0,
    Ev (∀ x, JetBound (F.m+2) p.G x M ∧ Metric.closedBall (p.G x) r ⊆ K) := by
  have ci : IsCompact (F.B '' cell 0 F.L) :=
    cell_compact.image_of_continuousOn (F.smooth.continuousOn.mono (subset_univ _))
  obtain ⟨r, hr, hs⟩ := ci.exists_cthickening_subset_open F.openV
    (image_subset_iff.2 fun x _ => F.inV x)
  let K := Metric.cthickening r (F.B '' cell 0 F.L)
  have : ∀ᶠ M in atTop, Ev (∀ x ∈ cell 0 F.L,
      JetBound (F.m+2) p.G x M ∧ Metric.closedBall (p.G x) (r/2) ⊆ K) := by
    refine Spillover.standard fun M hM => Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, cv⟩ := exists_cv_mem cell_compact hx
    have c : CvJet ↑(F.m+2 : ℕ) p.G x F.B y := (h.cv x y cv).lower (by enat_omega)
    refine Ev.and (c.jetBound hM) ?_
    have near : Ev (dist (p.G x) (F.B y) < r/2) := c.val (Metric.ball_mem_nhds _ (half_pos hr))
    refine near.mono fun n z hz =>
      Metric.mem_cthickening_of_dist_le z (F.B y) r _ (mem_image_of_mem F.B hy)
        ((dist_triangle _ (p.G x) _).trans (?_))
    exact (add_le_add (Metric.mem_closedBall.mp hz) n.le).trans (add_halves _).le
  obtain ⟨M, bd⟩ := this.exists
  refine ⟨M, K, ci.cthickening, hs, r/2, half_pos hr, ?_⟩
  evt [h.valid, bd] with v bd
  intro x
  obtain ⟨d, per, hx⟩ := v.repeatG.cell F.len x
  obtain ⟨b, g⟩ := bd _ hx
  exact ⟨b.translate.congr (Eventually.of_forall fun y => (per y).symm), per x ▸ g⟩

end Scheme

namespace Frame

variable (F : Frame ι)

def full := Icc (-1) (F.T + F.L + 1)

lemma full_lt : (-1 : ℝ) < F.T + F.L + 1 :=
  lt_trans (by norm_num : (-1 : ℝ) < 0) (add_pos F.endPos one_pos)

lemma full0 : 0 ∈ F.full := Ioo_subset_Icc_self (F.sub F.j0)

/-- Uniform dynamic coefficient control when jets are bounded and values in K. -/
lemma qbound {K : Set (ι → ℝ)} (hc : IsCompact K) (hs : K ⊆ F.V) (M : ℝ) :
    ∃ N, ∀ t ∈ F.full, ∀ x, ∀ z : Slot.LowJet ι, z none ∈ K → ‖z‖ ≤ M →
      QBound (F.m+1) F.Q (X.cons t x) z N := by
  have ck : IsCompact (cell (-1) (F.T + F.L + 1) ×ˢ
      (Metric.closedBall (0 : Slot.LowJet ι) M ∩ (fun z => z none) ⁻¹' K)) :=
    cell_compact.prod <| (isCompact_closedBall ..).inter_right
      (hc.isClosed.preimage (continuous_apply _))
  obtain ⟨N, h⟩ := exists_qBound_of_isCompact (n := F.m+1) (Q := F.Q) ck continuous_fst
    continuous_snd (by
      intro a ha
      have hy := hs ha.2.2
      have reg := (F.reg a.1 _ hy).of_le (l := ↑(F.m+1 : ℕ)) (by enat_omega)
      exact ⟨reg.wp, reg.low _ rfl, F.good a.1 _ hy⟩)
  refine ⟨N, fun t ht x z hz hb => ?_⟩
  obtain ⟨k, hk⟩ := cell_space ht x
  apply QBound.of_step (F.qper univ) univ_mem (k := k)
  exact h (X.cons _ _, z) ⟨hk, mem_closedBall_zero_iff.mpr hb, hz⟩

end Frame

lemma data_jet {u : Field ι} {t x} {n : ℕ} {M}
    (h : JetBound (n+1) u (X.cons t x) M) :
    ‖(ydata u t).jet x‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg h.nonneg).mpr ?_
  rintro (_|i)
  · exact h.norm_le
  cases i using Fin.cases with
  | zero => exact (h.pd 0 le_rfl).norm_le
  | succ j => exact (h.slice.pd j le_rfl).norm_le

/-- Launch parameters. -/
structure Ground (F : Frame ι) (p : Pack ι) (r M N : ℝ) : Prop extends Safe F p where
  bound : ∀ x, JetBound (F.m+2) p.G x M
  tube : QTube (F.m+1) F.full F.Q (ydata p.G) r M
  slack : ∀ t, p.υ + ynorm (F.m+1) (ydata p.G t) ≤ N

lemma Scheme.ground {p : ℋ (Pack ι)} (h : Scheme F p) :
    ∃ r > 0, ∃ M N, Ev (Ground F p r M N) := by
  obtain ⟨C, _, ybd⟩ := yHas_of_jetBound (ι → ℝ) (F.m+1)
  obtain ⟨M, K, hc, hs, r, hr, b⟩ := h.range
  obtain ⟨N, qb⟩ := F.qbound hc hs (r+M)
  have tiny : Ev (p.υ < r) := h.tiny.eventually (gt_mem_nhds hr)
  refine ⟨r, hr, max M N, r + C*M, ?_⟩
  evt [h.valid, b, tiny] with v b tiny
  have inside x : Metric.closedBall (p.G x) p.υ ⊆ F.V :=
    ((Metric.closedBall_subset_closedBall tiny.le).trans (b x).2).trans hs
  have rolls : Rolls (pd 0 p.G) :=
    rolls_iff.mpr fun k => (v.repeatG.space.offset_period k).pd 0
  have y (t) := ybd (y := ydata p.G t) (v.repeatG.space t) (rolls t)
    (fun x => ((b _).1.lower (Nat.le_succ _)).slice)
    (fun x => ((b _).1.pd 0 (by omega)).slice)
  refine ⟨⟨v, fun t => (y t).1, inside⟩, fun x => (b x).1.mono (le_max_left ..), ?_,
    fun t => add_le_add tiny.le (y t).2⟩
  intro t ht x z hz
  have zi : z none ∈ K := by
    apply (b (X.cons t x)).2
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_pi_norm (z - (ydata p.G t).jet x) none).trans hz
  have zb : ‖z‖ ≤ r + M := (norm_le_norm_sub_add z _).trans
    (add_le_add hz (data_jet (b (X.cons t x)).1))
  exact (qb t ht x z zi zb).mono (le_max_right ..)

/-! ## Launch -/

lemma state_sub {m : ℕ} {y z : YData (ι → ℝ)} (hy : YHas m y) (hz : YHas m z) :
    (y-z).realState = y.realState - z.realState := by
  change ((y-z).mapVal Complex.ofReal).state = _
  have sub : (y-z).mapVal Complex.ofReal =
      y.mapVal Complex.ofReal - z.mapVal Complex.ofReal :=
    Prod.ext (funext fun _ => funext fun _ => Complex.ofReal_sub ..)
      (funext fun _ => funext fun _ => Complex.ofReal_sub ..)
  rw [sub]
  exact (hy.mapVal Complex.ofRealCLM).state_sub (hz.mapVal Complex.ofRealCLM)

lemma Ball.physical {p : Pack ι} {a} {x : State ι}
    {n : ℕ} (hx : Ball p n a x) (hn : 3 ≤ n) :
    YHas n x.phys ∧ x.phys.realState = x := by
  have hm : 2.5 < (n : ℝ) := (by norm_num : (2.5 : ℝ) < (3 : ℕ)).trans_le
    (Nat.cast_le.mpr hn)
  constructor
  · unfold YHas; rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    exact State.phys_has hx.bd.has hm
  · rw [State.realState_phys hx.bd.has hm, HScale.re, hx.real,
      ← two_smul ℂ x, inv_smul_smul₀ (two_ne_zero' ℂ)]

/-- Launch at level m or m+1: within a budget dominating the initial
cost and force size by any standard factor. The finite-time constants
(projection `P`, norm bridge `B`, Cauchy `C`) are standard thanks to
`Ground` control and fixed outer aperture, so all losses fit. -/
lemma Scheme.sends {p : ℋ (Pack ι)} (h : Scheme F p)
    {r M N} (hr : 0 < r) (g : Ev (Ground F p r M N))
    {j} (ge : F.m ≤ j) (le : j ≤ F.m+1)
    {a b : ℋ ℝ} (margin : ∀ C : ℝ, Ev (C*a ≤ b))
    (force : Ev (p.δ ≤ a)) (budget : Ev (b ≤ p.υ)) :
    Ev (Sends F p N j a b) := by
  have ten : 10 ≤ j := le_trans (by decide) (F.size.trans ge)
  have one : 1 ≤ j := le_trans (by decide) ten
  obtain ⟨P, _, op⟩ := h.op j
  obtain ⟨B, hB, cmp⟩ := ynorm_real_comparison ι
  obtain ⟨C, _, ε, hε, go⟩ := cauchy_near_classical ι j ten F.full_lt r M hr
  let D := max B 1
  have tiny : Ev (p.υ < ε) := h.tiny.eventually (gt_mem_nhds hε)
  evt [g, op, tiny, margin D, margin (C*D), margin (P*(B*(C*D))), force, budget]
    with g op tiny db cb pb force budget
  intro x hx
  let data := x.phys + ydata p.G 0
  have e : data - ydata p.G 0 = x.phys := add_sub_cancel_right ..
  have a0 := g.force_pos.le.trans force
  obtain ⟨py, decoded⟩ := hx.physical (by omega)
  have err : ynorm j (data - ydata p.G 0) ≤ D*a := by
    rw [e]
    exact (cmp _ one py).2.trans (decoded.symm ▸
      (mul_le_mul_of_nonneg_left hx.bd.norm_le hB.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) a0))
  have fe y : JetBound (j-1) (p.target F - resid F.Q p.G) y (D*a) := by
    rw [Pack.target, add_sub_cancel_left]
    exact ((g.force y).lower (by omega)).mono
      (force.trans (le_mul_of_one_le_left a0 (le_max_right ..)))
  have gh (t) := (g.high t).lower le
  obtain ⟨u, sol, edata, cost, close⟩ := go F.full0
    (fun y _ => (g.bound y).lower (Nat.succ_le_succ le))
    (fun t _ => g.repeatG.space t) (F.qper _)
    (fun t ht x z hz => (g.tube t ht x z hz).lower le)
    rfl (db.trans (budget.trans tiny.le))
    (fun y _ => fe y) (fun t _ => g.toValid.target.space t)
    (py.add (gh 0)) err
  have path := sol.path.mono Ioo_subset_Icc_self
  have state {t} (ht : t ∈ F.run) : p.diff u t =
      (ydata u t - ydata p.G t).realState :=
    (state_sub (path.has t ht) (gh t)).symm
  have start : p.diff u 0 = x := by rw [state (F.sub F.j0), edata, e, decoded]
  have bd {t} (ht : t ∈ F.run) : (Y ι).Bd j (p.diff u t) (B*(C*D)*a) := by
    have has := (path.has t ht).sub (gh t)
    rw [state ht, mul_assoc, mul_assoc]
    apply (has.realState one).bd.mono
    exact (cmp _ one has).1.trans (mul_le_mul_of_nonneg_left
      (cost t (Ioo_subset_Icc_self ht)) hB.le)
  rw [mul_assoc] at cb pb
  refine ⟨u, ⟨path, ?_, fun y hy => ((close y hy).lower (by omega)).mono cb,
    fun _ ht => (op.bd (bd ht)).mono pb, budget, ?_, start.symm ▸ hx.toTwin⟩, start⟩
  · intro t ht
    rw [← sub_add_cancel (ydata u t) (ydata p.G t)]
    exact (((path.has t ht).sub (gh t)).ynorm_add_le (gh t)).trans
      ((add_le_add ((cost t (Ioo_subset_Icc_self ht)).trans (cb.trans budget))
        ((g.high t).ynorm_lower le)).trans (g.slack t))
  · intro y hy
    change pds [0, 0] u y - _ = _
    rw [sol.eqn y (Ioo_subset_Icc_self hy), add_sub_cancel_left]

lemma Scheme.launch {p : ℋ (Pack ι)} (h : Scheme F p) :
    ∃ N, Ev (Safe F p) ∧ Ev (Launch F p N) := by
  obtain ⟨r, hr, M, N, g⟩ := h.ground
  refine ⟨N, g.mono (fun g => g.toSafe), ?_⟩
  have small := h.sends hr g le_rfl (Nat.le_succ _) h.between
    (h.valid.mono fun v => v.force_le)
    (h.valid.mono fun v => v.large_le)
  have large := h.sends hr g le_rfl (Nat.le_succ _) h.spare
    (h.valid.mono fun v => v.force_le.trans v.small_le) (Ev.all le_rfl)
  have ref : Ev (Sends F p N (F.m+1) p.δ (p.σ/2)) := by
    refine h.sends hr g (Nat.le_succ _) le_rfl (fun C => ?_) (Ev.all le_rfl)
      (h.valid.mono fun v =>
        (half_le_self v.σpos.le).trans (v.small_le.trans v.large_le))
    evt [h.little (2*C)] with e
    rw [mul_assoc] at e
    linarith only [e]
  evt [small, large, ref]
  exact ⟨ref, small, large⟩

/-! ## Secant equation calculus -/

def lows (u : Field ι) : X 4 → Slot.LowJet ι :=
  Wave.jet u (pd 0 u)

@[expose] public def allSlots (u : Field ι) : X 4 → Slot ι → ℝ :=
  slots u (pd 0 u)

section
variable {x : ℋ (X 4)} {y : X 4} {u v : ℋ (Field ι)} {u₀ : Field ι} {k : ℕ∞}

public lemma slots_cv (hu : CvJet (k+2) u x u₀ y) :
    CvJet k (allSlots u) x (allSlots u₀) y := by
  refine CvJet.pi fun i => ?_
  simp only [allSlots, Slot.slots_pds]
  exact (hu.pds _ (add_le_add le_rfl (by exact_mod_cast Slot.word_length i))).apply _

lemma lows_cv (hu : CvJet (k+2) u x u₀ y) :
    CvJet k (lows u) x (lows u₀) y :=
  CvJet.pi fun i => CvJet.pi fun j => (slots_cv hu).apply (Sum.inl i, j)

end

def Frame.line (F : Frame ι) (z : X 4 × Slot.LowJet ι × (Slot ι → ℝ)) :=
  F.Q.line z.1 z.2.1 z.2.2

lemma Frame.line_reg (F : Frame ι) {x : X 4} {k : ℕ∞} {u v : Field ι}
    (inside : segment ℝ (v x) (u x) ⊆ F.V) (hk : k ≤ F.m+9) :
    CAt k F.line (x, lows u x, allSlots v x) :=
  QSym.line_reg (fun y hy => (F.reg x y (inside hy)).of_le (by enat_omega))

lemma Frame.segment (F : Frame ι) (x : X 4) :
    segment ℝ (F.B x) (F.B x) ⊆ F.V := by
  rw [segment_same]
  exact singleton_subset_iff.mpr (F.inV x)

lemma secant_cv {x : ℋ (X 4)} {y : X 4} {u v : ℋ (Field ι)} {u₀ v₀ : Field ι}
    (hx : Cv x y) (hu : CvJet (100+2) u x u₀ y) (hv : CvJet (100+2) v x v₀ y)
    (inside : segment ℝ (v₀ y) (u₀ y) ⊆ F.V) :
    CvJet 100 (F.Q.secant u v) x (F.Q.secant u₀ v₀) y :=
  ((CvJet.id hx).prodMk ((lows_cv hu).prodMk (slots_cv hv))).smooth
    (F.line_reg inside (by have := F.size; enat_omega))

section
variable {I : Set ℝ} {u v : Field ι} {Q : QEq ι}

lemma secant_echo {x d : X 4} (hq : Function.Periodic (param Q) d)
    (hu : shift d u =ᶠ[𝓝 x] u) (hv : shift d v =ᶠ[𝓝 x] v) :
    Q.secant u v (x+d) = Q.secant u v x := by
  have line (y : X 4) : Q.secant u v y =
      (param Q y).line () (Slot.lower (allSlots u y)) (allSlots v y) := by
    rw [param, QSym.line_rebase]
    rfl
  have repeatSlot (w : Field ι) (h : shift d w =ᶠ[𝓝 x] w) :
      allSlots w (x+d) = allSlots w x := by
    funext i
    rw [allSlots, Slot.slots_pds, Slot.slots_pds, ← pds_shift, pds_congr _ h]
  rw [line, line, hq x, repeatSlot u hu, repeatSlot v hv]

public lemma Frame.echo (F : Frame ι) : Cyl.Periodic F.op F.L := by
  rw [op, ← QSym.secant_self]
  intro x
  apply secant_echo F.repeatQ.time <;> exact Eventually.of_forall F.repeatB.time

lemma backdrop (openI : IsOpen I) (cu : COn (100+2) u (slab I)) (cv : COn (100+2) v (slab I))
    (pu : ∀ t ∈ I, Per (slice u t)) (pv : ∀ t ∈ I, Per (slice v t))
    (inside : ∀ x ∈ slab I, segment ℝ (v x) (u x) ⊆ F.V) :
    (F.Q.secant u v).Backdrop 100 I where
  reg x hx := (secant_cv cv_const (CvJet.fixed (cu x hx) cv_const)
    (CvJet.fixed (cv x hx) cv_const) (inside x hx)).reg
  per t ht x k := by
    have near {w : Field ι} (p : ∀ r ∈ I, Per (slice w r)) :
        shift (offset k) w =ᶠ[𝓝 (X.cons t x)] w := by
      have nh : ∀ᶠ y : X 4 in 𝓝 (X.cons t x), y 0 ∈ I :=
        (continuous_apply 0).continuousAt (openI.mem_nhds ht)
      filter_upwards [nh] with y hy
      rw [← X.cons_tail y, shift, ← cons_step]
      exact p (y 0) hy _ k
    unfold slice
    rw [cons_step]
    exact secant_echo (F.repeatQ.space.offset_period k) (near pu) (near pv)
  good x hx := by
    have e : (F.Q.secant u v).prin x = F.Q.wp (x, u x) := QSym.line_p ..
    rw [e]
    exact F.good x _ (inside x hx (right_mem_segment ..))

end

public lemma Frame.back (F : Frame ι) : F.op.Backdrop 100 univ := by
  have cb : COn (100+2) F.B (slab univ) :=
    fun x _ => (F.smooth x trivial).lower (by have := F.size; enat_omega)
  have pb : ∀ t ∈ (univ : Set ℝ), Per (slice F.B t) := fun t _ => F.repeatB.space t
  rw [op, ← QSym.secant_self]
  exact backdrop isOpen_univ cb cb pb pb (fun x _ => F.segment x)

variable {j : ℕ} {N : ℝ}

namespace Walk
variable {p : Pack ι} {u v : Field ι} {a b : ℝ} (h : Walk F p N j a u)
include h

lemma per (t : ℝ) (ht : t ∈ F.run) : Per (slice u t) :=
  (h.path.has t ht).1.per

lemma regular (s : Safe F p) : COn (100+2) u (slab F.run) :=
  fun _ hx => (h.smooth s hx).lower (by have := F.size; enat_omega)

lemma segmentV (s : Safe F p) (hv : Walk F p N (j+1) b v)
    (x) (hx : x ∈ slab F.run) : segment ℝ (v x) (u x) ⊆ F.V :=
  ((convex_closedBall _ _).segment_subset (hv.inside hx) (h.inside hx)).trans (s.inside x)

lemma back (s : Safe F p) (hv : Walk F p N (j+1) b v) :
    (F.Q.secant u v).Backdrop 100 F.run :=
  backdrop isOpen_Ioo (h.regular s) (hv.regular s) h.per hv.per (h.segmentV s hv)

end Walk

section
variable {p : ℋ (Pack ι)}

public lemma jetBound_zero {n : ℕ} {u : ℋ (Field ι)} {x : ℋ (X 4)} {y} {υ : ℋ ℝ}
    (h : Ev (JetBound n u x υ)) (cv : Cv υ 0) : CvJet n u x 0 y := by
  refine ⟨UCAt.of_ev (h.mono fun a => a.smooth), contDiffAt_const, fun w hw => ?_⟩
  rw [show pds w (0 : Field ι) y = 0 from pds_zero _]
  exact squeeze_zero_norm' (h.mono fun h => (h.pds w (show 0 + w.length ≤ n by
    rw [zero_add]; exact_mod_cast hw)).norm_le) cv

lemma track_cv (h : Scheme F p) {u : ℋ (Field ι)} {a : ℋ ℝ}
    (hu : Ev (Walk F p N j a u)) {x : ℋ (X 4)} {y} (hx : Cv x y)
    (ht : Ev (x 0 ∈ F.run)) :
    CvJet (100+2) u x F.B y := by
  have small : Ev (JetBound 102 (u-p.G) x p.υ) := by
    evt [hu, ht]
    exact (hu.close x ht).lower (by have := F.size; omega)
  have err : CvJet (100+2) (u-p.G) x 0 y := jetBound_zero small h.tiny
  have cv : CvJet (100+2) p.G x F.B y := (h.cv x y hx).lower (by have := F.size; enat_omega)
  simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add] using err.add cv

end

/-! ## High slice estimate -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {f : ℋ (X 3 → E)}

lemma local_bd {M : ℝ} (h : Ev (Bd n f M)) (x) : LDom n f x 1 := by
  let R := ‖x‖ + 1
  refine ⟨Metric.closedBall 0 R, Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball, dist_zero_right]; exact lt_add_one _), ?_⟩
  apply RDom.of_const (C := (Module.finrank ℝ E * readCost 3 n R)*M)
  evt [h]
  rw [abs_one, mul_one]
  exact ⟨h.has.hOn Metric.isBounded_closedBall, h.hNorm_le (Subset.refl _)⟩

lemma bd_local (hp : Ev (Per f)) (h : ∀ x, LDom n f x 1) :
    ∃ N, Ev (Bd n f N) := by
  have large := LDom.compact (isCompact_closedBall (0 : X 3) (2*Real.pi)) (fun x _ => h x)
  obtain ⟨C, _, b⟩ := (LDom.compact (isCompact_closedBall (0 : X 3) Real.pi)
    (fun x _ => h x)).hMono (Ev.const_iff.mpr (cube_subset_ball 3)) |>.exists_const
  refine ⟨writeCost 3 n * C, ?_⟩
  evt [hp, large.hHas, b] with hp h b
  rw [abs_one, mul_one] at b
  have has := (h.mono Metric.ball_subset_closedBall).torus hp
  exact ⟨has, has.hnorm_le.trans (mul_le_mul_of_nonneg_left b.2 (writeCost_nonneg ..))⟩

end

lemma low_some (u : Field ι) x (i : Fin 4) : lows u x (some i) = pd i u x := by
  cases i using Fin.cases <;> rfl

section
variable {p : ℋ (Pack ι)} {a b t : ℋ ℝ} {u v : ℋ (Field ι)}

lemma local_low (s : Ev (Safe F p)) (hj : 3 ≤ j)
    (hu : Ev (Walk F p N j a u)) (ht : Ev (t ∈ F.run)) (x) :
    LDom (j-1) (slice (lows u) t) x 1 := by
  apply local_bd (M := ‖YFld.jet (E := ι → ℝ) hj‖ * N)
  evt [s, hu, ht]
  have e : slice (lows u) t = (ydata u t).jet := funext fun y =>
    (jet_ydata ((hu.low s (x := X.cons t y) ht).diff (by decide))).symm
  rw [e]
  exact ((hu.path.has t ht).jet_bd hj).mono
    (mul_le_mul_of_nonneg_left (hu.size t ht) (norm_nonneg _))

lemma local_all (s : Ev (Safe F p)) (hj : 3 ≤ j)
    (hv : Ev (Walk F p N (j+1) b v)) (ht : Ev (t ∈ F.run)) (x) :
    LDom (j-1) (slice (allSlots v) t) x 1 := by
  have h (i) : LDom j (fun y => lows v (X.cons t y) i) x 1 :=
    (local_low s (by omega) hv ht x).clm (ContinuousLinearMap.proj i)
  refine LDom.pi (f := fun i y => allSlots v (X.cons t y) i) ?_
  rintro ⟨(i|⟨i, k⟩), a⟩
  · exact ((h i).lower (Nat.sub_le ..)).clm (ContinuousLinearMap.proj a)
  · have hk : LDom j (slice (pd k v) t) x 1 := by
      apply (h (some k)).congr; evt []
      exact funext fun y => low_some _ _ _
    apply ((hk.pder (by omega) i).clm (ContinuousLinearMap.proj a)).congr
    evt [s, hv, ht]
    funext y
    have d := ((hv.low s (x := X.cons t y) ht).pd k (l := 1) le_rfl).diff le_rfl
    rw [pd_slice i d, allSlots, Slot.slots_pds]
    rfl

def Frame.arc (F : Frame ι) := Icc 0 F.T

lemma Frame.arc_sub (F : Frame ι) : F.arc ⊆ F.run := F.restrict F.jT

lemma Frame.Level.le {j} (hj : F.Level j) : j ≤ F.m := by
  rcases hj with rfl | rfl
  · exact le_rfl
  · exact Nat.sub_le ..

lemma Frame.Level.big {j} (hj : F.Level j) : 119 ≤ j := by
  have := F.size
  rcases hj with rfl | rfl <;> omega

lemma Frame.Level.one (hj : F.Level j) : 1 ≤ j := le_trans (by decide) hj.big

/-- Uniform H^{j−1} slices of the secant coefficients. The front profile u
only enters through lower slots; the rear profile v, one level higher,
also through its second derivatives with a spatial index. -/
lemma high_slice (h : Scheme F p) (s : Ev (Safe F p)) (hj : F.Level j)
    (hu : Ev (Walk F p N j a u)) (hv : Ev (Walk F p N (j+1) b v)) :
    ∀ᶠ C in atTop, Ev (∀ t ∈ F.arc, Bd ↑(j-1 : ℕ) (slice (F.Q.secant u v) t) C) := by
  refine Spillover.standard fun M hM => Ev.forall_imp.mpr fun t ht => ?_
  obtain ⟨t₀, _, ct⟩ := exists_cv_mem isCompact_Icc ht
  have ht' : Ev (t ∈ F.run) := ht.mono fun h => F.arc_sub h
  have per : Ev (Per (slice (F.Q.secant u v) t)) := by
    evt [s, hu, hv, ht']
    exact (hu.back s hv).per _ ht'
  suffices ∀ x, LDom (j-1) (slice (F.Q.secant u v) t) x 1 by
    obtain ⟨C, b⟩ := bd_local per this
    have big : Ev (C ≤ M) := hM (mem_atTop C)
    evt [big, b]
    exact b.mono big
  intro x
  have := hj.big
  have hi : 3 + 2 < 2*(j-1) := by omega
  have xy := LDom.param hi (x := x) ct X.contDiff_cons.contDiffAt
  have pair := xy.pair ((local_low s (by omega) hu ht' x).pair
    (local_all s (by omega) hv ht' x))
  have le := hj.le
  refine pair.comp_at hi ?_ (F.line_reg (F.segment (X.cons t₀ x)) (by enat_omega))
  intro y hy
  have cy := ct.xcons hy
  exact cy.prodMk_nhds ((lows_cv (track_cv h hu cy ht')).val.prodMk_nhds
    (slots_cv (track_cv h hv cy ht')).val)

/-- HF evolution hypotheses at the secant. Low-order
coefficient bounds follow from jet convergence to the linearization at B;
for the needed high regularity supplement with `high_slice`. -/
lemma estimates (h : Scheme F p) (s : Ev (Safe F p)) (hj : F.Level j)
    (hu : Ev (Walk F p N j a u)) (hv : Ev (Walk F p N (j+1) b v)) :
    HF.Approx (F.Q.secant u v) 0 F.T F.op 0 F.T ∧
    ∃ D C, Ev ((F.Q.secant u v).Bounds .raw F.arc j D C) := by
  have cv (x : ℋ (X 4)) y (hx : Cv x y) (ht : Ev (x 0 ∈ F.arc)) :
      CvJet 100 (F.Q.secant u v) x F.op y := by
    have ht' : Ev (x 0 ∈ F.run) := ht.mono fun h => F.arc_sub h
    rw [Frame.op, ← QSym.secant_self]
    exact secant_cv hx (track_cv h hu hx ht') (track_cv h hv hx ht') (F.segment y)
  constructor
  · refine HF.Approx.of_cv cv_const cv_const ?_
    rw [uIcc_of_le F.time.le]
    exact cv
  have jets : JetsCv 100 (slab F.arc) (F.Q.secant u v) F.op :=
    fun x hx y _ h => cv x y h hx
  obtain ⟨D, lo⟩ := jets.low_event (by decide) F.time (by
    evt [s, hu, hv]
    have b := hu.back s hv
    exact ⟨fun x hx => b.reg x (F.arc_sub hx), fun t ht => b.per t (F.arc_sub ht),
      fun x hx => b.good x (F.arc_sub hx)⟩)
    (fun x _ => F.back.good x trivial)
  obtain ⟨C, hC, hi⟩ := ((eventually_ge_atTop 0).and (high_slice h s hj hu hv)).exists
  refine ⟨D, C, ?_⟩
  evt [lo, hi]
  rw [Nat.cast_sub hj.one, Nat.cast_one] at hi
  exact ⟨ordConnected_Icc, isCompact_Icc, lo, hC,
    fun _ => le_trans (by norm_num) (Nat.cast_nonneg j), fun _ => hi⟩

end

/-! ## Propagation -/

lemma Frame.arc0 (F : Frame ι) : 0 ∈ F.arc := left_mem_Icc.mpr F.time.le
lemma Frame.arcT (F : Frame ι) : F.T ∈ F.arc := right_mem_Icc.mpr F.time.le

/-- Difference evolves exactly by secant dynamics. The force terms cancel;
secant acceleration applies since the values can be joined in V by a segment. -/
lemma propagate {p : Pack ι} {a b : ℝ} {u v : Field ι}
    (s : Safe F p) (hj : F.Level j)
    (hu : Walk F p N j a u) (hv : Walk F p N (j+1) b v)
    (ok : (F.Q.secant u v).Valid .raw F.arc j) :
    p.diff u F.T - p.diff v F.T =
      (F.Q.secant u v).U .raw F.T 0 (p.diff u 0 - p.diff v 0) := by
  have pu := hu.path.mono F.arc_sub
  have pv := (hv.lower (Nat.le_succ _)).path.mono F.arc_sub
  have eq : EqOn (traceAt (u-v)) (traceAt u - traceAt v) F.arc := by
    intro t ht
    have data : ydata (u-v) t = ydata u t - ydata v t :=
      Prod.ext rfl (funext fun x =>
        pd_sub 0 ((hu.low s (x := X.cons t x) (F.arc_sub ht)).diff (by decide))
          ((hv.low s (F.arc_sub ht)).diff (by decide)))
    rw [traceAt, data, state_sub (pu.has _ ht) (pv.has _ ht)]
    rfl
  have cont := ((pu.realState hj.one).sub (pv.realState hj.one)).congr eq
  have back := hu.back s hv
  have solves : (F.Q.secant u v).Solves .raw F.arc (traceAt (u-v)) 0 := by
    have z : (fun t => ofRealFields 0 (slice (0 : Field ι) t)) = 0 := by
      funext _
      change (0 : YData (ι → ℝ)).realState = 0
      rw [← sub_self (0 : YData (ι → ℝ)),
        state_sub (m := 1) yHas_zero yHas_zero, sub_self]
    rw [← z]
    refine LinearEq.solves_real_of_classical F.time
      (back.reg.continuousOn.mono fun _ hx => F.arc_sub hx)
      (fun t ht => back.per t (F.arc_sub ht))
      (fun x hx => (hu.low s (F.arc_sub hx)).sub (hv.low s (F.arc_sub hx)))
      (fun t ht => (hu.per t (F.arc_sub ht)).sub (hv.per t (F.arc_sub ht))) ?_
    intro x hx
    have hx' : x ∈ slab F.run := F.arc_sub hx
    have cu := hu.low s hx'
    have cv := hv.low s hx'
    have sub : pds [0, 0] (u-v) x = pds [0, 0] u x - pds [0, 0] v x := pds_sub _ cu cv
    rw [Pi.zero_apply, add_zero, QSym.secant_acc _ cu cv, sub]
    · exact sub_eq_sub_iff_sub_eq_sub.mp ((hu.eqn hx').trans (hv.eqn hx').symm)
    · exact fun y hy => (F.reg x y (hu.segmentV s hv x hx' hy)).of_le (by enat_omega)
  have d {t} (ht : t ∈ F.arc) : p.diff u t - p.diff v t = traceAt (u-v) t := by
    rw [Pack.diff, Pack.diff, eq ht]
    exact sub_sub_sub_cancel_right ..
  rw [d F.arc0, d F.arcT, ok.duhamel cont solves ((Y ι).intble_zero ..) F.arc0 F.arcT]
  exact LinearEq.run_zero ok F.arc0 F.arcT _

/-- A unit-ball bound on Twin inputs gives the norm-proportional bound on such inputs. -/
lemma Twin.scale_loss {p : Pack ι} (v : p.Valid F) {s C : ℝ} {T : State ι → State ι}
    (op : (Y ι).Op s (Y ι) s T C)
    (loss : ∀ x, Twin p x → (Y ι).Bd s x 1 → (Y ι).Bd s (T x) (1/2))
    {x} (t : Twin p x) (hx : (Y ι).Has s x) :
    (Y ι).Bd s (T x) ((1/2) * (Y ι).norm s x) := by
  by_cases e : (Y ι).norm s x = 0
  · rw [e, hx.norm_eq_zero.mp e, op.zero, mul_zero]
    exact (Y ι).bd_zero _
  let c : ℂ := (Y ι).norm s x
  have n : ‖c‖ = (Y ι).norm s x :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg ((Y ι).norm_nonneg ..))
  have b := hx.bd.smul c⁻¹
  rw [norm_inv, n, inv_mul_cancel₀ e] at b
  have ne : c ≠ 0 := norm_ne_zero_iff.mp (by rwa [n])
  have r := (loss _ (t.scale v hx _) b).smul c
  rwa [op.smul _ hx, smul_inv_smul₀ ne, n, mul_comm] at r

variable [DecidableEq ι]

namespace Scheme

variable {p : ℋ (Pack ι)} (h : Scheme F p)
include h

/-- Projected gain in a high-frequency relation at B. -/
private lemma loss (red : Red F p) (hj : F.Level j)
    {x y : ℋ (State ι)}
    (hf : HF F.op j 0 F.T x y)
    (hx : Ev ((Y ι).Bd j x 1)) :
    Ev ((Y ι).Bd j (p.D.proj y) (1/2)) := by
  obtain ⟨c, hc, op, small⟩ := red j hj
  obtain ⟨_, _, lo⟩ := h.op ((j:ℝ)-1)
  have hy := hf.right.op op lo
  have hh : Ev (p.D.cover.Valid p.D.base) := by
    evt [h.valid] with w
    exact w.outer.cover
  have loss := HF.proj_out hf (by positivity) small hh hc.le op
  have left : HF.std ((Y ι).norm j x) ≤ 1 := by
    apply le_of_tendsto hf.left.cv_norm
    exact hx.mono (fun b => b.norm_le)
  have right : HF.std ((Y ι).norm j (p.D.proj y)) < 1/2 := by
    apply loss.trans_lt
    rw [mul_div_cancel₀ _ hc.ne']
    linarith only [left]
  have ht : Ev ((Y ι).norm j (p.D.proj y) < 1/2) :=
    hy.cv_norm.eventually (gt_mem_nhds right)
  evt [hy.has, ht] with hy ht
  exact hy.bd.mono ht.le

/-- Shrink both top and next-to-top differences:

* the secant propagator followed by projection has norm ≤ 1/2 on Twin inputs
  (thinness → normalized inputs are pure HF; apply projected gain);
* specialize to actual difference of solutions.
-/
private lemma beats (red : Red F p) (s : Ev (Safe F p)) (hj : F.Level j) :
    Ev (Beats F p N j) := by
  simp only [Beats, Ev.forall_iff, Ev.imp_iff]
  intro a b u v hu hv
  obtain ⟨approx, D, C, bounds⟩ := estimates h s hj hu hv
  have unit : Ev (∀ x, Twin p x → (Y ι).Bd j x 1 →
      (Y ι).Bd j (p.D.proj ((F.Q.secant u v).U .raw F.T 0 x)) (1/2)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x tx hx
    have five : (5 : ℝ) ≤ j := by exact_mod_cast le_trans (by decide) hj.big
    have ready : HF.Ready F.op (uIcc 0 F.T) :=
      .of_backdrop F.back isOpen_univ (by decide) (subset_univ _)
    have b' : Ev ((F.Q.secant u v).Bounds .raw (uIcc 0 F.T) j D C) := by
      rw [uIcc_of_le F.time.le]
      exact bounds
    have hf := HF.evolve ready approx b' (fun _ => Gauge.Dom.refl)
      (Ev.all (fun _ => Nat.cast_nonneg _)) (h.weak five hx tx)
    exact h.loss red hj hf hx
  evt [unit, bounds, s, hu, hv]
  have ok : (F.Q.secant u v).Valid .raw F.arc j := ⟨D, C, bounds⟩
  obtain ⟨_, op⟩ := ok.op_U
  obtain ⟨_, project⟩ := s.outer.proj (ι := ι) |>.bounded j
  have endTime := F.sub F.jT
  have start := F.sub F.j0
  have lo := hv.lower (Nat.le_succ _)
  rw [Pack.out, Pack.out, ← project.sub (hu.has s hj.one hj.le endTime)
      (lo.has s hj.one hj.le endTime),
    propagate s hj hu hv ok]
  have x := hu.has s hj.one hj.le start
  have y := lo.has s hj.one hj.le start
  exact Twin.scale_loss s.toValid (project.comp (op _ F.arcT _ F.arc0)) unit
    (hu.twin.sub hv.twin s.toValid x y) (x.sub y)

/-- Periodic correction on the thin domain. -/
public theorem solve (red : Red F p) : Ev (∃ w, Return F p w) := by
  obtain ⟨N, s, launch⟩ := h.launch
  obtain ⟨C, done⟩ := conclude F
  have hi := h.beats (N := N) red s (.inl rfl)
  have lo := h.beats (N := N) red s (.inr rfl)
  evt [lo, hi, s, launch, h.spare C] with lo hi s launch margin
  exact done p N lo hi s launch margin

end Scheme

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin
