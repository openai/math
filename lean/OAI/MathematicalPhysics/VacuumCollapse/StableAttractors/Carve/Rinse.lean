module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Duty
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Allocate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCorrectAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Closure
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Rinsing the carve exterior

How to cut off a collar with mild budgets, rinse the residual
and retain L¹-in-clock Hessian control. Uses Correct (also
its mild-case principal forcing bound) and the Drift trace estimate.

`rinse_game` below consumes the surgery game. In addition to
inner softness via `Fades` (vanishing L¹ price), it takes a
`Tide` hypothesis on traces from that game. Specifically, the
exterior first jet perturbation (all scaled derivatives in
range) is charged at K⁻², with a duty-price N^0.05 or N^(-0.4).
Stay on the higher tariff only on a band of local smooth phase,
spatially noncritical. This makes the charge smaller in L²;
it carries over to the residual of the cutoff. Choose N slow,
but faster even than powers of log K so that the trace price
for the Hessian of the final correction will vanish.

We do not assume or analyze a phase beyond the collar.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open StableAttractors.Extensions
open scoped Dominance

open _root_.Filter Set MeasureTheory
open scoped Topology

/-! ### Fading: control by a cheap majorizing weight -/

@[expose] public section

structure Cheap (d : ℝ) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  nonneg (t : ℝ) : 0 ≤ w t
  cost (t : ℝ) : (∫ s in t..t+1, w s) ≤ d

def Fades {E : Type} (D : ℋ (Set E)) (τ : E → ℝ) (f : ℋ (E → ℝ)) :=
  ∀ d : ℝ, 0 < d → Ev (∃ w, Cheap d w ∧ ∀ x ∈ D, f x ≤ w (τ x))

end

section

variable {E : Type} {D : ℋ (Set E)} {τ : E → ℝ} {f g : ℋ (E → ℝ)}

public lemma Cheap.add {a b d : ℝ} {w v : ℝ → ℝ}
    (h : Cheap a w) (hv : Cheap b v) (hd : a+b ≤ d) : Cheap d (w+v) := by
  refine ⟨h.cont.add hv.cont, fun t => add_nonneg (h.nonneg t) (hv.nonneg t), fun t => ?_⟩
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (h.cont.intervalIntegrable ..)
    (hv.cont.intervalIntegrable ..)]
  exact (add_le_add (h.cost t) (hv.cost t)).trans hd

namespace Fades

lemma add (hf : Fades D τ f) (hg : Fades D τ g) : Fades D τ (f+g) := by
  intro d hd
  evt [hf _ (half_pos hd), hg _ (half_pos hd)] with h1 h2
  obtain ⟨w, hw, he⟩ := h1
  obtain ⟨v, hv, hg⟩ := h2
  exact ⟨w+v, hw.add hv (by linarith), fun x hx => add_le_add (he x hx) (hg x hx)⟩

lemma mono (hf : Fades D τ f) (h : Ev (∀ x ∈ D, g x ≤ f x)) : Fades D τ g := by
  intro d hd
  evt [hf _ hd, h] with hf h
  obtain ⟨w, hw, he⟩ := hf
  exact ⟨w, hw, fun x hx => (h x hx).trans (he x hx)⟩

lemma quiet (h : ∀ d : ℝ, 0 < d → Ev (∀ x ∈ D, f x ≤ d)) : Fades D τ f := by
  intro d hd
  evt [h d hd] with h
  exact ⟨fun _ => d, ⟨continuous_const, fun _ => hd.le, fun _ => by simp⟩, h⟩

lemma finsetSum {ι : Type} (s : Finset ι) {f : ℋ (ι → E → ℝ)}
    (hf : ∀ i, Fades D τ (f i)) : Fades D τ (∑ i ∈ s, f i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ hx hy => add hx hy)
    (quiet (fun _ hd => Ev.all fun _ _ => hd.le)) (fun i _ => hf i)

lemma pi {ι Y : Type} [Fintype ι] [SeminormedAddCommGroup Y]
    {f : ℋ (E → ι → Y)} (h : ∀ i, Fades D τ (fun x => ‖f x i‖)) :
    Fades D τ (fun x => ‖f x‖) := by
  refine (finsetSum Finset.univ h).mono (Ev.all fun x _ => ?_)
  rw [Finset.sum_apply]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

end Fades

/-! #### Periodization -/

open intervalIntegral

public lemma wrap {w : ℝ → ℝ} (hc : Continuous w) (hw : HasCompactSupport w)
    (hn : ∀ t, 0 ≤ w t) {L d : ℝ} (hL : 0 < L)
    (hd : ⌈1/L⌉₊ * (∫ t, w t) ≤ d) :
    ∃ v, Cheap d v ∧ ∀ (t : ℝ) (i : ℤ), w (t+i*L) ≤ v t := by
  let G := AddSubgroup.zmultiples L
  let f (g : G) (x : ℝ) := w (g +ᵥ x)
  have cf g : Continuous (f g) := hc.comp (continuous_const.add continuous_id)
  have lf : LocallyFinite (fun g => Function.support (f g)) := by
    intro x
    obtain ⟨s, hs, hx⟩ := exists_compact_mem_nhds x
    have hG : IsClosed (G : Set ℝ) := AddSubgroup.isClosed_of_discreteTopology
    have he : Topology.IsClosedEmbedding (fun g : G => g.val) := hG.isClosedEmbedding_subtypeVal
    refine ⟨s, hx, (he.isCompact_preimage
      ((hw.isCompact.prod hs).image continuous_sub)).finite_of_discrete.subset ?_⟩
    rintro g ⟨y, hy, hys⟩
    exact ⟨(g +ᵥ y, y), ⟨subset_tsupport _ hy, hys⟩, add_sub_cancel_right g.val y⟩
  let v x := ∑' g, f g x
  have hv : Continuous v :=
    (continuous_finsum cf lf).congr (fun x => (tsum_eq_finsum (lf.point_finite x)).symm)
  have nv x : 0 ≤ v x := tsum_nonneg (fun g => hn _)
  have one t : (∫ x in t..t+L, v x) = ∫ x, w x := by
    have hf := isAddFundamentalDomain_Ioc hL t
    have hi := hc.integrable_of_hasCompactSupport (μ := volume) hw
    rw [integral_of_le (by linarith), hf.integral_eq_tsum'' w hi]
    refine integral_tsum (fun g => (cf g).aestronglyMeasurable) ?_
    exact (hf.lintegral_eq_tsum'' (fun x => ‖w x‖ₑ)).symm.trans_ne hi.2.ne
  refine ⟨v, ⟨hv, nv, fun t => ?_⟩, fun t i => ?_⟩
  · have h := (div_le_iff₀ hL).mp (Nat.le_ceil (1/L))
    refine (integral_mono_interval le_rfl (by linarith)
      (add_le_add le_rfl h) (.of_forall nv) (hv.intervalIntegrable ..)).trans ?_
    refine le_trans (le_of_eq ?_) hd
    simpa [add_mul, ← add_assoc, one] using
      (sum_integral_adjacent_intervals (μ := volume) (n := ⌈1/L⌉₊)
        (a := fun j => t+j*L) (fun _ _ => hv.intervalIntegrable ..)).symm
  · rw [add_comm, ← zsmul_eq_mul]
    exact (summable_of_hasFiniteSupport (f := fun g => f g t)
      (lf.point_finite t)).le_tsum ⟨i • L, ⟨i, rfl⟩⟩ fun _ _ => hn _

end

/-! ### Drift application -/

open Correct Wave ER Cyl WaveTrace
open Correct.Rig (wave)

namespace Trace

lemma wrapped {A Ω : Set (X 4)} {L d : ℝ} {τ : X 4 → ℝ} {g : TenF}
    (hb : WaveTrace.Bound g A Ω τ) (hL : 0 < L) (hd : 0 < d)
    {u : ℋ (X 4 → ℝ)} (hr : Ev (COn 20 u Ω))
    {K : Scale} {a : ℋ ℝ}
    (h : ordinary.Dom (norm2 (volume.restrict Ω) (data g K.val u)) a)
    (hs : Cv (a * (1+Real.log K.val)) 0) :
    Ev (∃ v, Cheap d v ∧ ∀ y ∈ A, ∀ t (n : ℤ), τ y = t+n*L → |u y| ≤ v t) := by
  obtain ⟨C, hc, hb⟩ := hb
  have hn : (0:ℝ) < ⌈1/L⌉₊ := by positivity
  have hk : Ev (2 ≤ K.val) := by dominance only
  have hl : Ev (0 < 1+Real.log K.val) := hk.mono fun hk => add_pos_of_pos_of_nonneg
    one_pos (Real.log_nonneg (by linarith only [hk]))
  have he : Ev (norm2 (volume.restrict Ω) (data g K.val u) ≤
      d / (⌈1/L⌉₊ * C * (1+Real.log K.val))) := by
    dominance only [h, cv_zero_iff.mp hs, hd, hn, hc, hl]
  evt [hr, hk, hl, he]
  obtain ⟨p, hp, hs, hn', hi, hb⟩ := hb _ hr _ _ hk (by positivity) he
  obtain ⟨v, hv, he⟩ := wrap hp hs hn' hL
    ((mul_le_mul_of_nonneg_left hi hn.le).trans (by exact le_of_eq (by field_simp) : _ ≤ d))
  exact ⟨v, hv, fun y hy t n h => (hb y hy).trans (by rw [h]; apply he)⟩

variable {b : Rig}

lemma wave_pd {u : TenF} {x : X 4} (h : CAt 3 u x)
    (hg : CAt 1 (Xop ∘ b.g) x) (i : Fin 4) :
    wave b.g (pd i u) x =
      pd i (wave b.g u) x + pd i (Xop ∘ b.g) x (Hess u x) := by
  have hh := (cAt_Hess (n := 1) h).diff1
  have he (j k : Fin 4) : pd i (pds [j, k] u) x = pds [j, k] (pd i u) x :=
    pds_perm (u := [i, j, k]) (v := [j, k, i])
      ((List.Perm.swap ..).trans (.cons _ (.swap ..))) h
  have he' : pd i (Hess u) x = Hess (pd i u) x := by
    funext j k
    rw [← pd_apply _ hh, ← pd_apply _ (differentiableAt_pi.mp hh j)]
    exact he j.succ k
  change _ = pd i (fun y => pds [0, 0] u y - (Xop ∘ b.g) y (Hess u y)) x + _
  rw [pd_sub _ ((h.pds (l := 1) [0, 0] le_rfl).diff1) (hg.diff1.clm_apply hh),
    pd_eval _ hg.diff1 hh, he', he, ← sub_sub, sub_right_comm, sub_add_cancel]
  rfl

lemma force_entry {u : TenF} {x : X 4} (h : CAt 2 u x) (r : IdS) :
    force b.g (fun y => u y r) x = wave b.g u x r := by
  have he (i j : Fin 4) :
      pd i (pd j (fun y => u y r)) x = pd i (pd j u) x r :=
    pds_apply [i, j] h _
  rw [force, wave, Xop_apply, pds_apply [0, 0] h]
  simp [WP.acc, WP.vel, pds_cons, he, Finset.sum_apply]

variable {K : Scale} {u : ℋ TenF} {x : ℋ (X 4)} {m : ℋ ℝ} {n : ℕ}

/-- Packet billed in (jet, wave operator), through n scaled derivatives. -/
structure Can (b : Rig) (K : Scale) (n : ℕ) (u : ℋ TenF) (x : ℋ (X 4)) (m : ℋ ℝ) : Prop where
  jet : Correct.Sym n (J u) x K.val m
  force : Correct.Sym n (wave b.g u) x K.val m

lemma Can.pd' (h : Can b K (n+1) u x m) (hg : Correct.Sym (n+1) (Xop ∘ b.g) x 1 1)
    (hn : 2 ≤ n) (i : Fin 4) : Can b K n (pd i u) x (m*K.val) := by
  have hk : (n : ℕ∞)+1 ≤ (↑(n+1 : ℕ)) := by simp
  have hu3 := (sym_J_none h.jet).uc 3 (by norm_cast0; omega)
  constructor
  · refine (h.jet.pd i hk).congr ?_
    evt [hu3] with hu
    filter_upwards [CAt.ev_nat (n := 3) hu] with y hy
    exact J_pds [i] (hy.lower (by norm_num))
  · have hh := ((hg.pd i hk).cost_iso K.one_dom).eval (sym_Hess h.jet le_rfl)
    refine ((h.force.pd i hk).add (hh.mono (by dominance only))).congr ?_
    evt [hu3, hg.uc 1 (by norm_cast0; omega)] with hu hg
    filter_upwards [CAt.ev_nat (n := 3) hu, CAt.ev_nat (n := 1) hg] with y hu hg
    exact wave_pd hu hg i

lemma Can.bill (h : Can b K 2 u x m) (r : IdS) :
    ordinary.Dom (data b.g K.val (fun y => u y r) x) m := by
  have hb : Correct.Sym 2 (bundle b.g (fun y => u y r)) x K.val m := by
    refine (((sym_J_none h.jet).apply r).prodMk
      ((Gauge.Sym.pi fun i => (sym_J_some h.jet i).apply r).prodMk (h.force.apply r))).congr ?_
    evt [(sym_J_none h.jet).uc 2 le_rfl] with hu
    filter_upwards [CAt.ev_nat hu] with y hy
    refine Prod.ext rfl (Prod.ext ?_ (force_entry hy r))
    exact funext fun i => pd_apply i (hy.lower (by decide)).diff1 r
  have hd : ordinary.Dom (grad4 (bundle b.g (fun y => u y r)) x) (m*K.val) :=
    Gauge.Dom.pi fun i => (hb.pd i (show 0+1 ≤ _ by decide)).val
  unfold data
  exact hb.val.prodMk (by dominance! only [hd])

abbrev I (b : Rig) := Icc (-1) (b.L+1)

lemma compact (r s t : ℝ) : IsCompact (Robust.span (Icc s t) (ball r)) := by
  rw [show t = s+(t-s) by ring]
  exact E5.compact_box r s (t-s)

/-- Pass from slice to box L². No side conditions needed: weaker
inequality holds even if not integrable (then Bochner gives zero). -/
lemma box_bound {E : Type} [NormedAddCommGroup E] {f : ℋ (X 4 → E)} {a : ℋ ℝ}
    (hf : ∀ t : ℋ ℝ, ordinary.Dom (norm2 b.vol (slice f t)) a) :
    ordinary.Dom (norm2 (volume.restrict (b.box (I b))) f) a := by
  let ν := volume.restrict (I b)
  let c := fun p : ℝ × X 3 => X.cons p.1 p.2
  have hm : MeasurePreserving c (ν.prod b.vol) (volume.restrict (b.box (I b))) := by
    unfold ν Rig.vol
    rw [Measure.prod_restrict,
      show I b ×ˢ b.disk = c ⁻¹' b.box (I b) by ext; simp [c, Rig.box, Robust.span]]
    exact (volume_cons 3).restrict_preimage (compact ..).measurableSet
  have hg : ordinary.LTwo ν (fun t => norm2 b.vol (slice f t)) a :=
    (LProbe.one_le ν).mono fun z hz => (hf z.x).trans (by dominance only [hz])
  refine hg.norm2.mono_left (Ev.all ?_)
  intro
  rw [Real.norm_of_nonneg (norm2_nonneg ..), Real.norm_of_nonneg (norm2_nonneg ..), norm2,
    ← hm.integral_comp (measurableEmbedding_cons 3)]
  have : SigmaFinite b.vol := by unfold Rig.vol; infer_instance
  by_cases hi : Integrable (fun p => ‖f (c p)‖^2) (ν.prod b.vol)
  · rw [integral_prod _ hi, norm2]
    simp_rw [Real.norm_eq_abs, sq_abs, norm2_sq]
    exact le_rfl
  · rw [integral_undef hi, Real.sqrt_zero]
    exact norm2_nonneg ..

variable {a w : ℋ TenF} {ε : ℋ ℝ}

abbrev entry (i j : Fin 4) (r : IdS) (w : TenF) (x : X 4) := hes4 w x i j r

variable (hb : b.Sound) (hw : Rig.Estimates b K b.g a w ε)
include hb hw

lemma bill (i j : Fin 4) (r : IdS) :
    ordinary.Dom (norm2 (volume.restrict (b.box (I b))) (data b.g K.val (entry i j r w)))
      (ε*K.val^2) := by
  refine box_bound fun t => ?_
  obtain ⟨e, ⟨hj, _, hf⟩, hp⟩ := probe hb.shape.compact hb.ne (hw.sites_bd t)
    (slice (data b.g K.val (entry i j r w)) t)
  have hq := hb.high
  have hc : Can b K 4 w e.pt (ε*e.m) :=
    ⟨hj.lower (by norm_cast0; omega), (hf rfl).lower (by norm_cast0; omega)⟩
  have hg : Correct.Sym 4 (Xop ∘ b.g) e.pt 1 1 := by
    refine (hb.X_sym ?_).lower (by norm_cast0; omega)
    exact e.mem.mono fun he => le_trans (by simpa [Site.pt, rad, Rig.disk, ball]) hb.width.le
  have he : ordinary.Dom (slice (data b.g K.val (entry i j r w)) t e.x)
      (ε*e.m*K.val*K.val) :=
    ((hc.pd' (n := 3) hg (by decide) j).pd' (hg.lower (by decide)) le_rfl i).bill r
  exact hp.trans (by dominance! only [he, e.prices, e.one])

variable (hs : Cv (ε*K.val^2*(1+Real.log K.val)) 0)
include hs

variable {τ : X 4 → ℝ} {s : ℝ}
variable (hc : COn 5 τ {x | rad x ∈ Icc s b.r})
variable (ht : ∀ n : ℤ, ∀ x : X 4, ∃ i : ℤ, τ x = τ (x + X.cons (n*b.L) 0) + i*b.L)
include hc ht

lemma fades_entry (i j : Fin 4) (r : IdS) :
    Fades {x | s ≤ rad x} τ (fun x => ‖entry i j r w x‖) := by
  let A := E5.box b.r 0 b.L ∩ {x | s ≤ rad x}
  have ha : IsCompact A :=
    (E5.compact_box ..).inter_right (isClosed_le continuous_const continuous_rad)
  have hi : A ⊆ interior (b.box (I b)) := by
    intro x hx
    have he : x 0 ∈ Icc 0 (0+b.L) := hx.1.1
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem
      ((continuous_apply 0).continuousAt (Icc_mem_nhds (by linarith [he.1]) (by linarith [he.2])))
      (continuous_rad.continuousAt (Iic_mem_nhds (lt_of_le_of_lt hx.1.2 hb.room))))
  have hb' := WaveTrace.bound ha (compact ..) hi (fun x hx => hc x ⟨hx.2, hx.1.2⟩)
    (fun x hx => (hb.cycle.field x hx.2).lower (by norm_cast0; omega))
    (fun x hx => hb.cycle.temporal x hx.2)
  intro d hd
  have hq := hb.high
  have hr : Ev (COn 20 (entry i j r w) (b.box (I b))) :=
    hw.fixed.mono fun hw x _ => contDiffAt_pi.mp ((hw.smooth x trivial).pds
      (l := 20) [i, j] (by change (22:ℕ∞) ≤ _; norm_cast0; omega)) r
  evt [wrapped hb' hb.cycle.period hd hr (bill hb hw i j r) hs, hw.fixed] with h hw
  obtain ⟨v, hv, he⟩ := h
  refine ⟨v, hv, fun x hx => ?_⟩
  rcases le_or_gt (rad x) b.r with hr|hr
  · obtain ⟨y, hy, k, rfl⟩ := E5.fold_box 0 hb.cycle.period hr
    have hy' : y ∈ A := ⟨hy, by simpa [E5.rad_shift] using hx⟩
    obtain ⟨n, ht⟩ := ht k y
    have hperm : Periodic (pds [i, j] w) (k*b.L) := E5.periodic_pds (hw.periodic.int_mul k) _
    change ‖pds [i, j] w _ r‖ ≤ _
    rw [hperm y]
    exact he y hy' _ n ht
  · have hz : w =ᶠ[𝓝 x] (fun _ => 0) :=
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hr)).mono fun z hz => hw.support _ hz.le
    change ‖pds [i, j] w _ r‖ ≤ _
    rw [(pds_congr_ev _ hz).self_of_nhds, pds_zero]; simpa using hv.nonneg (τ x)

lemma fades : Fades {x | s ≤ rad x} τ (fun x => ‖hes4 w x‖) :=
  Fades.pi fun i => Fades.pi fun j => Fades.pi fun r => fades_entry hb hw hs hc ht i j r

end Trace

/-! ### Collar estimates needed -/

@[expose] public section

open Surgery

variable {c : Source.Config}

abbrev Charge (b : Rig) (K N : Scale) (y : ℋ (X 4)) (u : ℋ TenF) (s : ℝ) :=
  Correct.Sym (b.q+1) (J u) y K.val (fee K N s)

structure Band (x : X 4) (φ : X 4 → ℝ) : Prop where
  reg : CAt 1 φ x
  transverse : ∃ i : Fin 3, pd i.succ φ x ≠ 0

def Tide (b : Rig) (K N : Scale) (r : Rim) (u : ℋ TenF) : Prop :=
  ∀ x, ∃ φ, Band x φ ∧
    ∀ y : ℋ (X 4), Cv y x → Ev (y ∈ r.collar) →
      Charge b K N y (u - b.g) 0.05 ∧
      (Ev (N.val^(-0.95 : ℝ) ≤ |φ y|) → Charge b K N y (u - b.g) (-0.4))

end

variable {K N : Scale} {x : X 4}

/-! ### Probe a band in the slice

L² estimates here are expressed using the `lProbe` filter of generic
points with budget `b`. For probes in the band, we'll show the budget
is at least of order (width)⁻¹ᐟ². Only need this locally, as follows.
-/

lemma local_probe {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : IsCompact s) (hm : ∀ᵐ x ∂μ, x ∈ s) (P : ℋ (α → ℝ → Prop))
    (h : ∀ x ∈ s, ∀ᶠ z in lProbe μ, Cv z.x x → Ev (P z.x z.b)) :
    ∀ᶠ z in lProbe μ, Ev (P z.x z.b) := by
  let Q (t : Set α) := ∀ᶠ z in lProbe μ, Ev (z.x ∈ t → P z.x z.b)
  suffices Q s from ((LProbe.ae (Ev.all hm)).and this).mono fun _ ⟨hm, h⟩ => Ev.imp_iff.mp h hm
  apply hs.induction_on (p := Q)
  · exact Eventually.of_forall fun _ => Ev.all fun h => h.elim
  · exact fun _ _ hs ht => ht.mono fun _ h => h.mono fun h hx => h (hs hx)
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ ⟨a, b⟩ =>
      (a.and b).mono fun ⟨a, b⟩ => Or.rec a b
  intro x hx
  obtain ⟨u, p, htest, h⟩ := eventually_lProbe.mp (h x hx)
  obtain ⟨t, ht, h⟩ := Spillover.uniform (l := 𝓝 x)
    (fun y => ∀ b, p y ∧ √(u y) ≤ b → P y b) (fun y hy =>
      Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun he => h ⟨y, b⟩ he hy)
  refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, eventually_lProbe.mpr ⟨_, _, htest, fun z he => ?_⟩⟩
  evt [h, he]
  exact fun hz => h _ hz _ he

/-- A positive weight from a bounded function increasing on a patch:
partial derivative there, localized by a fixed cutoff. Uniform integral
by parts. -/
lemma rising_test (i : Fin 3) {f : X 3 → ℝ} (hf : ∀ y, CAt 1 f y)
    (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    (S : Set (X 3)) {B : ℝ} {g : ℋ (X 3 → ℝ)}
    (hg : Ev ((∀ y ∈ tsupport f, CAt 1 g y ∧ 0 ≤ pd i g y) ∧ (∀ y, ‖g y‖ ≤ B))) :
    LProbe.Test (volume.restrict S) (fun y => f y * pd i g y) (fun _ => True) := by
  refine ⟨∫ y, ‖pd i f y‖ * B, ?_⟩
  evt [hg]
  have hs : Function.support (fun y => f y * pd i g y) ⊆ tsupport f :=
    (Function.support_mul_subset_left ..).trans (subset_tsupport f)
  have hp y : 0 ≤ f y * pd i g y := by
    by_contra! h
    exact h.not_ge (mul_nonneg (hn y) (hg.1 y (hs h.ne)).2)
  have hi : Integrable (fun y => f y * pd i g y) volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      (ContinuousOn.integrableOn_compact hc fun y hy =>
        ((hf y).continuousAt.mul
          (((hg.1 y hy).1.pd i (l := 0) le_rfl).continuousAt)).continuousWithinAt)
  refine ⟨hp, hi.restrict, ?_, ae_of_all _ (fun _ => trivial)⟩
  calc
    _ ≤ ∫ y, f y * pd i g y := setIntegral_le_integral hi (.of_forall hp)
    _ = -∫ y, pd i f y * g y := by_parts volume (.mul ℝ ℝ) i hc inter_subset_left
      (fun y _ => hf y) (fun y hy => (hg.1 y hy).1)
    _ ≤ _ := (neg_le_abs _).trans (norm_integral_le_of_norm_le
      ((integrable_pd_of_compact hc hf i).norm.mul_const B) (.of_forall fun y =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hg.2 y) (norm_nonneg _))))

lemma Band.probe {t : ℋ ℝ} {t' : ℝ} {x : X 3} {φ : X 4 → ℝ}
    (h : Band (X.cons t' x) φ) (ht : Cv t t') (S : Set (X 3)) (N : Scale) :
    ∀ᶠ z in lProbe (volume.restrict S), Cv z.x x →
      Ev (|φ (X.cons t z.x)| < N.val^(-0.95 : ℝ)) →
        ordinary.Dom (N.val^(0.475 : ℝ)) z.b := by
  obtain ⟨i, hi⟩ := h.transverse
  let c := pd i.succ φ (X.cons t' x)
  have hc : 0 < c^2 := sq_pos_of_ne_zero hi
  let M : ℋ ℝ := N.val^(0.95 : ℝ)
  let g : ℋ (X 3 → ℝ) := fun y => Real.arctan ((M*c) * φ (X.cons t y))
  have hM [Cur] : 0 < M := Real.rpow_pos_of_pos N.pos _
  obtain ⟨s, hs, hg⟩ := Spillover.uniform (l := 𝓝 x) (fun y =>
    CAt 1 g y ∧ M * (c^2/2) / (1 + (M*c * φ (X.cons t y))^2) ≤ pd i g y) (by
      intro y hy
      have hy' : Cv (X.cons t y) (X.cons t' x) := ht.xcons hy
      have hp : Cv (pd i.succ φ (X.cons t y)) c :=
        hy'.post (h.reg.pd i.succ (l := 0) le_rfl).continuousAt
      evt [hy'.ev (CAt.ev_nat (n := 1) h.reg),
        (hp.const_mul c).eventually (le_mem_nhds (show c^2/2 < c*c by linarith))]
        with hφ hp
      refine ⟨Real.contDiff_arctan.contDiffAt.comp _ (contDiffAt_const.mul hφ.slice), ?_⟩
      have hd := (Real.hasDerivAt_arctan _).comp (φ (X.cons t y))
        ((hasDerivAt_id' _).const_mul (M*c))
      refine le_trans ?_ (pd_scalar (a := fun z => φ (X.cons t z)) i hd hφ.slice.diff1).ge
      rw [StableAttractors.pd_slice i hφ.diff1]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hM.le) (by positivity)).trans ?_
      apply le_of_eq
      ring)
  obtain ⟨f, hf, hf', hr, hn, he⟩ := exists_contDiff_tsupport_subset (n := 1) hs
  have htest := rising_test i (fun _ => hr.contDiffAt) hf' (fun y => (hn ⟨_, rfl⟩).1)
    S (B := Real.pi/2) (g := g) (hg.mono fun hg =>
      ⟨fun _ hy => ⟨(hg _ (hf hy)).1, le_trans (by have hp : 0 < M := hM; positivity) (hg _ (hf hy)).2⟩,
        fun _ => (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le⟩)
  filter_upwards [LProbe.test htest] with z hz
  intro hcv hφ
  have hpd := (hg.and (hcv.ev hs)).mono fun ⟨hg, hx⟩ => (hg _ hx).2
  have hb := hz.mono fun hz => (Real.sqrt_le_iff.mp hz.2).2
  have hf : Ev (1 / 2 ≤ f z.x) := (hcv.post hr.continuous.continuousAt).eventually
    (le_mem_nhds (show 1/2 < f x by rw [he]; norm_num))
  unfold M at hpd
  dominance! only [hpd, hφ, hb, hf, hc, Ev.all N.pos]

/-! ### The commutator in the transition

There the cap term has no effect. Forming the principal wave
residual relative to the fixed background loses only products
with at most one Hessian (here small), so we can both transfer
to the wave estimate and back. And applying the cutoff to the
difference loses only a first jet charge. -/

namespace Blend

variable {b : Rig} {s : ℝ} {y : ℋ (X 4)} {u : ℋ TenF}

variable {f : ℋ (X 4 → ℝ)}

lemma cut (hf : Correct.Sym (b.q+2) f y 1 1)
    (hu : Charge b K N y u s) :
    Charge b K N y (f • u) s := by
  have hf' := (hf.cost_iso K.one_dom).lower (show b.q+1 ≤ (_ : ℕ∞) by simp)
  simpa using! (Rig.comm_J .refl hf hu).add (hf'.smul hu)

lemma residue (hb : b.Sound) (hd : Duty K N)
    (hy : Ev (1 < rad y ∧ rad y < b.R)) (hf : Correct.Sym (b.q+2) f y 1 1)
    (hu : Charge b K N y (u - b.g) s) (he : Ev (b.law.F u =ᶠ[𝓝 y] 0)) :
    Correct.Sym b.q (b.law.F (b.g + f • (u-b.g))) y K.val (fee K N s) := by
  have hd' : ordinary.Dom (fee K N s*K.val) (1 : ℋ ℝ) := by
    unfold fee
    dominance! only [hd.slower]
  have hc : Correct.Sym b.q (wave b.g (u-b.g)) y K.val (fee K N s) :=
    (hb.compare_wave hd' hy hu).congr (he.mono fun h => h.mono fun z hz => by simp [hz])
  have hw : Correct.Sym b.q (wave b.g (f • (u-b.g))) y K.val (fee K N s) := by
    have hX := (hb.X_sym (hy.mono fun h => (h.2.trans hb.width).le)).cost_iso K.one_dom
    have hq := hb.high
    have he := Rig.comm_wave .refl hf hu ((sym_J_none hu).uc 2 (by norm_cast0; omega)) hX
    have hf' := (hf.cost_iso K.one_dom).lower (show b.q ≤ (_ : ℕ∞) by simp)
    simpa using! he.add (hf'.smul hc)
  have hp := hb.compare_wave hd' hy (u := b.g + f • (u-b.g)) (by simpa using cut hf hu)
  simpa using! hw.sub hp

end Blend

open Surgery

variable {c : Source.Config} {R : Station c} {r : Rim}

/-- All hypotheses for rinsing a carve exterior. -/
structure Wash (K N : Scale) (R : Station c) (r : Rim) (u : ℋ TenF) : Prop where
  high : 6*c.M ≤ c.r
  duty : Duty K N
  chart : r.Chart R.L
  rigged : r.Rigged R
  trace : Ev (CollarTrace R r u)
  tide : Tide (r.rig R) K N r u

variable {u : ℋ TenF}

def foot (r : Rim) := r.R-r.d/2
def head (r : Rim) := r.R-r.d/4
def taper (r : Rim) (x : X 4) :=
  Real.smoothTransition ((rad x-foot r) / (head r-foot r))
def rinse (b : Rig) (r : Rim) (u : TenF) :=
  b.g + taper r • (u-b.g)

namespace Wash

variable (h : Wash K N R r u)
include h

local notation "b" => r.rig R
local notation "a" => rinse b r u

lemma sound : (b).Sound := h.rigged.sound

/-! Cutoff rises from zero to one across foot-to-head.
Out to the buffer for the correction, retain regularity and,
outside this transition, exact equation. -/

lemma foot_lo : 1 < foot r := by unfold foot; linarith [h.chart.lo, h.chart.width]
lemma span : foot r < head r := by unfold foot head; linarith [h.chart.width]
lemma room : head r < (b).r := by simp only [head, Rim.rig]; linarith [h.chart.width]

lemma low (hx : rad x < foot r) : taper r =ᶠ[𝓝 x] 0 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hy.le) (sub_pos.mpr h.span).le)

lemma high_cut (hx : head r < rad x) : taper r =ᶠ[𝓝 x] (fun _ => 1) :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h.span)).mpr (by linarith))

lemma taper_reg : CAt ⊤ (taper r) x := by
  rcases lt_or_ge (rad x) (foot r) with hx|hx
  · exact contDiffAt_const.congr_of_eventuallyEq (h.low hx)
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (((rad_cAt (by linarith [h.foot_lo])).sub contDiffAt_const).div_const _)

lemma from_foot (hx : foot r ≤ rad x) (hy : x ∈ (b).bufferSet) :
    ∀ᶠ y in 𝓝 x, y ∈ r.collar := by
  refine continuous_rad.continuousAt.eventually (Icc_mem_nhds ?_ ?_)
  · unfold foot at hx
    linarith only [hx, h.chart.width]
  · change rad x ≤ r.R+r.d/4 at hy
    linarith only [hy, h.chart.width]

omit h in
lemma taper_periodic (L : ℝ) : Periodic (taper r) L := fun _ => by simp [taper, E5.rad_shift]

lemma rinse_low (v : TenF) (hx : rad x < foot r) : rinse b r v =ᶠ[𝓝 x] (b).g :=
  (h.low hx).mono fun z hz => by simp [rinse, hz]

lemma rinse_high (v : TenF) (hx : head r < rad x) : rinse b r v =ᶠ[𝓝 x] v :=
  (h.high_cut hx).mono fun z hz => by simp [rinse, hz]

lemma solves_low (v : TenF) (hx : rad x < foot r) :
    (b).law.F (rinse b r v) =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [h.sound.F_local (h.rinse_low v hy)
    (.inr (fun z hz => (h.rinse_low v (lt_of_le_of_lt hz h.foot_lo)).eq_of_nhds))]
  exact h.sound.cycle.solves _ (hy.trans (h.span.trans (h.room.trans h.sound.room))).le

lemma wave_germ {v : TenF} (hv : CollarTrace R r v)
    (hx : foot r ≤ rad x) (hy : x ∈ (b).bufferSet) : (b).law.F v =ᶠ[𝓝 x] 0 :=
  (h.from_foot hx hy).mono fun _ hz => hv.wave _ hz

lemma solves_high {v : TenF} (hv : CollarTrace R r v)
    (hx : head r < rad x) (hy : x ∈ (b).bufferSet) :
    (b).law.F (rinse b r v) =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx),
    h.wave_germ hv (h.span.trans hx).le hy] with y hy he
  exact (h.sound.F_local (h.rinse_high v hy)
    (.inl (h.foot_lo.trans (h.span.trans hy)))).trans he

lemma regular : Ev (COn ((b).q+300) a (b).bufferSet) := by
  have hq : (b).q ≤ c.r := h.high
  evt [h.trace] with hu
  intro x hx
  have hr := h.sound.reg _ hx
  rcases lt_or_ge (rad x) (foot r) with hi|hi
  · exact hr.congr_of_eventuallyEq (h.rinse_low u hi)
  · exact hr.add ((h.taper_reg.lower le_top).smul
      (((hu.high x (h.from_foot hi hx).self_of_nhds).lower (by norm_cast0; omega)).sub hr))

lemma periodic : Ev (Periodic a (b).L) :=
  h.trace.mono fun hu =>
    have hg := h.sound.cycle.periodic_g
    hg.add fun x => congrArg₂ (· • ·) (taper_periodic _ x) (hu.periodic.sub hg x)

lemma collar : Ev (∃ r' < (b).r, ∀ x ∈ Cyl.tube (b).R, r' ≤ rad x → (b).law.F a x = 0) := by
  obtain ⟨r', h1, h2⟩ := exists_between h.room
  evt [h.trace] with hu
  exact ⟨r', h2, fun x hx he =>
    (h.solves_high hu (h1.trans_le he) (le_trans hx h.sound.width.le)).self_of_nhds⟩

variable {y : ℋ (X 4)}

lemma taper_sym (hy : Ev (y ∈ (b).bufferSet)) :
    Correct.Sym ((b).q+2) (taper r) y 1 1 :=
  (taper_periodic _).sym_tube h.sound.cycle.period (fun _ _ => h.taper_reg.lower le_top) hy

/-! ### Band estimates -/

/-- From the collar to the full buffer, at the same tariff:
cut off the jet increment; also estimate trial residual. -/
lemma cost {s : ℝ} (hy : Ev (y ∈ (b).bufferSet))
    (hu : Ev (y ∈ r.collar) → Charge b K N y (u-(b).g) s) :
    Charge b K N y (a-(b).g) s ∧
      Correct.Sym (b).q ((b).law.F a) y K.val (fee K N s) := by
  by_cases hi : Ev (rad y < foot r)
  · refine ⟨Gauge.Sym.zero.congr ?_, Gauge.Sym.zero.congr (hi.mono fun hi => h.solves_low u hi)⟩
    evt [hi] with hi
    have he : a-(b).g =ᶠ[𝓝 y] 0 :=
      (h.rinse_low u hi).mono (fun z hz => by simp [hz])
    simpa only [J_zero] using! J_germ he
  have hi' : Ev (foot r ≤ rad y) := (Ev.not_iff.mpr hi).mono fun h => not_lt.mp h
  specialize hu ((hi'.and hy).mono fun ⟨h₁, h₂⟩ => (h.from_foot h₁ h₂).self_of_nhds)
  constructor
  · simpa only [rinse, add_sub_cancel_left] using! Blend.cut (h.taper_sym hy) hu
  by_cases hj : Ev (head r < rad y)
  · refine Gauge.Sym.zero.congr ?_
    evt [hy, hj, h.trace] with hy hj hu
    exact h.solves_high hu hj hy
  refine Blend.residue h.sound h.duty ?_ (h.taper_sym hy) hu ?_
  · evt [hi', Ev.not_iff.mpr hj] with hi hj
    exact ⟨h.foot_lo.trans_le hi,
      (not_lt.mp hj).trans_lt (h.room.trans h.sound.room)⟩
  · evt [hy, hi', h.trace] with hy hi hu
    exact h.wave_germ hu hi hy

lemma charge (hy : Ev (y ∈ (b).bufferSet)) :
    Charge b K N y (a-(b).g) 0.05 := by
  obtain ⟨i, hy', x, _, hc⟩ := (PeriodCompact.tube h.sound.cycle.period _).slip_cv hy
  obtain ⟨_, _, hu⟩ := h.tide x
  have he := h.cost (hy'.mono fun hy => hy.1) (fun hm => (hu _ hc hm).1)
  refine he.1.translate.congr ?_
  evt [h.periodic] with ha
  have hs : slide (X.cons (i*(b).L) 0) (a-(b).g) = a-(b).g :=
    funext fun y => congrArg₂ (· - ·) (ha.int_mul i y) (h.sound.cycle.periodic_g.int_mul i y)
  exact Eventually.of_forall
    (congrFun (((J_slide ..).symm.trans (congrArg J hs)).symm))

/-- The key residual gain. For generic probes have
the cheaper tariff off-band; in band use `Band.probe`. -/
lemma on_slice {t : ℋ ℝ} {t' : ℝ} (ht : Cv t t') (w : List (Fin 4)) (hl : w.length ≤ (b).q) :
    Cv (norm2 (b).vol (slice (pds w ((b).law.F a)) t) /
      (fee K N (-0.2) * K.val^w.length)) 0 := by
  let g : ℋ (X 3 → V) := slice (pds w ((b).law.F a)) t
  let r₀ : ℋ ℝ := fee K N (-0.3) * K.val^w.length
  suffices hg : ordinary.LTwo (b).vol g r₀ by
    have hh := hg.norm2
    change Cv (norm2 (b).vol g / _) 0
    unfold r₀ fee at hh
    unfold fee
    rw [cv_zero_iff]
    dominance! only [N.val_mag, hh, Ev.all K.pos]
  have hs := h.sound.shape.compact
  have hm : ∀ᵐ x ∂(b).vol, x ∈ (b).disk := ae_restrict_mem hs.measurableSet
  refine (local_probe hs hm (fun x m => ‖g x‖ ≤ |r₀ * m|) ?_).mono fun z hz => .of_le hz
  intro x _
  obtain ⟨φ, hφ, hu⟩ := h.tide (X.cons t' x)
  have : IsFiniteMeasure (b).vol := ⟨by simpa [Rig.vol] using hs.measure_lt_top (μ := volume)⟩
  filter_upwards [LProbe.ae (Ev.all hm), LProbe.one_le (b).vol, hφ.probe ht (b).disk N]
    with z hz hb hp
  intro hc
  specialize hu _ (ht.xcons hc)
  have bill {s : ℝ} (hpay : Ev (X.cons t z.x ∈ r.collar) →
      Charge b K N (X.cons t z.x) (u-(b).g) s) :
      ordinary.Dom (g z.x) (fee K N s * K.val^w.length) := by
    have hy : Ev (X.cons t z.x ∈ (b).bufferSet) :=
      hz.mono fun hz => le_trans (by simpa [rad, Rig.disk, ball] using hz) h.sound.width.le
    exact (h.cost hy hpay).2.bound_iso w (Nat.cast_le.mpr hl)
  unfold r₀ fee
  by_cases he : Ev (N.val^(-0.95:ℝ) ≤ |φ (X.cons t z.x)|)
  · have hh := bill fun hm => (hu hm).2 he
    unfold fee at hh
    dominance! only [N.val_mag, hb, hh, Ev.all K.pos]
  · have hh := bill fun hm => (hu hm).1
    unfold fee at hh
    specialize hp hc ((Ev.not_iff.mpr he).mono fun h => not_le.mp h)
    dominance! only [N.val_mag, hb, hh, hp, Ev.all K.pos]

/-! ### Apply the correction and pay for second derivatives -/

lemma jump : (b).Jump K.val (K.val^(-1.8:ℝ)) (b).g a :=
  fun _ hx => (h.charge hx).mono (by unfold fee; dominance only [h.duty.slower])

lemma hes (hy : Ev (y ∈ (b).bufferSet)) :
    ordinary.Dom (hes4 (a-(b).g) y) (K.val^(-0.8:ℝ)) :=
  .pi fun i => .pi fun j =>
    ((sym_J_some (h.jump y hy) j).pd i (l := (b).q) le_rfl).val.trans (by dominance only)

local notation "budget" => fee K N (-0.2)

lemma ready : ∃ D : ℋ ℝ, (b).Ready K a D budget (K.val^(-0.1:ℝ)) (b).g := by
  obtain ⟨D, hD, he⟩ := h.rigged.base
  have hd : Ev (D ≤ K.val ^ (0.01:ℝ)) := by dominance
  refine ⟨D, h.regular, h.periodic, h.collar, by dominance only, by dominance only,
    .refl, h.jump, (Ev.all hD).and hd, Ev.all he, ?_, ?_⟩
  · unfold fee
    exact Ev.all (by
      intro
      have := K.pos
      have := N.pos
      exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos N.one_lt.le (by norm_num))⟩)
  · intro w hw t
    obtain ⟨k, _, hc⟩ := slip_time_cv h.sound.cycle.period t
    have cp := (h.on_slice hc w hw).const_mul D
    rw [mul_zero] at cp
    refine cp.congr' ?_
    evt [h.periodic] with hp
    have hf : Periodic ((b).law.F a) (k*(b).L) := by
      have hshift : shift (k*(b).L) a = a := funext (hp.int_mul k)
      exact congrFun ((h.sound.F_shift k _).trans (by rw [hshift]))
    rw [mul_div_assoc, show slice (pds w ((b).law.F a)) (t+k*(b).L) = _
      from funext ((E5.periodic_pds hf w).cons t)]
    rfl

variable {w : ℋ TenF}

lemma saves : Cv (budget * K.val ^ 2 * (1+Real.log K.val)) 0 := by
  rw [cv_zero_iff]
  unfold fee
  dominance! only [h.duty.log]

lemma fades (hw : (b).Estimates K (b).g a w budget)
    {s : ℝ} {τ : X 4 → ℝ} {F : Set (X 4)}
    (hc : COn 5 τ {x | rad x ∈ Icc s (b).r})
    (ht : ∀ n : ℤ, ∀ x : X 4, ∃ i : ℤ,
      τ x = τ (x + X.cons (n*(b).L) 0) + i*(b).L)
    (hf : F ⊆ {x | rad x ∈ Icc s (b).R}) :
    Fades F τ (fun x => dist (hes4 (a+w) x) (hes4 (b).g x)) := by
  have sub : F ⊆ (b).bufferSet := fun _ hx => le_trans (hf hx).2 h.sound.width.le
  have fg : Fades F τ (fun x => ‖hes4 (a-(b).g) x‖) := by
    refine Fades.quiet fun d hd => Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    dominance only [h.hes (hy.mono fun hy => sub hy), hd]
  have fw : Fades F τ (fun x => ‖hes4 w x‖) := by
    intro d hd
    evt [Trace.fades h.sound hw h.saves hc ht d hd] with hh
    obtain ⟨p, hp, he⟩ := hh
    exact ⟨p, hp, fun _ hx => he _ (hf hx).1⟩
  refine (fg.add fw).mono ?_
  evt [h.regular, hw.fixed] with ha hw
  intro x hx
  have hq := h.sound.high
  have ha : CAt 2 a x := (ha x (sub hx)).lower (by norm_cast0; omega)
  have hg : CAt 2 (b).g x := (h.sound.reg x (sub hx)).lower (by norm_cast0; omega)
  have he := hes4_add (show CAt 2 (a-(b).g) x from ha.sub hg) hg
  rw [sub_add_cancel] at he
  rw [dist_eq_norm, hes4_add ha ((hw.smooth x trivial).lower (by norm_cast0; omega)), he,
    add_sub_right_comm, add_sub_cancel_right]
  exact norm_add_le _ _

lemma done :
    ∃ e : ℋ TenF, Addon R r K u e ∧
      Fades (Cyl.tube r.R) (fun x => x 0) (fun x => dist (hes4 e x) (hes4 (b).g x)) ∧
      Fades ({x | rad x ∈ Icc 0.5 r.R}) (fun x => r.back x 0)
        (fun x => dist (hes4 e x) (hes4 (b).g x)) := by
  obtain ⟨_, hr⟩ := h.ready
  obtain ⟨w, hw⟩ := h.sound.estimates hr
  refine ⟨a+w, .of_correction h.sound hr (hw.correction h.sound) ?_,
    h.fades hw (s := 0) ?_ ?_ ?_, h.fades hw ?_ ?_ (s := 0.5) Subset.rfl⟩
  · refine Ev.all fun x hx => (h.rinse_high _ (h.room.trans_le ?_)).eq_of_nhds
    change r.R-r.d/8 ≤ _
    linarith only [(abs_le.mp hx).1]
  · intro x _; exact (by fun_prop : ContDiff ℝ (↑(5:ℕ∞)) (fun x : X 4 => x 0)).contDiffAt
  · exact fun n x => ⟨-n, by simp⟩
  · exact fun _ hx => ⟨rad_nonneg _, hx⟩
  · intro x hx
    have hx' : rad x ≤ r.R := hx.2.trans h.sound.room.le
    have hg : x ∈ r.backSet := ⟨hx'.trans (by linarith [h.chart.width]), hx.1⟩
    exact contDiffAt_pi.mp ((h.chart.reg_back x hg).lower le_top) 0
  · have hp : Periodic (fun x => r.back x 0 + x 0) (-(b).L) := by
      intro x
      have he : r.back (x+X.cons (-(b).L) 0) = r.back x+X.cons (b).L 0 := h.chart.echo_back x
      simp [he]; ring
    have hp' : Periodic (fun x => r.back x 0 + x 0) (b).L := by simpa using hp.neg
    intro n x
    refine ⟨n, ?_⟩
    have he := hp'.int_mul n x
    simp only [Pi.add_apply, X.cons_zero] at he
    linarith only [he]

end Wash

open Focus

public theorem rinse_game {j : Job c} {p : ℋ (Aug.Play c)}
    (hr : 6*c.M ≤ c.r)
    (hd : Duty K N) (hg : Game j K p)
    (hsoft : Fades (p.domain) (fun x => x 0)
      (fun x => dist (hes4 p.g x) (hes4 (j.root.g .inner) x)))
    (ht : ∀ (η : ℝ) (r : Rim) (f : ℋ TenF), Prepared j K 2.25 η p r f →
      Tide (r.rig j.root) K N r (r.trace f)) :
    ∃ S : ℋ (Station c), Ev (Return j p S) ∧ ∀ ε : ℝ, 0 < ε → Ev (j.root.soft ε S) := by
  obtain ⟨η, r, f, hp, hw⟩ := hg
  have h : Wash K N j.root r (r.trace f) :=
    ⟨hr, hd, hp.good.toChart, hp.rigged, hp.trace, ht η r f hp⟩
  obtain ⟨e, he, hf, hf'⟩ := h.done
  refine hw e he (fun d hd => ?_)
  have hd' : 0 < d/3 := by positivity
  evt [hsoft _ hd', hf _ hd', hf' _ hd'] with h1 h2 h3
  obtain ⟨u, hu, b1⟩ := h1
  obtain ⟨v, hv, b2⟩ := h2
  obtain ⟨w, hw, b3⟩ := h3
  have hc := (hu.add hv le_rfl).add hw (show _ ≤ d by linarith)
  refine ⟨_, hc.cont, hc.nonneg, hc.cost, ?_, ?_, ?_⟩
  · exact fun x hx => le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (b1 x hx) (hv.nonneg _)) (hw.nonneg _)
  · exact fun x hx => le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (hu.nonneg _) (b2 x hx)) (hw.nonneg _)
  · exact fun x hx he => le_add_of_nonneg_of_le
      (add_nonneg (hu.nonneg _) (hv.nonneg _)) (b3 x ⟨he, hx⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
