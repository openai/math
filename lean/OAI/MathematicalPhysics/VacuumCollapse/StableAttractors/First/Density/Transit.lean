module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Gas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Ray estimates for the short-step parametrix

* Flow, decay and brightness properties
* Oriented transits. In the ideal split, level monotonicity and
  rigidity in short bands (`transit_long`).
* A compactifying clock for duration. `ideal`: uniform work bound
  (transported source, cost per unit of that clock).
* `persist`: work and support control with finite split width.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard

open scoped Price

open Set Filter Topology Function Red Real

namespace Ctx
variable (s : Ctx)

/-! ## Ray flow basics -/

def flow (t : ℝ) (z : RayPt) := rayFlow s.g t z
def field (z : RayPt) := rayField s.g z
def time (z : RayPt) : ℝ := z.1 0

private theorem room : ∃ K, Room s.n 1 s.g K := by
  apply Room.exists Nat.one_pos _ s.temporal_all s.gentle
  have h : Gear.C (s.k 1) s.g :=
    ⟨s.g_zero, fun _ hx => (s.temp hx).smooth.lower (s.le 1 30)⟩
  have p : Gear.Periodic 1 s.g := funext fun _ => s.g_css _ (by positivity)
  simpa using h.has p

theorem wild : Wild s.g := by
  obtain ⟨_, h⟩ := s.room
  exact h.toBase.wild (by have := s.big; price)

variable {z : RayPt} (hz : Live z)
include hz

theorem flow_live (t) : Live (s.flow t z) := (s.wild.flows hz t).2

theorem flow_zero : s.flow 0 z = z := s.wild.zero hz

theorem flow_add (t u) : s.flow (t + u) z = s.flow t (s.flow u z) := by
  rw [add_comm]; exact s.wild.add hz _ _

theorem undo (t) : s.flow (-t) (s.flow t z) = z := by
  rw [← s.flow_add hz, neg_add_cancel, s.flow_zero hz]

theorem redo (t) : s.flow t (s.flow (-t) z) = z := by simpa using s.undo hz (-t)

theorem flow_squeeze {a : ℝ} (ha : 0 < a) (r t) :
    s.flow t (squeeze r a z) = squeeze r a (s.flow t z) := by
  rw [flow, squeeze, s.wild.flow_scale (exp_pos _) ha hz, s.scale_g]
  rfl

theorem flow_der (t) :
    HasDerivAt (fun t => s.flow t z) (s.field (s.flow t z)) t :=
  s.wild.deriv hz _

theorem flow_cont : Continuous (fun t => s.flow t z) :=
  continuous_iff_continuousAt.mpr fun t => (s.flow_der hz t).continuousAt

theorem flow_reg (t) : CAt (s.k 29) (uncurry s.flow) (t, z) :=
  s.wild.flow_reg hz t (fun _ hx => (s.temp hx).smooth)

theorem flow_at (t) : ContinuousAt (s.flow t) z :=
  (s.flow_reg hz t).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem cv_flow {t : ℋ ℝ} {t₀} (ct : Cv t t₀) {u : ℋ RayPt} (cu : Cv u z) :
    Cv (s.flow t u) (s.flow t₀ z) :=
  Cv.post (ct.prodMk_nhds cu) (s.flow_reg hz t₀).continuousAt

omit hz

theorem time_cont : Continuous time := (continuous_apply _).comp continuous_fst

include hz

theorem barrier_closed (hp : z.1 ∈ through) {t} (ht : t ≤ 0) :
    (s.flow t z).1 ∈ through := by
  rw [s.through_eq] at hp ⊢
  have := mem_closure_iff_nhdsWithin_neBot.mp (s.past_closure hp)
  have h : ContinuousAt (fun x => (s.flow t (x, z.2)).1) z.1 :=
    ((s.flow_at (z := (z.1, z.2)) hz t).comp (f := fun x => (x, z.2))
      (continuousAt_id.prodMk continuousAt_const)).fst
  apply (s.closed_past _).mem_of_tendsto
    (h.continuousWithinAt (s := s.earlier s.p.d)).tendsto
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_ne_nhds hz.1).filter_mono nhdsWithin_le_nhds] with x he hx
  apply s.earlier_past
  rw [← s.before_eq] at he ⊢
  exact s.wild.barrier s.barrier (z := (x, z.2)) ⟨hx, hz.2⟩ he ht

theorem through_path {t} (hp : z.1 ∈ through) (hw : (s.flow t z).1 ∈ through)
    {u} (hu : u ∈ uIcc 0 t) : (s.flow u z).1 ∈ through := by
  rcases mem_uIcc.mp hu with k | k
  · rw [← sub_add_cancel u t, s.flow_add hz]
    exact s.barrier_closed (s.flow_live hz _) hw (sub_nonpos.mpr k.2)
  · exact s.barrier_closed hz hp k.2

theorem field_whirl {q : X 4} (hq : len q = 1) (hp : z.1 ∈ through) :
    s.field (whirl q z) = whirl q (s.field z) := by
  rw [field, field, rayField, rayField, ← whirlL_apply q (len z.1 • _), map_smul, whirlL_apply]
  simp only [whirl, Spin.len_actT_of_mem hq, s.wind_whirl hq hp hz.1 hz.2]

theorem flow_whirl {q : X 4} (hq : len q = 1) (hp : z.1 ∈ through)
    {t} (hw : (s.flow t z).1 ∈ through) :
    s.flow t (whirl q z) = whirl q (s.flow t z) := by
  rw [← whirlL_apply q (s.flow t z)]
  apply (s.wild.flows (hz.whirl hq) t).1.flow_of_sol
    (z := fun u => whirlL q (s.flow u z))
  · intro u hu
    apply HasDerivAt.hasDerivWithinAt
    have d := (whirlL q).hasFDerivAt.comp_hasDerivAt u (s.flow_der hz u)
    rw [whirlL_apply, ← s.field_whirl (s.flow_live hz _) hq (s.through_path hz hp hw hu)] at d
    rw [whirlL_apply]
    exact d
  · rw [s.flow_zero hz, whirlL_apply]

theorem through_of_flow_whirl {q : X 4} (hq : len q = 1) (hp : z.1 ∈ through)
    {t} (hw : (s.flow t (whirl q z)).1 ∈ through) :
    (s.flow t z).1 ∈ through := by
  have hc := Spin.conj_mem hq
  have e := s.flow_whirl (hz.whirl hq) hc ((act_through hq).mpr hp) hw
  have k : whirl (Spin.conj q) (whirl q z) = z := by
    simp only [whirl, ← Spin.actT_mul, ← Spin.act_mul, Spin.conj_mul_of_mem hq,
      Spin.actT_one, Spin.act_one, Prod.mk.eta]
  rw [k] at e
  rw [e]
  exact (act_through hc).mpr hw

omit hz

/-! ## Brightness propagation and decay -/

/-- Propagator of brightness along ray. -/
def amp (z w : RayPt) : ℝ :=
  (len w.1 / len z.1)^2 * (len w.2 / len z.2)^4

theorem amp_pos {z w} (hz : Live z) (hw : Live w) : 0 < amp z w :=
  mul_pos (pow_pos (div_pos hw.lenX hz.lenX) _)
    (pow_pos (div_pos hw.lenP hz.lenP) _)

include hz

theorem b_flow (t) :
    s.b (s.flow t z).1 (s.flow t z).2 = (len (s.flow t z).1 / len z.1)^2 * s.b z.1 z.2 :=
  s.wild.gas_flow s.b_gas s.tr_zero hz t

theorem propagate (t) :
    s.brightness (s.flow t z) = amp z (s.flow t z) * s.brightness z := by
  simp only [brightness, lit, uncurry, smul_eq_mul, amp]
  rw [s.b_flow hz]
  field_simp [hz.lenX.ne', hz.lenP.ne']

theorem occupied (t) :
    s.brightness (s.flow t z) ≠ 0 ↔ s.brightness z ≠ 0 := by
  rw [s.propagate hz, mul_ne_zero_iff_left (amp_pos hz (s.flow_live hz t)).ne']

omit hz

theorem decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, Live z → ∀ t : ℝ, 0 ≤ t * time z →
    amp z (s.flow t z) * exp |t| ≤ K := by
  obtain ⟨_, r⟩ := s.room
  obtain ⟨K, h⟩ := r.decay ((by decide : 20 ≤ 10000).trans s.big)
  refine ⟨max K 0, le_max_right .., fun z hz t ht => le_trans ?_ (le_max_left ..)⟩
  rw [← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
  exact h z hz t ht

theorem long_decay {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ z, Live z → ∀ t : ℝ, T ≤ |t| → 0 ≤ t * time z →
      |s.brightness (s.flow t z)| < ε := by
  obtain ⟨K, hK, h⟩ := s.decay
  obtain ⟨M, _, m⟩ := s.brightness_bound
  obtain ⟨T, hT, e⟩ : ∃ T, 0 < T ∧ K * M / ε < exp T :=
    ((eventually_gt_atTop (0 : ℝ)).and (tendsto_exp_atTop.eventually
      (eventually_gt_atTop (K*M/ε)))).exists
  refine ⟨T, hT, fun z hz t ht hp => ?_⟩
  have l := (div_lt_iff₀ he).mp (e.trans_le (exp_le_exp.mpr ht))
  apply lt_of_mul_lt_mul_left _ (exp_pos |t|).le
  rw [s.propagate hz, abs_mul, abs_of_pos (amp_pos hz (s.flow_live hz t)),
    ← mul_assoc, mul_comm _ (amp _ _)]
  exact (mul_le_mul (h z hz t hp) (m z) (abs_nonneg _) hK).trans_lt l

theorem launch_hit (ho : s.brightness z ≠ 0) :
    ∃ t, time (s.flow t z) = 0 := by
  obtain ⟨T, hT, h⟩ := s.long_decay (abs_pos.mpr ho)
  have hz := s.live ho
  have lo : time (s.flow (-T) z) ≤ 0 := by
    by_contra! k
    have e := h _ (s.flow_live hz (-T)) T (le_abs_self _) (mul_nonneg hT.le k.le)
    rw [s.redo hz] at e
    exact lt_irrefl _ e
  have hi : 0 ≤ time (s.flow T z) := by
    by_contra! k
    have e := h _ (s.flow_live hz T) (-T) (by rw [abs_neg]; exact le_abs_self _)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le) k.le)
    rw [s.undo hz] at e
    exact lt_irrefl _ e
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ((neg_nonpos.mpr hT.le).trans hT.le)
    (time_cont.comp (s.flow_cont hz)).continuousOn ⟨lo, hi⟩
  exact ⟨t, ht⟩

theorem b_nonneg (x p) : 0 ≤ s.b x p := by
  by_cases ho : s.b x p = 0
  · exact ho.ge
  replace ho := s.brightness_ne (z := (x, p)) |>.mpr ho
  have hz := s.live ho
  obtain ⟨t, ht⟩ := s.launch_hit ho
  have g (z : RayPt) (k : time z = 0) : 0 ≤ s.b z.1 z.2 := by
    unfold time at k
    rw [← X.cons_tail z.1, k, s.launch]
    exact sq_nonneg _
  have m := g _ ht
  rw [s.b_flow hz] at m
  exact nonneg_of_mul_nonneg_right m (pow_pos (div_pos (s.flow_live hz t).lenX hz.lenX) _)

theorem brightness_nonneg (z) : 0 ≤ s.brightness z :=
  mul_nonneg (pow_nonneg (len_nonneg _) _) (s.b_nonneg ..)

/-- Long segments have at least one nearly dark end. -/
theorem endpoint_small {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ z, Live z → ∀ t : ℝ, T ≤ |t| →
      s.brightness z < ε ∨ s.brightness (s.flow t z) < ε := by
  obtain ⟨T, hT, h⟩ := s.long_decay he
  refine ⟨2*T, by positivity, fun z hz t ht => ?_⟩
  have hu : T ≤ |t/2| := by rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]; price
  have k := h _ (s.flow_live hz (t/2))
  rcases le_total 0 (t/2 * time (s.flow (t/2) z)) with l | l
  · right
    have e := k _ hu l
    rw [← s.flow_add hz, add_halves] at e
    exact lt_of_abs_lt e
  · left
    have e := k (-(t/2)) (by rwa [abs_neg]) (by rw [neg_mul]; exact neg_nonneg.mpr l)
    rw [s.undo hz] at e
    exact lt_of_abs_lt e

/-! ## Level motion -/

def level (z : RayPt) := s.p.yCoord z.1

def vel (z : RayPt) := s.p.dy s.g z

theorem level_squeeze (r a) (z) : s.level (squeeze r a z) = s.level z := by
  simp only [level, squeeze, Radial.Polar.yCoord, X.tail_smul, len_smul, abs_of_pos (exp_pos _),
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (exp_pos _).ne']

theorem level_whirl {q : X 4} (hq : len q = 1) (z) :
    s.level (whirl q z) = s.level z := by
  simp only [level, whirl, Radial.Polar.yCoord, Spin.actT_head, Spin.actT_tail,
    Spin.len_act_of_mem hq]

theorem h_slope : s.p.slope s.p.h = 0 := by
  rw [Radial.Polar.slope, s.shape.T_zero, zero_div]

theorem time_neg (hx : z.1.tail ≠ 0) : time z < 0 ↔ s.level z < s.p.h := by
  rw [level, ← s.earlier_iff hx, earlier, mem_ofPred, s.h_slope, zero_mul, time]

include hz

theorem field_reg : CAt (s.k 29) s.field z := by
  have k := gust_reg _ (show Temporal (air s.g z.1).1 from s.temporal_all _ hz.1) hz.2
  have r : CAt (s.k 29) (fun z : RayPt => gust (air s.g z.1) z.2) z :=
    (k.lower le_top).comp (f := fun z : RayPt => (air s.g z.1, z.2)) z
      (((s.air_reg hz.1).comp z contDiffAt_fst).prodMk contDiffAt_snd)
  refine (((contDiffAt_len hz.1).comp z contDiffAt_fst).smul r).congr_of_eventuallyEq ?_
  filter_upwards [hz.ev] with z hz
  exact congrArg (len z.1 • ·) (wind_eq (s.temp1 hz.1) hz.2)

theorem vel_reg (hx : z.1.tail ≠ 0) : CAt (s.k 29) s.vel z := by
  have k : CAt (s.k 29) (fderiv ℝ s.p.yCoord) z.1 :=
    (s.yReg hx).fderiv_right le_rfl
  exact (k.comp z contDiffAt_fst).clm_apply (s.field_reg hz).fst

theorem level_der (t) (hx : (s.flow t z).1.tail ≠ 0) :
    HasDerivAt (fun u => s.level (s.flow u z)) (s.vel (s.flow t z)) t :=
  ((s.yReg hx).lower (s.low 1 30)).diff1.hasFDerivAt.comp_hasDerivAt _ (s.flow_der hz t).fst

theorem level_der0 (hx : z.1.tail ≠ 0) :
    HasDerivAt (fun u => s.level (s.flow u z)) (s.vel z) 0 := by
  have k := s.level_der hz 0 (by rwa [s.flow_zero hz])
  rwa [s.flow_zero hz] at k

theorem vel_der (t) (hx : (s.flow t z).1.tail ≠ 0) :
    HasDerivAt (fun u => s.vel (s.flow u z))
      (fderiv ℝ s.vel (s.flow t z) (s.field (s.flow t z))) t :=
  ((s.vel_reg (s.flow_live hz _) hx).lower (s.low 1 29)).diff1.hasFDerivAt.comp_hasDerivAt _
    (s.flow_der hz t)

theorem vel_squeeze (hx : z.1.tail ≠ 0) {a : ℝ} (ha : 0 < a) (r) :
    s.vel (squeeze r a z) = s.vel z := by
  apply unique_left (s.level_der0 (hz.scale ha r) ((tail_smul_iff (exp_pos _)).mpr hx))
    (s.level_der0 hz hx)
  intro t _
  rw [s.flow_squeeze hz ha, s.level_squeeze]

theorem vel_whirl (hx : z.1.tail ≠ 0) (hp : z.1 ∈ through)
    {q : X 4} (hq : len q = 1) :
    s.vel (whirl q z) = s.vel z := by
  apply unique_left (s.level_der0 (hz.whirl hq) ((tail_act_iff hq).mpr hx)) (s.level_der0 hz hx)
  intro t ht
  rw [s.flow_whirl hz hq hp (s.barrier_closed hz hp ht), s.level_whirl hq]

omit hz

theorem occupied_tail (hp : z.1 ∈ through) (ho : s.brightness z ≠ 0) :
    z.1.tail ≠ 0 := by
  intro hc
  have ht := lt_of_le_of_ne ((through_center hc).mp hp) (center_ne (s.live ho).1 hc)
  exact s.brightness_ne.mp ho (congrFun (s.motion.center ht hc).self_of_nhds z.2)

theorem exterior_pos (hp : z.1 ∈ through) (ho : s.brightness z ≠ 0)
    (hc : s.p.c ≤ s.level z) : 0 < s.vel z := by
  have hx := s.occupied_tail hp ho
  rw [s.through_eq, s.past_iff hx] at hp
  rcases s.motion.exterior z hx (s.live ho).2 ⟨hc, hp⟩ with h | h
  · exact h
  · exact absurd h.2.2 (s.brightness_ne.mp ho)

theorem occupied_turn (hp : z.1 ∈ through) (ho : s.brightness z ≠ 0)
    (hv : s.vel z = 0) : 0 < fderiv ℝ s.vel z (s.field z) := by
  have hx := s.occupied_tail hp ho
  have hc : s.level z < s.p.c :=
    lt_of_not_ge fun h => (s.exterior_pos hp ho h).ne' hv
  exact s.motion.turn _ hx (s.live ho).2 hc hv

end Ctx

/-- If a critical point means turning up, and the initial slope is nonnegative,
then the path is monotone. -/
theorem turns_mono {f g h : ℝ → ℝ} {a b}
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc a b, HasDerivAt g (h x) x)
    (turn : ∀ x ∈ Icc a b, g x = 0 → 0 < h x)
    (ha : 0 ≤ g a) :
    MonotoneOn f (Icc a b) := by
  have c : ContinuousOn g (Icc a b) := fun x hx =>
    (dg x hx).continuousAt.continuousWithinAt
  have pos : ∀ ⦃x⦄, x ∈ Icc a b → 0 ≤ g x :=
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0) (f' := fun _ => 0)
      continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) ha c
      (fun x hx => (dg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x hx e => turn x (Ico_subset_Icc_self hx) e.symm)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => pos (interior_subset hx))

def Sign (σ : ℝ) := σ = 1 ∨ σ = -1

theorem plus : Sign 1 := .inl rfl
theorem minus : Sign (-1) := .inr rfl

namespace Sign
variable {σ} (h : Sign σ)
include h

theorem abs : |σ| = 1 := by rcases h with rfl | rfl <;> simp

theorem ne : σ ≠ 0 := abs_pos.mp (by rw [h.abs]; exact zero_lt_one)

theorem duration {u} (hu : 0 ≤ u) : |σ*u| = u := by rw [abs_mul, h.abs, one_mul, abs_of_nonneg hu]

theorem segment {t u} (ht : t ∈ Icc 0 u) : σ*t ∈ uIcc 0 (σ*u) := by
  rcases h with rfl | rfl
  · simpa using mem_uIcc_of_le ht.1 ht.2
  · simpa using mem_uIcc.mpr (Or.inr (show -t ∈ Icc (-u) 0 from
      ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩))
end Sign

theorem cv_sign {σ : ℋ ℝ} (h : Ev (Sign σ)) : ∃ σ₀, Sign σ₀ ∧ Cv σ σ₀ :=
  exists_cv_mem (s := {x | Sign x})
    (show IsCompact ({1} ∪ {-1} : Set ℝ) from isCompact_singleton.union isCompact_singleton) h

namespace Ctx
variable (s : Ctx)

/-- A segment carrying a split source towards the destination.
Width zero denotes the ideal sharp orientation. -/
structure Transit (a y δ σ : ℝ) (z : RayPt) (u : ℝ) : Prop where
  occupied : s.brightness z ≠ 0
  start : z.1 ∈ through
  stop : (s.flow (σ*u) z).1 ∈ through
  low : z.1 ∉ s.earlier a
  high : (s.flow (σ*u) z).1 ∈ s.past y
  duration : 0 ≤ u
  sign : Sign σ
  directed : -δ ≤ σ*s.vel z

variable {z : RayPt}

theorem signed_der (hz : Live z) (σ t : ℝ)
    (hx : (s.flow (σ*t) z).1.tail ≠ 0) :
    HasDerivAt (fun u => s.level (s.flow (σ*u) z)) (σ * s.vel (s.flow (σ*t) z)) t := by
  simpa [mul_comm] using! (s.level_der hz (σ*t) hx).comp t ((hasDerivAt_id' t).const_mul σ)

def bend (z : RayPt) := fderiv ℝ s.vel z (s.field z)

theorem signed_bend (hz : Live z) {σ} (hs : Sign σ) (t : ℝ)
    (hx : (s.flow (σ*t) z).1.tail ≠ 0) :
    HasDerivAt (fun u => σ * s.vel (s.flow (σ*u) z)) (s.bend (s.flow (σ*t) z)) t := by
  have d := ((s.vel_der hz _ hx).comp t ((hasDerivAt_id' t).const_mul σ)).const_mul σ
  rcases hs with rfl | rfl <;> simpa [bend, Function.comp_def] using d

namespace Transit
variable {s} {a y δ σ u : ℝ}

section
variable (h : s.Transit a y δ σ z u)
include h

theorem live : Live z := s.live h.occupied

theorem tail : z.1.tail ≠ 0 := s.occupied_tail h.start h.occupied

theorem mono {l} (hl : l ≤ a) : s.Transit l y δ σ z u :=
  {h with low := fun k => h.low (s.earlier_mono hl k)}

theorem on_path {t} (ht : t ∈ Icc 0 u) : (s.flow (σ*t) z).1 ∈ through :=
  s.through_path h.live h.start h.stop (h.sign.segment ht)

theorem lit_path (t) : s.brightness (s.flow (σ*t) z) ≠ 0 :=
  (s.occupied h.live _).mpr h.occupied

theorem path_tail {t} (ht : t ∈ Icc 0 u) :
    (s.flow (σ*t) z).1.tail ≠ 0 :=
  s.occupied_tail (h.on_path ht) (h.lit_path t)
end

variable (h : s.Transit a y 0 σ z u)
include h

theorem incr : MonotoneOn (fun t => s.level (s.flow (σ*t) z)) (Icc 0 u) := by
  apply turns_mono (fun t ht => s.signed_der h.live σ t (h.path_tail ht))
    (fun t ht => s.signed_bend h.live h.sign t (h.path_tail ht))
  · intro t ht e
    exact s.occupied_turn (h.on_path ht) (h.lit_path t)
      ((mul_eq_zero.mp e).resolve_left h.sign.ne)
  · simpa [s.flow_zero h.live] using h.directed

theorem path_band {t} (ht : t ∈ Icc 0 u) : (s.flow (σ*t) z).1 ∈ s.band a y := by
  have r := right_mem_Icc.mpr h.duration
  have lo := h.incr (left_mem_Icc.mpr h.duration) ht ht.1
  have hi := h.incr ht r ht.2
  simp only [mul_zero, s.flow_zero h.live] at lo
  have mn := h.low
  rw [s.earlier_iff h.tail, not_lt] at mn
  exact (s.band_iff (h.path_tail ht)).mpr
    ⟨mn.trans lo, hi.trans ((s.past_iff (h.path_tail r)).mp h.high)⟩

theorem start_band : z.1 ∈ s.band a y := by
  simpa [s.flow_zero h.live] using h.path_band (left_mem_Icc.mpr h.duration)

theorem exclude {l} (hl : l < a) : (s.flow (σ*u) z).1 ∉ s.past l := by
  have r := right_mem_Icc.mpr h.duration
  rw [s.past_iff (h.path_tail r), not_le]
  exact hl.trans_le ((s.band_iff (h.path_tail r)).mp (h.path_band r)).1

end Transit

/-! ## Rigidity of a limiting segment -/

theorem rigid (hz : Live z) {σ} (hs : Sign σ) {a} (ha : 0 < a)
    {y} (hy : y ≤ s.p.d)
    (flat : ∀ t ∈ Icc 0 a, (s.flow (σ*t) z).1.tail ≠ 0 ∧ s.level (s.flow (σ*t) z) = y) :
    s.vel z = 0 ∧ (y = s.p.c ∨ y = s.p.d) ∧ s.brightness z = 0 := by
  have h0 := left_mem_Icc.mpr ha.le
  have v (t) (ht : t ∈ Icc 0 a) : σ * s.vel (s.flow (σ*t) z) = 0 :=
    (uniqueDiffOn_Icc ha t ht).eq_deriv _
      (s.signed_der hz _ _ (flat t ht).1).hasDerivWithinAt
      ((hasDerivWithinAt_const t _ y).congr (fun t ht => (flat t ht).2) (flat t ht).2)
  have b : s.bend (s.flow (σ*0) z) = 0 :=
    (uniqueDiffOn_Icc ha 0 h0).eq_deriv _
      (s.signed_bend hz hs _ (flat _ h0).1).hasDerivWithinAt
      ((hasDerivWithinAt_const 0 _ 0).congr v (v 0 h0))
  have k := flat 0 h0
  have hv := (mul_eq_zero.mp (v 0 h0)).resolve_left hs.ne
  rw [mul_zero, s.flow_zero hz] at b k hv
  refine ⟨hv, ?_⟩
  rw [← k.2] at hy ⊢
  have ge : s.p.c ≤ s.level z := by
    by_contra! l
    exact (s.motion.turn z k.1 hz.2 l hv).ne' b
  rcases s.motion.exterior z k.1 hz.2 ⟨ge, hy⟩ with p | ⟨_, j, e⟩
  · exact False.elim (p.ne' hv)
  · exact ⟨j, s.brightness_zero.mpr e⟩

/-- Positive-length transit in a shrinking band: outgoing and fading. -/
theorem transit_long {l : ℋ ℝ} {y} (short : Short l y) (hy : y ≤ s.p.d)
    {σ u : ℋ ℝ} {z : ℋ RayPt} (hz : Ev (z ∈ unitSet 4))
    (h : Ev (s.Transit l y 0 σ z u))
    {a : ℝ} (ha : 0 < a) (hu : Ev (a ≤ u)) :
    Tiny (s.brightness z) ∧ Ev (0 ≤ (σ*u) * time z) := by
  obtain ⟨z₀, k, cz⟩ := exists_cv_mem (unit_compact _) hz
  have k0 := unit_live k
  obtain ⟨σ₀, hs, cs⟩ := cv_sign (h.mono fun r => r.sign)
  -- Initial segments are squeezed to level y, by monotonicity.
  have flat (t) (ht : t ∈ Icc 0 a) := s.band_limit short
    (s.flow_live k0 (σ₀*t)).1
    ((s.cv_flow k0 (cs.mul (cv_const (a := t))) cz).post continuousAt_fst)
    ((h.and hu).mono fun p => p.1.path_band ⟨ht.1, ht.2.trans p.2⟩)
  obtain ⟨v, e, b⟩ := s.rigid k0 hs ha hy (fun t ht => ⟨(flat t ht).1, (flat t ht).2.2⟩)
  refine ⟨?_, ?_⟩
  · have c := cz.post (s.brightness_reg k0).continuousAt
    rwa [b] at c
  -- Velocity has the same sign as time (nonzero);
  -- hence orientation is outgoing.
  obtain ⟨hx, n, _⟩ := s.band_limit short k0.1 (cz.post continuousAt_fst)
    (h.mono fun r => r.start_band)
  have cv := cz.post (s.vel_reg k0 hx).continuousAt
  rw [v] at cv
  have cy : Cv (s.level z) y := short.limit n
  rcases e with rfl | rfl
  · obtain ⟨ε, he, gap⟩ := s.motion.gap
    -- Near c rule out velocity ≥0 using the gap.
    have lo : Ev (s.p.c - ε ≤ s.level z) := cy.ev (le_mem_nhds (sub_lt_self _ he))
    have sm : Ev (s.vel z < ε) := cv.ev (gt_mem_nhds he)
    evt [lo, sm, h, n]
    have ht := (s.time_neg h.tail).mpr (n.2.trans_lt s.shape.c_lt)
    have neg : s.vel z < 0 := by
      by_contra! j
      exact sm.not_ge (gap z h.tail h.live.2 ⟨lo, n.2⟩ (s.brightness_ne.mp h.occupied) j)
    price only [neg, ht, h.duration, h.directed]
  · have hi : Ev (s.p.h < s.level z) := cy.ev (lt_mem_nhds s.shape.lt_d)
    evt [hi, h]
    have pos := s.exterior_pos h.start h.occupied (s.shape.c_lt.trans hi).le
    have ht : 0 ≤ time z := le_of_not_gt fun l => hi.not_gt ((s.time_neg h.tail).mp l)
    price only [pos, ht, h.duration, h.directed]

end Ctx

/-! ## Work per unit clock -/

/-- A compactifying clock for transit duration: also stretching the
very short durations, where the source may only be bounded rather than small. -/
def tick (u : ℝ) := √(1 - exp (-u))

/-- Conversion factor (duration rate w.r.t. the new clock). -/
def pace (u : ℝ) := 2 * tick u * exp u

theorem tick_zero : tick 0 = 0 := by simp [tick]
theorem tick_le (u) : tick u ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (exp_pos _).le)
theorem tick_cont : Continuous tick := by unfold tick; fun_prop

theorem pace_nonneg (u) : 0 ≤ pace u := by unfold pace tick; positivity
theorem pace_cont : Continuous pace :=
  (continuous_const.mul tick_cont).mul continuous_exp

theorem tick_der {u} (hu : 0 < u) :
    HasDerivAt tick (pace u)⁻¹ u ∧ 0 < pace u := by
  have p := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have t : 0 < tick u := Real.sqrt_pos.mpr p
  constructor
  · unfold tick pace
    simpa [tick, exp_neg, div_eq_mul_inv] using
      (((hasDerivAt_id' u).neg.exp.const_sub 1).sqrt p.ne')
  · unfold pace; positivity

/-- A single sample controls a finite-duration integral, by Cauchy mean value. -/
theorem pace_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T} (hT : 0 < T) {f : ℝ → E} (hf : Continuous f) :
    ∃ u ∈ Ioo 0 T, ‖∫ x in 0..T, f x‖ ≤ pace u * ‖f u‖ := by
  have d := prim_has 0 hf.norm
  obtain ⟨u, hu, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hT
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
    _ _ tick_cont.continuousOn (fun _ hu => (tick_der hu.1).1)
  simp only [tick_zero, prim, intervalIntegral.integral_same, sub_zero, ← div_eq_mul_inv] at h
  refine ⟨u, hu, (intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_⟩
  apply (div_le_iff₀' (tick_der hu.1).2).mp
  rw [← h]
  exact mul_le_of_le_one_left (norm_nonneg _) (tick_le T)

namespace Ctx
variable (s : Ctx) {c : Color} {z : RayPt}

def gain (σ : ℝ) (z : RayPt) (u : ℝ) :=
  pace u * amp z (s.flow (σ*u) z)

/-- For a split source at z traveling duration u towards its
destination, cost per unit of the new clock. Budget the phase
factor so we can squeeze later. -/
def work (g : c.Spectrum 4) (σ : ℝ) (z : RayPt) (u : ℝ) :=
  s.gain σ z u * ‖lit 4 g z‖ * c.phaseCost

theorem closed_through : IsClosed through :=
  isClosed_le (continuous_apply _) (continuous_const.mul continuous_len)

/-! ### Continuity & compactness -/

section
variable {σ u : ℋ ℝ} {σ₀ u₀} (cs : Cv σ σ₀) (cu : Cv u u₀)
  {w : ℋ RayPt} (hz : Live z) (cw : Cv w z)
include cs cu hz cw

theorem gain_cv : Cv (s.gain σ w u) (s.gain σ₀ z u₀) := by
  have cf := s.cv_flow hz (cs.mul cu) cw
  have ca : Cv (amp w (s.flow (σ*u) w)) (amp z (s.flow (σ₀*u₀) z)) :=
    (((cf.post (continuous_len.comp continuous_fst).continuousAt).div
      (cw.post (continuous_len.comp continuous_fst).continuousAt) hz.lenX.ne').pow 2).mul
    (((cf.post (continuous_len.comp continuous_snd).continuousAt).div
      (cw.post (continuous_len.comp continuous_snd).continuousAt) hz.lenP.ne').pow 4)
  exact (cu.post pace_cont.continuousAt).mul ca

theorem work_cv {g : c.Spectrum 4} {k} (r : c.IsGas k 4 g) :
    Cv (s.work g σ w u) (s.work g σ₀ z u₀) := by
  have k := cw.post (hz.lit (w := 4) (r.reg hz)).continuousAt
  exact ((s.gain_cv cs cu hz cw).mul k.norm).mul cv_const

omit hz

theorem transit_limit {a y : ℝ} {δ : ℋ ℝ} (cd : Tiny δ)
    (ho : s.brightness z ≠ 0) (hs : Sign σ₀)
    (tr : Ev (s.Transit a y δ σ w u)) :
    s.Transit a y 0 σ₀ z u₀ := by
  have hz := s.live ho
  have cx := cw.post continuousAt_fst
  have cf := (s.cv_flow hz (cs.mul cu) cw).post continuousAt_fst
  have st := cx.mem_closed closed_through (tr.mono fun p => p.start)
  refine ⟨ho, st, cf.mem_closed closed_through (tr.mono fun p => p.stop),
    cx.mem_closed (s.open_earlier a).isClosed_compl (tr.mono fun p => p.low),
    cf.mem_closed (s.closed_past y) (tr.mono fun p => p.high),
    cu.mem_closed isClosed_Ici (tr.mono fun p => p.duration), hs, ?_⟩
  have v := cw.post (s.vel_reg hz (s.occupied_tail st ho)).continuousAt
  exact le_of_tendsto_of_tendsto cd.cv.neg (cs.mul v) (tr.mono fun p => p.directed)

end

/-! ### Work envelope -/

theorem gain_zero (σ z) : s.gain σ z 0 = 0 := by simp [gain, pace, tick_zero]

theorem gain_nonneg (hz : Live z) (σ u) : 0 ≤ s.gain σ z u :=
  mul_nonneg (pace_nonneg _) (amp_pos hz (s.flow_live hz _)).le

/-- For durations bounded below, rigidity forces the source to be tiny
and the weighted amplification to be bounded. For infinitesimal durations
the source is bounded, and the weight itself is tiny. -/
theorem work_tiny {l : ℋ ℝ} {y} (short : Short l y) (hy : y ≤ s.p.d)
    {h : ℋ c.Field} (p : s.Pulse l y h)
    {σ u : ℋ ℝ} {w : ℋ RayPt} (hw : Ev (w ∈ unitSet 4))
    (tr : Ev (s.Transit l y 0 σ w u)) :
    Tiny (s.work (s.adv h) σ w u) := by
  unfold work
  refine Tiny.mul ?_ (.const _)
  have src := p.est w hw (tr.mono fun k => k.start_band)
  by_cases long : ∃ a > (0 : ℝ), Ev (a ≤ u)
  · obtain ⟨a, ha, hu⟩ := long
    obtain ⟨dark, out⟩ := s.transit_long short hy hw tr ha hu
    refine Bound.mul_tiny ?_ (src.2 dark).norm
    obtain ⟨K, _, k⟩ := s.decay
    apply (Bound.const (2*K)).of_le
    evt [tr, out]
    rw [Real.norm_of_nonneg (s.gain_nonneg tr.live ..)]
    have e := k w tr.live _ out
    rw [tr.sign.duration tr.duration] at e
    unfold gain pace
    price only [e, tick_le u, amp_pos tr.live (s.flow_live tr.live (σ*u))]
  · refine Tiny.mul ?_ src.1.norm
    have cu : Cv u 0 := tendsto_order.2
      ⟨fun _ ha => tr.mono (fun k => ha.trans_le k.duration),
        fun a ha => (Ev.not_iff.mpr (fun e => long ⟨a, ha, e⟩)).mono not_le.mp⟩
    obtain ⟨_, k, cw⟩ := exists_cv_mem (unit_compact _) hw
    obtain ⟨_, _, cs⟩ := cv_sign (tr.mono fun j => j.sign)
    simpa only [s.gain_zero] using! s.gain_cv cs cu (unit_live k) cw

/-- A strict work budget on ideal transits (any duration). -/
def Ideal (l y : ℝ) (g : c.Spectrum 4) (τ : ℝ) :=
  ∀ (σ : ℝ) (w : RayPt) (u : ℝ), w ∈ unitSet 4 → s.Transit l y 0 σ w u →
    s.work g σ w u < τ

theorem ideal {l : ℋ ℝ} {y} (short : Short l y) (hy : y ≤ s.p.d)
    {h : ℋ c.Field} (p : s.Pulse l y h) :
    ∃ τ : ℋ ℝ, Tiny τ ∧ Ev (0 ≤ τ ∧ s.Ideal l y (s.adv h) τ) := by
  apply Spillover.tiny (fun τ => 0 ≤ τ ∧ s.Ideal l y (s.adv h) τ)
  intro τ ht
  apply Ev.and (Ev.all ht.le)
  unfold Ideal
  rw [Ev.forall_iff]; intro σ
  rw [Ev.forall_iff]; intro w
  rw [Ev.forall_iff]; intro u
  rw [Ev.imp_iff]; intro hw
  rw [Ev.imp_iff]; intro tr
  exact (s.work_tiny short hy p hw tr).cv.ev (gt_mem_nhds ht)

/-- Budget and exclusion at some split width δ, for transit up to T
from sources (still normalized) above the brightness threshold. -/
def Width (l a y : ℝ) (g : c.Spectrum 4) (τ θ T δ : ℝ) :=
  ∀ (σ : ℝ) (z : RayPt) (u : ℝ),
    z ∈ unitSet 4 → s.Transit a y δ σ z u → u ≤ T → θ ≤ s.brightness z →
      (s.flow (σ*u) z).1 ∉ s.past l ∧ s.work g σ z u < τ

/-- Both budget and exclusion persist by compactness. This step is
for a **fixed** source and threshold: the width may need to be very small. -/
theorem persist {g : c.Spectrum 4} {k} (r : c.IsGas k 4 g)
    {l a y τ} (i : s.Ideal l y g τ) (hl : l < a) {θ} (ht : 0 < θ) (T) :
    ∃ δ : ℝ, 0 < δ ∧ s.Width l a y g τ θ T δ := by
  unfold Width
  apply Ev.const_iff.mp
  refine Ev.exists_iff.mpr ⟨smallSeq, Ev.and (Ev.all smallSeq_pos) ?_⟩
  rw [Ev.forall_iff]; intro σ
  rw [Ev.forall_iff]; intro z
  rw [Ev.forall_iff]; intro u
  rw [Ev.imp_iff]; intro hz
  rw [Ev.imp_iff]; intro tr
  rw [Ev.imp_iff]; intro hu
  rw [Ev.imp_iff]; intro ho
  obtain ⟨z₀, k, cz⟩ := exists_cv_mem (unit_compact _) hz
  obtain ⟨σ₀, hs, cs⟩ := cv_sign (tr.mono fun p => p.sign)
  obtain ⟨u₀, _, cu⟩ := exists_cv_mem (s := Icc 0 T) isCompact_Icc
    ((tr.and hu).mono fun p => ⟨p.1.duration, p.2⟩)
  have live := unit_live k
  have occ := (cz.post (s.brightness_reg live).continuousAt).mem_closed isClosed_Ici ho
  have j := s.transit_limit cs cu cz smallSeq_tiny (ht.trans_le occ).ne' hs tr
  have cf := (s.cv_flow live (cs.mul cu) cz).post continuousAt_fst
  have w := s.work_cv cs cu live cz r
  have q := i σ₀ z₀ u₀ k (j.mono hl.le)
  exact (cf.ev ((s.closed_past l).isOpen_compl.mem_nhds (j.exclude hl))).and
    (w.ev (gt_mem_nhds q))

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
