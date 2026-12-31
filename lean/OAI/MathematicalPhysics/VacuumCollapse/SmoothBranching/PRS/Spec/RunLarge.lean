module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Unison
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Mixed
import Mathlib.Tactic.ScopedNS

/-!
# Radial solver and steering estimates

Here we conclude the through-horizon solution results of the paired
scattering argument (PRS I.C). Besides the large-rate radial solver,
this file proves the bounds used for steering via trial drums.

Outline:
* Use the regular adjoint to listen to the singular system.
* Propagate one bound at one end of a segment into a bound at its
  other end. The collar allows mixed data. Compare against a trial,
  even if the peak size is huge.
* Forward assembly: transmit the primary solution into an outgoing
  solution by solving with some free data on a collar edge set to zero.
* Backward: approach from the bridge, or solve for a particular primary
  solution. (`Port.upgrade` tells how to glue after correction.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter
open Run Solver
open scoped Topology FastInstances FastInstances.Normed Tempo Run.Presto Run.Allegro

namespace Run.Ride

section

/-!
## Response drums for large-rate radial system

The adjoint at the regular singular point gives a regular response
kernel (all angular cutoffs). A pitch sensor cancels direct coupling
from the singular variables. At zero temporal frequency, its first
jet against a `yy` forcing contains the key `1 - κ` scalar signal.
-/

open Drum (pitch strike)

variable {m : ℕ} (r : Ride)

structure Playing (δ : ℝ) (d : Drum m) : Prop where
  good : r.lam = 0 → d.Good r.g.q r.c δ r.n
  compare {a D : ℝ} {F : Force m} {u : Reg m} {w : ℝ → Ship m} :
    uIcc r.c a ⊆ Icc (r.c-δ) (r.c+δ) →
    (∀ y ∈ uIcc r.c a, Dry F y) →
    d.Trial r.c a F.state u D → r.Path F w (uIcc r.c a) →
    (‖w a‖ ≤ D ∨ (‖(w r.c).1-u‖ ≤ D ∧ ‖(w a).2‖ ≤ D)) →
    ‖(w r.c).1-u‖ ≤ 4*D ∧ ‖w a‖ ≤ 4*D

def sensor : Reg m →L[ℂ] Data m := via pitch strike

lemma sensor_apply (z : Reg m) : sensor z = (z.2.1.2.1, z.1.1.2) := rfl

lemma sensor_A (w : Data m) (v : Sing m) :
    sensor (r.A r.c ((0, w, 0), v)) =
      ((evolveW r.lam (r.par r.c) ((0, w, v.1), 0)).2.1, w.2) := by
  change ((evolveW r.lam (r.par r.c) ((0, w, v.1), r.press r.c _)).2.1, w.2) = _
  have z : r.press r.c ((0, w, 0), v) = 0 := (r.press_c _).trans (map_zero _)
  rw [z]

lemma par_q : (r.par r.c).q = 0 := by simp [par, r.hp.q_c]

lemma pitch_rate (h : r.lam = 0) (a : Scalar m) (v : Sing m) :
    sensor (r.A r.c ((0, (a, 0), 0), v)) =
      ((2 + 4*(r.par r.c).k) • a, 0) := by
  rw [sensor_A, h, evolveW_apply]
  have q := r.par_q
  generalize r.par r.c = p at *
  simp [Formula.symbInv, Formula.actualReg, Formula.reg, Formula.B, q]
  module

lemma water_val (T : Source m) :
    r.water r.c T = (0, ((-(2⁻¹) : ℂ) • T.1.1, -T.1.2.1, (-2 : ℂ) • T.1.2.2), 0) := by
  change (0, evolveW r.lam (r.par r.c) (0, T), 0) = _
  rw [evolveW_source, par_q, zero_smul, zero_sub]

def sprayJet (T : Source m) : Reg m :=
  (0, (0, (-(r.par r.c).k) • T.1.1, 0), 0)

lemma water_der (T : Source m) :
    HasDerivAt (fun y => r.water y T) (r.sprayJet T) r.c := by
  have d : HasDerivAt (fun y => (r.par y).q) (-(r.par r.c).k) r.c := by
    rw [params_k, ← Complex.ofReal_neg]
    exact r.center.dq.ofReal_comp
  let s : Reg m := (0, (0, T.1.1, 0), 0)
  have e : (fun y => r.water y T) =
      fun y => (r.par y).q • s + r.water r.c T := by
    funext y
    change (0, evolveW r.lam (r.par y) (0, T), 0) = _
    rw [evolveW_source, water_val]
    simp [s, sub_eq_add_neg]
  rw [e]
  refine ((d.smul_const s).add_const (r.water r.c T)).congr_deriv ?_
  simp [sprayJet, s]

lemma spray_rate (h : r.lam = 0) (T : Source m) (hy : T.1.2.1 = 0) :
    ∃ a, sensor (r.sprayJet T - r.A r.c (r.water r.c T, 0)) = (a, 0, (2 : ℝ) • T.1.2.2) ∧
      (T.1.2.2 = 0 → a = (1 - deriv r.g.q r.c) • T.1.1) := by
  have z : sensor (r.sprayJet T) = ((-(r.par r.c).k) • T.1.1, 0) := rfl
  rw [map_sub, z, water_val, hy, neg_zero]
  refine ⟨_, Prod.ext rfl ?_, ?_⟩
  · rw [sensor_A]
    change 0 - (0, (-2 : ℂ) • _) = _
    simp [two_smul]
  · intro ht
    rw [ht, smul_zero, show ((0:Scalar m), (0:Vec m)) = 0 from rfl, pitch_rate r h,
      r.center.dq.deriv, ← Complex.coe_smul, params_k]
    push_cast
    module

local notation "Kernel" => ℝ → Ship m →L[ℂ] Reg m

def drum (W : Kernel) : Drum m := ⟨fun y => via (W y) (r.source y)⟩

lemma good {W : Kernel} {δ : ℝ} {I : Set ℝ} (h : (r.sys m).Echo r.n I W)
    (collar : ∀ y ∈ Icc (r.c-δ) (r.c+δ), y ∈ I ∧ r.site y) (z : r.lam = 0) :
    (r.drum W).Good r.g.q r.c δ r.n := by
  have kill (v) : sensor (r.A (m := m) r.c (0, v)) = 0 := by
    have a := r.pitch_rate z 0 v
    rw [smul_zero] at a
    exact a
  obtain ⟨center, jet⟩ := h.jet sensor kill
  constructor
  · intro y hy
    obtain ⟨i, s⟩ := collar y hy
    exact via_cd (h.cd _ i) ((r.cd_source s).of_le r.one_less)
  · intro T
    apply (center (r.source r.c T)).trans
    change sensor (r.water r.c T) = _
    rw [water_val]; rfl
  · intro T hy ht
    have e (y) : r.source y T = (r.water y T, 0) := by
      refine Prod.ext rfl ?_
      rw [source_eq, ht]
      change (_ • drive _ 0, _) = _
      rw [map_zero, smul_zero]
      rfl
    obtain ⟨a, ea, rate⟩ := r.spray_rate z T hy
    refine ⟨a, ?_, rate⟩
    change HasDerivAt (fun y => sensor (W y (r.source y T))) _ _
    simp only [e, ← ea]
    exact jet (r.water_der T)

theorem pickup (m : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ d : Drum m, r.Playing δ d := by
  obtain ⟨I, i, W, h⟩ := (r.ready m).echo (n := r.n)
    (by simpa [sys] using r.cd_A r.center)
    (by simpa [sys] using r.cd_B r.center)
  change I ∈ 𝓝 r.c at i
  obtain ⟨ε, pos, valid⟩ := Metric.eventually_nhds_iff.mp (inter_mem i r.center.eventually)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with δ small
  have collar : ∀ y ∈ Icc (r.c-δ) (r.c+δ), y ∈ I ∧ r.site y := by
    rw [← Real.closedBall_eq_Icc]
    exact fun _ hy => valid (lt_of_le_of_lt hy small)
  refine ⟨r.drum W, r.good h collar, ?_⟩
  intro a D F u w sub dry trial path init
  refine h.compare (fun _ hy => (collar _ (sub hy)).1)
    path.cont_rain path.cont path.sol ?_ init
  change ‖u + ∫ y in r.c..a, W y (r.rain F y)‖ ≤ D
  rw [intervalIntegral.integral_congr (g := fun y => W y (r.source y (F.state y)))
    (fun y hy => by rw [r.rain_dry (collar _ (sub hy)).2 (dry _ hy)])]
  exact trial.edge

end

variable {r : Ride} {m : ℕ} {b δ M : ℝ} {d : Drum m}
variable {F : Force m} {u : Reg m} {w : ℝ → Ship m} {a D : ℝ}

/-! ## Propagation costs

We allow the same generous factor `L` for each segment.
-/

private structure Price (r : Ride) (m : ℕ) (b δ G L : ℝ) : Prop where
  high : 1 ≤ G
  outer : ∀ y ∈ Icc (r.c+δ) b, ‖r.outer (m := m) y‖ ≤ G
  inlet : ∀ y ∈ Icc (r.c+δ) b, ‖r.inlet (m := m) y‖ ≤ G
  weight : ∀ y ∈ Icc (r.c+δ) b, ‖r.weight y‖ ≤ G
  one : 1 ≤ L
  short : 4 ≤ L
  long : G*((1+G)*Real.exp ((G+1)*(b-(r.c+δ)))) ≤ L

private theorem Port.outsite (h : r.Port m b δ M) {y} (hy : y ∈ Icc (r.c+δ) b) : r.deck y :=
  (h.sites y ⟨(h.lc.trans h.rc).le.trans hy.1, hy.2⟩).deck (h.rc.trans_le hy.1).ne'

private theorem price (h : r.Port m b δ M) : ∃ G L, Price r m b δ G L := by
  obtain ⟨G₂, H₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun y hy => (r.cd_outer (m := m) (h.outsite hy)).continuousAt.continuousWithinAt)
  obtain ⟨G₃, H₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun y hy => (r.cd_inlet (m := m) (h.outsite hy)).continuousAt.continuousWithinAt)
  obtain ⟨G₄, H₄⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun y hy => (r.cd_weight (h.outsite hy).toSite).continuousAt.continuousWithinAt)
  have exists_ge (x : ℝ) : ∃ y, x ≤ y := ⟨x, le_rfl⟩
  obtain ⟨G, g⟩ := exists_ge (max 1 (max G₂ (max G₃ G₄)))
  obtain ⟨L, l⟩ := exists_ge (max 4 (G*((1+G)*Real.exp ((G+1)*(b-(r.c+δ))))))
  simp only [max_le_iff] at g l
  exact ⟨G, L, g.1, fun y hy => (H₂ y hy).trans g.2.1, fun y hy => (H₃ y hy).trans g.2.2.1,
    fun y hy => (H₄ y hy).trans g.2.2.2, le_trans (by norm_num) l.1, l.1, l.2⟩

variable {G L : ℝ}

private theorem stalk (h : r.Port m b δ M) (p : Price r m b δ G L)
    (hd : r.Playing δ d) (hf : r.Input b δ F)
    (sub : uIcc r.c a ⊆ r.collar δ)
    (t : d.Trial r.c a F.state u D) (hw : r.Path F w (uIcc r.c a))
    (init : ‖w a‖ ≤ D ∨ (‖(w r.c).1-u‖ ≤ D ∧ ‖(w a).2‖ ≤ D)) :
    ‖(w r.c).1 - u‖ ≤ L*D ∧ ‖w a‖ ≤ L*D := by
  have k := hd.compare sub (fun y hy => h.dry hf y (sub hy)) t hw init
  have le := mul_le_mul_of_nonneg_right p.short t.nonneg
  exact ⟨k.1.trans le, k.2.trans le⟩

private theorem state_norm (z : Ship m) :
    ‖state z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def (state z), Prod.norm_def (state z).2]
  exact max_le ((norm_fst_le z.1).trans (norm_fst_le _))
    (max_le ((norm_fst_le z.1.2).trans ((norm_snd_le z.1).trans (norm_fst_le _)))
      ((norm_fst_le z.2).trans (norm_snd_le _)))

private theorem tape_norm (w : ℝ → Ship m) (v : Wing)
    {y} (gp : 1 ≤ G) (hg : ‖r.weight y‖ ≤ G) :
    ‖r.tape w v y‖ ≤ G * ‖w y‖ := by
  cases v
  · apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) gp)
    exact (norm_snd_le (w y).1.2).trans ((norm_snd_le (w y).1).trans (norm_fst_le _))
  · have k : ‖etaPath w (r.side y) y‖ ≤ ‖w y‖ := by
      have j := (norm_snd_le (w y).2).trans (norm_snd_le _)
      cases r.side y
      · exact (norm_fst_le _).trans j
      · exact (norm_snd_le _).trans j
    dsimp only [tape]
    rw [norm_smul]
    exact mul_le_mul hg k (norm_nonneg _) (zero_le_one.trans gp)

private theorem stretch (h : r.Port m b δ M) (p : Price r m b δ G L)
    (hw : r.Path F w (r.bay b))
    (fb : Bound r.c b δ F D) (ha : a ∈ Ico (r.c+δ) b) (init : ‖w a‖ ≤ D) :
    ‖w (r.c+δ)‖ ≤ L*D ∧ Bound r.c b δ (r.picture w) (L*D) := by
  have g : 1 ≤ G := p.high
  have gp := zero_le_one.trans g
  have d := (norm_nonneg _).trans init
  let e := r.c+δ
  have sub : Ico e b ⊆ r.bay b := fun _ k => ⟨h.rc.le.trans k.1, k.2⟩
  have der := fun x (hx : x ∈ Ico e b) =>
    (hw.mono sub).der hx (h.rc.trans_le hx.1).ne'
  have spray (y) (hy : y ∈ Ico e b) : ‖r.spray F y‖ ≤ G*D := by
    have t := Ico_subset_Icc_self hy
    have k := h.outsite t
    have pk v := norm_pack (hw.reg (sub hy)) (k.both v) (fb.gas y hy)
    refine (r.inlet y).le_of_opNorm_le_of_le (p.inlet y t) ?_
    rw [Prod.norm_def, Prod.norm_def (packets r.g F y).2]
    exact max_le (fb.state y hy) (max_le (pk _) (pk _))
  have growth y (hy : y ∈ Ico e b) :
      ‖r.outer y (w y) + r.spray F y‖ ≤ G * ‖w y‖ + G * D :=
    (norm_add_le ..).trans (add_le_add
      ((r.outer y).le_of_opNorm_le (p.outer y (Ico_subset_Icc_self hy)) _)
      (spray y hy))
  have est y (hy : y ∈ Ico e b) : G * ‖w y‖ ≤ L*D := by
    have len : |y-a| ≤ b-e := abs_le.mpr (by
      constructor <;> linarith only [ha.1, ha.2, hy.1, hy.2])
    calc
      _ ≤ G * ((D+G*D)*Real.exp ((G+1)*(b-e))) := by
        apply mul_le_mul_of_nonneg_left _ gp
        refine (Volterra.bound ordConnected_Ico ha hy gp (mul_nonneg gp d) der growth).trans ?_
        gcongr
      _ = G * ((1+G)*Real.exp ((G+1)*(b-e))) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p.long d
  have small y hy := (le_mul_of_one_le_left (norm_nonneg _) g).trans (est y hy)
  refine ⟨small e ⟨le_rfl, h.right⟩, fun y hy => (state_norm _).trans (small y hy), ?_⟩
  intro y hy z _
  exact (Packet.norm_apply_le _ _).trans ((tape_norm w _ g
    (p.weight y (Ico_subset_Icc_self hy))).trans (est y hy))

/-! ## Profiles for assembly -/

private theorem eta_zero {a} (ha : (w a).2 = 0) (s : Side) :
    ContDiff ℝ r.n (etaPath w s a) := by
  rw [etaPath, ha, map_zero]
  exact cd_packet_zero _

private theorem out (h : r.Port m b δ M) (hf : r.Input b δ F)
    (z : Reg m) (cd : ContDiff ℝ r.n z.2.2) :
    ∃ w, r.Path F w (r.bay b) ∧ (w r.c).1 = z ∧ (w (r.c+δ)).2 = 0 ∧
      r.Right b F (r.picture w) (state (w r.c)) (trPath w r.c) := by
  obtain ⟨w, hw, c, e⟩ := ((h.calm hf).mono h.bay_sub).edge
    h.hi h.plus_bay h.plus_near (by rw [bay_arm]; exact ordConnected_Ioo) z 0
  have t : ContDiff ℝ r.n (trPath w r.c) := by
    subst z
    exact cd
  exact ⟨w, hw, c, e, (hw.right ⟨h.rc, h.right⟩ ⟨le_rfl, h.cb⟩ (eta_zero e) t).1⟩

private theorem blank (h : r.Port m b δ M) (hf : r.Input b δ F)
    (z : ∀ᶠ y in 𝓝[<] b, F.IsAt y 0) :
    ∃ w, r.Path F w (r.bay b) ∧ (∀ᶠ y in 𝓝[<] b, w y = 0) ∧
      r.Right b F (r.picture w) (state (w r.c)) (trPath w r.c) ∧
      ContDiff ℝ r.n (trPath w r.c) := by
  obtain ⟨l, lb, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (z.and (Ioo_mem_nhdsLT h.cb))
  have lt : Ioo l b ⊆ Ioo r.c b := fun _ t => (sub t).2
  have sub' := lt.trans Ioo_subset_Ico_self
  change l < b at lb
  obtain ⟨a, al⟩ := nonempty_Ioo.mpr lb
  have cal := (h.calm hf).mono h.bay_sub
  obtain ⟨u, hu, s⟩ := (cal.mono Ioo_subset_Ico_self).solve ordConnected_Ioo
    (fun k => k.1.false) (lt al) 0
  have pk : r.Path F u (r.bay b \ {r.c}) := by rw [bay_arm]; exact hu
  obtain ⟨w, hw, e⟩ := cal.extend h.hi h.plus_bay h.plus_near pk
  rw [bay_arm] at e
  have eq := (e (lt al)).trans s
  have ta : ContDiff ℝ r.n (trPath w a) := by rw [trPath, eq, map_zero]; exact cd_packet_zero _
  refine ⟨w, hw, ?_, hw.right (lt al) (sub' al) (eta_zero (congrArg Prod.snd eq)) ta⟩
  have pw := hw.mono sub'
  have zero : r.Path F (fun _ => 0) (Ioo l b) := by
    apply pw.toCalm.path
    intro y hy
    apply (r.tick_iff (lt hy).1.ne').mpr
    rw [r.spray_zero (pw.at_site hy) (sub hy).1, map_zero, zero_add]
    exact hasDerivWithinAt_const _ _ _
  have ew := pw.unique zero ordConnected_Ioo (fun k => (lt k).1.false) al eq
  filter_upwards [Ioo_mem_nhdsLT lb] with y hy using ew hy

private theorem in_left [Turn.API] (h : r.Port m b δ M) (hf : r.Input b δ F) :
    ∃ P w, r.Path F w (r.minus δ) ∧
      r.Left F P (state (w r.c)) (trPath w r.c) ∧ ContDiff ℝ r.n (trPath w r.c) ∧
      (∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0) ∧
      ((∀ y ∈ Ioc (-4) (r.c-δ), F.state y = 0) → w (r.c-δ) = 0) := by
  obtain ⟨P, hp, start, zero⟩ := Turn.API.forced r.hp r.i r.lam r.pos F
    (fun y hy => hf.reg y ⟨hy.1, hy.2.trans h.cb⟩) hf.zero
    (fun y hy => hf.dry y ⟨hy.1, (hy.2.trans h.rc).le⟩)
  obtain ⟨w, hw, e, l, c⟩ := h.draw_left hf hp
  refine ⟨P, w, hw, l, c, start, fun k => ?_⟩
  rw [e (Damping.arm_end h.lo.ne)]
  exact r.embark_zero ((hw.at_site right_mem_uIcc).deck h.lc.ne)
    (zero _ ⟨h.left, h.lc⟩ k)

private theorem growth (hl : 1 ≤ L) (d : 0 ≤ D) :
    D ≤ L*D ∧ L*D ≤ L*(L*D) ∧ L*(L*D) ≤ L*(L*(L*D)) := by
  have lp := zero_le_one.trans hl
  exact ⟨le_mul_of_one_le_left d hl,
    le_mul_of_one_le_left (by positivity) hl, le_mul_of_one_le_left (by positivity) hl⟩

private theorem bound_mono (h : Bound r.c b δ F D) {E} (le : D ≤ E) :
    Bound r.c b δ F E :=
  ⟨fun y hy => (h.state y hy).trans le, fun y hy t ht => (h.gas y hy t ht).trans le⟩

private theorem norm_strike (z : Ship m) (v : Reg m) :
    ‖Drum.observe (state z) - Drum.strike v‖ ≤ ‖z.1 - v‖ :=
  max_le (norm_fst_le (z.1-v)) ((norm_fst_le (z.1-v).2).trans (norm_snd_le _))

/-! ## Conclusion of the solver -/

private theorem solved [Turn.API]
    (h : r.Port m b δ M) (p : Price r m b δ G L) (hd : r.Playing δ d) :
    Solver r.g r.c r.lam r.n b δ d (L*(L*L)) where
  good := hd.good
  pos := by have := zero_lt_one.trans_le p.one; positivity
  particular F hf := by
    obtain ⟨P, _, -, l, c, z, -⟩ := in_left h hf
    exact ⟨P, _, _, l, c, z⟩
  upgrade hf _ _ _ _ _ := h.upgrade hf
  backRight F hf z := by
    obtain ⟨w, hw, e, ri, c⟩ := blank h hf z
    refine ⟨_, _, _, ri, c, e.mono (fun _ eq => picture_zero eq _), ?_⟩
    intro u D t fb
    obtain ⟨a, wa, ha⟩ := (e.and (Ico_mem_nhdsLT h.right)).exists
    obtain ⟨l₁, -, l₃⟩ := growth p.one t.nonneg
    have k := (stretch h p hw fb ha (by rw [wa, norm_zero]; exact t.nonneg)).1
    have j := (stalk h p hd hf h.plus_in (t.mono l₁) (hw.mono h.plus_bay) (.inl k)).1
    rw [mul_assoc, mul_assoc]
    exact (norm_strike (w r.c) u).trans (j.trans l₃)
  forward F hf := by
    obtain ⟨P, v, hv, left, c, z, zero⟩ := in_left h hf
    obtain ⟨w, hw, e, k, ri⟩ := out h hf (v r.c).1 c
    have e₁ := congrArg Prod.fst e.symm
    have e₂ := congrArg Prod.snd e.symm
    have te : trPath v r.c = trPath w r.c := congrArg Prod.snd e₂
    rw [te] at left
    obtain ⟨Q, q, cen, le, re⟩ := h.upgrade hf left ri e₁ (by
      have := congrArg Prod.fst e₂; exact this)
    refine ⟨Q, q, ?_, ?_⟩
    · filter_upwards [z, Ioo_mem_nhdsGT r.c_low] with y hy l using (le y l).trans hy
    intro pre u D t s fb
    obtain ⟨l₁, l₂, l₃⟩ := growth p.one t.nonneg
    have minus := stalk h p hd hf h.minus_in t hv
      (.inl (by rw [zero pre, norm_zero]; exact t.nonneg))
    have plus := stalk h p hd hf h.plus_in (s.mono l₁) (hw.mono h.plus_bay)
      (.inr ⟨by rw [e]; exact minus.1, by rw [k, norm_zero]; exact t.nonneg.trans l₁⟩)
    have fin := (stretch h p hw (bound_mono fb (l₁.trans l₂)) ⟨le_rfl, h.right⟩ plus.2).2
    have rw_right (y) (hy : y ∈ Ico (r.c+δ) b) := re y ⟨h.rc.trans_le hy.1, hy.2⟩
    rw [mul_assoc, mul_assoc, cen]
    refine ⟨(norm_strike (w r.c) u).trans (plus.1.trans l₃), ?_, ?_⟩
    · intro y hy
      rw [(rw_right y hy).state]
      exact fin.state y hy
    · intro y hy t ht
      rw [(rw_right y hy).gas _ ht]
      exact fin.gas y hy t ht

end Run.Ride

public theorem makeSolverAPI [Turn.API] : SolverAPI where
  solver {p} hp i lam hre m n hn hs b hc hb := by
    let r : Ride := ⟨p, i, lam, n, hp, hre, hn, hs⟩
    filter_upwards [r.ports m hc hb, r.pickup m] with δ hδ d
    obtain ⟨_, h⟩ := hδ
    obtain ⟨_, _, p⟩ := Ride.price h
    obtain ⟨_, hd⟩ := d
    exact ⟨_, _, Ride.solved h p hd⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.makeSolverAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
