module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Reverse station metrics

For Ir, reversing the direction in a periodic shrinking chamber;
geometry and gauges.

* `back u`: normalized representation of the reversed metric.
* `Mode`: supported ancient variation, in expanding coordinates.
* `Test`: a duality bound concerning supported future variations,
  in shrinking coordinates.
* `pure`: given that bound, deduce that every mode is pure gauge
  (on a smaller interval, still ancient). Uses a finite-order
  annihilator argument with interior regularity, then uniqueness
  to patch.
* `test_of_forward`: get the duality bound from forward solvability
  and control (the latter required only for the error).

This is a time-domain variant of the reverse stability argument;
no spectral comparison is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ha EAlg
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "M" => Mat 4 4
local notation "X" => V 4

/-! ## Reflection in chamber coordinates -/

def T : M := jacmat Roll.rev 0

theorem tmv (v) : T *ᵥ v = Roll.rev v := jac_rev _ _

theorem tdet : T.det ≠ 0 := det_rev _

theorem jac_rev_eq (z : X) : jacmat Roll.rev z = T :=
  Matrix.ext_of_mulVec_single (fun i => by rw [jac_rev, tmv])

theorem T_mul : T * T = 1 :=
  Matrix.ext_of_mulVec_single (fun i => by
    rw [← Matrix.mulVec_mulVec, tmv, tmv, rev_rev, Matrix.one_mulVec])

theorem T_inv : T⁻¹ = T := Matrix.inv_eq_left_inv T_mul

private theorem pull_pos (u) : 0 < pull (Reduced.decode u) T 1 1 := by
  let v : X := Pi.single 1 1
  have vt : T *ᵥ v = v := by
    rw [tmv, Roll.rev, show -v 0 = v 0 from by simp [v], tx_sp]
  rw [← bil_single (pull _ _) 1 1, bil_pull, vt, bil_single]
  exact Reduced.decode_pos u

/-- The field in reversed time. -/
def back (u : U) : U :=
  fun t x => Reduced.encode (pull (Reduced.decode (u (-t) x)) T)

theorem met_back (u z) : met (back u) z = pull (met u (Roll.rev z)) T := by
  rw [met, met, Ground.uncurry, Ground.uncurry, rev_zero, rev_sp, back,
    Reduced.decode_encode ((Reduced.decode_sym _).pull _) (pull_pos _)]

variable {u : U} {P : ℝ} {k : ℕ∞}

theorem profile_back (h : Profile k u) : Profile k (back u) := by
  constructor
  · rw [show (back u).uncurry =
        fun z => Reduced.encode (pull (met u (Roll.rev z)) T) from by
      ext z; rw [Ground.uncurry, back, met, Ground.uncurry, rev_zero, rev_sp]]
    rw [contDiff_iff_contDiffAt]; intro z
    exact Reduced.encode_cd
      ((Reduced.decode_cd (h.cd.contDiffAt.comp z ((cd_rev.of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt))).pull contDiffAt_const)
      (pull_pos _).ne'
  · intro t
    exact (h.per (-t)).map fun v => Reduced.encode (pull (Reduced.decode v) T)

theorem periodic_back (h : Function.Periodic u P) : Function.Periodic (back u) P := by
  intro t; funext x
  rw [back, back, neg_add, h.neg _]

def Healthy (u : U) : Prop := ∀ t x, x ∈ ki → Reduced.Good (u t x)

private theorem slice (h : Healthy u) (z) (hz : sp z ∈ ki) : Sliced (met u z) :=
  (Reduced.sliced_decode _).mpr (h _ _ hz)

theorem healthy_back (h : Healthy u) : Healthy (back u) := by
  intro t x hx
  rw [back]
  exact Reduced.good_encode (((Reduced.sliced_decode _).mpr (h _ _ hx)).pull_of_zero tdet
    (fun v hv => by rw [tmv, rev_zero, hv, neg_zero]))

theorem inflow_back (h : Healthy u) (ho : Outflow (met u) (Icc 0.112 0.133))
    {I : Set ℝ} (hi : I ⊆ Icc 0.112 0.133) :
    Inflow (met (back u)) I := by
  intro z hz v hv hn
  have hm := hi hz
  have hm' : R (Roll.rev z) ∈ Icc 0.112 0.133 := by rwa [R, rev_sp]
  have hr := diff_R (lt_of_lt_of_le (by norm_num) hm'.1)
  change 0 < (- grad R z) ⬝ᵥ v
  rw [neg_dotProduct, grad_dot, show R = R ∘ Roll.rev by ext; simp [R],
    fderiv_comp _ hr (diff_rev z), ContinuousLinearMap.comp_apply, ← jacmat_mulVec,
    jac_rev, ← map_neg, ← grad_dot]
  apply ho _ hm'
  · obtain ⟨hh, hp⟩ := (slice (healthy_back h) z hm.2).causal_iff.mp hv
    apply (slice h _ hm'.2).causal_iff.mpr
    rw [bil_neg_left, bil_neg_right, neg_neg, Pi.neg_apply, rev_zero, neg_neg]
    rw [met_back, bil_pull, tmv] at hh
    exact ⟨hh, hp⟩
  · intro e; rw [neg_eq_zero, ← tmv] at e
    exact hn (by rw [← Matrix.one_mulVec v, ← T_mul, ← Matrix.mulVec_mulVec, e,
      Matrix.mulVec_zero])

/-! ## Windows -/

open PDE

def window (P r : ℝ) : Set X :=
  {z | z 0 ∈ Ioo P (4*P)} ∩ {z | R z < r}

def wideFuture : Set X :=
  {z | 0 < z 0} ∩ {z | R z < 0.14}

abbrev chamber : Set X := sp ⁻¹' ki

variable {r : ℝ} {z : X}

theorem open_window : IsOpen (window P r) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_lt continuous_R continuous_const)

theorem closed_chamber : IsClosed chamber := isClosed_le continuous_R continuous_const

theorem compact_box (a b r : ℝ) : IsCompact ({z : X | z 0 ∈ Icc a b} ∩ {z | R z ≤ r}) := by
  let K := Icc a b ×ˢ {x : V 3 | rad x ≤ r}
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_rad_le _)
  exact (hk.image (continuous_fst.tx continuous_snd)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter (isClosed_le continuous_R continuous_const))
    (fun w hw => ⟨(w 0, sp w), hw, tx_sp _⟩)

/-- The fields in each direction; room slightly beyond the chamber. -/
structure Air (P r : ℝ) (u : U) : Prop where
  pos : 0 < P
  room : r ∈ Ioc 0.133 0.14
  cd : ContDiff ℝ 5000 u.uncurry
  ball : ∃ C, CBall 5000 univ u.uncurry C
  returnBall : ∃ C, CBall 5000 univ (back u).uncurry C
  good {z : X} : R z < r → Reduced.Good (u.uncurry z)
  period : Function.Periodic u P

theorem air (hp : 0 < P) (hper : Function.Periodic u P) (hg : Healthy u)
    (hb : ∃ C, CBall 5000 univ u.uncurry C)
    (hb' : ∃ C, CBall 5000 univ (back u).uncurry C) : ∃ r, Air P r u := by
  have cd := hb.choose_spec.contDiff
  let s := {z | Reduced.Good (u.uncurry z)}
  let bad := ({z : X | z 0 ∈ Icc 0 P} ∩ {z | R z ≤ 0.14}) \ s
  obtain ⟨r, room, hr⟩ : ∃ r ∈ Ioc (0.133 : ℝ) 0.14, ∀ z ∈ bad, r ≤ R z := by
    rcases bad.eq_empty_or_nonempty with he|he
    · exact ⟨_, ⟨by norm_num, le_rfl⟩, by rw [he]; simp⟩
    · have hk : IsCompact bad :=
        (compact_box ..).diff (Reduced.isOpen_good.preimage cd.continuous)
      obtain ⟨z, hz, hr⟩ := hk.exists_isMinOn he continuous_R.continuousOn
      exact ⟨_, ⟨not_le.mp fun h => hz.2 (hg _ _ h), hz.1.2⟩, fun _ hw => hr hw⟩
  refine ⟨r, hp, room, cd, hb, hb', ?_, hper⟩
  intro z hz
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp (z 0) 0
  rw [zero_add] at hm
  rw [← Mantle.uncurry_shift (hper.zsmul m)]
  by_contra hn
  have e : R (z + tx (m • P) 0) < r := by simpa [R, sp_add] using hz
  exact e.not_ge (hr _ ⟨⟨show _ ∈ Icc _ _ from by simpa using Ico_subset_Icc_self hm,
    e.le.trans room.2⟩, hn⟩)

namespace Air
variable (a : Air P r u)
include a

theorem through (hz : z ∈ chamber) : R z < r := lt_of_le_of_lt hz a.room.1

theorem rev_cd : ContDiff ℝ 5000 (back u).uncurry :=
  a.returnBall.choose_spec.contDiff

theorem rev_good (hz : R z < r) : Reduced.Good ((back u).uncurry z) := by
  change Reduced.Good (Reduced.encode _)
  apply Reduced.good_encode
  have hg := a.good (z := Roll.rev z) (by simpa [R] using hz)
  rw [Ground.uncurry, rev_zero, rev_sp] at hg
  exact ((Reduced.sliced_decode _).mpr hg).pull_of_zero tdet
    (fun v hv => by rw [tmv, rev_zero, hv, neg_zero])

theorem on_window : Weak.Healthy 5000 (window P r) (gland .i u) :=
  ⟨fun _ _ => gland_cd _ a.cd.contDiffAt, fun _ hz => gland_det _ (a.good hz.2)⟩

theorem future : window P r ⊆ wideFuture :=
  fun _ hz => ⟨a.pos.trans hz.1.1, lt_of_lt_of_le hz.2 a.room.2⟩

end Air

/-! ## Duality criterion -/

/-- Physical vacuum tangent, measured in shrinking coordinates. The metric
variation itself decays towards the singularity. Its spatial support stays
back from the outer radius. No conditions outside the indicated regions. -/
structure Incoming (u : U) (h : X → G) (L : ℝ) : Prop where
  reg : Weak.Reg 5000 wideFuture h
  size (z : X) : z ∈ wideFuture → ‖h z‖ ≤ L * Real.exp (-2 * z 0)
  rim (z : X) : z ∈ wideFuture → 0.127 < R z → h z = 0
  lin (z : X) : z ∈ wideFuture → z ∈ chamber → Weak.lin 0 (gland .i u) h z = 0

/-- Annihilator inequality on a fixed window. -/
def Test (P r : ℝ) (u : U) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, ∀ (h : X → G), Incoming u h L →
    ∀ (s : X → G), ContDiff ℝ ∞ s → Weak.Inside (window P r) s →
      ∀ d : ℝ, 0 < d →
        (∀ z ∈ window P r ∩ chamber, jnorm 500 (Weak.D (gland .i u) s) z ≤ d) →
        |∫ z, s z ⬝ᵥ h z| ≤ C * d

/-- An ancient mode in expanding coordinates. -/
structure Mode (u w : U) (L : ℝ) : Prop where
  ball : CBall 5000 {z | z 0 < 0} w.uncurry L
  rim (z : X) : z 0 < 0 → R z ∈ Ioo 0.127 0.14 → w.uncurry z = 0
  lin (z : X) : z 0 < 0 → z ∈ chamber → dWeft .e (back u) w z = 0

variable {w : U} {L : ℝ}

def earlier (P : ℝ) (w : U) (n : ℕ) : U :=
  fun t => w (t + -(n • P))

theorem earlier_uncurry (P) (w : U) (n : ℕ) (z : X) :
    w.uncurry (z + tx (-(n • P)) 0) = (earlier P w n).uncurry z :=
  Mantle.uncurry_shift (fun _ => rfl) _

theorem Mode.earlierMode (a : Air P r u) (h : Mode u w L) (n : ℕ) :
    Mode u (earlier P w n) L := by
  have he (z : X) (hz : z 0 < 0) : (z + tx (-(n • P)) 0 : X) 0 < 0 := by
    rw [Pi.add_apply, tx_zero]
    exact add_neg_of_neg_of_nonpos hz (neg_nonpos.mpr (nsmul_nonneg a.pos.le _))
  constructor
  · rw [← funext (earlier_uncurry P w n)]
    exact (h.ball.comp_add_right _).restrict (fun z => he z)
  · intro z hz hr
    rw [← earlier_uncurry]
    exact h.rim _ (he _ hz) (by simpa [R, sp_add] using hr)
  · intro z hz hr
    rw [← dWeft_shift _ ((periodic_back a.period).nsmul n).neg
      (du := w) (dv := earlier P w n) (fun _ => rfl) (a.rev_good (a.through hr))]
    exact h.lin _ (he _ hz) (show sp _ ∈ ki from by simpa [sp_add] using hr)

theorem gland_back (u : U) (z : X) :
    gland .e (back u) z = pullMat T *ᵥ gland .i u (Roll.rev z) := by
  apply mat_injective
  rw [mat_gland, mat_pullMat, mat_gland]
  change _ • met (back u) z = _
  rw [met_back, Matrix.mul_smul, Matrix.smul_mul]
  simp only [seam, Cyl.scaleLog, Cyl.Ch.sgn, rev_zero, neg_mul, one_mul, neg_neg]
  rfl

theorem pull_round (v : G) : pullMat T *ᵥ (pullMat T *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← pullMat_mul, T_mul, pullMat_one, Matrix.one_mulVec]

theorem gland_forth (u : U) (z : X) :
    gland .i u z = pullMat T *ᵥ gland .e (back u) (Roll.rev z) := by
  rw [gland_back, pull_round, rev_rev]

theorem weft_back [CovarianceAPI]
    (hu : ContDiff ℝ 2 u.uncurry) (hg : Reduced.Good (u.uncurry (Roll.rev z))) :
    weft .e (back u) z = weigh T *ᵥ weft .i u (Roll.rev z) := by
  have e : gland .e (back u) =
      fun z => pullMat (jacmat Roll.rev z) *ᵥ gland .i u (Roll.rev z) :=
    funext fun z => by rw [gland_back, jac_rev_eq]
  rw [weft, weft, e, ein_pullMat
    ((cd_rev.of_le (by decide)).contDiffAt) (det_rev _)
    (gland_cd _ hu.contDiffAt) (gland_det _ hg), jac_rev_eq]

/-! ## Returning an incoming tangent -/

def returned (u w : U) (z : X) : G :=
  pullMat T *ᵥ dGland .e (back u) w (Roll.rev z)

theorem rev_returned (u w : U) (z : X) :
    pullMat T *ᵥ returned u w (Roll.rev z) = dGland .e (back u) w z := by
  rw [returned, rev_rev, pull_round]

private theorem past (hz : z ∈ wideFuture) : Roll.rev z 0 < 0 := by simpa using hz.1

private theorem future_radius (hz : z ∈ wideFuture) : R (Roll.rev z) < 0.14 := by
  simpa [R] using hz.2

theorem Mode.incoming [CovarianceAPI] (h : Mode u w L) (a : Air P r u)
    {D : ℝ} (bd : ∀ z ∈ wideFuture, ‖returned u w z‖ ≤ D * Real.exp (-2 * z 0)) :
    Incoming u (returned u w) D := by
  have hw (z) (hz : z ∈ wideFuture) :=
    dGland_cd .e a.rev_cd.contDiffAt (h.ball.contDiffAt _ (past hz))
  have cd (z) (hz : z ∈ wideFuture) : ContDiffAt ℝ 5000 (returned u w) z :=
    contDiffAt_const.matrix_mulVec
      ((hw z hz).comp z ((cd_rev.of_le (by decide)).contDiffAt))
  refine ⟨cd, bd, ?_, ?_⟩
  · intro z hz hz'
    rw [returned, dGland, h.rim _ (past hz) ⟨by simpa [R] using hz', future_radius hz⟩,
      Matrix.mulVec_zero, smul_zero, Matrix.mulVec_zero]
  intro z hz hr
  have le : (2 : ℕ∞ω) ≤ 5000 := by decide
  have hr' : sp (Roll.rev z) ∈ ki := by simpa using hr
  refine (ein_lin_overlap
    ((cd_rev.of_le (by decide)).contDiffAt) (det_rev _)
    (gland_cd .e (a.rev_cd.of_le le).contDiffAt) (gland_cd _ (a.cd.of_le le).contDiffAt)
    (gland_det _ (a.rev_good (a.through hr')))
    (show z ∈ closure (interior (univ : Set X)) from by simp)
    (fun y _ => by beta_reduce; rw [jac_rev_eq]; exact gland_forth u y)
    ((hw z hz).of_le le) ((cd z hz).of_le le)
    (fun y _ => by beta_reduce; rw [jac_rev_eq]; rfl) 0).trans ?_
  rw [← dWeft, h.lin _ (past hz) hr', Matrix.mulVec_zero]

theorem post {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E} {m : ℕ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ m f x) (r : ℝ) :
    ∃ D, ∀ (A : Set X) (g : X → E), CBall m A g r → MapsTo g A K →
      CBall m A (f ∘ g) D := by
  obtain ⟨C, hb⟩ := exists_cBall hK hf
  have hn := hb.nonneg
  refine ⟨m.factorial * C * max 1 r ^ m, fun A g hg hi => ⟨by positivity,
    fun x hx => (hf _ (hi hx)).comp x (hg.contDiffAt _ hx), fun x hx => ?_⟩⟩
  apply (jnorm_comp (hf _ (hi hx)) (hg.contDiffAt _ hx)).trans
  gcongr
  · exact hb.bound _ (hi hx)
  · exact hg.bound _ hx

theorem post_global {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : E → F} {m : ℕ} (hf : ContDiff ℝ m f) (r : ℝ) :
    ∃ D, ∀ (A : Set X) (g : X → E), CBall m A g r → CBall m A (f ∘ g) D := by
  have := FiniteDimensional.proper_real E
  obtain ⟨D, hD⟩ := post (isCompact_closedBall (0 : E) r) (fun _ _ => hf.contDiffAt) r
  exact ⟨D, fun A g hg => hD A g hg (fun _ hx =>
    mem_closedBall_zero_iff.mpr (hg.norm_le hx))⟩

private theorem reflect_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (r : ℝ) :
    ∃ D, ∀ (A : Set X) (g : X → E), CBall m A g r →
      CBall m (Roll.rev ⁻¹' A) (g ∘ Roll.rev) D := by
  let L := T.mulVecLin.toContinuousLinearMap
  rw [show Roll.rev = L from funext fun v => (tmv v).symm]
  exact ⟨_, fun _ _ h => h.comp_clm L⟩

private theorem returns {ι : Type} [Nonempty ι] [CovarianceAPI]
    (a : Air P r u) (w : ι → U) (h : ∀ i, Mode u (w i) L) :
    Weak.LocalBounded 5000 (window P r) (returned u ∘ w) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, Incoming u (returned u (w i)) D := by
  let f (p : G × G) := pullMat T *ᵥ Reduced.vary 0 p.1 p.2
  have cf : ContDiff ℝ 5000 f := by
    rw [contDiff_iff_contDiffAt]
    exact fun _ => contDiffAt_const.matrix_mulVec
      (Reduced.vary_cd contDiffAt_const contDiffAt_fst contDiffAt_snd)
  obtain ⟨C, hc⟩ := a.returnBall
  obtain ⟨F, hF⟩ := post_global (m := 5000) cf (max C L)
  obtain ⟨D, hD⟩ := reflect_ball (E := G) 5000 F
  let g i z := f ((back u).uncurry (Roll.rev z), (w i).uncurry (Roll.rev z))
  have gb (i) : CBall 5000 wideFuture (g i) D :=
    (hD _ _ (hF _ _ ((hc.restrict (subset_univ _)).prodMk (h i).ball))).restrict
      (fun _ hz => past hz)
  have e i z : returned u (w i) z = Real.exp (-2 * z 0) • g i z := by
    simp only [returned, g, f, dGland, Reduced.vary, Reduced.theta, seam, Cyl.scaleLog,
      Cyl.Ch.sgn, rev_zero, one_mul, zero_add, Real.exp_add,
      mul_neg, neg_mul, Matrix.mulVec_smul, mul_smul]
  have inc i : Incoming u (returned u (w i)) D := by
    apply (h i).incoming a
    intro z hz
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm D]
    exact mul_le_mul_of_nonneg_left ((gb i).norm_le hz) (Real.exp_pos _).le
  refine ⟨⟨fun i z hz => (inc i).reg _ (a.future hz), ?_⟩,
    D, (gb (Classical.arbitrary ι)).nonneg, inc⟩
  intro A hA sub
  obtain ⟨B, hb⟩ := exists_cBall (k := 5000) (f := fun z : X => Real.exp (-2 * z 0)) hA
    (fun _ _ => (contDiffAt_const.mul (contDiff_apply ℝ ℝ _).contDiffAt).exp)
  obtain ⟨M', hm⟩ := post_global (m := 5000) (f := fun x : ℝ × G => x.1 • x.2)
    (contDiff_fst.smul contDiff_snd) (max B D)
  refine ⟨M', fun i => ?_⟩
  rw [Function.comp_apply, funext (e i)]
  exact (hm _ _ (hb.prodMk ((gb i).restrict (sub.trans a.future)))).bound

/-! ## Patching shifted gauges -/

def strip (P r : ℝ) (n : ℕ) : Set X :=
  (fun z => Roll.rev (z + tx (n • P) 0)) ⁻¹' window P r

theorem open_strip {n} : IsOpen (strip P r n) :=
  open_window.preimage (cd_rev.continuous.comp (continuous_id.add continuous_const))

theorem strip_eq (n : ℕ) :
    strip P r n =
      {z | z 0 ∈ Ioo (-(4*P) - n • P) (-P - n • P)} ∩ {z | R z < r} := by
  ext z
  simp only [strip, window, mem_preimage, mem_inter_iff, mem_ofPred, mem_Ioo, rev_zero,
    Pi.add_apply, tx_zero, R, rev_sp, sp_add, sp_tx, add_zero,
    sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  exact and_congr_left fun _ => by
    rw [← neg_lt_neg_iff, neg_neg, ← neg_lt_neg_iff (b := -(z 0 + n • P)), neg_neg]
    exact and_comm

private theorem convex_R_lt : Convex ℝ {z | R z < r} := by
  intro x hx y hy a b ha hb hab
  have hr := (convex_Iio r) (show R x ∈ Iio r from hx) (show R y ∈ Iio r from hy) ha hb hab
  change R _ < r
  rw [R, sp_add, sp_smul, sp_smul]
  apply lt_of_le_of_lt (rad_add_le ..)
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact hr

private theorem convex_strip (n) : Convex ℝ (strip P r n) := by
  rw [strip_eq]
  exact Convex.inter
    (fun x hx y hy _ _ ha hb hab => convex_Ioo _ _
      (show x 0 ∈ _ from hx) (show y 0 ∈ _ from hy) ha hb hab)
    convex_R_lt

private theorem on_strip {n : ℕ} (hz : z ∈ strip P r n) : R z < r := by
  rw [strip_eq] at hz
  exact hz.2

private theorem out_strip {n : ℕ} (hz : z ∈ strip P r n) (x : V 3) (hx : rad x < r) :
    tx (z 0) x ∈ strip P r n := by
  rw [strip_eq] at *
  exact ⟨by simpa using hz.1, by simpa [R] using hx⟩

private theorem cover_strip (hp : 0 < P) (hz : z 0 ≤ -(2*P)) (hr : R z < r) :
    ∃ n : ℕ, z ∈ strip P r n ∧ z 0 + n • P ∈ Icc (-(3*P)) (-(2*P)) := by
  obtain ⟨m, ⟨lo, hi⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc hp (z 0) (-(3*P))
  rw [show -(3*P) + P = -(2*P) by ring] at hi
  have mn : 0 ≤ m := by
    by_contra! h
    have hl : m • P ≤ (-1 : ℤ) • P := by
      simp only [zsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ -1 by omega)) hp.le
    rw [neg_smul, one_smul] at hl
    linarith only [lo, hz, hl]
  lift m to ℕ using mn
  rw [natCast_zsmul] at lo hi
  refine ⟨m, ?_, lo.le, hi⟩
  rw [strip_eq]
  exact ⟨⟨by linarith only [lo, hp], by linarith only [hi, hp]⟩, hr⟩

def panel (P r₀ : ℝ) (n : ℕ) : Set X :=
  {z | z 0 + n • P ∈ Icc (-(3*P)) (-(2*P))} ∩ {z | R z ≤ r₀}

structure StripGauge (P r r₀ : ℝ) (u w : U) (n : ℕ) (y : X → X) (B : ℝ) : Prop where
  reg : Weak.Reg 2 (strip P r n) y
  rim {z : X} : z ∈ strip P r n → 0.133 < R z → y z = 0
  lie : EqOn (Weak.J (gland .e (back u)) y) (dGland .e (back u) w) (strip P r n)
  bound : CBall 100 (panel P r₀ n) y B

private theorem radial_point (hr : 0.133 < r) : ∃ x : V 3, rad x ∈ Ioo 0.133 r := by
  obtain ⟨q, hq, hqr⟩ := exists_between hr
  obtain ⟨x, hx⟩ := exists_ne (0 : V 3)
  refine ⟨q • dir x, ?_⟩
  rw [rad_smul, rad_dir hx, mul_one, abs_of_pos (lt_trans (by norm_num) hq)]
  exact ⟨hq, hqr⟩

variable {r₀ B : ℝ}

theorem StripGauge.unique [Coord.KillingAPI] (a : Air P r u)
    {n m} {v y} (h : StripGauge P r r₀ u w n v B) (k : StripGauge P r r₀ u w m y B)
    (hz : z ∈ strip P r n) (hz' : z ∈ strip P r m) : v z = y z := by
  obtain ⟨x, hx, hx'⟩ := radial_point a.room.1
  have hu : tx (z 0) x ∈ strip P r n ∩ strip P r m :=
    ⟨out_strip hz x hx', out_strip hz' x hx'⟩
  have ho : IsOpen (strip P r n ∩ strip P r m) := open_strip.inter open_strip
  refine Weak.J_unique ho ((convex_strip _).inter (convex_strip _)).isPreconnected
    ⟨fun _ _ => gland_cd _ (a.rev_cd.of_le (by decide)).contDiffAt,
      fun _ hw => gland_det _ (a.rev_good (on_strip hw.1))⟩
    (fun _ hw => h.reg _ hw.1) (fun _ hw => k.reg _ hw.2)
    (fun _ hw => (h.lie hw.1).trans (k.lie hw.2).symm) hu ?_ ⟨hz, hz'⟩
  have hp : 0.133 < R (tx (z 0) x) := by simpa [R] using hx
  filter_upwards [ho.mem_nhds hu, continuous_R.continuousAt.eventually (lt_mem_nhds hp)]
    with w hw hp using (h.rim hw.1 hp).trans (k.rim hw.2 hp).symm

def reflectX (v : X → X) (z : X) : X := T *ᵥ v (Roll.rev z)

theorem reflectX_cd {v : X → X} (hv : ContDiffAt ℝ 2 v (Roll.rev z)) :
    ContDiffAt ℝ 2 (reflectX v) z :=
  contDiffAt_const.matrix_mulVec (hv.comp z (cd_rev.of_le (by decide)).contDiffAt)

private def stripX (P : ℝ) (n : ℕ) (v : X → X) (z : X) := reflectX v (z + tx (n • P) 0)

private theorem stripX_bound (a : Air P r u) (hr : r₀ < r)
    {v : ℕ → X → X} (hv : Weak.LocalBounded 100 (window P r) v) :
    ∃ B : ℝ, ∀ n, CBall 100 (panel P r₀ n) (stripX P n (v n)) B := by
  let K := {z : X | z 0 ∈ Icc (2*P) (3*P)} ∩ {z | R z ≤ r₀}
  have sub : K ⊆ window P r :=
    fun _ hz => ⟨⟨lt_of_lt_of_le (by linarith only [a.pos]) hz.1.1,
      lt_of_le_of_lt hz.1.2 (by linarith only [a.pos])⟩, lt_of_le_of_lt hz.2 hr⟩
  obtain ⟨C, hc⟩ := hv.2 _ (compact_box ..) sub
  have cb (n : ℕ) : CBall 100 K (v n) |C| :=
    ⟨abs_nonneg _, fun _ hz => hv.1 n _ (sub hz), fun _ hz => (hc n _ hz).trans (le_abs_self _)⟩
  obtain ⟨D, hd⟩ := reflect_ball (E := X) 100 |C|
  let L := T.mulVecLin.toContinuousLinearMap
  refine ⟨_, fun n => (((hd _ _ (cb n)).clm L).comp_add_right (tx (n • P) 0)).restrict ?_⟩
  intro z hz
  change Roll.rev _ ∈ K
  exact ⟨by simpa using And.intro (neg_le_neg hz.1.2) (neg_le_neg hz.1.1),
    by simpa [R, sp_add] using hz.2⟩

private theorem rev_drape [CovarianceAPI] (a : Air P r u) {v : X → X}
    (hz : Roll.rev z ∈ window P r) (hv : ContDiffAt ℝ 2 v (Roll.rev z))
    (he : Weak.J (gland .i u) v (Roll.rev z) = returned u w (Roll.rev z)) :
    w.uncurry z = drape .e (back u) (Ground.curry (reflectX v)) z := by
  rw [eq_drape_iff, Ground.uncurry_curry]
  have le : (1 : ℕ∞ω) ≤ 2 := by decide
  refine Eq.trans ?_ (lie_overlap (cd_rev.of_le (by decide)).contDiffAt (det_rev _)
    (gland_cd .i (a.cd.of_le (by decide)).contDiffAt)
    (gland_cd _ (a.rev_cd.of_le (by decide)).contDiffAt)
    (gland_det _ (a.good hz.2))
    (show z ∈ closure (interior (univ : Set X)) from by simp)
    (fun x _ => by beta_reduce; rw [jac_rev_eq, gland_back])
    (hv.of_le le) ((reflectX_cd hv).of_le le)
    (fun _ _ => by beta_reduce; rw [jac_rev_eq, T_inv]; rfl)).symm
  rw [jac_rev_eq, ← Weak.J, he, rev_returned]

private theorem strips [CovarianceAPI] [Weak.API]
    (a : Air P r u) (test : Test P r u) (h : Mode u w L) (hr : r₀ < r) :
    ∃ B, ∀ n, ∃ v, StripGauge P r r₀ u w n v B := by
  obtain ⟨bounded, D, hn, inc⟩ := returns a _ (h.earlierMode a)
  obtain ⟨_, ht⟩ := test D hn
  obtain ⟨v, localBound, sol⟩ := Weak.API.pure open_window
    (H := chamber) (open_window.inter closed_chamber.isOpen_compl) a.on_window bounded
    (fun n => ht _ (inc n))
  obtain ⟨B, hb⟩ := stripX_bound a hr localBound
  refine ⟨B, ?_⟩
  intro n
  have hv := (localBound.1 n).of_le (show (2 : ℕ∞ω) ≤ _ by decide)
  refine ⟨stripX P n (v n), ?_, ?_, ?_, hb n⟩
  · intro z hz
    exact (reflectX_cd (hv _ hz)).comp z (contDiffAt_id.add contDiffAt_const)
  · intro z hz hz'
    have hn' : 0.133 < R (Roll.rev (z + tx (n • P) 0)) := by simpa [R, sp_add] using hz'
    rw [stripX, reflectX, (sol n).2 ⟨hz, hn'.not_ge⟩, Pi.zero_apply, Matrix.mulVec_zero]
  intro z hz
  have e := rev_drape a hz (hv _ hz) ((sol n).1 hz)
  have shift (t) :
      Ground.curry (reflectX (v n)) (t + n • P) = Ground.curry (stripX P n (v n)) t := by
    funext x
    rw [Ground.curry, Ground.curry, stripX, ← tx_add, add_zero]
  have ret (t) : earlier P w n (t + n • P) = w t := by rw [earlier, add_neg_cancel_right]
  rw [drape_shift _ ((periodic_back a.period).nsmul n) shift, Mantle.uncurry_shift ret,
    eq_drape_iff, Ground.uncurry_curry] at e
  exact e.symm

theorem StripGauge.margin [Coord.KillingAPI] (a : Air P r u)
    (hw : Mode u w L) {n v} (h : StripGauge P r r₀ u w n v B)
    (hz : z ∈ strip P r n) (hx : 0.127 < R z) : v z = 0 := by
  let I := Ioo 0.127 r
  let f (s : ℝ) := tx (z 0) (s • dir (sp z))
  have nz : sp z ≠ 0 := by
    intro e
    rw [R, e, rad_zero] at hx
    norm_num at hx
  have rf {s} (hs : s ∈ I) : R (f s) = s := by
    rw [R, show sp (f s) = _ from sp_tx .., rad_smul, rad_dir nz, mul_one,
      abs_of_pos (lt_trans (by norm_num) hs.1)]
  have zf : z ∈ f '' I := ⟨R z, ⟨hx, on_strip hz⟩, by simp [f, R]⟩
  let V := strip P r n ∩ {z | 0.127 < R z}
  let D := connectedComponentIn V z
  have sub : D ⊆ V := connectedComponentIn_subset _ _
  have through : f '' I ⊆ D := by
    refine (isPreconnected_Ioo.image f
      (continuous_const.tx (continuous_id.smul continuous_const)).continuousOn
      ).subset_connectedComponentIn zf ?_
    rintro _ ⟨s, hs, rfl⟩
    have sr : R (f s) ∈ I := by rwa [rf hs]
    exact ⟨out_strip hz _ (by simpa [R, f] using sr.2), sr.1⟩
  have op : IsOpen D :=
    (open_strip.inter (isOpen_lt continuous_const continuous_R)).connectedComponentIn
  obtain ⟨s, hs, sr⟩ := exists_between a.room.1
  have si : s ∈ I := ⟨lt_trans (by norm_num) hs, sr⟩
  have sf := through (mem_image_of_mem f si)
  change v z = (0 : X → X) z
  refine Weak.J_unique (g := gland .e (back u)) (w := 0) op isPreconnected_connectedComponentIn
    ⟨fun _ _ => gland_cd _ (a.rev_cd.of_le (by decide)).contDiffAt,
      fun _ hd => gland_det _ (a.rev_good (on_strip (sub hd).1))⟩
    (fun _ hd => h.reg _ (sub hd).1) (fun _ _ => contDiffAt_const)
    ?_ sf ?_ (through zf)
  · intro y hy
    obtain ⟨st, ry⟩ := sub hy
    have ty : y 0 < 0 := by
      rw [strip_eq] at st
      exact lt_trans st.1.2 (sub_neg.mpr
        ((neg_neg_of_pos a.pos).trans_le (nsmul_nonneg a.pos.le _)))
    rw [h.lie st, Weak.J_zero_at (.refl ..), dGland, hw.rim _ ty
      ⟨ry, lt_of_lt_of_le (on_strip st) a.room.2⟩, Matrix.mulVec_zero, smul_zero]
  · have hs' : 0.133 < R (f s) := by rwa [rf si]
    filter_upwards [op.mem_nhds sf, continuous_R.continuousAt.eventually (lt_mem_nhds hs')]
      with y hy ry using h.rim (sub hy).1 ry

/-- A bounded generator further into the past. It is itself supported
away from the rim, and respects the physical scale (no weight
required on the vector field). -/
theorem pure [CovarianceAPI] [Weak.API] [Coord.KillingAPI]
    (a : Air P r u) (test : Test P r u) (h : Mode u w L) (hr : r₀ < r) :
    ∃ (y : Ground X) (B : ℝ),
      CBall 100 {z | z 0 ≤ -(2*P) ∧ R z ≤ r₀} y.uncurry B ∧
      (∀ z : X, z 0 ≤ -(2*P) → R z ∈ Ioo 0.127 r → y.uncurry z = 0) ∧
      (∀ z : X, z 0 ≤ -(2*P) → R z < r → w.uncurry z = drape .e (back u) y z) := by
  obtain ⟨B, bv⟩ := strips a test h hr
  choose v hv using bv
  classical
  let f (z) := if hz : ∃ n, z ∈ strip P r n then v hz.choose z else 0
  have eq (n z) (hz : z ∈ strip P r n) : f z = v n z := by
    have he : ∃ n, z ∈ strip P r n := ⟨n, hz⟩
    exact (dite_eq_left he).trans (StripGauge.unique a (hv _) (hv _) he.choose_spec hz)
  have agree (n z) (hz : z ∈ strip P r n) : f =ᶠ[𝓝 z] v n :=
    mem_of_superset (open_strip.mem_nhds hz) (fun _ => eq n _)
  refine ⟨Ground.curry f, B, ?_, ?_, ?_⟩
  · rw [Ground.uncurry_curry]
    apply CBall.of_singleton (hv 0).bound.nonneg
    intro z hz
    obtain ⟨n, hn, ht⟩ := cover_strip a.pos hz.1 (lt_of_le_of_lt hz.2 hr)
    exact ((hv n).bound.singleton ⟨ht, hz.2⟩).congr_nhds (by rintro _ rfl; exact agree _ _ hn)
  · intro z ht hx
    obtain ⟨n, hn, -⟩ := cover_strip a.pos ht hx.2
    rw [Ground.uncurry_curry, eq _ _ hn]
    exact StripGauge.margin a h (hv n) hn hx.1
  intro z ht hx
  obtain ⟨n, hn, -⟩ := cover_strip a.pos ht hx
  rw [eq_drape_iff, Ground.uncurry_curry, WJ.j1_congr (agree _ _ hn)]
  exact ((hv n).lie hn).symm

/-! ## Establishing the test inequality from forward responses

Suppose a retarded response to a stress solves the linearized Einstein
equation up to an error controlled by finitely many derivatives of the
divergence of that stress. Properly interpreted this is precisely the
conclusion made available by an inhomogeneous stability bound on the
auxiliary constraint equation.

Pair the response (after cutting off far out) against the incoming
tangent and apply the formal symmetry of linearized Einstein. The
cutoff error is arbitrarily small: the incoming field decays in physical
scale while the Einstein variation on the final slab stays bounded by
scale invariance. Thus the pairing of the tangent with the stress is
controlled as well by derivatives of the divergence. -/

/-- A sufficiently accurate response `v` for stress `s`, allowing error `d`. -/
structure Response (P : ℝ) (u v : U) (s : X → G) (d : ℝ) : Prop where
  bounded : ∃ B, CBall 2 univ v.uncurry B
  early (z : X) : z 0 ≤ P → v.uncurry z = 0
  error (z : X) : z ∈ chamber → ‖s z - dWeft .i u v z‖ ≤ d

section
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ball_pd {f : X → E} {A : Set X} {m : ℕ} (hf : CBall (m+1) A f r) (i) :
    CBall m A (pd i f) r := by
  apply hf.fderiv.clm_of_le_one (ContinuousLinearMap.apply ℝ E (Pi.single i 1))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  simpa [Pi.norm_single] using L.le_opNorm (Pi.single i 1)

theorem ball_j1 {f : X → E} {A : Set X} {m : ℕ} (hf : CBall (m+1) A f r) :
    CBall m A (WJ.j1 f) r := by
  have h : CBall m A (grad f) r := CBall.pi (ball_pd hf)
  exact ((hf.lower (by omega)).prodMk h).mono (max_le le_rfl le_rfl)

theorem ball_j2 {f : X → E} {A : Set X} {m : ℕ} (hf : CBall (m+2) A f r) :
    CBall m A (WJ.j2 f) r := by
  have h : CBall m A (WJ.hess f) r :=
    CBall.pi fun i => CBall.pi fun j => ball_pd (ball_pd hf j) i
  exact ((ball_j1 (hf.lower (by omega))).prodMk h).mono (max_le le_rfl le_rfl)

private theorem integrable_weight : Integrable (fun z : X => Real.exp (-‖z‖)) := by
  have h : Integrable (fun z : X => (1+‖z‖) ^ (-(5:ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (h.const_mul (5^5)).mono'
    continuous_norm.neg.rexp.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    Real.rpow_neg (by positivity), Real.rpow_ofNat,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  conv_rhs => rw [show ‖z‖ = (5:ℕ) * (‖z‖/5) by push_cast; ring, Real.exp_nat_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.add_one_le_exp (‖z‖/5)]) _

private theorem variation_bound (a : Air P r u) {K : Set X} (hK : IsCompact K)
    (sub : K ⊆ chamber) (B : ℝ) :
    ∃ D : ℝ, ∀ v : U, CBall 2 K v.uncurry B → ∀ z ∈ K, ‖dWeft .i u v z‖ ≤ D := by
  obtain ⟨C, c⟩ := exists_cBall (k := 2) hK (fun _ _ => seam_cd .i)
  obtain ⟨A, hA⟩ := a.ball
  obtain ⟨F, hf⟩ := post_global (m := 2)
    (f := fun p : ℝ × G × G => Reduced.vary p.1 p.2.1 p.2.2)
    (contDiff_iff_contDiffAt.mpr fun _ => Reduced.vary_cd contDiffAt_fst
      (contDiffAt_snd.fst) (contDiffAt_snd.snd)) (max C (max A B))
  let op (z : X) := fderiv ℝ (ein 0) (WJ.j2 (gland .i u) z)
  obtain ⟨D, hop⟩ : ∃ D, ∀ z ∈ K, ‖op z‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun z hz => by
      have jet : ContDiffAt ℝ 0 (WJ.j2 (gland .i u)) z :=
        WJ.j2_cd (gland_cd _ a.cd.contDiffAt) (by decide)
      have ein : ContDiffAt ℝ 1 (ein 0) (WJ.j2 (gland .i u) z) :=
        ein_cd contDiffAt_const contDiffAt_id
          (gland_det _ (a.good (a.through (sub hz))))
      exact ((ein.continuousAt_fderiv (by decide)).comp jet.continuousAt).continuousWithinAt
  refine ⟨D * F, fun v hv z hz => ?_⟩
  have dg : CBall 2 K (dGland .i u v) F := by
    rw [show dGland .i u v = fun z => Reduced.vary (seam .i z) (u.uncurry z) (v.uncurry z)
      from by ext; rw [dGland]; rfl]
    exact hf _ _ (c.prodMk (((hA.lower (by decide)).restrict (subset_univ _)).prodMk hv))
  rw [dWeft]
  exact ((op z).le_opNorm _).trans (mul_le_mul (hop z hz)
    ((ball_j2 (m := 0) dg).norm_le hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hop z hz)))

def fieldZone : Set X := {z | 0 < z 0 ∧ R z < 0.133}

private theorem zone_fut : fieldZone ⊆ wideFuture :=
  fun _ hz => ⟨hz.1, lt_trans (show R _ < 0.133 from hz.2) (by norm_num : (0.133:ℝ)<0.14)⟩

variable {h s : X → G} {v : U} {d : ℝ}

/-- Make the response compact; now allow the error to grow like eᵗ.
Only precision inside the support radius matters. -/
private theorem truncate (a : Air P r u) (hs : Weak.Inside (window P r) s)
    (hv : Response P u v s d) (hd : 0 < d) :
    ∃ p : X → G, ContDiff ℝ 2 p ∧ Weak.Inside fieldZone p ∧
      ∀ z ∈ fieldZone, R z ≤ 0.127 →
        ‖s z - Weak.lin 0 (gland .i u) p z‖ ≤ d * Real.exp (z 0) := by
  obtain ⟨φ, cd, -, one, zero⟩ := exists_contDiff_cutoff_of_isClosed
    ((isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le continuous_R continuous_const) :
        IsClosed ({z : X | z 0 ≤ 0} ∩ {z | R z ≤ 0.127}))
    ((isClosed_le continuous_const (continuous_apply 0)).union
      (isClosed_le continuous_const continuous_R) :
        IsClosed ({z : X | 1 ≤ z 0} ∪ {z | 0.132 ≤ R z}))
    (by
      simp only [Set.disjoint_left, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact fun z hz => not_or.mpr
        ⟨not_le.mpr (lt_of_le_of_lt hz.1 (by norm_num)),
          not_le.mpr (lt_of_le_of_lt hz.2 (by norm_num))⟩)
  let K := {z : X | z 0 ∈ Icc 0 1} ∩ {z | R z ≤ 0.127}
  have hk : IsCompact K := compact_box ..
  obtain ⟨A, ball⟩ := exists_cBall (k := 2) hk (fun _ _ => (cd.of_le (by decide)).contDiffAt)
  obtain ⟨V, vb⟩ := hv.bounded
  obtain ⟨B, post⟩ := post_global (m := 2) (f := fun x : ℝ × G => x.1 • x.2)
    (contDiff_fst.smul contDiff_snd) (max A V)
  have sub : K ⊆ chamber :=
    fun _ hz => le_trans (show R _ ≤ 0.127 from hz.2) (by norm_num : (0.127:ℝ) ≤ 0.133)
  obtain ⟨D, bound⟩ := variation_bound a hk sub B
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4*P) (D/d) / P)
  let t := n • P
  have both : 4*P < t ∧ D/d < t :=
    max_lt_iff.mp (by simpa [t] using (div_lt_iff₀ a.pos).mp hn)
  let x : X := tx t 0
  let q := Ground.curry (fun z => φ (z - x) • v.uncurry z)
  have eq : q.uncurry = _ := Ground.uncurry_curry _
  have qc : ContDiff ℝ 2 q.uncurry := by
    rw [eq]
    exact ((cd.of_le (by decide)).comp (contDiff_id.sub contDiff_const)).smul vb.contDiff
  let p := dGland .i u q
  let K' := {z : X | z 0 ∈ Icc P (t+1)} ∩ {z | R z ≤ 0.132}
  have sup : tsupport p ⊆ K' := by
    apply closure_minimal _ (compact_box ..).isClosed
    intro z hz
    have nz : φ (z - x) ≠ 0 ∧ v.uncurry z ≠ 0 := by
      contrapose! hz
      apply Function.notMem_support.mpr
      have qz : q.uncurry z = 0 := by
        rw [eq]
        exact smul_eq_zero.mpr (or_iff_not_imp_left.mpr hz)
      unfold p; rw [dGland, qz, Matrix.mulVec_zero, smul_zero]
    refine ⟨⟨le_of_not_gt (fun h => nz.2 (hv.early z h.le)), le_of_not_gt ?_⟩,
      show R z ≤ _ from le_of_not_gt ?_⟩
    · intro hz'
      exact nz.1 (zero.self_of_nhdsSet _ (.inl (by
        simpa [x] using (le_sub_iff_add_le'.mpr hz'.le))))
    · intro hz'
      exact nz.1 (zero.self_of_nhdsSet _ (.inr (by simpa [R, x, sp_sub] using hz'.le)))
  refine ⟨p, contDiff_iff_contDiffAt.mpr fun _ =>
    dGland_cd _ (a.cd.of_le (by decide)).contDiffAt qc.contDiffAt,
    ⟨(compact_box ..).of_isClosed_subset (isClosed_tsupport _) sup,
      sup.trans fun _ hz => ⟨lt_of_lt_of_le a.pos hz.1.1,
        lt_of_le_of_lt (show R _ ≤ 0.132 from hz.2) (by norm_num)⟩⟩,
    fun z hz hr => ?_⟩
  by_cases ht : z 0 ≤ t
  · have hp : p =ᶠ[𝓝 z] dGland .i u v := by
      have hi : ∀ᶠ y in 𝓝 (z-x), φ y = 1 :=
        one.filter_mono (nhds_le_nhdsSet
          (show z - x ∈ {z : X | z 0 ≤ 0} ∩ {z | R z ≤ 0.127} from
            ⟨by simpa [x] using ht, by simpa [x, R, sp_sub] using hr⟩))
      filter_upwards [(tendsto_id.sub_const x).eventually hi] with y hy
      exact dGland_congr _ rfl (by simp [eq, show φ (y-x) = 1 from hy])
    rw [Weak.lin, WJ.j2_congr hp, ← dWeft]
    exact (hv.error _ hz.2.le).trans (le_mul_of_one_le_right hd.le
      (Real.one_le_exp hz.1.le))
  have hot := (not_le.mp ht).le
  rw [hs.off_eq (fun hw => ht (le_trans hw.1.2.le both.1.le)), zero_sub, norm_neg]
  by_cases hs' : z ∈ tsupport p
  · have yk : z - x ∈ K := ⟨by
      simpa [x, add_comm t 1] using And.intro hot (sup hs').1.2,
      by simpa [x, R, sp_sub] using hr⟩
    let q' := Ground.curry (fun y => φ y • v.uncurry (y+x))
    have shift (s) : q (s + t) = q' s := by
      funext y
      unfold q q'; rw [Ground.curry, Ground.curry,
        show tx (s+t) y = tx s y + x by simp [x, ← tx_add], add_sub_cancel_right]
    have bb : CBall 2 K q'.uncurry B := by
      unfold q'; rw [Ground.uncurry_curry]
      exact post _ _ (ball.prodMk ((vb.comp_add_right x).restrict (subset_univ _)))
    have e := dWeft_shift .i (a.period.nsmul n) shift (a.good (a.through (sub yk)))
    rw [sub_add_cancel] at e
    rw [Weak.lin, show p = dGland .i u q from rfl, ← dWeft, e]
    exact (bound q' bb _ yk).trans
      ((div_le_iff₀' hd).mp ((both.2.le.trans hot).trans
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))))
  rw [Weak.lin_zero_at (notMem_tsupport_iff_eventuallyEq.mp hs'), norm_zero]
  exact mul_nonneg hd.le (Real.exp_pos _).le

private theorem green_zero (a : Air P r u) (inc : Incoming u h L)
    {p : X → G} (cd : ContDiff ℝ 2 p) (hi : Weak.Inside fieldZone p) :
    Integrable (fun z => h z ⬝ᵥ Weak.lin 0 (gland .i u) p z) ∧
      (∫ z, h z ⬝ᵥ Weak.lin 0 (gland .i u) p z) = 0 := by
  have hg : Weak.Healthy 2 fieldZone (gland .i u) :=
    ⟨fun _ _ => gland_cd _ (a.cd.of_le (by decide)).contDiffAt,
      fun _ hz => gland_det _ (a.good (a.through hz.2.le))⟩
  have hh : Weak.Reg 2 fieldZone h := fun _ hz =>
    (inc.reg _ (zone_fut hz)).of_le (by decide)
  constructor
  · apply Weak.Inside.integrable (hi.transfer (fun _ hp => by simp [Weak.lin_zero_at hp])) (n := 0)
    exact fun _ hz => ((hh _ hz).of_le (by decide)).dotProduct
      (Weak.lin_cd (hg.2 _ hz) (hg.1 _ hz) cd.contDiffAt)
  rw [Weak.integral_lin hg hh (fun _ _ => cd.contDiffAt) (.of_right hi)]
  have eq : ∀ z, p z ⬝ᵥ Weak.lin 0 (gland .i u) h z = 0 := by
    intro z
    by_cases hz : z ∈ fieldZone
    · rw [inc.lin _ (zone_fut hz) hz.2.le, dotProduct_zero]
    rw [hi.off_eq hz, zero_dotProduct]
  simp only [eq, integral_zero]

def Forward (P r : ℝ) (u : U) : Prop :=
  ∃ C > (0:ℝ), ∀ (s : X → G), ContDiff ℝ ∞ s → Weak.Inside (window P r) s →
    ∀ d : ℝ, 0 < d →
      (∀ z ∈ window P r ∩ chamber, jnorm 500 (Weak.D (gland .i u) s) z ≤ d) →
      ∃ v, Response P u v s (C*d)

theorem test_of_forward (a : Air P r u) (hf : Forward P r u) : Test P r u := by
  obtain ⟨C, c, sol⟩ := hf
  intro L l
  let A := 10 * L * C * Real.exp 1
  refine ⟨A * (∫ z : X, Real.exp (-‖z‖)), ?_⟩
  intro h inc s cs hs d hd b
  obtain ⟨v, hv⟩ := sol s cs hs d hd b
  obtain ⟨p, cd, hi, err⟩ := truncate a hs hv (mul_pos c hd)
  have st : Integrable (fun z => s z ⬝ᵥ h z) :=
    Weak.Inside.integrable (hs.post (fun _ hz => by simp [hz])) (n := 0)
      (fun _ hz => ((cs.of_le (by decide)).contDiffAt).dotProduct
        ((inc.reg _ (a.future hz)).of_le (by decide)))
  obtain ⟨pt, eq⟩ := green_zero a inc cd hi
  rw [← Real.norm_eq_abs, ← sub_zero (∫ z, s z ⬝ᵥ h z), ← eq, ← integral_sub st pt,
    mul_right_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (integrable_weight.const_mul _)
  apply ae_of_all
  intro z
  rw [dotProduct_comm (s z), ← dotProduct_sub]
  have nn : 0 ≤ A*d*Real.exp (-‖z‖) := by unfold A; positivity
  by_cases hz : z ∈ wideFuture
  · by_cases hr : 0.127 < R z
    · rw [inc.rim z hz hr, zero_dotProduct, norm_zero]
      exact nn
    have hr' := not_lt.mp hr
    have inside : z ∈ fieldZone := ⟨hz.1, lt_of_le_of_lt hr' (by norm_num)⟩
    have exp : Real.exp (-z 0) ≤ Real.exp 1 * Real.exp (-‖z‖) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have t : 0 < z 0 := inside.1
      have nz : ‖z‖ ≤ z 0 + 1 := by
        rw [show ‖z‖ = max ‖z 0‖ ‖sp z‖ by rw [← norm_tx, tx_sp], Real.norm_eq_abs, abs_of_pos t]
        exact max_le (le_add_of_nonneg_right zero_le_one)
          (((norm_le_rad _).trans hr').trans (by linarith only [t]))
      linarith only [nz]
    calc
      _ ≤ 10 * ‖h z‖ * ‖s z - Weak.lin 0 (gland .i u) p z‖ := by
        simpa using norm_dotProduct_le (h z) (s z - Weak.lin 0 (gland .i u) p z)
      _ ≤ 10 * (L * Real.exp (-2 * z 0)) * (C*d*Real.exp (z 0)) := by
        gcongr
        · exact inc.size z hz
        · exact err _ inside hr'
      _ = 10 * L * C * d * Real.exp (-z 0) := by
        rw [show -z 0 = -2 * z 0 + z 0 by ring, Real.exp_add]
        ring
      _ ≤ 10 * L * C * d * (Real.exp 1 * Real.exp (-‖z‖)) :=
        mul_le_mul_of_nonneg_left exp (by positivity)
      _ = _ := by unfold A; ring
  rw [hs.off_eq (fun hw => hz (a.future hw)),
    Weak.lin_zero_at (hi.off (fun hw => hz (zone_fut hw))),
    sub_zero, dotProduct_zero, norm_zero]
  exact nn

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir
