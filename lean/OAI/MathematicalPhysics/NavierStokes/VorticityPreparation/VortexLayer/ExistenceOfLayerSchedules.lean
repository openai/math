module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Scenario
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleWinding
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.HarmonicSynthesis
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.VenueForConstruction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.PrefixEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SynthMotion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexLayer.Unwind

open VortexWinding Set
open scoped Real ContDiff

variable {p : Param} {w : Single} {P : ℝ} {J : ℕ}

/-! ## Depth matching

Choose clock slots equally spaced; then $\log R$ is affine along the clock.
In the construction of the motion we use *forward winding time*, so the
actual schedule runs through the slots in reverse order.
-/

/-- Reference transverse scale for the circular chart. -/
def rootScale (p : Param) : ℝ := Real.sqrt p.κ

lemma rootScale_sq (p : Param) : rootScale p ^ 2 = p.κ := Real.sq_sqrt p.κ_pos.le

lemma rootScale_ge (p : Param) : 1 ≤ rootScale p :=
  Real.one_le_sqrt.mpr (one_le_two.trans p.two_κ)

lemma rootScale_pos (p : Param) : 0 < rootScale p :=
  one_pos.trans_le (rootScale_ge _)

lemma rootScale_le (p : Param) : rootScale p ≤ p.Rf :=
  calc
    _ ≤ rootScale p ^ 2 := le_self_pow₀ (rootScale_ge p) (by decide)
    _ = p.κ := rootScale_sq p
    _ ≤ _ := p.κ_P.trans p.P_Rf

/-- Target horizontal expansion compared to the root. -/
def targetScale (p : Param) : ℝ := p.R 0 / rootScale p

lemma targetScale_ge (p : Param) : 1 ≤ targetScale p :=
  (one_le_div (rootScale_pos p)).mpr ((rootScale_le p).trans (p.Rf_R zero_le_one))

lemma targetScale_le (p : Param) : targetScale p ≤ p.V := calc
  _ ≤ p.R 0 := div_le_self (p.R_pos _).le (rootScale_ge p)
  _ ≤ p.V := by
    rw [p.R_zero]
    simpa using Real.rpow_le_rpow_of_exponent_le
      (one_le_two.trans p.two_V) (by norm_num : (0.68 : ℝ) ≤ 1)

/-- Model fitted for the deepest node. -/
abbrev Fit (p : Param) (w : Single) (P : ℝ) (J : ℕ) :=
  w.Fit J P (targetScale p) (targetScale p)

/-- How much the flat horizontal scale requested in the schedule
exceeds that of winding level j. -/
def ratio (p : Param) (w : Single) (t : ℝ) (j : ℕ) : ℝ :=
  (p.R t / rootScale p) / (w.d : ℝ) ^ j

lemma ratio_pos (h : Fit p w P J) (t) (j) : 0 < ratio p w t j :=
  div_pos (div_pos (p.R_pos _) (rootScale_pos p)) (pow_pos (one_pos.trans_le h.d_one) _)

open PotentialSynthesis.Scene hiding node
open PotentialSynthesis.Scene renaming node → clock

/-- Alignment at every slot when we start winding from level l. -/
structure Aligned (p : Param) (w : Single) (P : ℝ) (J l N : ℕ) : Prop where
  N_pos : 0 < N
  end_eq : l + N = J
  match_ratio : ∀ i < N, ∀ t : ℝ, 1 - t ∈ Icc (clock N i) (clock N (i + 1)) →
    ratio p w t (l + i) ∈ Icc P⁻¹ (P ^ 2)

/-- Propagate bounds along a geometric sequence. -/
private lemma byEndpoints {x : ℕ → ℝ} {r a b : ℝ} {N : ℕ}
    (hx : ∀ i, 0 < x i) (step : ∀ i, x (i + 1) = x i * r)
    (start : x 0 ∈ Icc a b) (finish : x N ∈ Icc a b) :
    ∀ i ≤ N, x i ∈ Icc a b := by
  intro i hi
  rcases le_total 1 r with h | h
  · have mono : Monotone x := monotone_nat_of_le_succ fun n => by
      rw [step]; exact le_mul_of_one_le_right (hx n).le h
    exact ⟨start.1.trans (mono (Nat.zero_le i)), (mono hi).trans finish.2⟩
  · have anti : Antitone x := antitone_nat_of_succ_le fun n => by
      rw [step]; exact mul_le_of_le_one_right (hx n).le h
    exact ⟨finish.1.trans (anti hi), (anti (Nat.zero_le i)).trans start.2⟩

lemma aligned (h : Fit p w P J) : ∃ l N, Aligned p w P J l N := by
  have hi : 1 ≤ p.R 1 / rootScale p :=
    (one_le_div (rootScale_pos p)).mpr (by rw [p.R_one]; exact rootScale_le p)
  have hd : (1 : ℝ) < w.d := by exact_mod_cast h.d_ge
  have dp := one_pos.trans hd
  obtain ⟨l, ll, lr⟩ := exists_nat_pow_near hi hd
  have last : l < J := by
    have : p.R 1 / rootScale p < targetScale p :=
      div_lt_div_of_pos_right (p.strictAnti_R zero_lt_one) (rootScale_pos p)
    by_contra! hn
    exact (ll.trans_lt (this.trans_le h.d_pow.1)).not_ge (pow_le_pow_right₀ hd.le hn)
  let N := J - l
  have np : 0 < N := Nat.sub_pos_of_lt last
  have e : l + N = J := Nat.add_sub_of_le last.le
  refine ⟨l, N, np, e, ?_⟩
  have Pp := one_pos.trans_le h.one_le
  have dP := h.d_le_m.trans h.m_le
  have nodes : ∀ i ≤ N, ratio p w (1 - clock N i) (l + i) ∈ Icc P⁻¹ P := by
    refine byEndpoints (r := Real.exp (p.gamma * (N : ℝ)⁻¹) / w.d)
      (fun i => ratio_pos h _ _) ?_ ?_ ?_
    · intro i
      rw [sub_eq_iff_eq_add'.mp (node_sub _), ratio, ratio, Param.R, Param.R,
        sub_sub_cancel, sub_sub_cancel, mul_add, Real.exp_add, ← Nat.add_assoc, pow_succ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · rw [node_zero, sub_zero, Nat.add_zero, ratio]
      exact ⟨(inv_le_one_of_one_le₀ h.one_le).trans ((one_le_div (pow_pos dp l)).mpr ll),
        le_trans ((div_le_iff₀ (pow_pos dp l)).mpr (by simpa [pow_succ'] using lr.le)) dP⟩
    · rw [node_last np, sub_self, e]
      change targetScale p / (w.d : ℝ) ^ J ∈ Icc P⁻¹ P
      exact ⟨(le_div_iff₀ (pow_pos dp J)).mpr ((inv_mul_le_iff₀ Pp).mpr h.d_pow.2),
        ((div_le_one (pow_pos dp J)).mpr h.d_pow.1).trans h.one_le⟩
  intro i hi t ht
  have anti (j) : Antitone (fun s => ratio p w s j) := fun _ _ le =>
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (p.strictAnti_R.antitone le) (rootScale_pos p).le)
      (pow_pos dp j).le
  refine ⟨(nodes i hi.le).1.trans (anti _ (le_sub_comm.mp ht.1)),
    (anti _ (sub_le_comm.mp ht.2)).trans ?_⟩
  have hi' := (nodes (i + 1) hi).2
  rw [ratio, ← Nat.add_assoc, pow_succ, ← div_div] at hi'
  exact ((div_le_iff₀ dp).mp hi').trans
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left dP Pp.le)

/-! ## Seeding chart and advection -/

open LayerGeneration (Flat norm_zoom zoom hor_zoom)
open LayerGeneration.Layout (Shape region ax_eq axis)

/-- Flat label body of native depth sqrt(κ), model size 100.
Take the aperture a round disc (not tuned to any packet or spectator). -/
def body (p : Param) : Flat := ⟨100, rootScale p, fun x => 1 / 10 - ‖hor x‖⟩

lemma model (p : Param) :
    (body p).model = zoom (1000 * rootScale p)⁻¹ p.κ := by
  rw [Flat.model, Flat.w]
  change zoom (rootScale p * (100 : ℝ) ^ _)⁻¹ (rootScale p ^ 2) = _
  rw [rootScale_sq, mul_comm]
  have : (100 : ℝ) ^ (1.5 : ℝ) = 1000 := by pay []
  rw [this]

lemma aperture (p) : (body p).D = {x | ‖hor x‖ < 1 / 10} :=
  Set.ext fun x => show 0 < 1 / 10 - ‖hor x‖ ↔ _ from sub_pos

lemma inner (p) : (body p).D ⊆ ctube 1 1 := by
  rw [aperture]
  intro x hx
  have h := (show ‖hor x‖ < 1 / 10 from hx).le.trans (by norm_num : (1 : ℝ) / 10 ≤ 1)
  exact ⟨(PiLp.norm_apply_le (hor x) 0).trans h, (PiLp.norm_apply_le (hor x) 1).trans h⟩

lemma shape (p) : Shape (body p) where
  r := rootScale_pos p
  d := by change (0 : ℝ) < 100; norm_num
  region _ hx := ⟨((inner p) hx).1.trans (by norm_num), ((inner p) hx).2.trans (by norm_num)⟩
  open_D := by rw [aperture]; exact isOpen_lt hor.continuous.norm continuous_const
  periodic x k := by
    have : hor (period k) = 0 := by ext i; fin_cases i <;> simp
    simp [aperture, this]

lemma domain_eq (p) : (body p).dom = {x | ‖hor x‖ < 100 * rootScale p} := by
  have hp := rootScale_pos p
  ext x
  rw [Flat.dom, aperture, mem_ofPred, mem_ofPred, mem_ofPred, model,
    hor_zoom, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity)]
  ring_nf

/-- The chart for schedule time t; `F` describes a forward winding. -/
def chart (p : Param) (F : Motion) :=
  (body p).chart p.R (fun t x => F (1 - t) ((body p).place x))

lemma isChart (p : Param) (F : Motion) : IsChart (chart p F) (Icc 0 1) :=
  (shape p).chart
    (fun _ ht => one_le_two.trans (p.two_Rf.trans (p.Rf_R ht.2)))
    p.continuous_R.continuousOn
    (F.reparam (fun t => 1 - t) (contDiff_const.sub contDiff_id)) (fun _ _ _ => rfl)

lemma chart_motion (p : Param) (F : Motion) (t : ℝ) (x : R3) :
    HasDerivAt (fun u => (chart p F).F u x) (-F.velocity (1 - t) ((chart p F).F t x)) t := by
  simpa using! (F.hasDerivAt (1 - t) ((body p).place x)).scomp t ((hasDerivAt_id' t).const_sub 1)

/-! ## Slot chart estimate -/

/-- Physical chart before the step at level j. -/
def node (p : Param) (w : Single) (j : ℕ) (x : R3) : R3 :=
  (100 : ℝ) • w.chart j ((body p).model x)

lemma node_bound (h : Fit p w P J) {j} (hj : j ≤ J) {x} (hx : x ∈ (body p).dom) :
    ‖node p w j x‖ ≤ 100 * P := by
  rw [node, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using (h.toLaw.chart_jet 0 j hj _ (inner p hx)).norm_le

/-- Axis conversion identity. -/
lemma label_ax (h : Fit p w P J) (F : Motion) (t : ℝ) (j : ℕ) (v : R3) :
    (body p).model ((chart p F).ax t v) =
    w.axes j (zoom (ratio p w t j / 1000) ((ratio p w t j)⁻¹ ^ 2) v) := by
  have dp := one_pos.trans_le h.d_one
  have sp := rootScale_pos p
  have e : w.e = w.d := (h.iso rfl).symm
  rw [model, ax_eq]
  change zoom _ _ (axis (p.R t) v) = _
  apply Clasp.vec_ext <;>
    simp only [axis, ratio, LayerGeneration.zoom_0,
      LayerGeneration.zoom_1, LayerGeneration.third_zoom,
      Single.axes_fst, Single.axes_snd, Single.axes_thd, Single.Z, Single.m, e, mul_pow]
  · field_simp
  · field_simp
  · rw [← rootScale_sq]
    field_simp

/-- At aligned depth, the winding axes chart bound gives the bound
for this one position of the node in flat chart axes. -/
lemma node_jet (h : Fit p w P J) {j} (hj : j ≤ J) {t}
    (hr : ratio p w t j ∈ Icc P⁻¹ (P ^ 2))
    {x} (hx : x ∈ (body p).dom) (F : Motion) (k : ℕ) :
    JetBoundAt k 2 (100 * P ^ 3)⁻¹ (fun v => node p w j (x + (chart p F).ax t v)) 0
      (100 * P ^ 3) := by
  let r := ratio p w t j
  let L := zoom (r / 1000) (r⁻¹ ^ 2)
  have rp : 0 < r := ratio_pos h t j
  have hp := one_pos.trans_le h.one_le
  have hl : ‖L‖ ≤ P ^ 2 := by
    refine (norm_zoom ..).trans (max_le ?_ ?_) <;> pay [hp, hr.1, hr.2, rp]
  have ineq : ‖L‖ * (100 * P ^ 3)⁻¹ ≤ P⁻¹ := by pay [hp, hl]
  have jet : JetBoundAt k 2 P⁻¹ (fun u => w.chart j ((body p).model x + w.axes j u)) (L 0) P := by
    rw [map_zero]
    exact h.chart_jet _ _ hj _ (inner p hx)
  simp only [node, map_add, label_ax h F t j]
  refine ((jet.precomp L ineq).const_smul (100 : ℝ)).weaken ?_
  norm_num
  pay [h.one_le]

/-- During a synthesis slot, the position is a single (bounded) reference-motion slice
applied to the node. -/
lemma slot_jet (h : Fit p w P J) {j} (hj : j ≤ J) {t}
    (hr : ratio p w t j ∈ Icc P⁻¹ (P ^ 2))
    {F G : Motion} {Q τ : ℝ} (hq : 100 * P ≤ Q) (hb : G.Bound Q)
    (he : ∀ y ∈ (body p).dom, (chart p F).F t y = G τ (node p w j y))
    {x} (hx : x ∈ (body p).dom) (k : ℕ) :
    JetBoundAt k 2 (Q ^ 22)⁻¹ (fun v => (chart p F).F t (x + (chart p F).ax t v)) 0 (Q ^ 22) := by
  refine (LocalizedVorticity.Lens.Depth.jet_post ?_ hb τ (node_jet h hj hr hx F k) ?_ ?_).congr ?_
    <;> try pay [h.one_le, hq]
  have c : ContinuousAt (fun v => x + (chart p F).ax t v) 0 :=
    continuousAt_const.add (chart p F |>.ax t).continuous.continuousAt
  have eqn : Set.EqOn ((chart p F).F t) (fun y => G τ (node p w j y)) (body p).dom := fun y => he y
  exact c.eventually (eqn.eventuallyEq_of_mem ((shape p).open_dom.mem_nhds (by simpa using hx)))

open PotentialSynthesis Metric Motion

variable {l N : ℕ} {D : Device}

/-! ## Synthesizing the slots -/

/-- A plan in Euclidean space. Workspace: ball of radius W. -/
def Plan (p : Param) (B ε : ℝ) : Prop :=
  1 ≤ B ∧ ∃ (W : ℝ) (c : Chart) (G : Motion),
    1 ≤ W ∧ W ≤ B ∧
    c.dom = (body p).dom ∧ c.per = p.κ⁻¹ ∧ c.R = p.R ∧
    ChartBound c (Icc 0 1) B ∧
    (∀ t ∈ Icc 0 1, ∀ x ∈ c.dom, ‖c.F t x‖ ≤ W - 1 ∧
      HasDerivAt (fun u => c.F u x) (G.velocity t (c.F t x)) t) ∧
    G.VelBound B ∧ G.SupportedIn (ball 0 (8 * W)) ∧
    ∃ v, IsScore G envelope (ball 0 (8 * W)) (BasicOn (ball 0 W)) B ε v

def work (P : ℝ) := 1000 * P

/-- Motion we want synthesized (in actual size rather than model coordinates). -/
def step (w : Single) (j : ℕ) := (w.step j).dilate 100

/-- Reference motion after synthesis. -/
def run (w : Single) (D : Device) (l i : ℕ) := D.refMotion (step w (l + i))

/-- Chain of reference motions. -/
def tour (w : Single) (D : Device) (l N : ℕ) :=
  Motion.chain (clock N) (run w D l) N

/-- Set up the wound body, then play the tour. -/
def scene (w : Single) (D : Device) (l N : ℕ) : Motion :=
  (((w.roll l).dilate 100).freeze 0).trans (tour w D l N)

lemma step_supp (h : Fit p w P J) {j} (hj : j < J) :
    (step w j).SupportedIn (ball 0 (400 * P)) := by
  refine ((h.supp j hj.le).dilate_ball (by norm_num : (0 : ℝ) < 100)).mono
    (ball_subset_ball ?_)
  rw [← mul_assoc]
  rw [show (100 : ℝ) * 4 = 400 by norm_num]
  exact mul_le_mul_of_nonneg_left (h.toLaw.L_pow_le hj) (by norm_num)

lemma step_input (h : Fit p w P J) {j} (hj : j < J) :
    Device.Input (work P) (work P) (step w j) := by
  have pp := one_pos.trans_le h.one_le
  unfold work
  refine ⟨(h.move j).dilate 100, (step_supp h hj).mono (ball_subset_ball ?_), ?_⟩
  · gcongr; norm_num
  · rw [mul_comm]
    exact (h.bound j hj.le).dilate (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Cost of a single synthesis step; we'll raise this to the 22nd power
for the finished Euclidean bound. -/
def cost (D : Device) (P : ℝ) :=
  D.L * (work P) ^ synthExp

structure Setup (p : Param) (w : Single) (P : ℝ) (J l N : ℕ) (D : Device) : Prop where
  fit : Fit p w P J
  align : Aligned p w P J l N
  good : D.Good synthExp (work P) (work P) (work P) (work P)

namespace Setup

variable (s : Setup p w P J l N D)
include s

lemma index_lt {i} (hi : i < N) : l + i < J := by rw [← s.align.end_eq]; omega

lemma spec {i} (hi : i < N) :
    Device.Spec synthExp (work P) (work P) (work P) (work P) D.L D.ε
      (step w (l + i)) (run w D l i) (D.wave (step w (l + i))) :=
  s.good.spec (step_input s.fit (s.index_lt hi))

lemma running : Motion.IsChain (clock N) (run w D l) N where
  lt i _ := node_lt s.align.N_pos i
  move _ hi := (s.spec hi).move

lemma pace : ∀ i < N, (clock N (i + 1) - clock N i)⁻¹ ≤ P := by
  intro i _
  have nj : N ≤ J := by rw [← s.align.end_eq]; omega
  rw [node_sub, inv_inv]
  exact (Nat.cast_le.mpr nj).trans s.fit.J_le

lemma work_one : 1 ≤ work P :=
  one_le_mul_of_one_le_of_one_le (by norm_num) s.fit.one_le

lemma funded : work P ≤ cost D P := calc
  _ ≤ (work P) ^ synthExp := le_self_pow₀ s.work_one synthExp_pos.ne'
  _ ≤ cost D P := le_mul_of_one_le_left
    (pow_nonneg (zero_le_one.trans s.work_one) _) s.good.one_le

lemma cost_one : 1 ≤ cost D P := s.work_one.trans s.funded

lemma big : 100 * P ≤ cost D P := le_trans (by unfold work; pay [s.fit.one_le]) s.funded

lemma step_node {x} (hx : x ∈ (body p).dom) {i} (hi : i < N) :
    run w D l i 1 (node p w (l + i) x) = node p w (l + i + 1) x := by
  have hp := inner p hx
  have ne : (100 : ℝ) ≠ 0 := by norm_num
  rw [(s.spec hi).endpoint, step, Motion.dilate_apply _ ne, node, inv_smul_smul₀ ne,
    s.fit.toBase.step_chart _ hp, node]

lemma nodes {x} (hx : x ∈ (body p).dom) (t : ℝ) {i} (hi : i ≤ N) :
    Motion.endpoints (run w D l) i t (((w.roll l).dilate 100) 0 ((body p).place x)) =
      node p w (l + i) x := by
  induction i with
  | zero =>
    have ne : (100 : ℝ) ≠ 0 := by norm_num
    change Motion.endpoints _ 0 t (((w.roll l).dilate 100) 0
      ((100 : ℝ) • volumeCoordinates ((body p).model x))) = _
    rw [Motion.dilate_apply _ ne, inv_smul_smul₀ ne,
      s.fit.toBase.roll_volumeCoordinates _ _ (inner p hx)]
    rfl
  | succ i ih =>
    rw [Motion.endpoints, Motion.trans_apply, Motion.freeze_apply, ih (Nat.le_of_succ_le hi)]
    exact s.step_node hx hi

/-- Position as *one* reference motion applied to a node of acceptable depth. -/
lemma slot {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (i : ℕ) (τ : ℝ), i < N ∧ ratio p w t (l + i) ∈ Icc P⁻¹ (P ^ 2) ∧
      ∀ x ∈ (body p).dom, (chart p (scene w D l N)).F t x =
        run w D l i τ (node p w (l + i) x) := by
  obtain ⟨i, hi, ht'⟩ := node_cases s.align.N_pos (t := 1 - t)
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨i, ((1 - t) - clock N i) / (clock N (i + 1) - clock N i), hi,
    s.align.match_ratio _ hi _ ht', ?_⟩
  intro x hx
  change scene w D l N (1 - t) ((body p).place x) = _
  rw [scene, Motion.trans_apply, Motion.freeze_apply, tour, s.running.on hi ht',
    Motion.trans_apply, Motion.slot_apply, s.nodes hx _ hi.le]

/-- Room control via the device's radial tracking. (We couldn't just
use the single-step cost, which involves arbitrarily larger factors.) -/
lemma image {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x} (hx : x ∈ (body p).dom) :
    ‖(chart p (scene w D l N)).F t x‖ ≤ work P - 1 := by
  obtain ⟨i, τ, hi, -, he⟩ := s.slot ht
  have j := s.index_lt hi
  have mem : node p w (l + i) x ∈ ball 0 (400 * P) := by
    rw [mem_ball, dist_zero_right]
    exact (node_bound s.fit j.le hx).trans_lt (by linarith only [s.fit.one_le])
  have hm := (step_supp s.fit j).mapsTo τ mem
  rw [mem_ball, dist_zero_right] at hm
  rw [he x hx]
  have rad := (abs_le.mp ((s.spec hi).radial τ (node p w (l + i) x))).2.trans
    (inv_le_one_of_one_le₀ s.work_one)
  exact (sub_le_iff_le_add.mp rad).trans ((add_le_add_right hm.le 1).trans (by
    unfold work; linarith only [s.fit.one_le]))

lemma chartBound :
    ChartBound (chart p (scene w D l N)) (Icc 0 1) (cost D P ^ 22) where
  toIsChart := isChart p _
  one := one_le_pow₀ s.cost_one
  gev := by
    intro t ht x hx k
    obtain ⟨i, τ, hi, hr, he⟩ := s.slot ht
    exact slot_jet s.fit (s.index_lt hi).le hr s.big (s.spec hi).bound he hx k

lemma score : ∃ v, IsScore (tour w D l N).reverse envelope (ball 0 (8 * work P))
    (BasicOn (ball 0 (work P))) (cost D P ^ 22) (D.ε * P) v := by
  have qp := one_pos.trans_le s.cost_one
  have qp' := mul_pos qp (one_pos.trans_le s.fit.one_le)
  have g := (ScoreOn.chain s.running (fun _ hi => (s.spec hi).score)
    qp s.good.nonneg s.fit.one_le s.pace (zero_mem_BasicOn _) (fun c _ => smul_mem_BasicOn c)).1
  rw [node_zero, node_last s.align.N_pos] at g
  refine ⟨_, (g.back profile_envelope.symm qp' (fun v hv => ?_)).mono qp' ?_ le_rfl⟩
  · simpa using smul_mem_BasicOn (-1) hv
  · change cost D P * P ≤ cost D P ^ 22
    pay [s.big, s.fit.one_le]

lemma vel : (tour w D l N).reverse.VelBound (cost D P ^ 22) := by
  have qp := one_pos.trans_le s.cost_one
  have q3 : 0 < 8 * cost D P ^ 3 := by positivity
  have qp' := mul_pos q3 (one_pos.trans_le s.fit.one_le)
  have g := IsChain.playVel s.running (fun _ hi => (s.spec hi).bound.velBound)
    q3 s.fit.one_le s.pace
  refine (VelBound.playBack g qp' 0 1).mono qp' ?_
  change 8 * cost D P ^ 3 * P ≤ cost D P ^ 22
  pay [s.big, s.fit.one_le]

lemma plan : Plan p (cost D P ^ 22) (D.ε * P) := by
  refine ⟨one_le_pow₀ s.cost_one, work P, chart p (scene w D l N), (tour w D l N).reverse,
    s.work_one, s.funded.trans (le_self_pow₀ s.cost_one (by decide)),
    rfl, congrArg Inv.inv (rootScale_sq p), rfl, s.chartBound, ?_, s.vel,
    (Motion.supportedIn_chain (fun _ hi => (s.spec hi).supp)).reverse, s.score⟩
  intro t ht x hx
  refine ⟨s.image ht hx, ?_⟩
  rw [Motion.velocity_reverse]
  have hm := chart_motion p (scene w D l N) t x
  rw [scene, Motion.velocity_freeze_trans] at hm
  exact hm

end Setup

end VorticityPreparation.VortexLayer.Unwind

namespace VorticityPreparation.VortexLayer.Unwind

open PotentialSynthesis Set Metric Filter
open scoped ContDiff Topology

/-! ## Periodization and pulse budget -/

def period (W : ℝ) := 32 * W

def tile (W : ℝ) (f : Field) : Field :=
  fun t => periodize (period W) (f t)

variable {W B ε : ℝ} {p : Param}

/-- Fits the periodization box with a margin. -/
structure Localized (W : ℝ) (f : Field) : Prop where
  pos : 0 < W
  supp (t : ℝ) : Function.support (f t) ⊆ closedBall 0 (8 * W)

namespace Localized

variable {f g : Field} (hf : Localized W f)
include hf

lemma sub (hg : Localized W g) : Localized W (f - g) :=
  ⟨hf.pos, fun t => (Function.support_sub (f t) (g t)).trans
    (union_subset (hf.supp t) (hg.supp t))⟩

lemma period_pos : 0 < period W := mul_pos (by norm_num) hf.pos
lemma width : 8 * W < period W / 2 := by unfold period; linarith only [hf.pos]

lemma compactSupport (t : ℝ) : HasCompactSupport (f t) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) (hf.supp t)

lemma tile_sub (hg : Localized W g) (t : ℝ) :
    tile W (f - g) t = tile W f t - tile W g t :=
  periodize_sub hf.period_pos (hf.compactSupport t) (hg.compactSupport t)

lemma agree (t : ℝ) {x : R3} (hx : ‖x‖ ≤ W) :
    tile W f t x = f t x :=
  periodize_of_norm hf.period_pos (hf.supp t) (hx.trans_lt (by unfold period; linarith [hf.pos]))

lemma regular (h : ContDiff ℝ ∞ (Function.uncurry f)) (I : Set ℝ) :
    CxPer ∞ (period W) (tile W f) I :=
  ⟨SpatialContDiffOn.periodize (cxOn_of_contDiff h) hf.period_pos hf.width (fun t _ => hf.supp t),
   fun _ _ => isPer_periodize _ _⟩

lemma div {t : ℝ} (h : coordDivergence (f t) = 0) : coordDivergence (tile W f t) = 0 := by
  rw [tile, coordDivergence_periodize hf.period_pos hf.width (hf.supp t), h, periodize_zero]

lemma jet {k : ℕ} {A : ℝ}
    (h : ∀ z, JetBoundAt k 2 B⁻¹ (Function.uncurry f) z A) (t : ℝ) :
    JetBoundOn k 2 B⁻¹ (tile W f t) univ A :=
  fun x _ => (periodize_jetNorm_joint hf.period_pos hf.width hf.supp h (t, x)).slice_right

end Localized

/-- Turning a plan into a periodic schedule. -/
lemma deliver {K : ℝ} (h : Plan p B ε) (he : ε ≤ 1) (hk : 32 * B ≤ K) :
    ∃ s : Schedule, (∀ prec, ε ≤ prec → s.OK p K prec) ∧ s.Harmonic K := by
  obtain ⟨hb, W, c, G, hw, hwb, hdom, hper, hd, hc, hm, hv, hs, w, score⟩ := h
  let s : Schedule := ⟨period W, W, tile W G.velocity, c, tile W w⟩
  have bp := one_pos.trans_le hb
  have big : B ≤ K := (le_mul_of_one_le_left bp.le (by norm_num : (1 : ℝ) ≤ 32)).trans hk
  have inv := inv_anti₀ bp big
  have wp := one_pos.trans_le hw
  have localize {f : Field} (h : ∀ t x, x ∉ ball 0 (8 * W) → f t x = 0) : Localized W f :=
    ⟨wp, fun t x hx => ball_subset_closedBall (by_contra fun hn => hx (h t x hn))⟩
  have lv : Localized W G.velocity := localize fun t _ => hs.velocity t
  have lw := localize score.support
  have Hjet k t : JetBoundOn k 2 B⁻¹ (s.H t) univ B := lv.jet (hv k) t
  have err k t : JetBoundOn k 2 B⁻¹ (s.H t - s.h t) univ ε := by
    have j := (lv.sub lw).jet (score.error k) t
    rw [lv.tile_sub lw] at j
    exact j
  refine ⟨s, fun prec hprec => {
    r_one := hw
    room := show W ≤ 32 * W / 10 by linarith only [wp]
    cost := (mul_le_mul_of_nonneg_left hwb (by norm_num : (0 : ℝ) ≤ 32)).trans hk
    dom := hdom.trans (domain_eq p)
    per := hper
    depth := hd
    chart := ⟨hc.toIsChart, hb.trans big,
      fun t ht x hx k => ((hc.gev _ ht _ hx k).shrink inv).weaken big⟩
    image := fun t ht x hx => (hm t ht x hx).1
    motion := ?_
    H_reg := lv.regular G.smooth_velocity _
    H_div := fun t _ => lv.div (G.coordDivergence_velocity t)
    H_jet := fun t _ k => ((Hjet k t).shrink inv).weaken big
    h_reg := lw.regular score.smooth _
    h_div := fun t _ => lw.div (score.solenoidal t)
    error := ?_
  }, ?_⟩
  · intro t ht x hx
    have e : s.H t (s.c.F t x) = G.velocity t (s.c.F t x) :=
      lv.agree _ ((hm t ht x hx).1.trans (sub_le_self _ (by norm_num)))
    rw [e]
    exact (hm t ht x hx).2.hasDerivWithinAt
  · intro t _ k
    rw [← neg_sub]
    exact (((err k t).neg).shrink inv).weaken hprec
  · refine ⟨profile_envelope, bp.trans_le big,
      (score.pulsed.map (periodize _) (periodize_smul _)).mono bp big, ?_, ?_⟩
    · intro t
      obtain ⟨i, d, eq⟩ := score.allowed t
      refine ⟨i, d, fun x hx => ?_⟩
      exact (lw.agree t (mem_ball_zero_iff.mp hx).le).trans (eq hx)
    · intro t x
      rw [show s.h t = s.H t - (s.H t - s.h t) by abel]
      exact ((Hjet 0 t x trivial).sub (err 0 t x trivial)).norm_le.trans
        (by linarith only [he, hb, hk])

/-! ## Subpower costs -/

open Analysis.AsymptoticField

section Costs
variable [Scale]

/-- With winding and synthesis we can achieve rapid precision at
sub-power cost. The only growth requirement is that the target winding depth
is polynomial. -/
lemma slow_plan
    (q : RepresentativeSequence Param) (hp : PolyGrowth (fun i => targetScale (q i))) :
    ∃ B ε : RepresentativeSequence ℝ, B ≼ 1 ∧ Rapid ε ∧ Ev i, Plan (q i) (B i) (ε i) := by
  let target i := targetScale (q i)
  obtain ⟨w, J, P, hP, hfit⟩ := VortexWinding.exists_coil target target
    (Eventually.of_forall (fun _ => targetScale_ge _)) (Eventually.of_forall (fun _ => le_rfl)) hp
  let W i := work (P i)
  have hw : W ≼ 1 := SoftCost.mul (Growth.const (1000 : ℝ)) hP
  have one : Ev i, 1 ≤ W i := by
    filter_upwards [hfit] with i hi
    exact one_le_mul_of_one_le_of_one_le (by norm_num) hi.one_le
  obtain ⟨D, L, E, good⟩ := synthesis W W W W
    (one.mono fun _ h => ⟨h, le_rfl, le_rfl, le_rfl, le_rfl⟩)
    (hw.trans_polyGrowth PolyGrowth.one)
  refine ⟨fun i => (cost (D i) (P i)) ^ 22, fun i => (D i).ε * P i,
    SoftCost.pow (SoftCost.mul L (SoftCost.pow hw synthExp)) _,
    E.mul (hP.trans_polyGrowth PolyGrowth.one), ?_⟩
  filter_upwards [hfit, good] with i h g
  obtain ⟨l, N, a⟩ := aligned h
  exact (Setup.mk h a g).plan

omit [Scale] in
lemma lift_power {x y a : ℝ} (hx : 1 ≤ x) (hy : 0 < y)
    (h : x ≤ y ^ a) (b : ℝ) : x ^ b ≤ y ^ (a * max b 0) := by
  rw [Real.rpow_mul hy.le]
  exact (Real.rpow_le_rpow_of_exponent_le hx (le_max_left b 0)).trans
    (Real.rpow_le_rpow (zero_le_one.trans hx) h (le_max_right ..))

/-- Finish for sequences with scale parameter ceiling G. -/
lemma eventual_slot (q : RepresentativeSequence Param) (d m : ℝ)
    (hv : ∀ i, (q i).V ≤ (q i).G ^ d)
    (hq : ∀ i, 2 ≤ (q i).G ∧ Scale.n i = ⌈(q i).G⌉₊) :
    Ev i, ∃ s : Schedule,
      s.OK (q i) (q i).geom ((q i).V ^ (-m)) ∧ s.Good (q i) ∧ s.Harmonic (q i).geom := by
  let a := max d 0
  have ha (i) : (q i).V ≤ scalePower a i := by
    have hi : (q i).G ≤ (Scale.n i : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one, (hq i).2]; exact Nat.le_ceil _
    apply (hv i).trans
    simpa only [one_mul] using! lift_power (one_le_two.trans (hq i).1) (Scale.pos i) hi d
  have hp : PolyGrowth (fun i => targetScale (q i)) := by
    refine polyGrowth_iff_le_scalePower.mpr ⟨a, Eventually.of_forall (fun i => ?_)⟩
    rw [Real.norm_of_nonneg (zero_le_one.trans (targetScale_ge _))]
    exact (targetScale_le _).trans (ha i)
  obtain ⟨B, ε, hB, he, h⟩ := slow_plan q hp
  have pay : Ev i, 32 * B i ≤ (q i).geom := by
    unfold Param.geom
    growth [hB, (ceil_growth hq).2, holds_of_all fun i => (hq i).1]
  have pre (w : ℝ) : Ev i, ε i ≤ (q i).V ^ (-w) := by
    filter_upwards [rapid_iff_le_scalePower.mp he (-(a * max w 0))] with i rapid
    refine ((le_abs_self _).trans rapid).trans ?_
    rw [scalePower_neg, Pi.inv_apply, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (lift_power (one_le_two.trans (q i).two_V)
      (Scale.pos i) (ha i) w)
  filter_upwards [pay, h, pre 0, pre 2, pre m] with i paid plan one sq wish
  obtain ⟨s, ok, harm⟩ := deliver plan (by simpa using one) paid
  exact ⟨s, ok _ wish, ok _ (by simpa [Real.rpow_neg (q i).V_pos.le] using sq), harm⟩

end Costs
end VorticityPreparation.VortexLayer.Unwind

namespace VorticityPreparation.VortexLayer

open Analysis.AsymptoticField Filter

public theorem scheduleAPI : ScheduleAPI where
  exists_schedule d m := by
    obtain ⟨C, h⟩ := polynomial (fun _ => 2) Param.G (fun _ _ => le_rfl)
      (P := fun p => p.V ≤ p.G ^ d)
      (Q := fun p => ∃ s : Schedule, s.OK p p.geom (p.V ^ (-m)) ∧ s.Good p ∧ s.Harmonic p.geom)
      (fun q hp _ hc => Unwind.eventual_slot q d m hp hc)
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ C)] with G hG
    rintro p rfl
    exact h p hG

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
