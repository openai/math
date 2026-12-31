module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel.Means
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereSky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin.Hodge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Homogeneous model calculations in the closed wedge

Assembly of `CircleAPI`. Use a small calculus of symbols `Ray` for the
polarization integral, applying naturality of the order-zero mean
and the derivative rule (`Angular.aloft_pd_open`).

* Electric curvature calculation and boundary formula, assuming
  that the radial potential `span` is a wave ramp. (We'll prove
  the wave ramp property for the angular case below.)
* TT plane-wave term and linearized curvature duality.
* Regularity at null faces after division.
* Radial potential identity.
* Final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter NP.Alt
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : V 3 → E} {C : V 3 → F} {z : V 4}

lemma map_pd2 {f : V 4 → E} (hf : ContDiffAt ℝ 2 f z)
    (T : E →L[ℝ] F) (i j) :
    pd i (pd j (fun x => T (f x))) z = T (pd i (pd j f) z) := by
  have e : pd j (fun x => T (f x)) =ᶠ[𝓝 z] fun x => T (pd j f x) := by
    filter_upwards [hf.eventually (by decide)] with x hx
    exact pd_clm_comp _ (hx.differentiableAt (by decide))
  exact e.pd_eq.trans (pd_clm_comp _ ((hf.pd j (by decide)).differentiableAt one_ne_zero))

def take (d : ℕ) (z : V 4) (B : V 3 → E) : E :=
  match d with
  | 0 => aloft B z
  | 1 => pd 0 (aloft B) z
  | _ + 2 => pd 0 (pd 0 (aloft B)) z

/-- `b` is the order-`d` (through order 2) reading of angular data `B` at
the point. We only combine readings of a fixed order; `Ray.eq` then
allows equality checks sitewise on the sphere. -/
def Ray (d : ℕ) (_ : z ∈ closedWedge) (b : E) (B : V 3 → E) : Prop :=
  Angular 4 B ∧ b = take d z B

variable [CompleteSpace E] [CompleteSpace F] [Seeley.Theory]

lemma Angular.safe (h : Angular 4 B) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ 2 (aloft B) z :=
  h.aloft_cd (k := 2) le_rfl hz

lemma take_map (d : ℕ) (hz : z ∈ closedWedge)
    (h : Angular 4 B) (g : Angular 4 C)
    (T : E →L[ℝ] F) (he : ∀ n, rad n = 1 → T (B n) = C n) :
    T (take d z B) = take d z C := by
  have f := h.safe hz
  have hc := g.safe hz
  have t := T.contDiff.contDiffAt.comp z f
  have e : EqOn (fun x => T (aloft B x)) (aloft C) wedge :=
    fun _ hw => h.map_aloft g (wedge_closed hw) T he
  match d with
  | 0 => exact h.map_aloft g hz T he
  | 1 =>
    rw [take, take, ← pd_clm_comp T (f.differentiableAt (by decide))]
    exact pd_closed hz (t.of_le (by decide)) (hc.of_le (by decide)) e _
  | _ + 2 =>
    rw [take, take, ← map_pd2 f]
    exact pd2_closed hz t hc e _ _

namespace Ray

variable {d : ℕ} {hz : z ∈ closedWedge} {b : E}

lemma map (h : Ray d hz b B) (T : E →L[ℝ] F) :
    Ray d hz (T b) (fun n => T (B n)) := by
  have g : Angular 4 (fun n => T (B n)) :=
    fun n hn => T.contDiff.contDiffAt.comp n (h.1 n hn)
  exact ⟨g, (congrArg T h.2).trans (take_map d hz h.1 g T fun _ _ => rfl)⟩

lemma pair (h : Ray d hz b B) {c} (g : Ray d hz c C) :
    Ray d hz (b, c) (fun n => (B n, C n)) := by
  have k : Angular 4 (fun n => (B n, C n)) :=
    fun n hn => (h.1 n hn).prodMk (g.1 n hn)
  refine ⟨k, Prod.ext ?_ ?_⟩
  · exact h.2.trans (take_map d hz k h.1 (.fst ..) fun _ _ => rfl).symm
  · exact g.2.trans (take_map d hz k g.1 (.snd ..) fun _ _ => rfl).symm

lemma eq (h : Ray d hz b B) {b' B'} (g : Ray d hz b' B')
    (he : ∀ n, rad n = 1 → B n = B' n) : b = b' := by
  rw [h.2, g.2]
  exact take_map d hz h.1 g.1 (.id ..) he

lemma add (h : Ray d hz b B) {b' B'} (g : Ray d hz b' B') :
    Ray d hz (b + b') (fun n => B n + B' n) :=
  (h.pair g).map (ContinuousLinearMap.fst ℝ E E + .snd ..)

lemma sub (h : Ray d hz b B) {b' B'} (g : Ray d hz b' B') :
    Ray d hz (b - b') (fun n => B n - B' n) :=
  (h.pair g).map (ContinuousLinearMap.fst ℝ E E - .snd ..)

lemma smul (r : ℝ) (h : Ray d hz b B) : Ray d hz (r • b) (fun n => r • B n) :=
  h.map (r • .id ℝ E)

lemma mul (r : ℝ) {b : ℝ} {B} (h : Ray d hz b B) : Ray d hz (r * b) (fun n => r * B n) :=
  h.smul r

lemma div {b : ℝ} {B} (h : Ray d hz b B) (r : ℝ) :
    Ray d hz (b / r) (fun n => B n / r) := by
  simpa only [inv_mul_eq_div] using h.mul r⁻¹

lemma zero : Ray d hz (0 : E) (fun _ => 0) :=
  have k : Angular 4 (fun _ => (0 : E)) := fun _ _ => contDiffAt_const
  ⟨k, take_map d hz k k 0 (fun _ _ => rfl)⟩

lemma vanishes (h : Ray d hz b B) (he : ∀ n, rad n = 1 → B n = 0) :
    b = 0 :=
  h.eq zero he

lemma sum {ι : Type} [Fintype ι] {b : ι → E} {B : ι → V 3 → E}
    (h : ∀ i, Ray d hz (b i) (B i)) :
    Ray d hz (∑ i, b i) (fun n => ∑ i, B i n) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E) (hz := hz) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma entry {b : Mat 4 4} {B} (h : Ray d hz b B) (i j) :
    Ray d hz (b i j) (fun n => B n i j) :=
  h.map (entryL i j)

end Ray

omit [CompleteSpace E] [Seeley.Theory] in
lemma Angular.ray (h : Angular 4 B) (hz : z ∈ closedWedge) :
    Ray 0 hz (aloft B z) B :=
  ⟨h, rfl⟩

omit [CompleteSpace E] [Seeley.Theory] in
lemma Angular.low (h : Angular 6 B) : Angular 4 B := h.lower (by decide)

lemma Angular.first (h : Angular 6 B) (hz : z ∈ closedWedge) (i) :
    Ray 1 hz (pd i (aloft B) z) (tilt i B) :=
  have g := h.low.tilted i
  ⟨g, at_closed hz
    (((h.low.safe hz).pd i (m := 1) (by decide)).continuousAt)
    (((g.safe hz).pd 0 (m := 1) (by decide)).continuousAt)
    (fun _ hw => h.aloft_pd_open hw i)⟩

lemma Angular.second (h : Angular 6 B) (hz : z ∈ closedWedge) (i j) :
    Ray 2 hz (pd i (pd j (aloft B)) z) (tilt i (tilt j B)) := by
  have g := h.tilted j
  have k := g.tilted i
  have step {U : V 3 → E} (f : Angular 6 U) (i j) :
      pd i (pd j (aloft U)) z = pd i (pd 0 (aloft (tilt j U))) z :=
    pd_closed hz ((f.low.safe hz).pd j (by decide)) (((f.tilted j).low.safe hz).pd 0 (by decide))
      (fun _ hw => f.aloft_pd_open hw j) i
  rw [step h, pd_comm (g.low.safe hz), step g]
  exact ⟨k.low, rfl⟩

lemma Angular.ramp_second (h : Angular 4 B) (hw : z ∈ wedge) (i j) :
    Ray 0 (wedge_closed hw) (pd i (pd j (ramp B)) z) (tilt i (tilt j B)) := by
  have step {U : V 3 → E} (f : Angular 4 U) (i j) :
      pd i (pd j (ramp U)) z = pd i (pd 0 (ramp (tilt j U))) z :=
    Filter.EventuallyEq.pd_eq (Eventually.mono (isOpen_wedge.mem_nhds hw) fun _ hx => f.ramp_pd hx j)
  have g := h.tilted j
  rw [step h, pd_comm (g.ramp_cd (k := 2) hw), step g,
      ← L, ← aloft_wedge _ hw]
  exact (g.tilted i).ray _

lemma Angular.second_extended (h : Angular 4 B) (hz : z ∈ closedWedge)
    {f : V 4 → E} (hc : ContDiffAt ℝ 2 f z) (e : EqOn f (ramp B) wedge) (i j) :
    Ray 0 hz (pd i (pd j f) z) (tilt i (tilt j B)) := by
  have g := (h.tilted j).tilted i
  refine ⟨g, at_closed hz
    (((hc.pd j (m := 1) (by decide)).pd i (m := 0) (by decide)).continuousAt)
    ((g.safe hz).continuousAt)
    (fun _ hw => ?_)⟩
  have t := e.eventuallyEq_of_mem (isOpen_wedge.mem_nhds hw)
  exact (t.pd j).pd_eq.trans (h.ramp_second hw i j).2

end

lemma tilt_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i) (B : V 3 → E) (n) :
    tilt i B n = flag n i • B n := by
  rw [tilt, ell, dotProduct_comm, Polar.flag_eq]

variable [Seeley.Theory] {z : V 4}

/-! ## Electric curvature -/

namespace Tide
open scoped TensorRing.Gen

variable {B : V 3 → ℝ} {f : V 4 → Mat 4 4}

lemma hess_ray (hf : Tide ∞ f) (hz : z ∈ closedWedge)
    (h : Angular 4 B) (e : EqOn (span f) (ramp B) wedge) (a b) :
    Ray 0 hz (kick b (kick a (span f)) z)
      (fun n => (a ⬝ᵥ flag n) * (b ⬝ᵥ flag n) * B n) := by
  have hc := span_cd (hf.cd2 hz)
  have hr := h.second_extended hz hc e
  have eq (n) : (a ⬝ᵥ flag n) * (b ⬝ᵥ flag n) * B n =
      ∑ i, b i • ∑ j, a j • tilt i (tilt j B) n := by
    simp only [dotProduct, tilt_eq, smul_eq_mul]
    tensor_ring
  rw [kick2_sum hc, funext eq]
  exact .sum fun i => .smul _ (.sum fun j => .smul _ (hr i j))

lemma radial_zero (hf : Tide ∞ f) (hz : z ∈ closedWedge)
    (h : Angular 4 B) (e : EqOn (span f) (ramp B) wedge)
    (h0 : ∀ n, rad n = 1 → B n = 0) (a b) : radialE (linR f) a b z = 0 := by
  rw [hf.electric hz, (hf.hess_ray hz h e a b).vanishes, neg_zero, zero_div]
  intro n hn
  rw [h0 n hn, mul_zero]

lemma radial_edge (hf : Tide ∞ f) (hr : 0 < rad (sp z)) (ht : z 0 = -rad (sp z))
    (h : Angular 4 B) (e : EqOn (span f) (ramp B) wedge) (a b) :
    radialE (linR f) a b z = -(B (-dir (sp z)) / 2) / rad (sp z) ^ 3 *
      bil (eta 4) z a * bil (eta 4) z b := by
  have ts : |z 0| = rad (sp z) := by rw [ht, abs_neg, abs_of_pos hr]
  have hz : z ∈ closedWedge := ⟨ts.le, hr⟩
  have vf (v) : v ⬝ᵥ flag (-dir (sp z)) = bil (eta 4) z v / rad (sp z) := by
    rw [flag, neg_neg, bil_eta, ht, dotProduct_comm]
    have d (a b : V 4) : a ⬝ᵥ b = a 0 * b 0 + sp a ⬝ᵥ sp b :=
      Fin.sum_univ_succ (fun i => _)
    rw [d, tx_zero, sp_tx, dir, smul_dotProduct, smul_eq_mul]
    field_simp
  rw [hf.electric hz, (hf.hess_ray hz h e a b).2, take, aloft_edge _ hz ts, ht,
    neg_div (rad (sp z)), div_self hr.ne', neg_smul, one_smul, vf, vf, smul_eq_mul]
  ring

end Tide

/-! ## Plane-wave metric -/

variable {B T : V 3 → Mat 3 3}

omit [Seeley.Theory] in
lemma high (h : TT 5000 B) : Angular 5000 B := h.cd

omit [Seeley.Theory] in
lemma angular_infty (h : TT ∞ B) (k) : Angular k B :=
  fun n hn => contDiffAt_infty.mp (h.cd n hn) k

omit [Seeley.Theory] in
lemma low (h : TT 5000 B) : Angular 6 B :=
  (high h).lower (by decide)

omit [Seeley.Theory] in
lemma sail_cd_aux {k} (hc : ContDiffAt ℝ k (aloft B) z) : ContDiffAt ℝ k (sail B) z :=
  padCLM.contDiff.contDiffAt.comp z ((hc.add (transposeL.contDiff.contDiffAt.comp z hc)).const_smul _)

lemma high_cd (h : TT 5000 B) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ 2500 (aloft B) z :=
  (high h).aloft_cd (k := 2500) (by decide) hz

lemma sail_cd (h : TT 5000 B) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ 2500 (sail B) z :=
  sail_cd_aux (high_cd h hz)

lemma sail_smooth (h : TT ∞ B) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ ∞ (sail B) z := by
  refine sail_cd_aux (contDiffAt_infty.mpr fun k => ?_)
  exact ((angular_infty h _).aloft_cd (le_max_left _ k) hz).of_le (by exact_mod_cast le_max_right 2 k)

lemma sail_eq (h : TT 5000 B) (hz : z ∈ closedWedge) :
    sail B z = pad (aloft B z) := by
  have f := (low h).low
  have e : (aloft B z)ᵀ = aloft B z :=
    f.map_aloft f hz transposeL (fun n hn => (h.symm n hn).eq)
  rw [sail, e, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma sail_wedge (h : TT 5000 B) (hw : z ∈ wedge) :
    sail B z = pad (L B z) := by
  rw [sail_eq h (wedge_closed hw), aloft_wedge _ hw]

lemma edge (h : TT 5000 B) {σ n} (hσ : |σ| = (1 : ℝ)) (hn : rad n = 1) :
    sail B (tx σ n) = pad (B (σ • n)) := by
  have he : |tx σ n 0| = rad (sp (tx σ n)) := by rw [tx_zero, sp_tx, hσ, hn]
  have hz : tx σ n ∈ closedWedge := ⟨he.le, by rw [sp_tx, hn]; exact zero_lt_one⟩
  rw [sail_eq h hz, aloft_edge _ hz he, sp_tx, tx_zero, dir, hn, inv_one, div_one, one_smul,
    one_smul]

lemma L_cd (h : TT 5000 B) (hw : z ∈ wedge) :
    ContDiffAt ℝ 2000 (L B) z := by
  refine ((high_cd h (wedge_closed hw)).of_le (by decide)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_wedge.mem_nhds hw] with x hx
  exact (aloft_wedge _ hx).symm

lemma sail_pd (h : TT 5000 B) (hw : z ∈ wedge) (i) :
    pd i (sail B) z = pad (pd i (L B) z) := by
  have e : sail B =ᶠ[𝓝 z] fun x => padCLM (L B x) :=
    Eventually.mono (isOpen_wedge.mem_nhds hw) fun _ => sail_wedge h
  exact e.pd_eq.trans (pd_clm_comp _ ((L_cd h hw).differentiableAt (by decide)))

lemma sail_homog (h : TT 5000 B) (hz : z ∈ closedWedge) {d : ℝ} (hd : 0 < d) :
    d • sail B (d • z) = sail B z := by
  rw [sail_eq h (closedWedge_smul hz hd), sail_eq h hz, ← padCLM_apply,
    ← map_smul, (low h).low.aloft_homog hz hd, padCLM_apply]

lemma sail_ray (h : TT 5000 B) (hz : z ∈ closedWedge) :
    Ray 0 hz (sail B z) (fun n => pad (B n)) := by
  rw [sail_eq h hz]
  exact ((low h).low.ray hz).map padCLM

lemma first (h : TT 5000 B) (hz : z ∈ closedWedge) (i) :
    Ray 1 hz (pd i (sail B) z) (fun n => flag n i • pad (B n)) := by
  have hc := (low h).low.safe hz
  have hp := padCLM.contDiff.contDiffAt.comp z hc
  have e := pd_closed hz ((sail_cd h hz).of_le (by decide)) (hp.of_le (by decide))
    (fun _ hw => sail_eq h (wedge_closed hw)) i
  rw [e, Function.comp_def, pd_clm_comp _ (hc.differentiableAt (by decide))]
  simpa only [tilt_eq, map_smul] using! ((low h).first hz i).map padCLM

lemma second (h : TT 5000 B) (hz : z ∈ closedWedge) (i j) :
    Ray 2 hz (pd i (pd j (sail B)) z) (fun n => flag n i • flag n j • pad (B n)) := by
  have hc := (low h).low.safe hz
  have hp := padCLM.contDiff.contDiffAt.comp z hc
  have e := pd2_closed hz ((sail_cd h hz).of_le (by decide)) hp
    (fun _ hw => sail_eq h (wedge_closed hw)) i j
  rw [e, Function.comp_def, map_pd2 hc]
  simpa only [tilt_eq, map_smul] using! ((low h).second hz i j).map padCLM

lemma sail_trace (h : TT 5000 B) (hz : z ∈ closedWedge) :
    (sail B z).trace = 0 :=
  (Ray.sum fun i => (sail_ray h hz).entry i i).vanishes (fun _ hn => pad_trace h hn)

lemma sail_div (h : TT 5000 B) (hz : z ∈ closedWedge) (j) :
    ∑ i : Fin 3, pd i.succ (sail B) z i.succ j = 0 :=
  (Ray.sum fun i : Fin 3 => (first h hz i.succ).entry i.succ j).vanishes
    (fun _ hn => flag_div h hn j)

lemma wave (h : TT 5000 B) (hz : z ∈ closedWedge) :
    pd 0 (pd 0 (sail B)) z = ∑ i : Fin 3, pd i.succ (pd i.succ (sail B)) z := by
  refine (second h hz ..).eq (Ray.sum fun i : Fin 3 => second h hz i.succ i.succ)
    (fun n hn => ?_)
  simp only [flag_zero, smul_smul, ← Finset.sum_smul, flag_sp hn, mul_one]

lemma lin_ray (h : TT 5000 B) (hz : z ∈ closedWedge) (i j k l) :
    Ray 2 hz (linR (sail B) z i j k l) (fun n => icon B n i j k l) := by
  let r (a b c d) := (second h hz a b).entry c d
  exact ((((r k j i l).add (r l i j k)).sub (r k i j l)).sub (r l j i k)).div 2

lemma tide_low (h : TT 5000 B) : Tide 2 (sail B) where
  cd hz := (sail_cd h hz).of_le (by decide)
  symm := sail_symm B
  homog hz := sail_homog h hz
  trace hz j l :=
    (Ray.sum fun i => (lin_ray h hz i j i l).mul (eta 4 i i)).vanishes
      (fun _ hn => icon_trace h hn j l)

lemma sail_tide (h : TT ∞ B) : Tide ∞ (sail B) :=
  { tide_low h.lower with cd := sail_smooth h }

lemma lin_roll (h : TT 5000 B) (hz : z ∈ closedWedge) :
    dual2 (linR (sail B) z) = linR (sail (roll B)) z := by
  ext i j k l
  have r : Ray 2 hz (dual2 (linR (sail B) z) i j k l) (fun n => dual2 (icon B n) i j k l) :=
    (Ray.sum fun p => Ray.sum fun q =>
      (lin_ray h hz i j p q).mul (vol4 k l p q * eta 4 p p * eta 4 q q)).div 2
  refine r.eq (lin_ray (tt_roll h) hz i j k l) (fun _ hn => ?_)
  rw [icon_dual h hn]

lemma sail_add (h : TT 5000 B) (ht : TT 5000 T) (hz : z ∈ closedWedge) :
    sail (B + T) z = sail B z + sail T z :=
  (sail_ray (h.add ht) hz).eq ((sail_ray h hz).add (sail_ray ht hz))
    (fun n _ => map_add padCLM (B n) (T n))

lemma atlas_tide (h : TT ∞ B) (m) : Tide ∞ (atlas m B) :=
  (mass_tide m).add (sail_tide h)

lemma atlas_eq (h : TT ∞ B) (m) : EqOn (atlas m B) (field m B) wedge :=
  fun _ hw => congrArg (_ + ·) (sail_wedge h.lower hw)

lemma rest (h : TT ∞ B) (m) : RestModel (field m B) where
  cd z hw := ((atlas_tide h m).cd (wedge_closed hw)).congr_of_eventuallyEq
    ((atlas_eq h m).eventuallyEq_of_mem (isOpen_wedge.mem_nhds hw)).symm
  symm z hw := (atlas_eq h m hw) ▸ (atlas_tide h m).symm z
  homog z hw d hd := by
    rw [← atlas_eq h m (wedge_smul hw hd), ← atlas_eq h m hw]
    exact (atlas_tide h m).homog (wedge_closed hw) hd

lemma arc_wedge (h : TT ∞ B) (hw : z ∈ wedge) (m) :
    arc m B z = linR (field m B) z :=
  linR_congr ((atlas_eq h m).eventuallyEq_of_mem (isOpen_wedge.mem_nhds hw))

lemma arc_add (h : TT ∞ B) (hz : z ∈ closedWedge) (ht : TT ∞ T) (m m') :
    arc (m + m') (B + T) z = arc m B z + arc m' T z := by
  have hc := (atlas_tide h m).cd2 hz
  have hc' := (atlas_tide ht m').cd2 hz
  refine Eq.trans ?_ (linR_add hc hc')
  refine linR_closed hz ((atlas_tide (h.add ht) _).cd2 hz) (hc.add hc') (fun _ hw => ?_)
  simp only [atlas, sail_add h.lower ht.lower (wedge_closed hw), mul_add, add_div, add_smul,
    Pi.add_apply]
  abel

lemma arc_sub (h : TT ∞ B) (hz : z ∈ closedWedge) (ht : TT ∞ T) (m m') :
    arc (m - m') (B - T) z = arc m B z - arc m' T z := by
  rw [eq_sub_iff_add_eq, ← arc_add (h.sub ht) hz ht, sub_add_cancel, sub_add_cancel]

lemma arc_split (h : TT ∞ B) (hz : z ∈ closedWedge) (m) :
    arc m B z = linR (mass m) z + linR (sail B) z :=
  linR_add ((mass_tide m).cd2 hz) ((sail_tide h).cd2 hz)

omit [Seeley.Theory] in
lemma arc0 (B) : arc 0 B = linR (sail B) := by
  rw [arc, show atlas 0 B = sail B from funext fun z => by simp [atlas]]

lemma arc_dual (h : TT ∞ B) (hz : z ∈ closedWedge) :
    dual2 (arc 0 B z) = arc 0 (roll B) z := by
  rw [arc0, arc0, lin_roll h.lower hz]

/-! ## Removing radial factors -/

section
omit [Seeley.Theory]

lemma sheet_bil : sheet = fun z => bil (eta 4) (id z) (id z) := by
  ext z
  rw [bil_eta, id, sheet, rad_sq]
  ring

lemma sheet_cd {k} : ContDiffAt ℝ k sheet z := by
  rw [sheet_bil]
  exact contDiffAt_const.bil contDiffAt_id contDiffAt_id

lemma sheet_pd (i) : eta 4 i i * pd i sheet z = 2 * z i := by
  rw [sheet_bil, pd_bil (differentiableAt_const _) differentiableAt_id differentiableAt_id,
    pd_id, bil_single_left, bil_single_right, (isSymm_eta 4).eq]
  simp [eta, pd_const, zero_bil, Matrix.mulVec_diagonal]
  split <;> ring

lemma sheet_submersion (hr : 0 < rad (sp z)) : fderiv ℝ sheet z ≠ 0 := by
  intro e
  have : sp z = 0 := by
    ext i
    have h := sheet_pd (z := z) i.succ
    rw [pd, e] at h
    simpa using! h.symm
  rw [this, rad_zero] at hr
  exact (lt_irrefl _ hr)

lemma near_radius (hr : 0 < rad (sp z)) : ∀ᶠ x in 𝓝 z, 0 < rad (sp x) :=
  (continuous_rad.comp (spCLM 3).continuous).continuousAt.eventually (lt_mem_nhds hr)

lemma face_abs (hr : 0 < rad (sp z)) (hs : sheet z = 0) : |z 0| = rad (sp z) := by
  rw [← Real.sqrt_sq_eq_abs, ← sub_eq_zero.mp hs, Real.sqrt_sq hr.le]

end

omit [Seeley.Theory] in
lemma pad_mulVec (A : Mat 3 3) (z : V 4) :
    pad A *ᵥ z = tx 0 (A *ᵥ sp z) := by
  ext i
  cases i using Fin.cases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pad_zero_left, pad_zero_right, pad_succ, sp]

lemma face_single (h : TT 5000 B) (hr : 0 < rad (sp z)) (hs : sheet z = 0) :
    sail B z *ᵥ z = 0 := by
  have he := face_abs hr hs
  have hz : z ∈ closedWedge := ⟨he.le, hr⟩
  rw [sail_eq h hz, aloft_edge _ hz he, pad_mulVec, Matrix.smul_mulVec]
  let t := z 0 / rad (sp z)
  have et : |t| = 1 := by rw [abs_div, he, abs_of_pos hr, div_self hr.ne']
  have en : rad (t • dir (sp z)) = 1 := by
    rw [rad_smul, et, dir, rad_smul, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne', mul_one]
  have a := h.tangent _ en
  let A := B (t • dir (sp z))
  change A *ᵥ _ = 0 at a
  rw [Matrix.mulVec_smul, dir, Matrix.mulVec_smul] at a
  have t0 : t ≠ 0 := abs_ne_zero.mp (et ▸ one_ne_zero)
  rw [smul_eq_zero_iff_right t0, smul_eq_zero_iff_right (inv_ne_zero hr.ne')] at a
  rw [a, smul_zero]
  exact map_zero (txCLE 3)

lemma near_single (h : TT 5000 B) (hr : 0 < rad (sp z)) :
    ∀ᶠ x in 𝓝 z, sheet x = 0 → sail B x *ᵥ x = 0 :=
  (near_radius hr).mono fun _ => face_single h

lemma hem_eq (h : TT 5000 B) (hr : 0 < rad (sp z)) : sail B z *ᵥ z = sheet z • hem B z :=
  (Division.smul_quot (g := fun x => sail B x *ᵥ x) (face_single h hr)).symm

lemma hem_cd (h : TT 5000 B) (hz : z ∈ closedWedge) {k} (hk : k ≤ ∞)
    (hc : ContDiffAt ℝ (k + 1) (sail B) z) : ContDiffAt ℝ k (hem B) z :=
  Division.contDiffAt_quot hk sheet_cd (hc.matrix_mulVec contDiffAt_id)
    (sheet_submersion hz.2) (near_single h hz.2)

lemma flux (h : TT 5000 B) (hz : z ∈ closedWedge) :
    ∑ i, eta 4 i i * pd i (fun x => sail B x *ᵥ id x) z i = 0 := by
  have hd := (sail_cd h hz).differentiableAt (by decide)
  simp only [pd_matrix_mulVec hd differentiableAt_id, pd_id, Matrix.mulVec_single_one,
    Pi.add_apply, Matrix.col_apply, mul_add, Finset.sum_add_distrib]
  have tr : ∑ i, eta 4 i i * sail B z i i = 0 := by
    rw [← sail_trace h hz]
    simp [Matrix.trace, Fin.sum_univ_succ, eta_apply, sail_zero_left]
  rw [tr, add_zero]
  have t0 (j) : pd 0 (sail B) z 0 j = 0 :=
    ((first h hz 0).entry 0 j).vanishes (fun _ _ => by simp [pad_zero_left])
  simp only [Matrix.mulVec, dotProduct]
  have e (j) : ∑ i, eta 4 i i * pd i (sail B) z i j = 0 := by
    simp [Fin.sum_univ_succ, eta_apply, t0, sail_div h hz]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, e]

lemma face_double (h : TT 5000 B) (hr : 0 < rad (sp z)) (hs : sheet z = 0) :
    z ⬝ᵥ hem B z = 0 := by
  have hz : z ∈ closedWedge := ⟨(face_abs hr hs).le, hr⟩
  have hd := ((sail_cd h hz).matrix_mulVec contDiffAt_id).differentiableAt (by decide)
  have e (i) : pd i (fun x => sail B x *ᵥ id x) z = pd i sheet z • hem B z :=
    Division.fderiv_eq_smul_quot sheet_cd hs (sheet_submersion hr) hd (near_single h hr) _
  suffices 2 * (z ⬝ᵥ hem B z) = 0 by simpa using this
  rw [dotProduct, Finset.mul_sum, ← flux h hz]
  simp only [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, sheet_pd]

lemma trim_eq (h : TT 5000 B) (hr : 0 < rad (sp z)) :
    bil (sail B z) z z = sheet z ^ 2 * trim B z := by
  have e : sheet z * trim B z = z ⬝ᵥ hem B z :=
    Division.smul_quot (g := fun x => x ⬝ᵥ hem B x) (face_double h hr)
  rw [bil, hem_eq h hr, dotProduct_smul, smul_eq_mul, sq, mul_assoc, e]

lemma trim_cd (h : TT 5000 B) (hz : z ∈ closedWedge) {k} (hk : k ≤ ∞)
    (hc : ContDiffAt ℝ (k + 1 + 1) (sail B) z) : ContDiffAt ℝ k (trim B) z := by
  have hk' : k + 1 ≤ ∞ := add_le_add_left hk 1
  exact Division.contDiffAt_quot hk sheet_cd
    (contDiffAt_id.dotProduct (hem_cd h hz hk' hc)) (sheet_submersion hz.2)
    ((near_radius hz.2).mono fun _ => face_double h)

/-! ## Radial potential by integration by parts -/

open MeasureTheory

namespace Flux

omit [Seeley.Theory]

variable {n : V 3} {X Y : V 3 → V 3}

def D (X : V 3 → V 3) (n : V 3) : ℝ := ∑ i, da3 i X n i

lemma D_add (h : DifferentiableAt ℝ X n) (g : DifferentiableAt ℝ Y n) :
    D (X + Y) n = D X n + D Y n := by
  simp [D, da3, fderiv_add h g, Finset.sum_add_distrib]

lemma D_smul (h : DifferentiableAt ℝ X n) (ht : n ⬝ᵥ X n = 0)
    {b : V 3 → ℝ} (g : DifferentiableAt ℝ b n) :
    D (b • X) n = b n * D X n + fderiv ℝ b n (X n) := by
  simp only [D, da3, fderiv_smul g h, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e : ∑ i, X n i • (NP.Alt.proj n).col i = X n := by
    calc
      _ = NP.Alt.proj n *ᵥ X n := by
        ext j
        simp [Matrix.mulVec, dotProduct, mul_comm]
      _ = _ := by
        simp [NP.Alt.proj, NP.q, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, ht]
  conv => rhs; rhs; rw [← e, map_sum]
  simp [mul_comm]

def b (r : ℝ) (p : ℕ) (z : V 4) : V 3 → ℝ := r • (bump p ∘ ell z)

lemma b_cd (r) {p : ℕ} (hp : p ≠ 0) : ContDiffAt ℝ 1 (b r (p + 1) z) n := by
  have hp' : 1 ≤ p := Nat.pos_of_ne_zero hp
  have hc : ContDiffAt ℝ 1 (ell z) n :=
    contDiffAt_const.sub (contDiffAt_id.dotProduct contDiffAt_const)
  exact (((bump_cd p).of_le (by exact_mod_cast hp')).contDiffAt.comp n hc).const_smul r

lemma b_deriv (r) {p : ℕ} (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ (b r (p + 1) z) n v =
      r * (↑(p+1) * bump p (ell z n) * -(v ⬝ᵥ sp z)) := by
  let L : (V 3) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun w := w ⬝ᵥ sp z
    map_add' := fun _ _ => add_dotProduct ..
    map_smul' := fun _ _ => smul_dotProduct ..
  }
  have h : HasFDerivAt (ell z) (-L) n := L.hasFDerivAt.const_sub _
  have db := ((bump_deriv hp _).comp_hasFDerivAt n h).const_smul r
  rw [b, db.fderiv]
  rfl

def flow (B : V 3 → Mat 3 3) (z : V 4) (n : V 3) := B n *ᵥ sp z

lemma flow_tan (h : TT ∞ B) (hn : rad n = 1) :
    n ⬝ᵥ flow B z n = 0 := by
  change bil (B n) n (sp z) = 0
  rw [(h.symm _ hn).bil_comm, bil, h.tangent _ hn, dotProduct_zero]

lemma flow_cd (h : TT ∞ B) (hn : rad n = 1) :
    ContDiffAt ℝ 1 (flow B z) n :=
  ((h.cd _ hn).of_le (by decide)).matrix_mulVec contDiffAt_const

lemma flow_div (h : TT ∞ B) (hn : rad n = 1) :
    D (flow B z) n = divQ B n ⬝ᵥ sp z := by
  let L : Mat 3 3 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap {
    toFun A := A *ᵥ sp z
    map_add' := fun _ _ => Matrix.add_mulVec ..
    map_smul' := fun _ _ => Matrix.smul_mulVec ..
  }
  have eq (i) : da3 i (flow B z) n = da3 i B n *ᵥ sp z := by
    change da3 i (L ∘ B) n = _
    rw [da3, (L.hasFDerivAt.comp _ ((h.cd _ hn).differentiableAt
      (by decide)).hasFDerivAt).fderiv]
    rfl
  simp only [D, eq, Matrix.mulVec, dotProduct, divQ, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma div_cd (h : TT ∞ B) (hn : rad n = 1) : ContDiffAt ℝ 1 (divQ B) n :=
  cd_divQ ((h.cd _ hn).of_le (by decide))

/-- Divergence packs two integrations by parts. -/
def current (B : V 3 → Mat 3 3) (z : V 4) : V 3 → V 3 :=
  b 1 (2+1) z • divQ B + b 3 (1+1) z • flow B z

lemma regular (h : TT ∞ B) (hn : rad n = 1) : ContDiffAt ℝ 1 (current B z) n :=
  ((b_cd _ (by decide)).smul (div_cd h hn)).add
    ((b_cd _ (by decide)).smul (flow_cd h hn))

lemma tangent (h : TT ∞ B) (hn : rad n = 1) : n ⬝ᵥ current B z n = 0 := by
  rw [current, Pi.add_apply, dotProduct_add, Pi.smul_apply', Pi.smul_apply',
    dotProduct_smul, dotProduct_smul, h.div_tangent (by decide) hn,
    flow_tan h hn, smul_zero, smul_zero, add_zero]

lemma divergence (h : TT ∞ B) (hn : rad n = 1) :
    D (current B z) n = bump 3 (ell z n) * dd B n -
      6 * bump 1 (ell z n) * bil (B n) (sp z) (sp z) := by
  have d := (div_cd h hn).differentiableAt one_ne_zero
  have f := (flow_cd (z := z) h hn).differentiableAt one_ne_zero
  have d3 := (b_cd 1 (p := 2) (n := n) (z := z) (by decide)).differentiableAt one_ne_zero
  have d2 := (b_cd 3 (p := 1) (n := n) (z := z) (by decide)).differentiableAt one_ne_zero
  rw [current, D_add (d3.smul d) (d2.smul f)]
  rw [D_smul d (h.div_tangent (by decide) hn) d3, D_smul f (flow_tan h hn) d2,
    b_deriv _ (by decide), b_deriv _ (by decide), flow_div h hn,
    show D (divQ B) n = dd B n from rfl, dotProduct_comm (flow B z n)]
  simp only [b, Pi.smul_apply, Function.comp_apply, smul_eq_mul, flow, bil]
  ring

def readout (z : V 4) : Mat 3 3 →L[ℝ] ℝ :=
  (6 : ℝ) • LinearMap.toContinuousLinearMap {
    toFun A := bil A (sp z) (sp z)
    map_add' := fun _ _ => add_bil ..
    map_smul' := fun _ _ => smul_bil ..
  }

end Flux

omit [Seeley.Theory] in
lemma dd_angular (h : TT ∞ B) : Angular 4 (dd B) :=
  fun _ hn => cd_dd ((h.cd _ hn).of_le (by decide))

open Flux in
omit [Seeley.Theory] in
lemma power3_dd (h : TT ∞ B) :
    power 3 (dd B) = (6 : ℝ) • (fun z => bil (ramp B z) (sp z) (sp z)) := by
  rw [← power_one]
  funext z
  change power _ _ _ = readout z (power 1 B z)
  have d := (dd_angular h).integrable 3 z
  have f := (angular_infty h 1).integrable 1 z
  rw [power, power, map_smul, ← (readout z).integral_comp_comm f]
  congr 1
  rw [← sub_eq_zero, ← integral_sub d ((readout z).integrable_comp f)]
  refine Eq.trans ?_ (integral_div (X := current B z)
    (fun _ => regular h) (fun _ => tangent h))
  refine integral_congr_ae ?_
  filter_upwards [Round.ae_unit] with n hn
  rw [← D, divergence h hn]
  change _ - 6 * bil _ _ _ = _
  rw [smul_bil, ← mul_assoc]
  rfl

omit [Seeley.Theory] in
lemma time_pd {A : V 4 → Mat 3 3} (h : DifferentiableAt ℝ A z) :
    pd 0 (fun x => bil (A x) (sp x) (sp x)) z = bil (pd 0 A z) (sp z) (sp z) := by
  have d : DifferentiableAt ℝ sp z := (spCLM 3).differentiableAt
  have e : pd 0 sp z = 0 := by
    rw [pd_sp]
    ext i
    simp [sp, Pi.single_eq_of_ne]
  rw [pd_bil h d d, e, bil_zero_left, bil_zero_right, add_zero, add_zero]

omit [Seeley.Theory] in
lemma pad_bil (A : Mat 3 3) (z : V 4) : bil (pad A) z z = bil A (sp z) (sp z) := by
  rw [bil, pad_mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, mul_zero, zero_add]
  rfl

/-- Double integration by parts, followed by two time derivatives. -/
lemma span_eq (h : TT ∞ B) : EqOn (span (sail B)) (ramp (dd B)) wedge := by
  intro z hw
  have g : Angular 1 (dd B) := (dd_angular h).lower (by decide)
  have a : pd 0 (pd 0 (power 3 (dd B))) z = 6 * ramp (dd B) z := by
    rw [g.power_pd (p := 2) (by decide), tilt_time, pd_const_smul,
      g.power_pd (p := 1) (by decide), tilt_time, power_one, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hc : ContDiffAt ℝ 2 (ramp B) z :=
    (angular_infty h _).ramp_cd (k := 2) hw
  have e : pd 0 (power 3 (dd B)) =ᶠ[𝓝 z]
      (6 : ℝ) • (fun x => bil (pd 0 (ramp B) x) (sp x) (sp x)) := by
    filter_upwards [hc.eventually (by decide)] with x dx
    rw [power3_dd h, pd_const_smul, time_pd (dx.differentiableAt (by decide))]
    rfl
  rw [e.pd_eq, pd_const_smul, smul_eq_mul,
    time_pd ((hc.pd _ (by decide)).differentiableAt one_ne_zero)] at a
  rw [span, sail_wedge h.lower hw, pad_bil]
  exact mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0) a

/-! ## Final assembly -/

section
omit [Seeley.Theory]

lemma eval4_add (A C : T4 4) (a b c d) :
    eval4 (A + C) a b c d = eval4 A a b c d + eval4 C a b c d := by
  simp only [eval4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dual2_add (A C : T4 4) : dual2 (A + C) = dual2 A + dual2 C := by
  ext i j k l
  simp only [dual2, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

lemma dual_mass (hz : z ∈ closedWedge) (m a b) :
    eval4 (dual2 (linR (mass m) z)) z a z b = 0 := by
  obtain ⟨p, hp⟩ := mass_simple hz m a
  rw [Kelvin.eval4_dual2_eq_of_simple _ _ _ _ _ hp]
  have e (v) : orient z b z v = 0 :=
    Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 2) (Eq.refl z)
  simp only [e, mul_zero, zero_mul, Finset.sum_const_zero]

end

lemma radial_dual (h : TT ∞ B) (hz : z ∈ closedWedge)
    (he : ∀ n, rad n = 1 → dd (roll B) n = 0) (m a b) :
    eval4 (dual2 (arc m B z)) z a z b = 0 := by
  rw [arc_split h hz, dual2_add, eval4_add, dual_mass hz, zero_add, lin_roll h.lower hz]
  have t := tt_roll h
  exact (sail_tide t).radial_zero hz (dd_angular t) (span_eq t) he a b

lemma radial_edge (h : TT ∞ B) (hr : 0 < rad (sp z)) (ht : z 0 = -rad (sp z)) (m a b) :
    radialE (arc m B) a b z =
      -(2 * m + dd B (-dir (sp z)) / 2) / rad (sp z) ^ 3 *
        bil (eta 4) z a * bil (eta 4) z b := by
  have hz : z ∈ closedWedge := ⟨by rw [ht, abs_neg, abs_of_pos hr], hr⟩
  rw [radialE, arc_split h hz, eval4_add, ← radialE, ← radialE, mass_edge hr ht,
    (sail_tide h).radial_edge hr ht (dd_angular h) (span_eq h)]
  ring

public theorem circle : CircleAPI where
  roll_tt := tt_roll
  sail_wedge h _ hz := sail_wedge h hz
  edge := edge
  sail_homog h _ hz := sail_homog h hz
  sail_cd h _ hz := (sail_cd h hz).of_le (by decide)
  sail_trace h _ hz := sail_trace h hz
  sail_div h _ hz := sail_div h hz
  ricci h := (tide_low h).ricci
  wave h _ hz := wave h hz
  hem_cd h _ hz := hem_cd h hz (by decide) ((sail_cd h hz).of_le (by decide))
  hem_eq h _ hz := hem_eq h hz
  trim_cd h _ hz := trim_cd h hz (by decide) ((sail_cd h hz).of_le (by decide))
  trim_eq h _ hz := trim_eq h hz
  L_cd h _ hz := L_cd h hz
  sail_pd h _ hz := sail_pd h hz
  sail_smooth h _ hz := sail_smooth h hz
  hem_smooth h _ hz := hem_cd h.lower hz le_rfl (sail_smooth h hz)
  trim_smooth h _ hz := trim_cd h.lower hz le_rfl (sail_smooth h hz)
  rest := rest
  arc_wedge h _ hz := arc_wedge h hz
  arc_maxwell h _ hz m := (atlas_tide h m).maxwell hz
  arc_homog h _ hz m := (atlas_tide h m).linR_homog hz
  arc_add h _ hz _ ht := arc_add h hz ht
  arc_sub h _ hz _ ht := arc_sub h hz ht
  arc_dual h _ hz := arc_dual h hz
  radial_curl h _ hz m := (atlas_tide h m).radial_curl hz
  radial_dual h _ hz := radial_dual h hz
  radial_edge h _ hr := radial_edge h hr

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Plane.Kernel.circle
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel
