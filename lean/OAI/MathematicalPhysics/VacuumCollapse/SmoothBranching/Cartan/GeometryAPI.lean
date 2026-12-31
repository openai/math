module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CartanTetrad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Conformal Cartan geometry (interface)

This is a local tractor description of conformal geometry (Zc2, CV). Signature `-+++`. Chart `V 4`. `Regular` skew tractor connection; `Normal`
two vanishing curvature contractions, `Vac` adds a parallel tractor of prescribed
norm square κ (cosmological constant −3κ).

* `GeometryAPI`: D e formula including explicit torsion correction;
  normal curvature; equivalence with Einstein; Weyl vanishing on the cone.
* `GaugeAPI`: gauge and chart changes; naturality of canonical vacuum construction;
  lift of a conformal relation; Cartan ODE.

`Vac` and normality are pointwise. For differentiated consequences we use
hypotheses on neighborhoods or approach through interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix

/-! ## Parabolic gauges

For factor `r`, quotient-map `Q` and nil parameter `b`, write a gauge as a
block-diagonal gauge times a unipotent one.
-/

def parabolicAct (r : ℝ) (Q : Mat 4 4) (b : V 4) (v : V 6) : V 6 :=
  tx (r * v 0)
    (tx (r⁻¹ * (v 1 - bil (eta 4) b (middle v) - bil (eta 4) b b / 2 * v 0))
      (Q *ᵥ (middle v + v 0 • b)))

def parabolic (r : ℝ) (Q : Mat 4 4) (b : V 4) : Mat 6 6 :=
  Matrix.of fun i j => parabolicAct r Q b (Pi.single j 1) i

/-- Nil parameter. -/
def shift (h : Mat 6 6) : V 4 :=
  (quotientMap h)⁻¹ *ᵥ middle (h *ᵥ Y₀)

section
variable (r : ℝ) (Q : Mat 4 4) (b : V 4)

lemma parabolic_mulVec (v : V 6) :
    parabolic r Q b *ᵥ v = tx (r * v 0)
      (tx (r⁻¹ * (v 1 - bil (eta 4) b (middle v) - bil (eta 4) b b / 2 * v 0))
        (Q *ᵥ (middle v + v 0 • b))) := by
  have ha : ∀ v w, parabolicAct r Q b (v+w) = parabolicAct r Q b v + parabolicAct r Q b w := by
    intro v w
    simp only [parabolicAct, Pi.add_apply, mul_add, middle_add, bil_add_right, add_smul,
      ← tx_add, ← mulVec_add]
    rw [add_add_add_comm (middle v)]
    congr 2
    ring
  have hs : ∀ (c : ℝ) v, parabolicAct r Q b (c • v) = c • parabolicAct r Q b v := by
    intro c v
    simp only [parabolicAct, Pi.smul_apply, smul_eq_mul, middle_smul, bil_smul_right, mul_smul,
      ← tx_smul, ← mulVec_smul, smul_add]
    rw [mul_left_comm r]
    congr 2
    ring
  let f : V 6 →ₗ[ℝ] V 6 := ⟨⟨parabolicAct r Q b, ha⟩, hs⟩
  exact LinearMap.toMatrix'_mulVec f v

lemma parabolic_X : parabolic r Q b *ᵥ X = r⁻¹ • X := by
  rw [parabolic_mulVec]
  simp only [X_zero, X_one, middle_X, mul_zero, zero_smul, bil_zero_right,
    sub_zero, mul_one, add_zero, mulVec_zero]
  simpa [← tx_smul] using congrArg (r⁻¹ • ·) (tx_middle X)

lemma parabolic_factor : factor (parabolic r Q b) = r := by
  rw [factor_eq (parabolic_X ..), inv_inv]

lemma parabolic_quotientMap : quotientMap (parabolic r Q b) = Q := by
  apply ext_of_mulVec_single
  intro i
  rw [quotientMap_mulVec, parabolic_mulVec, middle_tx, middle_ofMiddle, ofMiddle_zero,
    zero_smul, add_zero]

lemma parabolic_shift (hd : Q.det ≠ 0) : shift (parabolic r Q b) = b := by
  rw [shift, parabolic_quotientMap, parabolic_mulVec, middle_tx, middle_Y₀, Y₀_zero, one_smul,
    zero_add, inv_mulVec_mulVec₀ hd]

variable {r Q}

lemma isGauge_parabolic (hr : r ≠ 0) (hQ : pull (eta 4) Q = eta 4) :
    IsGauge (parabolic r Q b) := by
  refine ⟨?_, _, parabolic_X ..⟩
  apply isOrtho_iff_pair.mpr
  intro v w
  rw [parabolic_mulVec, parabolic_mulVec, pair_slots, pair_slots, middle_tx, middle_tx,
    ← bil_pull, hQ]
  change r * _ * (r⁻¹ * _) + (r⁻¹ * _) * (r * _) + _ = _
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  rw [bil_comm (isSymm_eta _) (middle v) b, mul_mul_mul_comm r _ r⁻¹, mul_inv_cancel₀ hr,
    mul_mul_mul_comm r⁻¹ _ r, inv_mul_cancel₀ hr]
  ring

end

namespace IsGauge

variable {h h' : Mat 6 6} (hh : IsGauge h)
include hh

lemma det_quotientMap : (quotientMap h).det ≠ 0 := by
  apply left_ne_zero_of_mul (b := (quotientMap h⁻¹).det)
  rw [← det_mul, ← hh.quotientMap_mul hh.inv,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_ne), quotientMap_one, det_one]
  exact one_ne_zero

lemma middle_Y₀_image : middle (h *ᵥ Y₀) = quotientMap h *ᵥ shift h := by
  rw [shift, mulVec_inv_mulVec₀ hh.det_quotientMap]

lemma middle_image (v : V 6) :
    middle (h *ᵥ v) = quotientMap h *ᵥ (middle v + v 0 • shift h) := by
  have hv : (v - v 0 • Y₀) 0 = 0 := by simp
  have e := hh.middle_map hv
  rw [mulVec_sub, mulVec_smul, middle_sub, middle_smul, hh.middle_Y₀_image,
    middle_sub, middle_smul, middle_Y₀, smul_zero, sub_zero] at e
  rw [mulVec_add, mulVec_smul, ← e, sub_add_cancel]

lemma ext_params (hh' : IsGauge h')
    (hr : factor h = factor h') (hQ : quotientMap h = quotientMap h') (hb : shift h = shift h') :
    h = h' := by
  have ht (v : V 6) : (h *ᵥ v) 0 = (h' *ᵥ v) 0 := by rw [hh.top, hh'.top, hr]
  have hm (v : V 6) : middle (h *ᵥ v) = middle (h' *ᵥ v) := by
    rw [hh.middle_image, hh'.middle_image, hQ, hb]
  have hb' (v : V 6) :
      factor h' * (h *ᵥ v) 1 + (h *ᵥ Y₀) 1 * (h' *ᵥ v) 0 =
      factor h' * (h' *ᵥ v) 1 + (h' *ᵥ Y₀) 1 * (h' *ᵥ v) 0 := by
    have he := (hh.ortho.pair_map Y₀ v).trans (hh'.ortho.pair_map Y₀ v).symm
    rw [pair_slots, pair_slots, ht v, ht Y₀, hm, hm v, add_left_inj, hh'.top Y₀,
      Y₀_zero, mul_one] at he
    exact he
  have hy := hb' Y₀
  rw [hh'.top Y₀, Y₀_zero, mul_one, mul_comm ((h *ᵥ Y₀) 1), mul_comm ((h' *ᵥ Y₀) 1),
    ← two_mul, ← two_mul] at hy
  have hy' := mul_left_cancel₀ hh'.factor_ne (mul_left_cancel₀ (by norm_num) hy)
  apply ext_of_mulVec_single
  intro i
  refine slots_ext (ht _) (mul_left_cancel₀ hh'.factor_ne ?_) (hm _)
  simpa only [hy', add_left_inj] using hb' (Pi.single i 1)

lemma parabolic_eq : parabolic (factor h) (quotientMap h) (shift h) = h :=
  (isGauge_parabolic _ hh.factor_ne hh.quotientMap_pull).ext_params hh
    (parabolic_factor ..) (parabolic_quotientMap ..) (parabolic_shift _ _ _ hh.det_quotientMap)

lemma bottom (v : V 6) :
    (h *ᵥ v) 1 = (factor h)⁻¹ * (v 1 - bil (eta 4) (shift h) (middle v) -
      bil (eta 4) (shift h) (shift h) / 2 * v 0) := by
  conv_lhs => rw [← hh.parabolic_eq, parabolic_mulVec]
  rfl

end IsGauge

section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S} {k : ℕ∞ω}

lemma cd_parabolic {r : S → ℝ} {Q : S → Mat 4 4} {b : S → V 4}
    (hr : ContDiffAt ℝ k r x) (hne : r x ≠ 0) (hQ : ContDiffAt ℝ k Q x) (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun z => parabolic (r z) (Q z) (b z)) x := by
  have ha (v : V 6) : ContDiffAt ℝ k (fun z => parabolicAct (r z) (Q z) (b z) v) x :=
    (hr.mul contDiffAt_const).tx <|
      ((hr.inv hne).mul ((contDiffAt_const.sub
        (contDiffAt_const.bil hb contDiffAt_const)).sub
          (((contDiffAt_const.bil hb hb).div_const _).mul contDiffAt_const))).tx
        (hQ.matrix_mulVec (contDiffAt_const.add (hb.const_smul (v 0))))
  exact contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (ha _) i

lemma cd_shift {h : S → Mat 6 6} (hh : ContDiffAt ℝ k h x)
    (hd : (quotientMap (h x)).det ≠ 0) :
    ContDiffAt ℝ k (fun z => shift (h z)) x :=
  ((cd_quotientMap hh).matrix_inv hd).matrix_mulVec (cd_middle (hh.matrix_mulVec contDiffAt_const))

end

/-! ## Geometric quantities -/

/-- Metric associated to a connection. -/
def toMetric (A : Conn) (x : V 4) : Mat 4 4 := metric (A x)

/-- Scale associated to a (parallel) tractor. -/
def omegaOf (I : V 4 → V 6) (x : V 4) : ℝ := I x 0

def phys (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (x : V 4) : Mat 4 4 := (u x)⁻¹ ^ 2 • g x

/-- Tractor Schouten slot. Defined also off-shell. -/
def sch (A : Conn) (x : V 4) : Mat 4 4 :=
  Matrix.of fun i j => -pair (Y (A x)) (D A (fun z => e (A z) j) x i)

/-- Compensator when the coframe connection has torsion. -/
def contorsion (f : Frame) (T : Fin 4 → Fin 4 → V 6) (i j : Fin 4) : V 4 :=
  (gram f)⁻¹ *ᵥ fun l =>
    (pair (f l) (T i j) - pair (f i) (T j l) + pair (f j) (T l i)) / 2

/-- Horizontal curvature. -/
def wCurv (A : Conn) (x : V 4) : T4 4 :=
  fun l k i j => pair (e (A x) l) (F A x i j *ᵥ e (A x) k)

/-- Vacuum equations at a point. -/
structure Vac (A : Conn) (I : V 4 → V 6) (κ : ℝ) (x : V 4) : Prop where
  normal : Normal A x
  parallel : D A I x = 0
  normEq : pair (I x) (I x) = κ

lemma Vac.congr {A A' : Conn} {I I' : V 4 → V 6} {κ : ℝ} {x : V 4}
    (h : Vac A I κ x) (ha : A' =ᶠ[𝓝 x] A) (hi : I' =ᶠ[𝓝 x] I) :
    Vac A' I' κ x :=
  ⟨h.normal.congr ha, (D_congr ha.eq_of_nhds hi).trans h.parallel, by
    rw [hi.eq_of_nhds, h.normEq]⟩

/-- Approach through an open physical region. -/
def vacClosure (A : Conn) (I : V 4 → V 6) (κ : ℝ) : Set (V 4) :=
  closure (interior {x | omegaOf I x ≠ 0 ∧ Vac A I κ x})

/-- Approach through interior Einstein points (`Ric = -3κ • g` in physical scale). -/
def einClosure (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (κ : ℝ) : Set (V 4) :=
  closure (interior {x | u x ≠ 0 ∧ Coord.ricci (phys g u) x = (-3*κ) • phys g u x})

/-- A Lorentz coframe for the metric, as germs of regularity k. -/
structure Framed (g m : V 4 → Mat 4 4) (k : ℕ∞ω) (x : V 4) : Prop where
  cd : ContDiffAt ℝ k m x
  det : (m x).det ≠ 0
  pull : ∀ᶠ z in 𝓝 x, SmoothBranching.pull (eta 4) (m z) = g z

namespace Framed
variable {g m : V 4 → Mat 4 4} {k : ℕ∞ω} {x : V 4}

lemma of_le (h : Framed g m k x) {l : ℕ∞ω} (hle : l ≤ k) : Framed g m l x :=
  ⟨h.cd.of_le hle, h.det, h.pull⟩

lemma eventually (h : Framed g m k x) (hk : k ≠ ∞) : ∀ᶠ z in 𝓝 x, Framed g m k z := by
  filter_upwards [h.cd.eventually hk, h.cd.continuousAt.matrix_det.eventually_ne h.det,
    eventually_eventually_nhds.mpr h.pull]
  exact fun _ => Framed.mk

lemma isMetricAt (h : Framed g m k x) : Coord.IsMetricAt k g x := by
  refine ⟨(contDiffAt_const.pull h.cd).congr_of_eventuallyEq
    (h.pull.mono fun _ hz => hz.symm), ?_, ?_⟩
  · filter_upwards [h.pull] with z hz
    rw [← hz]
    exact (isSymm_eta _).pull _
  · rw [← h.pull.self_of_nhds, ← gram_frameMid]
    exact (basis_frameMid h.det).det

lemma slice (hg : ContDiffAt ℝ k g x) (hs : ∀ᶠ z in 𝓝 x, Sliced (g z)) :
    Framed g (fun z => sliceCoframe (g z)) k x :=
  ⟨hs.self_of_nhds.contDiffAt_sliceCoframe.comp x hg, hs.self_of_nhds.det_sliceCoframe_pos.ne',
    hs.mono fun _ hz => hz.sliceCoframe_pull⟩

end Framed

/-! ## Canonical construction -/

def metricTrace (g p : Mat 4 4) : ℝ :=
  ∑ i, ∑ j, g⁻¹ i j * p i j

/-- Pointwise construction. `dm` is the partial-derivative array. -/
def buildSlot (g m p : Mat 4 4) (Γ : T3 4) (dm : Fin 4 → Mat 4 4) : Fiber :=
  let f := frameMid m
  fun i => byBasis X f Y₀ (f i)
    (fun j => evalOne f (fun k => Γ k i j) - g i j • Y₀ - p i j • X - frameMid (dm i) j)
    (evalOne f (g⁻¹ *ᵥ p i))

/-- Pointwise scale tractor construction. `s` is its bottom slot, recovered from
the trace of the Hessian. -/
def buildISlot (g m p : Mat 4 4) (u : ℝ) (N : V 4) (hess : Mat 4 4) : V 6 :=
  let s := -metricTrace g (hess + u • p) / 4
  u • Y₀ + s • X + evalOne (frameMid m) N

def build (g m p : V 4 → Mat 4 4) (x : V 4) : Fiber :=
  buildSlot (g x) (m x) (p x) (Coord.christ g x) (fun i => pd i m x)

def buildI (g m p : V 4 → Mat 4 4) (u : V 4 → ℝ) (x : V 4) : V 6 :=
  buildISlot (g x) (m x) (p x) (u x) (Coord.gradUp g u x) (Coord.hessian g u x)

/-- Canonical connection in the given coframe. -/
def canon (g m : V 4 → Mat 4 4) : Conn :=
  build g m (Coord.schouten g)

def canonI (g m : V 4 → Mat 4 4) (u : V 4 → ℝ) : V 4 → V 6 :=
  buildI g m (Coord.schouten g) u

lemma buildSlot_e (g m p : Mat 4 4) (Γ : T3 4) (dm : Fin 4 → Mat 4 4)
    (hd : m.det ≠ 0) :
    e (buildSlot g m p Γ dm) = frameMid m :=
  funext fun _ => (basis_frameMid hd).byBasis_ξ ..

lemma buildISlot_top (g m p : Mat 4 4) (u : ℝ) (N : V 4) (hess : Mat 4 4) :
    buildISlot g m p u N hess 0 = u := by
  simp [buildISlot, evalOne, Finset.sum_apply, frameMid]

lemma omegaOf_buildI (g m p : V 4 → Mat 4 4) (u : V 4 → ℝ) :
    omegaOf (buildI g m p u) = u := funext fun _ => buildISlot_top ..

lemma omegaOf_canonI (g m : V 4 → Mat 4 4) (u : V 4 → ℝ) :
    omegaOf (canonI g m u) = u := omegaOf_buildI ..

section

variable {g m : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}

namespace Framed
variable (hg : Framed g m k x) (p : V 4 → Mat 4 4)
include hg

lemma build_e : e (build g m p x) = frameMid (m x) :=
  buildSlot_e _ _ _ _ _ hg.det

lemma build_coframe : coframe (build g m p x) = m x := by
  ext i j
  simp [coframe, hg.build_e, frameMid]

lemma build_metric : metric (build g m p x) = g x := by
  rw [metric, hg.build_e, gram_frameMid, hg.pull.self_of_nhds]

lemma build_Y : Y (build g m p x) = Y₀ := by rw [Y, hg.build_e, dual_frameMid hg.det]

lemma canon_e : e (canon g m x) = frameMid (m x) := hg.build_e _

lemma canon_coframe : coframe (canon g m x) = m x := hg.build_coframe _

lemma canon_metric : metric (canon g m x) = g x := hg.build_metric _

lemma canon_Y : Y (canon g m x) = Y₀ := hg.build_Y _

end Framed

end

/-! ## Regularity of the pointwise recipes -/

section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S} {k : ℕ∞ω}
    {g m p : S → Mat 4 4}

lemma cd_metricTrace (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0) (hp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (fun z => metricTrace (g z) (p z)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hg.matrix_inv hd).matrix_elem i j).mul (hp.matrix_elem i j)

lemma cd_contorsion {f : S → Frame} {T : S → Fin 4 → Fin 4 → V 6}
    (hf : ContDiffAt ℝ k f x) (hd : (gram (f x)).det ≠ 0) (ht : ContDiffAt ℝ k T x) :
    ContDiffAt ℝ k (fun z => contorsion (f z) (T z)) x := by
  have gi := (cd_gram hf).matrix_inv hd
  rw [contDiffAt_pi] at hf ht
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    gi.matrix_mulVec (contDiffAt_pi.mpr fun l => ?_)
  exact (((cd_pair (hf l) (contDiffAt_pi.mp (ht i) j)).sub
      (cd_pair (hf i) (contDiffAt_pi.mp (ht j) l))).add
      (cd_pair (hf j) (contDiffAt_pi.mp (ht l) i))).div_const _

lemma cd_buildSlot {Γ : S → T3 4} {dm : S → Fin 4 → Mat 4 4}
    (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0) (hm : ContDiffAt ℝ k m x)
    (hd' : (m x).det ≠ 0) (hp : ContDiffAt ℝ k p x)
    (hΓ : ContDiffAt ℝ k Γ x) (hdm : ContDiffAt ℝ k dm x) :
    ContDiffAt ℝ k (fun z => buildSlot (g z) (m z) (p z) (Γ z) (dm z)) x := by
  have hf := cd_frameMid hm
  refine contDiffAt_pi.mpr fun i =>
    cd_byBasis contDiffAt_const hf contDiffAt_const (basis_frameMid hd').det
      (contDiffAt_pi.mp hf i) (contDiffAt_pi.mpr fun j => ?_)
      (cd_evalOne hf ((hg.matrix_inv hd).matrix_mulVec
        (contDiffAt_pi.mpr fun j => hp.matrix_elem i j)))
  simp only [contDiffAt_pi] at hΓ
  exact (((cd_evalOne hf (contDiffAt_pi.mpr fun _ => hΓ _ i j)).sub
    ((hg.matrix_elem i j).smul contDiffAt_const)).sub
    ((hp.matrix_elem i j).smul contDiffAt_const)).sub
    (contDiffAt_pi.mp (cd_frameMid (contDiffAt_pi.mp hdm i)) j)

lemma cd_buildISlot {u : S → ℝ} {N : S → V 4} {hess : S → Mat 4 4}
    (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0) (hm : ContDiffAt ℝ k m x)
    (hp : ContDiffAt ℝ k p x) (hu : ContDiffAt ℝ k u x) (hN : ContDiffAt ℝ k N x)
    (hh : ContDiffAt ℝ k hess x) :
    ContDiffAt ℝ k (fun z => buildISlot (g z) (m z) (p z) (u z) (N z) (hess z)) x :=
  ((hu.smul contDiffAt_const).add
    (((cd_metricTrace hg hd (hh.add (hu.smul hp))).neg.div_const _).smul contDiffAt_const)).add
    (cd_evalOne (cd_frameMid hm) hN)

end

section
variable {A : Conn} {x : V 4} {k : ℕ∞ω}

lemma cd_sch (ha : ContDiffAt ℝ (k+1) A x) (hd : (metric (A x)).det ≠ 0) :
    ContDiffAt ℝ k (sch A) x := by
  have ha' : ContDiffAt ℝ k A x := ha.of_le le_self_add
  exact contDiffAt_matrix.mpr fun i j =>
    (cd_pair (cd_Y ha' hd) (contDiffAt_pi.mp (cd_D ha' (contDiffAt_pi.mp (cd_e ha) j)) i)).neg

lemma cd_wCurv (ha : ContDiffAt ℝ (k+1) A x) :
    ContDiffAt ℝ k (wCurv A) x := by
  have he := cd_e (ha.of_le (show k ≤ k + 1 from le_self_add))
  have hf := cd_F ha
  refine contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr fun k =>
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact cd_pair (contDiffAt_pi.mp he l)
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hf i) j).matrix_mulVec (contDiffAt_pi.mp he k))

variable {I : V 4 → V 6}

lemma cd_omegaOf (hi : ContDiffAt ℝ k I x) :
    ContDiffAt ℝ k (omegaOf I) x :=
  contDiffAt_pi.mp hi 0

lemma pd_omegaOf_sub (ha : ∀ i, skew (A x i)) (hi : DifferentiableAt ℝ I x) (i : Fin 4) :
    pd i (omegaOf I) x - pair (I x) (e (A x) i) = D A I x i 0 := by
  have h := pd_pair_D (ha i) hi (differentiableAt_const X)
  simp_rw [pair_X_right] at h
  rw [D_X] at h
  exact sub_eq_iff_eq_add.mpr h

lemma pd_omegaOf (ha : ∀ i, skew (A x i)) (hi : DifferentiableAt ℝ I x)
    (hp : D A I x = 0) (i : Fin 4) :
    pd i (omegaOf I) x = pair (I x) (e (A x) i) := by
  rw [← sub_eq_zero, pd_omegaOf_sub ha hi, hp]
  rfl

lemma gradUp_omegaOf (ha : ∀ i, skew (A x i)) (hi : DifferentiableAt ℝ I x)
    (hp : D A I x = 0) :
    Coord.gradUp (toMetric A) (omegaOf I) x = horizontal (e (A x)) (I x) := by
  unfold Coord.gradUp
  simp_rw [pd_omegaOf ha hi hp, pair_comm (I x)]
  rfl

lemma parallel_decomp (ha : Good (A x)) (hi : DifferentiableAt ℝ I x)
    (hp : D A I x = 0) :
    I x = omegaOf I x • Y (A x) + pair (I x) (Y (A x)) • X +
      evalOne (e (A x)) (Coord.gradUp (toMetric A) (omegaOf I) x) := by
  rw [gradUp_omegaOf ha.sk hi hp, omegaOf, ← pair_X_left (I x), pair_comm (I x)]
  exact ha.basis.decomp _

lemma bil_inverse_pd_omegaOf (ha : Good (A x)) (hi : DifferentiableAt ℝ I x)
    (hp : D A I x = 0) :
    bil (metric (A x))⁻¹ (fun i => pd i (omegaOf I) x) (fun i => pd i (omegaOf I) x) =
      pair (I x) (I x) - 2 * pair (I x) (Y (A x)) * omegaOf I x := by
  simp_rw [pd_omegaOf ha.sk hi hp, pair_comm _ (e (A x) _)]
  rw [ha.basis.expansion (I x) (I x), omegaOf, pair_X_left, pair_comm _ (Y (A x))]
  simp only [metric, bil, mulVec, dotProduct, Finset.mul_sum]
  have he (s t u : ℝ) : s * (t * u) = t * s * u := by ring
  simp_rw [he (pair _ _) ((gram _)⁻¹ _ _)]
  ring

end

/-! ## Geometry contract -/

class GeometryAPI : Prop where
  /-- Koszul formula with torsion. -/
  D_e {A : Conn} {x : V 4} (ha : Regular A 1 x) (i j : Fin 4) :
    D A (fun z => e (A z) j) x i =
      evalOne (e (A x)) ((fun k => Coord.christ (toMetric A) x k i j) +
        contorsion (e (A x)) (K A x) i j) -
      metric (A x) i j • Y (A x) - sch A x i j • X

  D_e_of_K {A : Conn} {x : V 4} (ha : Regular A 1 x) (hk : K A x = 0) (i j : Fin 4) :
    D A (fun z => e (A z) j) x i =
      evalOne (e (A x)) (fun k => Coord.christ (toMetric A) x k i j) -
      metric (A x) i j • Y (A x) - sch A x i j • X

  sch_antisym {A : Conn} {x : V 4} (ha : Regular A 1 x) (i j : Fin 4) :
    sch A x i j - sch A x j i = -pair (Y (A x)) (K A x i j)

  D_Y {A : Conn} {x : V 4} (ha : Regular A 1 x) (i : Fin 4) :
    D A (fun z => Y (A z)) x i =
      evalOne (e (A x)) ((metric (A x))⁻¹ *ᵥ sch A x i)

  wCurv_eq {A : Conn} {x : V 4} (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    wCurv A x = Coord.riemann (toMetric A) x - kulkarni (metric (A x)) (sch A x)

  hessian_omegaOf {A : Conn} {I : V 4 → V 6} {x : V 4}
      (ha : Regular A 1 x) (hi : ContDiffAt ℝ 2 I x) (hp : ∀ᶠ z in 𝓝 x, D A I z = 0)
      (hk : K A x = 0) :
    Coord.hessian (toMetric A) (omegaOf I) x =
      -(pair (I x) (Y (A x)) • metric (A x) + omegaOf I x • sch A x)

  normal_to_curvature {A : Conn} {x : V 4} (ha : Regular A 2 x)
      (hk : ∀ᶠ z in 𝓝 x, K A z = 0) (hl : L A x = 0) :
    sch A x = Coord.schouten (toMetric A) x ∧ wCurv A x = Coord.weyl (toMetric A) x

  regular_build {g m p : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}
      (hg : Framed g m (k+1) x) (hp : ContDiffAt ℝ k p x) :
    Regular (build g m p) k x

  cd_buildI {g m p : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {k : ℕ∞ω}
      (hg : Framed g m (k+1) x) (hp : ContDiffAt ℝ k p x)
      (hu : ContDiffAt ℝ (k+2) u x) :
    ContDiffAt ℝ k (buildI g m p u) x

  regular_canon {g m : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}
      (hg : Framed g m (k+2) x) :
    Regular (canon g m) k x

  cd_canonI {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {k : ℕ∞ω}
      (hg : Framed g m (k+2) x) (hu : ContDiffAt ℝ (k+2) u x) :
    ContDiffAt ℝ k (canonI g m u) x

  canon_congr {g g' m m' : V 4 → Mat 4 4} {x : V 4}
      (hg : g =ᶠ[𝓝 x] g') (hm : m =ᶠ[𝓝 x] m') :
    canon g m x = canon g' m' x

  canonI_congr {g g' m m' : V 4 → Mat 4 4} {u u' : V 4 → ℝ} {x : V 4}
      (hg : g =ᶠ[𝓝 x] g') (hm : m =ᶠ[𝓝 x] m') (hu : u =ᶠ[𝓝 x] u') :
    canonI g m u x = canonI g' m' u' x

  normal_canon {g m : V 4 → Mat 4 4} {x : V 4} (hg : Framed g m 4 x) :
    Normal (canon g m) x

  normal_unique {A A' : Conn} {x : V 4}
      (ha : Regular A 2 x) (ha' : Regular A' 2 x)
      (hn : ∀ᶠ z in 𝓝 x, Normal A z) (hn' : ∀ᶠ z in 𝓝 x, Normal A' z)
      (he : ∀ᶠ z in 𝓝 x, e (A z) = e (A' z)) :
    A x = A' x

  /-- Construction, allowing approach from the physical side. -/
  vac_canon {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {κ : ℝ} {x : V 4}
      (hg : Framed g m 4 x) (hu : ContDiffAt ℝ 4 u x)
      (hv : x ∈ einClosure g u κ) :
    Vac (canon g m) (canonI g m u) κ x

  /-- Recovery on the physical interior. -/
  ricci_phys {A : Conn} {I : V 4 → V 6} {κ : ℝ} {x : V 4}
      (ha : Regular A 2 x) (hi : ContDiffAt ℝ 3 I x)
      (hv : ∀ᶠ z in 𝓝 x, Vac A I κ z) (ho : omegaOf I x ≠ 0) :
    Coord.ricci (phys (toMetric A) (omegaOf I)) x =
      (-3*κ) • phys (toMetric A) (omegaOf I) x

  vac_of_mem_closure {A : Conn} {I : V 4 → V 6} {κ : ℝ} {x : V 4}
      (ha : Regular A 1 x) (hi : ContDiffAt ℝ 1 I x)
      (hx : x ∈ closure {z | Vac A I κ z}) :
    Vac A I κ x

  /-- Boundary consequences from interior vacuum. -/
  vac_boundary {A : Conn} {I : V 4 → V 6} {κ : ℝ} {x : V 4}
      (ha : Regular A 2 x) (hi : ContDiffAt ℝ 2 I x)
      (hx : x ∈ closure (interior {z | Vac A I κ z})) :
    Vac A I κ x ∧
    sch A x = Coord.schouten (toMetric A) x ∧
    wCurv A x = Coord.weyl (toMetric A) x ∧
    Coord.hessian (toMetric A) (omegaOf I) x =
      -(pair (I x) (Y (A x)) • metric (A x) + omegaOf I x • sch A x) ∧
    ∀ i j, F A x i j *ᵥ I x = 0

  curvature_canon {g m : V 4 → Mat 4 4} {x : V 4} (hg : Framed g m 4 x) :
    sch (canon g m) x = Coord.schouten g x ∧ wCurv (canon g m) x = Coord.weyl g x

  /-- Curvature vanishes at the vertex. -/
  apex_F {A : Conn} {I : V 4 → V 6} {x : V 4} {c : ℝ}
      (ha : Regular A 2 x) (hi : ContDiffAt ℝ 2 I x)
      (hx : x ∈ vacClosure A I 0) (hc : c ≠ 0) (hv : I x = c • X) :
    F A x = 0

  /-- Horizontal curvature vanishes along a boundary generator from the vertex.
  The velocity proportionality off the vertex need not have bounded factor. -/
  generator_F {A : Conn} {I : V 4 → V 6} {γ : ℝ → V 4} {b c : ℝ} (hb : 0 ≤ b)
      (ha : ∀ t ∈ Icc 0 b, Regular A 4 (γ t))
      (hi : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 3 I (γ t))
      (hx : ∀ t ∈ Icc 0 b, γ t ∈ vacClosure A I 0)
      (hc : c ≠ 0) (hv : I (γ 0) = c • X)
      (hγ : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 γ t)
      (ho : ∀ t ∈ Icc 0 b, omegaOf I (γ t) = 0)
      (hvel : ∀ t ∈ Ioc 0 b, ∃ r : ℝ,
        deriv γ t = r • Coord.gradUp (toMetric A) (omegaOf I) (γ t)) :
    wCurv A (γ b) = 0 ∧
      ∀ i j, ∃ u : V 6, pair X u = 0 ∧ F A (γ b) i j = wedge X u

export GeometryAPI (D_e D_e_of_K sch_antisym D_Y wCurv_eq hessian_omegaOf
  normal_to_curvature regular_build cd_buildI regular_canon cd_canonI
  canon_congr canonI_congr normal_canon normal_unique vac_canon ricci_phys
  vac_of_mem_closure vac_boundary curvature_canon apex_F generator_F)

/-! ## Coordinate pullback calculus -/

section

variable {A : Conn} {y : V 4 → V 4} {x : V 4} {k : ℕ∞ω}

lemma pullback_eq_evalOne (A : Conn) (y : V 4 → V 4) (x : V 4) (i : Fin 4) :
    pullback A y x i = evalOne (A (y x)) ((jacmat y x).col i) := rfl

lemma evalOne_pullback (A : Conn) (y : V 4 → V 4) (x v : V 4) :
    evalOne (pullback A y x) v = evalOne (A (y x)) (jacmat y x *ᵥ v) := by
  simp only [evalOne, pullback, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma e_pullback (A : Conn) (y : V 4 → V 4) (x : V 4) :
    e (pullback A y x) = framePull (e (A (y x))) (jacmat y x) := by
  funext i
  rw [framePull, evalOne_e]
  rfl

lemma metric_pullback (A : Conn) (y : V 4 → V 4) (x : V 4) :
    metric (pullback A y x) = pull (metric (A (y x))) (jacmat y x) := by
  rw [metric, e_pullback, gram_framePull]
  rfl

lemma coframe_pullback (A : Conn) (y : V 4 → V 4) (x : V 4) :
    coframe (pullback A y x) = coframe (A (y x)) * jacmat y x := by
  ext i j
  change middle (e _ j) i = (coframe _ *ᵥ (jacmat y x).col j) i
  rw [e_pullback, coframe_mulVec]
  rfl

lemma pullback_comp {z : V 4 → V 4} (hz : DifferentiableAt ℝ z (y x))
    (hy : DifferentiableAt ℝ y x) :
    pullback A (z ∘ y) x = pullback (pullback A z) y x := by
  funext i
  rw [pullback_eq_evalOne A, pullback_eq_evalOne (pullback A z), evalOne_pullback,
    jacmat_comp hz hy]
  rfl

lemma pullback_id (A : Conn) : pullback A id = A := by
  funext x i
  simp [pullback, jacmat_id, Matrix.one_apply]

lemma pullback_congr {A' : Conn} {y' : V 4 → V 4} (hy : y =ᶠ[𝓝 x] y')
    (ha : A (y x) = A' (y x)) :
    pullback A y x = pullback A' y' x := by
  unfold pullback
  rw [ha, hy.jacmat_eq, hy.eq_of_nhds]

lemma skew_pullback (hs : ∀ j, skew (A (y x) j)) (i : Fin 4) :
    skew (pullback A y x i) :=
  skew_evalOne _ hs _

lemma good_pullback (ha : Good (A (y x))) (hd : (jacmat y x).det ≠ 0) :
    Good (pullback A y x) := by
  rw [good_iff, coframe_pullback, det_mul]
  exact ⟨skew_pullback ha.sk, mul_ne_zero ha.det_coframe hd⟩

lemma cd_pullback (ha : ContDiffAt ℝ k A (y x)) (hy : ContDiffAt ℝ (k+1) y x) :
    ContDiffAt ℝ k (pullback A y) x :=
  contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ =>
    ((hy.jacmat le_rfl).matrix_elem j i).smul
      (contDiffAt_pi.mp (ha.comp _ (hy.of_le le_self_add)) j)

lemma Regular.pullback (ha : Regular A k (y x)) (hy : ContDiffAt ℝ (k+1) y x)
    (hd : (jacmat y x).det ≠ 0) :
    Regular (Cartan.pullback A y) k x := by
  refine ⟨cd_pullback ha.cd hy, ?_⟩
  filter_upwards [hy.continuousAt.eventually ha.eventually_good,
    (hy.jacmat le_rfl).continuousAt.matrix_det.eventually_ne hd]
  exact fun _ => good_pullback

lemma D_pullback {u : V 4 → V 6} (hy : DifferentiableAt ℝ y x)
    (hu : DifferentiableAt ℝ u (y x)) (i : Fin 4) :
    D (pullback A y) (u ∘ y) x i = evalOne (D A u (y x)) ((jacmat y x).col i) := by
  rw [D, pd_comp hu hy, pullback_eq_evalOne, evalOne_mulVec]
  simp only [fderiv_apply_eq_sum_pd, evalOne, D, smul_add, Finset.sum_add_distrib]
  rfl

end

/-! ## Gauge calculus -/

section

variable {A : Conn} {H : V 4 → Mat 6 6} {x : V 4} {k : ℕ∞ω}

lemma changeGauge_mul (hd : (H x).det ≠ 0) (i : Fin 4) :
    changeGauge A H x i * H x = H x * A x i - pd i H x := by
  rw [changeGauge, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), mul_one]

lemma eq_changeGauge_iff {B : Fiber} (hd : (H x).det ≠ 0) :
    B = changeGauge A H x ↔ ∀ i, B i * H x = H x * A x i - pd i H x := by
  constructor
  · rintro rfl
    exact changeGauge_mul hd
  · intro h
    funext i
    rw [changeGauge, ← h, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]

lemma changeGauge_congr {A' : Conn} {H' : V 4 → Mat 6 6}
    (ha : A x = A' x) (hh : H =ᶠ[𝓝 x] H') :
    changeGauge A H x = changeGauge A' H' x := by
  funext i
  rw [changeGauge, changeGauge, hh.eq_of_nhds, ha, hh.pd_eq]

lemma cd_changeGauge (ha : ContDiffAt ℝ k A x) (hh : ContDiffAt ℝ (k+1) H x)
    (hd : (H x).det ≠ 0) :
    ContDiffAt ℝ k (changeGauge A H) x := by
  have hh' : ContDiffAt ℝ k H x := hh.of_le le_self_add
  exact contDiffAt_pi.mpr fun i =>
    ((hh'.matrix_mul (contDiffAt_pi.mp ha i)).sub (hh.pd i le_rfl)).matrix_mul (hh'.matrix_inv hd)

lemma changeGauge_const (A : Conn) (h : Mat 6 6) :
    changeGauge A (fun _ => h) = fun x i => h * A x i * h⁻¹ := by
  funext x i
  rw [changeGauge, pd_const, sub_zero]

lemma changeGauge_one (A : Conn) :
    changeGauge A (fun _ => 1) = A := by
  rw [changeGauge_const]
  simp

lemma D_changeGauge {u : V 4 → V 6} (hd : (H x).det ≠ 0)
    (hh : DifferentiableAt ℝ H x) (hu : DifferentiableAt ℝ u x) (i : Fin 4) :
    D (changeGauge A H) (fun z => H z *ᵥ u z) x i = H x *ᵥ D A u x i := by
  rw [D, D, pd_matrix_mulVec hh hu, mulVec_mulVec, changeGauge_mul hd, sub_mulVec,
    mulVec_add, mulVec_mulVec]
  abel

lemma changeGauge_comp {G : V 4 → Mat 6 6}
    (hh : DifferentiableAt ℝ H x) (hg : DifferentiableAt ℝ G x)
    (hd : (H x).det ≠ 0) (hd' : (G x).det ≠ 0) :
    changeGauge (changeGauge A H) G x = changeGauge A (fun z => G z * H z) x := by
  rw [eq_changeGauge_iff]
  · intro i
    rw [← Matrix.mul_assoc, changeGauge_mul hd', pd_matrix_mul hg hh, Matrix.sub_mul,
      Matrix.mul_assoc, changeGauge_mul hd, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [det_mul]
    exact mul_ne_zero hd' hd

lemma changeGauge_inv (hh : DifferentiableAt ℝ H x) (hd : (H x).det ≠ 0) :
    changeGauge (changeGauge A H) (fun z => (H z)⁻¹) x = A x := by
  have hi : ((H x)⁻¹).det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hd
  have e : (fun z => (H z)⁻¹ * H z) =ᶠ[𝓝 x] fun _ => 1 :=
    (hh.continuousAt.matrix_det.eventually_ne hd).mono fun _ h =>
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  rw [changeGauge_comp hh (hh.matrix_inv hd) hd hi,
    changeGauge_congr rfl e, changeGauge_one]

lemma pullback_changeGauge {y : V 4 → V 4} (hy : DifferentiableAt ℝ y x)
    (hh : DifferentiableAt ℝ H (y x)) :
    pullback (changeGauge A H) y x = changeGauge (pullback A y) (H ∘ y) x := by
  funext i
  unfold pullback changeGauge
  rw [pd_comp hh hy, fderiv_apply_eq_sum_pd]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Finset.sum_sub_distrib, Matrix.sum_mul,
    ← Matrix.smul_mul, smul_sub, jacmat_apply]
  rfl

lemma skew_changeGauge (hh : DifferentiableAt ℝ H x)
    (ho : ∀ᶠ z in 𝓝 x, IsOrtho (H z))
    (i : Fin 4) (hs : skew (A x i)) :
    skew (changeGauge A H x i) := by
  have o := ho.self_of_nhds
  have sur := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr o.det_ne))
  apply skew_iff_pair.mpr
  intro v w
  obtain ⟨v,rfl⟩ := sur v
  obtain ⟨w,rfl⟩ := sur w
  have e : (fun z => pair (H z *ᵥ v) (H z *ᵥ w)) =ᶠ[𝓝 x] (fun _ => pair v w) :=
    ho.mono fun z hz => hz.pair_map ..
  have df (u : V 6) : DifferentiableAt ℝ (fun z => H z *ᵥ u) x :=
    hh.matrix_mulVec (differentiableAt_const u)
  have ed := e.pd_eq (i := i)
  simp only [pd_const, pd_pair (df v) (df w), pd_matrix_mulVec hh (differentiableAt_const _),
    mulVec_zero, add_zero] at ed
  rw [mulVec_mulVec, mulVec_mulVec, changeGauge_mul o.det_ne, sub_mulVec, sub_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, pair_sub_left, pair_sub_right, o.pair_map,
    o.pair_map, hs.pair_left, eq_neg_of_add_eq_zero_left ed]
  ring

lemma diff_factor (hh : DifferentiableAt ℝ H x) (hne : factor (H x) ≠ 0) :
    DifferentiableAt ℝ (fun z => factor (H z)) x := by
  have h : ContDiffAt ℝ 1 factor (H x) := cd_factor contDiffAt_id hne
  exact (h.differentiableAt (by decide)).comp x hh

lemma e_changeGauge (hh : DifferentiableAt ℝ H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (i : Fin 4) :
    e (changeGauge A H x) i = H x *ᵥ (factor (H x) • e (A x) i +
      pd i (fun z => factor (H z)) x • X) := by
  have g := hg.self_of_nhds
  have dr := diff_factor hh g.factor_ne
  have e : (fun z => H z *ᵥ (factor (H z) • X)) =ᶠ[𝓝 x] (fun _ => X) :=
    hg.mono fun z hz => hz.map_smul_X
  rw [← D_X (changeGauge A H), ← D_congr rfl e,
    D_changeGauge g.det_ne hh (dr.fun_smul (differentiableAt_const X)),
    D_smul dr (differentiableAt_const X), D_X, add_comm]

lemma coframe_changeGauge (hs : ∀ i, skew (A x i))
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    coframe (changeGauge A H x) = factor (H x) • (quotientMap (H x) * coframe (A x)) := by
  ext i j
  have g := hg.self_of_nhds
  change middle (e _ j) i =
    (factor (H x) • (quotientMap (H x) *ᵥ middle (e (A x) j))) i
  rw [e_changeGauge hh hg, mulVec_add, mulVec_smul, mulVec_smul, g.map_X, middle_add,
    middle_smul, middle_smul, middle_smul, middle_X, smul_zero, smul_zero, add_zero,
    g.middle_map (show e (A x) j 0 = 0 from (hs j).mulVec_X_zero)]

lemma metric_changeGauge (hs : ∀ i, skew (A x i))
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    metric (changeGauge A H x) = factor (H x)^2 • metric (A x) := by
  ext i j
  rw [Matrix.smul_apply, metric_apply, metric_apply, e_changeGauge hh hg, e_changeGauge hh hg,
    hg.self_of_nhds.ortho.pair_map]
  have h (i) : e (A x) i 0 = 0 := (hs i).mulVec_X_zero
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right]
  simp only [pair_X_left, pair_X_right, h, X_zero, smul_eq_mul]
  ring

lemma good_changeGauge (ha : Good (A x))
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    Good (changeGauge A H x) := by
  refine ⟨fun i => skew_changeGauge hh (hg.mono fun _ h => h.ortho) i (ha.sk i), ?_⟩
  rw [metric_changeGauge ha.sk hh hg, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hg.self_of_nhds.factor_ne)) ha.det

lemma Regular.changeGauge (ha : Regular A k x) (hh : ContDiffAt ℝ (k+1) H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    Regular (Cartan.changeGauge A H) k x := by
  refine ⟨cd_changeGauge ha.cd hh hg.self_of_nhds.det_ne, ?_⟩
  have hh' : ContDiffAt ℝ 1 H x := hh.of_le le_add_self
  filter_upwards [ha.eventually_good, hh'.eventually (by decide),
    eventually_eventually_nhds.mpr hg] with z ha' hh' hg'
  exact good_changeGauge ha' (hh'.differentiableAt (by decide)) hg'

end

/-! ## Gauge lift and ODE -/

/-- Pointwise recipe for the lift of a conformal relation with scale `r`.
Maps the scaled source frame to the target. -/
def liftPoint (a a' : Fiber) (r : ℝ) (dr : V 4) : Mat 6 6 :=
  let ξ := r • X
  let f := frameScale X (e a) r dr
  byBasis ξ f (dual ξ f) X (e a') (Y a')

def gaugeLift (A A' : Conn) (r : V 4 → ℝ) (x : V 4) : Mat 6 6 :=
  liftPoint (A x) (A' x) (r x) (fun i => pd i r x)

section
variable {a a' : Fiber} {r : ℝ} (ha : Good a) (hr : r ≠ 0)
include ha hr

lemma scale_basis (dr : V 4) :
    IsBasis (r • X) (frameScale X (e a) r dr)
      (dual (r • X) (frameScale X (e a) r dr)) := by
  apply (ha.frame.scale hr dr).basis
  rwa [pair_smul_right, pair_X_right, Y₀_zero, mul_one]

lemma liftPoint_map_scaled_X (dr : V 4) :
    liftPoint a a' r dr *ᵥ (r • X) = X :=
  (scale_basis ha hr dr).byBasis_ξ ..

lemma liftPoint_map_X (dr : V 4) :
    liftPoint a a' r dr *ᵥ X = r⁻¹ • X := by
  conv_lhs => arg 2; rw [← inv_smul_smul₀ hr X]
  rw [mulVec_smul, liftPoint_map_scaled_X ha hr]

lemma liftPoint_factor (dr : V 4) : factor (liftPoint a a' r dr) = r := by
  rw [factor_eq (liftPoint_map_X ha hr _), inv_inv]

lemma liftPoint_map_scaled_e (dr : V 4) (i : Fin 4) :
    liftPoint a a' r dr *ᵥ (r • e a i + dr i • X) = e a' i :=
  (scale_basis ha hr dr).byBasis_frame ..

lemma liftPoint_isGauge (ha' : Good a') (hg : metric a' = r^2 • metric a)
    (dr : V 4) : IsGauge (liftPoint a a' r dr) := by
  refine ⟨(scale_basis ha hr dr).byBasis_ortho ha'.basis ?_, _, liftPoint_map_X ha hr _⟩
  rw [ha.frame.gram_frameScale]
  exact hg

end

lemma cd_liftPoint {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω}
    {a a' : S → Fiber} {r : S → ℝ} {dr : S → V 4} {x : S}
    (ha : ContDiffAt ℝ k a x) (ha' : ContDiffAt ℝ k a' x)
    (hg : Good (a x)) (hg' : Good (a' x))
    (hr : ContDiffAt ℝ k r x) (hne : r x ≠ 0) (hdr : ContDiffAt ℝ k dr x) :
    ContDiffAt ℝ k (fun z => liftPoint (a z) (a' z) (r z) (dr z)) x := by
  have hd := (scale_basis hg hne (dr x)).det
  have hξ : ContDiffAt ℝ k (fun z => r z • X) x := hr.smul contDiffAt_const
  have hf := cd_frameScale (contDiffAt_const (c := X)) (cd_e ha) hr hdr
  refine cd_byBasis hξ hf (cd_dual hξ hf ?_ hd) hd contDiffAt_const (cd_e ha') (cd_Y ha' hg'.det)
  rwa [pair_smul_right, pair_X_right, Y₀_zero, mul_one]

lemma cd_gaugeLift {A A' : Conn} {k : ℕ∞ω} {x : V 4} {r : V 4 → ℝ}
    (ha : Regular A k x) (ha' : Regular A' k x) (hr : ContDiffAt ℝ (k+1) r x) (hne : r x ≠ 0) :
    ContDiffAt ℝ k (gaugeLift A A' r) x :=
  cd_liftPoint ha.cd ha'.cd ha.good ha'.good (hr.of_le le_self_add) hne
    (contDiffAt_pi.mpr fun i => hr.pd i le_rfl)

/-- Velocity dictated by the middle slot when prescribing the transformed connection `B`
along a curve. -/
def cartanVel (a : Fiber) (B H : Mat 6 6) : V 4 :=
  (coframe a)⁻¹ *ᵥ middle ((adj H * B * H) *ᵥ X)

/-- ODE field for a coordinate map `y` and gauge `H` along a curve.
Here `a` is the source connection at `y`; `H` maps to the target. -/
def cartanField (a : Fiber) (B H : Mat 6 6) : V 4 × Mat 6 6 :=
  let v := cartanVel a B H
  (v, H * evalOne a v - B * H)

section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω}
    {a : S → Fiber} {B H : S → Mat 6 6} {x : S}

lemma cd_cartanVel (ha : ContDiffAt ℝ k a x) (hd : (coframe (a x)).det ≠ 0)
    (hb : ContDiffAt ℝ k B x) (hh : ContDiffAt ℝ k H x) :
    ContDiffAt ℝ k (fun z => cartanVel (a z) (B z) (H z)) x :=
  ((cd_coframe ha).matrix_inv hd).matrix_mulVec
    (cd_middle ((((cd_adj hh).matrix_mul hb).matrix_mul hh).matrix_mulVec contDiffAt_const))

lemma cd_cartanField (ha : ContDiffAt ℝ k a x) (hd : (coframe (a x)).det ≠ 0)
    (hb : ContDiffAt ℝ k B x) (hh : ContDiffAt ℝ k H x) :
    ContDiffAt ℝ k (fun z => cartanField (a z) (B z) (H z)) x := by
  have hv := cd_cartanVel ha hd hb hh
  exact hv.prodMk ((hh.matrix_mul (cd_evalOne ha hv)).sub (hb.matrix_mul hh))

end

/-! ## Gauge contract -/

class GaugeAPI : Prop where
  F_pullback {A : Conn} {y : V 4 → V 4} {x : V 4}
      (ha : DifferentiableAt ℝ A (y x)) (hy : ContDiffAt ℝ 2 y x)
      (i j : Fin 4) :
    F (pullback A y) x i j =
      ∑ k, ∑ l, (jacmat y x k i * jacmat y x l j) • F A (y x) k l

  F_changeGauge {A : Conn} {H : V 4 → Mat 6 6} {x : V 4}
      (ha : DifferentiableAt ℝ A x) (hh : ContDiffAt ℝ 2 H x) (hd : (H x).det ≠ 0)
      (i j : Fin 4) :
    F (changeGauge A H) x i j = H x * F A x i j * (H x)⁻¹

  normal_pullback {A : Conn} {y : V 4 → V 4} {x : V 4}
      (ha : Regular A 1 (y x)) (hy : ContDiffAt ℝ 2 y x) (hd : (jacmat y x).det ≠ 0)
      (hn : Normal A (y x)) :
    Normal (pullback A y) x

  normal_changeGauge {A : Conn} {H : V 4 → Mat 6 6} {x : V 4}
      (ha : Regular A 1 x) (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (hn : Normal A x) :
    Normal (changeGauge A H) x

  /-- Naturality under diffeomorphisms. -/
  canon_pullback {g m : V 4 → Mat 4 4} {y : V 4 → V 4} {x : V 4}
      (hg : Framed g m 4 (y x)) (hy : ContDiffAt ℝ 5 y x) (hd : (jacmat y x).det ≠ 0) :
    canon (Coord.pullback y g) (fun z => m (y z) * jacmat y z) x = pullback (canon g m) y x

  canonI_pullback {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {y : V 4 → V 4} {x : V 4}
      (hg : Framed g m 4 (y x)) (hy : ContDiffAt ℝ 5 y x) (hd : (jacmat y x).det ≠ 0)
      (hu : ContDiffAt ℝ 4 u (y x)) :
    canonI (Coord.pullback y g) (fun z => m (y z) * jacmat y z) (u ∘ y) x = canonI g m u (y x)

  /-- Naturality under constant change of coframe and constant rescaling. -/
  canon_const {g m : V 4 → Mat 4 4} {x : V 4} {h : Mat 6 6}
      (hg : Framed g m 4 x) (hh : IsGauge h) (h₀ : h *ᵥ Y₀ = factor h • Y₀) :
    canon (fun z => factor h ^ 2 • g z) (fun z => factor h • (quotientMap h * m z)) x =
      fun i => h * canon g m x i * h⁻¹

  canonI_const {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {h : Mat 6 6}
      (hg : Framed g m 4 x) (hu : ContDiffAt ℝ 4 u x)
      (hh : IsGauge h) (h₀ : h *ᵥ Y₀ = factor h • Y₀) (c : ℝ) :
    canonI (fun z => factor h ^ 2 • g z) (fun z => factor h • (quotientMap h * m z))
      (fun z => c * factor h * u z) x =
      c • (h *ᵥ canonI g m u x)

  lift_normal {A A' : Conn} {r : V 4 → ℝ} {x : V 4}
      (ha : Regular A 3 x) (ha' : Regular A' 3 x)
      (hr : ContDiffAt ℝ 4 r x) (hne : r x ≠ 0)
      (hn : ∀ᶠ z in 𝓝 x, Normal A z) (hn' : ∀ᶠ z in 𝓝 x, Normal A' z)
      (hg : ∀ᶠ z in 𝓝 x, metric (A' z) = r z ^ 2 • metric (A z)) :
    changeGauge A (gaugeLift A A' r) x = A' x

  lift_unique {A A' : Conn} {H : V 4 → Mat 6 6} {x : V 4}
      (ha : Good (A x)) (hh : DifferentiableAt ℝ H x)
      (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (he : changeGauge A H x = A' x) :
    gaugeLift A A' (fun z => factor (H z)) x = H x

  /-- Lift a conformal relation known on the physical side, in the vacuum case. -/
  lift_vac {A A' : Conn} {I I' : V 4 → V 6} {κ : ℝ} {r : V 4 → ℝ} {x : V 4}
      (ha : Regular A 3 x) (ha' : Regular A' 3 x)
      (hi : ContDiffAt ℝ 3 I x) (hi' : ContDiffAt ℝ 3 I' x)
      (hr : ContDiffAt ℝ 4 r x) (hne : r x ≠ 0)
      (hx : x ∈ closure (interior {z | Vac A I κ z ∧ Vac A' I' κ z ∧
        metric (A' z) = r z ^ 2 • metric (A z) ∧ omegaOf I' z = r z * omegaOf I z})) :
    IsGauge (gaugeLift A A' r x) ∧ factor (gaugeLift A A' r x) = r x ∧
    changeGauge A (gaugeLift A A' r) x = A' x ∧
    gaugeLift A A' r x *ᵥ I x = I' x

  /-- Gauge preservation under the Cartan ODE (matrix part only).
  `a` will typically be `A ∘ y`, with `y` itself evolving by the
  other part of `cartanField`. -/
  isGauge_of_ode {s : Set ℝ} (hs : OrdConnected s)
      {a : ℝ → Fiber} {B H : ℝ → Mat 6 6}
      (ca : ContinuousOn a s) (cb : ContinuousOn B s)
      (ha : ∀ t ∈ s, Good (a t)) (hb : ∀ t ∈ s, skew (B t))
      (dH : ∀ t ∈ s, HasDerivWithinAt H (cartanField (a t) (B t) (H t)).2 s t)
      {t : ℝ} (ht : t ∈ s) (init : IsGauge (H t)) :
    ∀ t ∈ s, IsGauge (H t)

  /-- The middle equation for Cartan velocity (modulo the distinguished line
  in the target). -/
  cartanVel_iff {a : Fiber} {B h : Mat 6 6}
      (ha : Good a) (hb : skew B) (hh : IsGauge h) (v : V 4) :
    v = cartanVel a B h ↔
      factor h • middle (h *ᵥ evalOne (e a) v) = middle (B *ᵥ X)

  /-- Conversely, if a gauge curve intertwines, velocity is necessarily the
  Cartan velocity. -/
  eq_cartanVel {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
      {a : Fiber} {B : Mat 6 6} {H : ℝ → Mat 6 6} {v : V 4}
      (ha : Good a) (hb : skew B) (hg : ∀ᶠ r in 𝓝[s] t, IsGauge (H r))
      (dH : HasDerivWithinAt H (H t * evalOne a v - B * H t) s t) :
    v = cartanVel a B (H t)

export GaugeAPI (F_pullback F_changeGauge normal_pullback normal_changeGauge
  canon_pullback canonI_pullback canon_const canonI_const lift_normal lift_unique lift_vac
  isGauge_of_ode cartanVel_iff eq_cartanVel)

section
variable [GaugeAPI] {A : Conn} {I : V 4 → V 6} {κ : ℝ} {x : V 4}

lemma vac_pullback {y : V 4 → V 4}
    (ha : Regular A 1 (y x)) (hi : DifferentiableAt ℝ I (y x))
    (hy : ContDiffAt ℝ 2 y x) (hd : (jacmat y x).det ≠ 0)
    (hv : Vac A I κ (y x)) :
    Vac (pullback A y) (I ∘ y) κ x := by
  refine ⟨normal_pullback ha hy hd hv.normal, ?_, hv.normEq⟩
  funext i
  rw [D_pullback (hy.differentiableAt (by decide)) hi, hv.parallel]
  simp [evalOne]

lemma vac_changeGauge {H : V 4 → Mat 6 6}
    (ha : Regular A 1 x) (hi : DifferentiableAt ℝ I x)
    (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (hv : Vac A I κ x) :
    Vac (changeGauge A H) (fun z => H z *ᵥ I z) κ x := by
  have g := hg.self_of_nhds
  refine ⟨normal_changeGauge ha hh hg hv.normal, ?_, (g.ortho.pair_map _ _).trans hv.normEq⟩
  funext i
  rw [D_changeGauge g.det_ne (hh.differentiableAt (by decide)) hi, hv.parallel]
  simp

end

/-! ## Generator corollary -/

lemma metricTrace_self {g : Mat 4 4} (hs : g.IsSymm) (hd : g.det ≠ 0) :
    metricTrace g g = 4 := by
  have e : g⁻¹ * gᵀ = 1 := by
    rw [hs.eq, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  calc
    _ = ∑ i, (g⁻¹ * gᵀ) i i := rfl
    _ = 4 := by rw [e]; norm_num

lemma metricTrace_smul_right (g p : Mat 4 4) (r : ℝ) :
    metricTrace g (r • p) = r * metricTrace g p := by
  simp only [metricTrace, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma buildI_apex {g m p : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {c : ℝ}
    (hs : (g x).IsSymm) (hd : (g x).det ≠ 0)
    (hu : u x = 0) (hd₁ : ∀ i, pd i u x = 0)
    (hd₂ : Coord.hessian g u x = c • g x) :
    buildI g m p u x = (-c) • X := by
  have he : Coord.gradUp g u x = 0 := by
    rw [Coord.gradUp, show (fun i => pd i u x) = (0 : V 4) from funext hd₁, mulVec_zero]
  simp only [buildI, buildISlot, hu, zero_smul, hd₂, he, add_zero, zero_add, evalOne_zero]
  rw [metricTrace_smul_right, metricTrace_self hs hd]
  congr 1
  ring

lemma canonI_apex {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4} {c : ℝ}
    (hs : (g x).IsSymm) (hd : (g x).det ≠ 0)
    (hu : u x = 0) (hd₁ : ∀ i, pd i u x = 0)
    (hd₂ : Coord.hessian g u x = c • g x) :
    canonI g m u x = (-c) • X :=
  buildI_apex hs hd hu hd₁ hd₂

section
variable [GeometryAPI]

lemma mem_vacClosure_canon {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {κ : ℝ} {x : V 4}
    (hg : Framed g m 4 x) (hu : ContDiffAt ℝ 4 u x) (hx : x ∈ einClosure g u κ) :
    x ∈ vacClosure (canon g m) (canonI g m u) κ := by
  unfold einClosure at hx
  unfold vacClosure
  rw [mem_closure_iff_frequently] at hx ⊢
  refine (hx.and_eventually (eventually_eventually_nhds.mpr
    ((hg.eventually (by decide)).and (hu.eventually (by decide))))).mono ?_
  rintro y ⟨hy,reg⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [isOpen_interior.mem_nhds hy, reg] with z hz hr
  rw [omegaOf_canonI]
  exact ⟨(interior_subset hz).1, vac_canon hr.1 hr.2 (subset_closure hz)⟩

lemma generator_weyl {g m : V 4 → Mat 4 4} {u : V 4 → ℝ}
    {γ : ℝ → V 4} {b c : ℝ} (hb : 0 ≤ b)
    (hg : ∀ t ∈ Icc 0 b, Framed g m 6 (γ t))
    (hu : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 6 u (γ t))
    (hx : ∀ t ∈ Icc 0 b, γ t ∈ einClosure g u 0)
    (hc : c ≠ 0) (hd₁ : ∀ i, pd i u (γ 0) = 0)
    (hd₂ : Coord.hessian g u (γ 0) = c • g (γ 0))
    (hγ : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 γ t)
    (ho : ∀ t ∈ Icc 0 b, u (γ t) = 0)
    (hvel : ∀ t ∈ Ioc 0 b, ∃ r : ℝ, deriv γ t = r • Coord.gradUp g u (γ t)) :
    Coord.weyl g (γ b) = 0 := by
  have hg₄ : ∀ t ∈ Icc 0 b, Framed g m 4 (γ t) :=
    fun t ht => (hg t ht).of_le (by decide)
  rw [← (curvature_canon (hg₄ b ⟨hb,le_rfl⟩)).2]
  have h0 : 0 ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have h := (hg 0 h0).isMetricAt
  refine (generator_F (I := canonI g m u) hb
    (fun t ht => regular_canon (hg t ht))
    (fun t ht => cd_canonI ((hg t ht).of_le (by decide)) ((hu t ht).of_le (by decide)))
    (fun t ht => mem_vacClosure_canon (hg₄ t ht) ((hu t ht).of_le (by decide)) (hx t ht))
    (neg_ne_zero.mpr hc) (canonI_apex h.isSymm h.det_ne (ho 0 h0) hd₁ hd₂) hγ
    (by rw [omegaOf_canonI]; exact ho) ?_).1
  intro t ht
  rw [omegaOf_canonI, Coord.gradUp, toMetric, (hg t ⟨ht.1.le,ht.2⟩).canon_metric]
  exact hvel t ht

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
