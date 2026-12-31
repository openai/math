module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverOperator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Constraint operator identities

* Expand the tension: definitional and frame representations.
* Constraint wave operator and divergence formulas.
* Recovery identity via Bianchi.

Exact results continuing Operator, feeding estimates in
Tension and Constraint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public noncomputable section

open scoped TensRing
open ER

open ER.Raw Filter Topology
open scoped Accelerate

open Ribbon.Inner

/-! ## Ambient constraint equation linearity -/

namespace Ambient

lemma P_eq (B : Ambient) (G : TenF) (v : VecF) (y : X 4) :
    B.P G v y = wave (invTen (G y)) (hes4 v y) +
      (cFirst (G y) (invTen (G y)) (B.a y) (B.frozen.C G y) (grad4 v y) +
        cPot (G y) (invTen (G y)) (grad4 G y) (B.a y) (grad4 B.a y) (v y)) := by
  simp only [P, Inp.cF, one_smul]; rfl

lemma Q_eq (B : Ambient) (G : TenF) (v : VecF) (y : X 4) :
    B.Q G v y = (B.normFactor G y)⁻¹ • B.P G v y := by
  simp only [Q, P, Inp.cF, one_smul]; rfl

lemma P_add (B : Ambient) (G : TenF) {v w : VecF} {y : X 4}
    (hv : CAt 2 v y) (hw : CAt 2 w y) :
    B.P G (v + w) y = B.P G v y + B.P G w y := by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  simp only [P_eq, Pi.add_apply, grad4_add (hv.lower h12) (hw.lower h12), hes4_add hv hw, wave_add,
    (cFirst_linear ..).map_add, (cPot_linear ..).map_add]
  abel

lemma P_congr (B : Ambient) (G : TenF) {v w : VecF} {y : X 4} (he : v =ᶠ[𝓝 y] w) :
    B.P G v y = B.P G w y := by
  have hg : grad4 v y = grad4 w y := funext fun i => pd_congr i he
  have hh : hes4 v y = hes4 w y := funext fun i => funext fun j =>
    pd_congr i (pd_congr_ev j he)
  rw [P_eq, P_eq, hg, hh, he.self_of_nhds]

end Ambient

/-! ## Ambient Bianchi adapted to our constraint equation -/

lemma div_smul (u : Ten ℝ) (c : GradTen) (r : ℝ) (h : Ten ℝ) (p : GradTen) :
    Raw.div u c (r • h) (r • p) = r • Raw.div u c h p := by
  funext
  simp only [Raw.div, Pi.smul_apply, unpack_smul]
  tens_ring

lemma div_scale (u : Ten ℝ) (c : GradTen) (r : ℝ) (h : Ten ℝ) (p : GradTen) :
    Raw.div u (r • c) h (r • p) = r • Raw.div u c h p := by
  funext
  simp only [Raw.div, Pi.smul_apply, unpack_smul]
  tens_ring

lemma frozen_div_smul (B : Frozen) (G : TenF) (r : ℝ) (H : TenF) (y : X 4) :
    B.div G (r • H) y = r • B.div G H y := by
  simp only [Frozen.div, grad4_smul, Pi.smul_apply, div_smul]

lemma Tube.Regular.ambient_bianchi {g : Tube} {s : Span} {x : X 4} (h : Regular s g x)
    {G : TenF} (hG : CAt 3 G (g.emb x)) (hd : Mat.det (unpack (G (g.emb x))) ≠ 0) :
    g.base.P G (g.base.frozen.C G) (g.emb x) =
      g.base.divergence G (g.base.E G) (g.emb x) := by
  obtain ⟨l, hl, hz⟩ := h.point.integrable
  have h' := Frozen.bianchi_raw (s := g.base.frozen) (Λ := 0) hG (h.coeff.lower (by decide)) hd
    (hl.lower (by decide)) hz (.of_forall fun x => (zero_mul _).symm) 1
  rw [mul_one, show g.base.frozen.f = 0 from rfl, add_zero] at h'
  refine h'.trans ?_
  rw [← frozen_div_smul, Ambient.divergence]
  apply Frozen.div_congr
  filter_upwards [ev_tensor_det hG hd] with x hx
  have hu := invTen_isInv (g := G x) hx
  have he : g.base.E G x = (-2 : ℝ) • rev (G x) (invTen (G x)) (g.base.frozen.stress G x) :=
    reduced_eq_stress hu _ _ _ _ _ _
  rw [he, (rev_linear ..).map_smul, hu.rev_rev]
  rfl

namespace Tube

/-! ## Constraint terms -/

section
variable (g : Tube) (s : Span) (f : CirclePt → Ten ℝ)

/-- Actual constraint in the perturbed metric. -/
def actual (z : CirclePt) :=
  Raw.C (g.G' z.1 (f z)) (g.U' z.1 (f z)) (g.slope s f z) (g.aux z.1)

def driftC (z : CirclePt) :=
  cFirst (g.G' z.1 (f z)) (g.U' z.1 (f z)) (g.aux z.1) (g.actual s f z)

def potC (z : CirclePt) :=
  cPot (g.G' z.1 (f z)) (g.U' z.1 (f z)) (g.slope s f z) (g.aux z.1) (g.daux z.1)

/-- Pulled-back constraint wave, scaled by depth. -/
def cop (v : CirclePt → X 4) (z : CirclePt) :=
  (∑ i, ∑ j, g.A' s z.1 (f z) i j • cov s i (cov s j v) z) +
  (∑ i, g.wb' s z.1 (f z) i • cov s i v z) +
  g.driftC s f z (g.dD s v z) +
  s.dep z.1 • g.potC s f z (v z)

/-- Constraint wave applied to background constraint. -/
def driver (z : CirclePt) :=
  let x := z.1
  Raw.wave (g.U' x (f z)) (g.dHess s x) +
  s.dep x • g.driftC s f z (grad4 g.background (g.emb x)) +
  s.dep x • g.potC s f z (g.background (g.emb x))

/-- Physical Christoffel symbols scaled by depth. -/
def connection (z : CirclePt) :=
  s.dep z.1 • gamma (g.U' z.1 (f z))
    (physD (g.G' z.1 (f z)) (g.slope s f z) (Raw.z (g.aux z.1)))

/-- Pulled-back depth-scaled divergence. -/
def dop (H : CirclePt → Ten ℝ) (z : CirclePt) :=
  Raw.div (g.U' z.1 (f z)) (g.connection s f z) (H z) (g.dD s H z)

/-- Trace reversal of metric equation RHS. -/
def revRhs (x : X 4) (q η : Ten ℝ) :=
  rev (g.G' x q) (g.U' x q) (g.ν' x q • (g.Fhost x + g.put x η))

def rhsField (Q : Fields) (z : CirclePt) :=
  g.revRhs z.1 (Q.total z) (Q.η z.1)

/-- Trace reversal of metric residual. -/
def revMet (Q : Fields) (z : CirclePt) :=
  rev (g.G' z.1 (Q.total z)) (g.U' z.1 (Q.total z))
    ((s.dep z.1)⁻¹ • g.put z.1 (g.met s Q z))

end

lemma tensionPot_zero (g : Tube) (x : X 4) :
    g.tensionPot x 0 = g.background (g.emb x) := by
  rw [tensionPot, G'_zero, U'_zero, p'_zero]
  rfl

lemma slope_zero (g : Tube) (s : Span) (z : CirclePt) : g.slope s 0 z = g.dh z.1 :=
  (slope_const g s 0 z).trans (p'_zero ..)

lemma actual_zero (g : Tube) (s : Span) (z : CirclePt) :
    g.actual s 0 z = g.background (g.emb z.1) := by
  rw [actual, Pi.zero_apply, G'_zero, U'_zero, slope_zero]; rfl

lemma metricAt_zero (g : Tube) (s : Span) (z : CirclePt) :
    g.metricAt s z 0 = g.base.G := by
  funext y
  rw [metricAt, Pi.add_apply, push_apply, eval, Pi.zero_apply, map_zero, add_zero]

/-- On the background, `cop` is precisely the tube linear operator. -/
lemma cop_zero (g : Tube) (s : Span) {z : CirclePt} {v : CirclePt → X 4}
    (hv : CAt 2 v z) :
    g.cop s 0 v z = (g.linC s).circle s v z := by
  have he : g.dD s v z = ∑ i, fun k => g.dj s z.1 i k • cov s i v z := by
    funext k; rw [Finset.sum_apply]; rfl
  simp only [cop, Pi.zero_apply, A'_zero, wb'_zero, driftC, potC, actual_zero, slope_zero,
    G'_zero, U'_zero, lin_circle s _ hv, linC, coe_asCLM (bc_linear ..), coe_asCLM (cc_linear ..),
    bc, Finset.sum_add_distrib]
  rw [he, linear_sum (cFirst_linear ..), add_assoc (∑ i, ∑ j, _)]
  rfl

/-! ## Pullback -/

namespace Regular
variable {g : Tube} {s : Span} {z : CirclePt}
variable (h : Regular s g z.1) {f : CirclePt → Ten ℝ}
include h

lemma actual_eq (hf : CAt 1 f z) :
    g.base.frozen.C (g.metricAt s z f) (g.emb z.1) = g.actual s f z := by
  rw [Frozen.C, h.metric_value, h.gradient hf]; rfl

lemma tension_eq {Q : Fields} (hf : CAt 1 Q.total z) :
    g.tension s Q z = g.actual s Q.total z - g.background (g.emb z.1) := by
  rw [← h.actual_eq hf]
  rfl

lemma tension_frame {Q : Fields} (hf : CAt 1 Q.total z) (hv : g.ValidMetric z.1 (Q.total z)) :
    s.dep z.1 • (g.frm z.1).tp.mv (g.tension s Q z) =
      s.dep z.1 • (g.frm z.1).tp.mv (g.tensionPot z.1 (Q.total z) - g.tensionPot z.1 0) +
      lorenz (Uframe (Q.total z)) (g.eD s Q.total z) := by
  have he : g.actual s Q.total z = g.tensionPot z.1 (Q.total z) +
      (s.dep z.1)⁻¹ • lorenz (g.U' z.1 (Q.total z)) (g.dp s Q.total z) := by
    rw [actual, tensionPot, C_expand hv.isInv, C_expand hv.isInv, slope,
      (lorenz_linear _).map_add, (lorenz_linear _).map_smul]
    abel
  rw [h.tension_eq hf, he, tensionPot_zero, add_sub_right_comm, Mat.mv_add, Mat.mv_smul,
    smul_add, smul_inv_smul₀ (s.dep_ne _), ← lorenz_frame h.point.frame_det,
    h.point.frameU, h.dp_frame]

lemma driver_eq (hf : CAt 1 f z) :
    s.dep z.1 • g.base.P (g.metricAt s z f) g.background (g.emb z.1) = g.driver s f z := by
  simp only [Ambient.P_eq, h.actual_eq hf, h.metric_value, h.gradient hf, smul_add, ← add_assoc,
    driver, dHess, wave_smul]
  rfl

lemma cop_eq (hf : CAt 1 f z) {v : CirclePt → X 4} (hv : CAt 2 v z) :
    s.dep z.1 • g.base.P (g.metricAt s z f) (g.realize s z v) (g.emb z.1) =
      g.cop s f v z := by
  rw [Ambient.P_eq, h.actual_eq hf, h.metric_value, h.gradient hf, smul_add, smul_add,
    ← (cFirst_linear ..).map_smul, h.grad (hv.lower (by decide)), h.value,
    ← add_assoc, ← U']
  unfold realize
  rw [h.wave_back (cat_eval s hv), ← box', box'_eval _ _ hv]
  rfl

lemma cop_add (hf : CAt 1 f z) {v w : CirclePt → X 4} (hv : CAt 2 v z) (hw : CAt 2 w z) :
    g.cop s f (v + w) z = g.cop s f v z + g.cop s f w z := by
  rw [← h.cop_eq (v := v+w) hf (hv.add hw), ← h.cop_eq hf hv, ← h.cop_eq hf hw, ← smul_add,
    ← g.base.P_add _ (h.cat_realize hv (by decide)) (h.cat_realize hw (by decide))]
  rfl

lemma dop_eq (hf : CAt 1 f z) {H : CirclePt → Ten ℝ} (hH : CAt 1 H z) :
    s.dep z.1 • g.base.frozen.div (g.metricAt s z f) (g.realize s z H) (g.emb z.1) =
      g.dop s f H z := by
  have hd (B : Ambient) (G K : TenF) (y : X 4) :
      B.frozen.div G K y = Raw.div (invTen (G y))
        (gamma (invTen (G y)) (physD (G y) (grad4 G y) (Raw.z (B.a y))))
        (K y) (grad4 K y) := rfl
  rw [hd, h.metric_value, h.gradient hf, h.value, ← div_scale, h.grad hH]
  rfl

/-! ### Germ reconstruction

`realize` evaluates the circle field on a fixed phase shift,
so identities of ambient fields below also give derivative identities.
-/

omit h in
private lemma metric_germ {y : X 4} (hy : g.emb (g.back y) = y) :
    g.G' (g.back y) (eval s z f (g.back y)) = g.metricAt s z f y := by
  rw [G', host, hy, metricAt, Pi.add_apply, push_apply]

lemma tension_germ (Q : Fields) :
    g.background + g.realize s z (g.tension s Q) =ᶠ[𝓝 (g.emb z.1)]
      g.base.frozen.C (g.metricAt s z Q.total) := by
  filter_upwards [h.right] with y hy
  simp only [background, Pi.add_apply, realize, eval, phase, tension, add_sub_cancel_left, hy,
    Pi.sub_apply, add_sub_cancel]
  rfl

lemma rhs_germ (Q : Fields) :
    let G := g.metricAt s z Q.total
    g.realize s z (g.rhsField Q) =ᶠ[𝓝 (g.emb z.1)]
      fun y => rev (G y) (invTen (G y)) (g.base.rhs G (g.push Q.η) y) := by
  dsimp only
  filter_upwards [h.right] with y hy
  change g.revRhs (g.back y) (eval s z Q.total (g.back y)) (Q.η (g.back y)) = _
  rw [revRhs, ν', U', metric_germ hy, Fhost, hy, Ambient.rhs, push_apply]
  rfl

lemma met_germ (Q : Fields) :
    let G := g.metricAt s z Q.total
    g.realize s z (g.revMet s Q) =ᶠ[𝓝 (g.emb z.1)]
      fun y => rev (G y) (invTen (G y)) (g.base.left G (g.push Q.η) y) := by
  dsimp only
  filter_upwards [h.right, h.back_tendsto.eventually h.point_ev] with y hy hp
  let q := eval s z Q.total (g.back y)
  change rev (g.G' (g.back y) q) (g.U' (g.back y) q)
    ((s.dep (g.back y))⁻¹ • g.put (g.back y) (g.met s Q (phase s (s.shift z) (g.back y)))) = _
  unfold q
  simp only [U', metric_germ hy, met, shift_phase, pull]
  simp only [phase, hy]
  rw [map_smul, inv_smul_smul₀ (s.dep_ne (g.back y)), put_eq, inBase_inFrame hp.frame_det]
  rfl

lemma rhs_dop {Q : Fields} (hf : CAt 1 Q.total z) (hr : CAt 1 (g.rhsField Q) z) :
    let G := g.metricAt s z Q.total
    s.dep z.1 • g.base.divergence G (g.base.rhs G (g.push Q.η)) (g.emb z.1) =
      g.dop s Q.total (g.rhsField Q) z := by
  dsimp only
  rw [← h.dop_eq hf hr, Frozen.div_congr _ _ (h.rhs_germ Q)]
  rfl

/-! ## Residual decomposition and recovery law -/

/-- Split the `cw` residual. See `driver_bg` for cancellation of
the first two terms on the host. -/
lemma cw_eq {q : State} (hf : CAt 1 q.toFields.total z)
    (hr : CAt 1 (g.rhsField q.toFields) z)
    (hv : CAt 2 (g.cAdd s q) z) :
    g.cw s q z =
      g.driver s q.toFields.total z - g.dop s q.toFields.total (g.rhsField q.toFields) z +
      g.cop s q.toFields.total (g.cAdd s q) z := by
  let G := g.metricAt s z q.toFields.total
  change s.dep z.1 • (g.base.P G (g.background + g.realize s z (g.cAdd s q)) (g.emb z.1)
    - g.base.divergence G (g.base.rhs G (g.push q.η)) (g.emb z.1)) = _
  rw [← h.driver_eq hf, ← h.cop_eq hf hv,
    Ambient.P_add (v := g.background) _ _ h.C (h.cat_realize hv (by decide)), ← h.rhs_dop hf hr,
    smul_sub, smul_add, add_sub_right_comm]

lemma bianchi {Q : Fields} (hf : CAt 3 Q.total z)
    (hv : g.ValidMetric z.1 (Q.total z))
    (hr : CAt 1 (g.rhsField Q) z) (hm : CAt 1 (g.revMet s Q) z)
    (ht : CAt 2 (g.tension s Q) z) :
    g.driver s Q.total z + g.cop s Q.total (g.tension s Q) z =
      g.dop s Q.total (g.revMet s Q) z + g.dop s Q.total (g.rhsField Q) z := by
  let G := g.metricAt s z Q.total
  let y := g.emb z.1
  -- Along phase: trace reversal on met + RHS gives that on E.
  have hm' : g.realize s z (g.revMet s Q) + g.realize s z (g.rhsField Q)
      =ᶠ[𝓝 y] fun w => rev (G w) (invTen (G w)) (g.base.E G w) := by
    filter_upwards [h.met_germ Q, h.rhs_germ Q] with w hm hr
    rw [Pi.add_apply, hm, hr, ← (rev_linear ..).map_add, Ambient.left, Pi.sub_apply, sub_add_cancel]
  have hd : Mat.det (unpack (G y)) ≠ 0 := by
    unfold G y; rw [h.metric_value]; exact hv
  have hf₁ := hf.lower (l := 1) (by decide)
  -- Use this and the germ identity for the tension to reduce to Bianchi.
  rw [← h.driver_eq hf₁, ← h.cop_eq hf₁ ht, ← smul_add,
    ← Ambient.P_add (v := g.background) _ _ h.C (h.cat_realize ht (by decide)),
    Ambient.P_congr _ _ (h.tension_germ Q),
    ← h.dop_eq hf₁ hm, ← h.dop_eq hf₁ hr, ← smul_add,
    ← Frozen.div_add _ _ (h.cat_realize hm (by decide)) (h.cat_realize hr (by decide)),
    Frozen.div_congr _ _ hm']
  exact congrArg (s.dep z.1 • ·) (h.ambient_bianchi (h.cat_metric hf le_rfl) hd)

/-- Divergence of metric residual through constraint and constraint wave
residuals. Exact equation feeding recovery of missing metric equations. -/
lemma recovery {q : State} (hf : CAt 3 q.toFields.total z)
    (hv : g.ValidMetric z.1 (q.toFields.total z))
    (hr : CAt 1 (g.rhsField q.toFields) z) (hm : CAt 1 (g.revMet s q.toFields) z)
    (ht : CAt 2 (g.tension s q.toFields) z) (hc : CAt 2 (g.cAdd s q) z) :
    g.dop s q.toFields.total (g.revMet s q.toFields) z = g.cw s q z +
      g.cop s q.toFields.total (g.tension s q.toFields - g.cAdd s q) z := by
  have hf₁ := hf.lower (l := 1) (by decide)
  have hs : CAt 2 (g.tension s q.toFields - g.cAdd s q) z := ht.sub hc
  rw [h.cw_eq hf₁ hr hc, add_assoc, ← h.cop_add hf₁ hc hs, add_sub_cancel,
    sub_add_eq_add_sub, h.bianchi hf hv hr hm ht, add_sub_cancel_right]

/-! ## Auxiliary normalized operator -/

lemma opDiff_eq {Q : Fields} (hf : CAt 1 Q.total z) {v : CirclePt → X 4} (hv : CAt 2 v z) :
    g.opDiff s Q v z =
      g.cop s 0 v z - (g.ν z.1 / g.ν' z.1 (Q.total z)) • g.cop s Q.total v z := by
  have h0 : CAt 1 (0 : CirclePt → Ten ℝ) z := CAt.const _
  have hn : g.ν z.1 ≠ 0 := h.point.accel
  change (s.dep z.1 * g.ν z.1) •
    (g.base.Q g.base.G (g.realize s z v) (g.emb z.1) -
      g.base.Q (g.metricAt s z Q.total) (g.realize s z v) (g.emb z.1)) = _
  rw [← h.cop_eq h0 hv, ← h.cop_eq hf hv, metricAt_zero, Ambient.Q_eq, Ambient.Q_eq,
    h.norm, ← ν, mul_smul, smul_sub, smul_inv_smul₀ hn, smul_sub, div_eq_mul_inv,
    smul_comm (_ * _), mul_smul]

end Regular

lemma Regular.linC_phase {s : Span} {g : Tube} {x : X 4} (h : Regular s g x)
    {v : CirclePt → X 4} {ψ : ℝ} (hv : CAt 2 v (phase s ψ x)) :
    (g.linC s).circle s v (phase s ψ x) =
      (s.dep x * g.ν x) • g.base.Q g.base.G (g.putC s v ψ) (g.emb x) := by
  have he : g.realize s (phase s ψ x) v = g.putC s v ψ := by
    funext; rw [realize, eval, shift_phase]; rfl
  have h0 : CAt 1 (0 : CirclePt → Ten ℝ) (phase s ψ x) := CAt.const _
  rw [← cop_zero g s hv, ← Regular.cop_eq h h0 hv, he, metricAt_zero, Ambient.Q_eq,
    ← ν, mul_smul, smul_inv_smul₀ (show g.ν x ≠ 0 from h.point.accel)]
  rfl

end Tube

namespace Inner

/-! ## Background balance -/

/-- Trace reversal of the background RHS. -/
def rhsBg (g : Tube) (x : X 4) :=
  g.revRhs x 0 0

lemma rhsBg_eq (g : Tube) {x : X 4} (hne : g.ν x ≠ 0) :
    rhsBg g x = Raw.rev (g.host x) (g.inv x) (g.base.E g.base.G (g.emb x)) := by
  rw [rhsBg, Tube.revRhs, Tube.G'_zero, Tube.U'_zero, Tube.ν'_zero, map_zero, add_zero,
    Tube.Fhost, Ambient.F, ← Tube.ν, smul_inv_smul₀ hne]
  rfl

lemma driver_bg {g : Tube} {s : Span} {z : CirclePt}
    (h : Tube.Regular s g z.1)
    (hr : CAt 1 (fun w : CirclePt => rhsBg g w.1) z) :
    g.driver s 0 z = g.dop s 0 (fun w => rhsBg g w.1) z := by
  have hb := h.ambient_bianchi h.metric h.point.metric
  have h0 : CAt 1 (0 : CirclePt → Ten ℝ) z := CAt.const _
  rw [← h.driver_eq h0, ← h.dop_eq h0 hr, Tube.metricAt_zero, Tube.background, hb]
  refine congrArg _ (Frozen.div_congr _ _ ?_)
  filter_upwards [h.right, h.back_tendsto.eventually h.point_ev] with y hy hr
  change _ = rhsBg g (g.back y)
  rw [rhsBg_eq _ hr.accel, Tube.inv, Tube.host, hy]

end Inner

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
