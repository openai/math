module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Thickness
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Revolve
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Product
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# The revolved isotopies

`fw` and `bw` are the nominal maps through one stretch range
(any pair of parameters, from 1 up to the target). The same construction
works between arbitrary ordered stages ≥ 1, without upper bound.
For parameter ratio of sharp norm 1 each of these maps gives
a zero-cost synthesis request. Here we record global estimates,
near-internality in parameters and basic formulas.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField ScalarLine Set Filter Topology Stretch Revolve Function
open scoped FastCol Matrix.Norms.Elementwise
variable [Scale]

lemma area_act (g : O2) (x : AsymptoticVector3) : area (g.act x) = area x :=
  mul_left_cancel₀ two_ne_zero (by rw [← L_area, ← L_area, L_act])

lemma radius_smul {x y : AsymptoticVector3} {a : 𝓡} (ha : 0 ≤ a) (e : hor y = a • hor x) :
    L y = a * L x := by
  rw [L, L, e, clen_smul, abs_of_nonneg ha]

lemma lift_act (f) (g : O2) (x) : lift f (g.act x) = g.act (lift f x) := by
  unfold lift
  have e : project (g.act x) = project x := Prod.ext (area_act g x) rfl
  rw [e, g.act_mk3, map_smul]
  rfl

/-! ## A device to reparameterize an ordered pair in NI constructions -/

def pe (x : 𝓡 × 𝓡) := 1 + x.1 ^ 2
def pf (x : 𝓡 × 𝓡) := pe x + x.2 ^ 2
lemma ge_pe (x) : 1 ≤ pe x := le_add_of_nonneg_right (sq_nonneg _)
lemma ge_pf (x) : pe x ≤ pf x := le_add_of_nonneg_right (sq_nonneg _)

lemma regular_pe : Regular pe := RegularOn.const 1 |>.add (RegularOn.id.fst.pow 2)
lemma regular_pf : Regular pf := regular_pe.add (RegularOn.id.snd.pow 2)

def pack (E F : 𝓡) := (csqrt (E - 1), csqrt (F - E))

lemma unpack {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F) :
    pe (pack E F) = E ∧ pf (pack E F) = F := by
  simp only [pack, pf, pe, sq_csqrt (sub_nonneg.mpr he), sq_csqrt (sub_nonneg.mpr hf),
    add_sub_cancel, and_self]

section
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {g : 𝓡 → 𝓡 → X → Y}

/-- Regular family parameterized by ordered stages (parameterized in turn
by two free variables, by squaring). -/
abbrev Family (g : 𝓡 → 𝓡 → X → Y) :=
  Regular (fun p : (𝓡 × 𝓡) × X => g (pe p.1) (pf p.1) p.2)

lemma Family.slice (r : Family g) {E F} (he : 1 ≤ E) (hf : E ≤ F) :
    Regular (g E F) := by
  simpa only [(unpack he hf).1, (unpack he hf).2] using
    r.after ((RegularOn.const (pack E F)).prod .id)

lemma Family.params [Model Z Z₀] (r : Family g)
    {e f : Z → 𝓡} (ne : NearlyInternal e) (nf : NearlyInternal f)
      (he : ∀ z, 1 ≤ e z) (hf : ∀ z, e z ≤ f z)
    {x : Z → X} (nx : NearlyInternal x) :
    NearlyInternal (fun z => g (e z) (f z) (x z)) := by
  have p : NearlyInternal (fun z => pack (e z) (f z)) :=
    (ne.sub (.const 1)).csqrt.prod (nf.sub ne).csqrt
  refine (r.ni.after (p.prod nx)).congr (fun z _ => ?_)
  simp only [(unpack (he z) (hf z)).1, (unpack (he z) (hf z)).2]

lemma Family.atOne {f : 𝓡 → 𝓡 → (𝓡 × X) → Y} (r : Family f) :
    Family (fun E F x => f E F (1, x)) :=
  r.after (RegularOn.id.fst.prod ((RegularOn.const 1).prod RegularOn.id.snd))

end

/-! ## Revolved maps -/

/-- Radius for support (in the `clen` norm). -/
def work (T : Turn) := 2 * T.span
lemma Good.work_ge {T : Turn} (h : T.Good) : 1 ≤ T.work := by unfold work; linarith [h.span_one]
lemma Good.work_n {T : Turn} (h : T.Good) : ‖T.work‖ = 1 := by unfold work; trop [h.span_n]

section
variable [Params]

/-- The isotopy from stage `E` to stage `F`. Throughout,
`v = false`: horizontal; `v = true`: vertical. -/
def fly (T : Turn) (v : Bool) (E F t : 𝓡) :
    AsymptoticVector3 → AsymptoticVector3 := lift (T.roll v E F t)
def unfly (T : Turn) (v : Bool) (E F t : 𝓡) :
    AsymptoticVector3 → AsymptoticVector3 := lift (T.unroll v E F t)
def fw (T : Turn) (v : Bool) (E F) := T.fly v E F 1
def bw (T : Turn) (v : Bool) (E F) := T.unfly v E F 1

lemma fw_act (T : Turn) (v E F) (g : O2) (x) :
    T.fw v E F (g.act x) = g.act (T.fw v E F x) := lift_act _ _ _

lemma bw_act (T : Turn) (v E F) (g : O2) (x) :
    T.bw v E F (g.act x) = g.act (T.bw v E F x) := lift_act _ _ _

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h
section
variable {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F) (v : Bool)
include he hf

/-- Both directions lift on each slice. We use `Revolve` throughout,
including its quantitative jet bound. -/
lemma revolve (t) : IsPair (T.roll v E F t) (T.unroll v E F t) where
  reg := (h.regular_roll v (.const E) (.const F) (.const t) .id (fun _ => he) (fun _ => hf)).1
  regular_back := (h.regular_roll v (.const E) (.const F)
    (.const t) .id (fun _ => he) (fun _ => hf)).2
  left := h.left he hf v t
  right := h.right he hf v t
  axis := (h.roll_axis he hf v t _).mpr
  axis_back hp := (h.roll_axis he hf v t _).mp (by rw [h.right he hf]; exact hp)
  det := h.jac_roll he hf v t
  outside {p} hp := by
    refine h.roll_support he hf v t ?_
    rw [Prod.norm_def, lt_max_iff] at hp
    have l {x : 𝓡} (hx : 1 < ‖x‖) : T.span ≤ |x| := by ctrop (mode := fine) [hx, h.span_n]
    exact hp.imp l l

lemma bw_fw (x) : T.bw v E F (T.fw v E F x) = x := (h.revolve he hf v 1).left_lift x
lemma fw_bw (x) : T.fw v E F (T.bw v E F x) = x := (h.revolve he hf v 1).symm.left_lift x

lemma regular_fw : Regular (T.fw v E F) := (h.revolve he hf v 1).regular_lift
lemma regular_bw : Regular (T.bw v E F) := (h.revolve he hf v 1).symm.regular_lift

lemma det_fw (x) : (jacobianWithin univ (T.fw v E F) x).det = 1 := (h.revolve he hf v 1).det_lift x
lemma ray_fw (x) : Ray x (T.fw v E F x) :=
  (h.revolve he hf v 1).ray x

lemma image_fw (x) : project (T.fw v E F x) = T.roll v E F 1 (project x) :=
  (h.revolve he hf v 1).project_lift _

lemma guide_fw (x b) : T.fw v E F x 2 = guideZ b ↔ x 2 = guideZ b :=
  h.roll_guide he hf v 1 (project x) b

omit hf in
lemma fw_self (x) : T.fw v E E x = x :=
  (h.revolve he le_rfl v 1).idle (h.roll_same he v 1 _)

omit hf in
lemma bw_self (x) : T.bw v E E x = x := by
  simpa only [h.fw_self he] using h.bw_fw he le_rfl v x

lemma fly_supp (t) {x} (hx : T.work < clen x) : T.fly v E F t x = x := by
  refine (h.revolve he hf v t).idle (h.roll_support he hf v t ?_)
  change T.span ≤ |area x| ∨ T.span ≤ |x 2|
  by_contra! hz
  refine hx.not_ge (le_of_sq_le_sq ?_ (zero_le_one.trans h.work_ge))
  rw [sq_clen, dotProduct, Fin.sum_univ_three, ← sq, ← sq, ← sq, ← two_mul_area, work]
  have a := (le_abs_self _).trans hz.1.le
  have b := (sq_lt_sq.mpr (hz.2.trans_le (le_abs_self _))).le
  linarith only [a, b, le_self_pow₀ h.span_one (by decide : (2 : ℕ) ≠ 0), h.span_one]

end

lemma families (v) :
    Family (fun E F => uncurry (T.fly v E F)) ∧
    Family (fun E F => uncurry (T.unfly v E F)) := by
  obtain ⟨rf, rb⟩ := h.regular_roll v (regular_pe.after RegularOn.id.fst.fst)
    (regular_pf.after RegularOn.id.fst.fst) RegularOn.id.fst.snd RegularOn.id.snd
    (fun _ => ge_pe _) (fun _ => ge_pf _)
  have i (q : (𝓡 × 𝓡) × 𝓡) := h.revolve (ge_pe q.1) (ge_pf q.1) v q.2
  have r : Regular (fun p : (𝓡 × 𝓡) × 𝓡 × AsymptoticVector3 => ((p.1, p.2.1), p.2.2)) :=
    (RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd
  have ℓ := (regular_lift_joint (h := i) rf).after r
  have m := (regular_lift_joint (h := fun q => (i q).symm) rb).after r
  exact ⟨ℓ, m⟩

lemma family_fw (v) : Family (T.fw v) := (h.families v).1.atOne
lemma family_bw (v) : Family (T.bw v) := (h.families v).2.atOne

section
variable {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F) (v : Bool)
include he hf

/-- Uniform power loss on jets throughout the flight. In particular
for `‖F/E‖ = 1`, the full unit box estimate. -/
lemma both_jets (p) :
    PositiveOrderJetBound (dirs (‖E / F‖ ^ 8)) (uncurry (T.fly v E F)) p (dirs 1) ∧
    PositiveOrderJetBound (dirs (‖E / F‖ ^ 8)) (uncurry (T.unfly v E F)) p (dirs 1) := by
  rw [show 8 = 2 * 4 from rfl, pow_mul]
  have pos : 0 < ‖E / F‖ ^ 2 := by ctrop (mode := fine) [he, hf]
  have le : ‖E / F‖ ^ 2 ≤ 1 := by ctrop (mode := fine) [he, hf]
  obtain ⟨rf, rb⟩ : Regular (uncurry (T.roll v E F)) ∧ Regular (uncurry (T.unroll v E F)) :=
    h.regular_roll v (.const E)
      (.const F) RegularOn.id.fst RegularOn.id.snd (fun _ => he) (fun _ => hf)
  exact ⟨jet_lift_joint pos le rf rb (h.revolve he hf v)
      (fun _ => (h.jet_roll he hf v _).1) (fun _ => (h.jet_roll he hf v _).2) p,
    jet_lift_joint pos le rb rf (fun t => (h.revolve he hf v t).symm)
      (fun _ => (h.jet_roll he hf v _).2) (fun _ => (h.jet_roll he hf v _).1) p⟩

/-- Thus, a single-step request in that case. -/
lemma draft (r : ‖E / F‖ = 1) :
    AsymptoticSynthesis.Draft T.work (T.fly v E F) (T.unfly v E F) where
  small := h.work_n.le
  regular_f := (h.families v).1.slice he hf
  regular_b := (h.families v).2.slice he hf
  left t := (h.revolve he hf v t).left_lift
  right t := (h.revolve he hf v t).symm.left_lift
  det t := (h.revolve he hf v t).det_lift
  supp := h.fly_supp he hf v
  before {t} ht := funext fun _ => (h.revolve he hf v t).idle (h.roll_start he hf v ht _)
  after_time ht := congrArg lift (roll_end _ _ _ _ ht)
  local_f {p} _ := by simpa only [r, one_pow] using (h.both_jets he hf v p).1
  local_b {p} _ := by simpa only [r, one_pow] using (h.both_jets he hf v p).2

omit h he hf [Params] [FarApart] in
private lemma jac_cost_aux {r : ℝ} (hr : 0 < r) {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {x}
    (hj : PositiveOrderJetBound (dirs r) (uncurry f) (1, x) (dirs 1)) :
    ‖jacobianWithin univ (f 1) x‖ ≤ r⁻¹ := by
  have i := CJetOffset.id_box x hr.le
  have j : CJetOffset (dirs r) (f 1) x 1 :=
    (hj.toOffset zero_le_one).comp_ball (((CJetOffset.const 1).mono hr.le).prod_same i)
  refine (Matrix.norm_le_iff (inv_pos.mpr hr).le).mpr fun k l => ?_
  rw [jacobianWithin_apply]
  simpa [norm_asymptoticUnitVec] using ((j.toMap.dirDerivWithin_ball hr
    (asymptoticUnitVec l)).apply k).norm

lemma norm_jac (x) :
    ‖jacobianWithin univ (T.fw v E F) x‖ ≤ (‖E / F‖ ^ 8)⁻¹ ∧
    ‖jacobianWithin univ (T.bw v E F) x‖ ≤ (‖E / F‖ ^ 8)⁻¹ := by
  have hp : 0 < ‖E / F‖ ^ 8 := by ctrop (mode := fine) [he, hf]
  obtain ⟨a, b⟩ := h.both_jets he hf v (1, x)
  exact ⟨jac_cost_aux hp a, jac_cost_aux hp b⟩

end
end Good
end

/-!
## Formulas on active cores

On the horizontal core, describing the plane map back by a radial
multiplier `bandScale`, with transparent unit-scale smoothness.
On the vertical core, a forward formula with no axis issues.
Also axial response in the forward direction: the horizontal
case is exact on lines through the core (as long as the gap
condition stays satisfied); vertical uses the smooth stretch.
-/

lemma back_trans {p : Duet} (hp : p.Good) {E F G} (g : 1 ≤ F) (a) :
    p.back E G a = p.back E F (p.back F G a) :=
  (hp.back_φ g E _).symm

lemma rate_trans {p : Duet} (hp : p.Good) {E F G} (g : 1 ≤ F) (a) :
    p.rate E G a = p.rate F G a * p.rate E F (p.back F G a) := by
  unfold Duet.rate Duet.back
  rw [(hp.road g).left]
  rw [mul_comm (p.ρ F _), mul_assoc, mul_left_comm (p.ρ F _),
    mul_inv_cancel₀ ((hp.road g).pos _).ne', mul_one, mul_comm]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.ScalarLine.Line.cdat
    {f d : 𝓡 → 𝓡} {x v} (h : Line f d) :
    HasRegularDerivAlongAt x v f (v * d x) :=
  ⟨h.reg.regAt univ_mem, by rw [h.dirDerivWithin_eq]⟩

lemma normal_line {f : AsymptoticVector3 → AsymptoticVector3}
    {g : 𝓡 → 𝓡} (rf : Regular f) (x : AsymptoticVector3)
    (eg : (fun z => f (mk3 (hor x) z) 2) =ᶠ[𝓝 (x 2)] g) :
    jacobianWithin univ f x 2 2 = dirDerivWithin univ 1 g (x 2) := by
  have d : HasRegularDerivAlongAt (x 2) 1 (mk3 (hor x)) (asymptoticUnitVec 2) := by
    rw [asymptoticUnitVec_two]
    exact CDAt.mk3 (HasRegularDerivAlongAt.const _) HasRegularDerivAlongAt.id
  have e := ((d.after _ (rf.regAt univ_mem)).apply 2).2
  rw [mk3_hor] at e
  rw [jacobianWithin_apply, ← e, dirDerivWithin_univ, dirDerivWithin_univ, eg.fderiv_eq]

section
variable [Params]

/-- Backward multiplier of the horizontal coordinates
on the core (`a` = area after). Written for a regular convention at zero. -/
def bandScale (T : Turn) (E F a) :=
  csqrt ((T.H.p.back E F a - a) / a + 1)

/-- Backward multiplier of axial depth on the core (`a` = area after). -/
def gain (T : Turn) (E F a : 𝓡) := (T.H.p.rate E F a)⁻¹

/-- Formula for the backward map wherever the result lies in the band. -/
def coreH (T : Turn) (E F : 𝓡) (b : Bool) (y : AsymptoticVector3) :=
  mk3 (T.bandScale E F (area y) • hor y)
    (guideZ b + T.gain E F (area y) * (y 2 - guideZ b))

namespace Good

variable {T : Turn} (h : T.Good)
include h

omit [Params] in
lemma center_n (i) : ‖T.center i‖ = 1 := by
  ctrop (mode := fine) [h.lower i, h.upper i, h.rp, h.rn]

omit [Params] in
lemma strip_n {a i} (ha : |a - T.center i| ≤ T.w) : ‖a‖ = 1 := by
  have e : a ≼ₐ T.center i := by ctrop [ha, h.w_center i]
  have f : T.center i ≼ₐ a := by ctrop [ha, h.w_center i]
  ctrop (mode := fine) [e, f, h.center_n i]

lemma offstrip {a} (ha : ‖a‖ ≠ 1) (i) : T.H.p.r.W ≤ |a - T.H.p.c i| := by
  change T.w / 2 ≤ |a - T.center i|
  have l := not_le.mp (mt (h.strip_n (a := a) (i := i)) ha)
  linarith [h.w_pos]

section Horizontal

variable [FarApart] {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F)
include he hf

lemma back_zero : T.H.p.back E F 0 = 0 :=
  h.horiz.duet.back_out he (he.trans hf) h.h_axis

lemma back_n (a) : ‖T.H.p.back E F a‖ = ‖a‖ := by
  have eq {a} (ha : ‖a‖ ≠ 1) := h.horiz.duet.back_out he (he.trans hf) (h.offstrip ha)
  by_cases ha : ‖a‖ = 1
  · rw [ha]
    by_contra hn
    have e := (h.horiz.duet.back_road he (he.trans hf)).strict.injective (eq hn)
    exact hn (by rw [e, ha])
  · rw [eq ha]

omit h he hf [FarApart] in
lemma band_off {a} (ee : T.H.p.back E F a = a) : T.bandScale E F a = 1 := by
  simp [bandScale, ee]

private lemma band_base (a) :
    0 < (T.H.p.back E F a - a) / a + 1 ∧
      ‖(T.H.p.back E F a - a) / a + 1‖ = 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [sub_div, div_self ha, sub_add_cancel, norm_div, h.back_n he hf,
    div_self (norm_ne_zero_iff.mpr ha)]
  have i := (h.horiz.duet.back_road he (he.trans hf)).strict
  refine ⟨div_pos_iff.mpr ?_, rfl⟩
  rcases lt_or_gt_of_ne ha with l | r
  · exact .inr ⟨(i l).trans_eq (h.back_zero he hf), l⟩
  · exact .inl ⟨(h.back_zero he hf).ge.trans_lt (i r), r⟩

lemma band_n (a) : ‖T.bandScale E F a‖ = 1 := by
  rw [bandScale, norm_csqrt (h.band_base he hf a).1.le, (h.band_base he hf a).2, Real.sqrt_one]

lemma band_sq (a) :
    T.bandScale E F a ^ 2 * a = T.H.p.back E F a := by
  by_cases ha : a = 0
  · rw [ha, mul_zero, h.back_zero he hf]
  rw [bandScale, sq_csqrt (h.band_base he hf a).1.le, add_mul, div_mul_cancel₀ _ ha,
    one_mul, sub_add_cancel]

/-- Horizontal backward multiplier has unit-cost jets. The formula's
division is only needed at `‖a‖ = 1`, as relevant strips have this radius. -/
lemma jet_band (a) : JetBound (dirs 1) (T.bandScale E F) a 1 := by
  by_cases ha : ‖a‖ = 1
  · have jd := (h.horiz.duet.jet_back_sub he hf a).mul_one_right
      ((JetBound.id_box ha.le).inv_unit ha)
    have e := h.band_base he hf a
    have b : JetBound (dirs 1) (fun z => (T.H.p.back E F z - z) / z + 1) a 1 := by
      simp_rw [div_eq_mul_inv]
      exact jd.add_same (.const_of norm_one.le)
    exact (b.csqrt e.1 e.2.ge).mono (h.band_n he hf a).le
  · refine (JetBound.const_of (y := 1) norm_one.le).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually_ne ha] with y hy
    exact band_off (h.horiz.duet.back_out he (he.trans hf) (h.offstrip hy))

/-- Forward on a core. -/
lemma fw_band {x : AsymptoticVector3} {a b} (ha : area x = T.H.p.back E F a)
    (hz : |x 2 - guideZ b| ≤ T.h) :
    project (T.fw false E F x) =
      (a, guideZ b + T.H.p.rate E F a * (x 2 - guideZ b)) := by
  rw [h.image_fw he hf, project, ha]
  exact h.roll_h he hf _ hz

lemma band_transport {x : AsymptoticVector3} {b} (hx : |x 2 - guideZ b| ≤ T.h) :
    area x = T.H.p.back E F (area (T.fw false E F x)) ∧
    T.fw false E F x 2 - guideZ b =
      T.H.p.rate E F (area (T.fw false E F x)) * (x 2 - guideZ b) := by
  obtain ⟨a, ha⟩ := (h.horiz.duet.back_road he (he.trans hf)).bij.2 (area x)
  have p := h.fw_band he hf ha.symm hx
  have e : area (T.fw false E F x) = a := congrArg Prod.fst p
  rw [e, sub_eq_iff_eq_add']
  exact ⟨ha.symm, congrArg Prod.snd p⟩

/-- Cumulativity when both portions start on the same core. -/
lemma band_trans {G} (hg : F ≤ G) {x : AsymptoticVector3} {b} (hx : |x 2 - guideZ b| ≤ T.h)
    (hy : |T.fw false E F x 2 - guideZ b| ≤ T.h) :
    T.fw false E G x = T.fw false F G (T.fw false E F x) := by
  have ge := he.trans hf
  obtain ⟨a, g⟩ := h.band_transport he hf hx
  obtain ⟨a', g'⟩ := h.band_transport ge hg hy
  rw [a', ← back_trans h.horiz.duet ge] at a
  refine ((h.ray_fw he (hf.trans hg) _ _).symm.trans
    ((h.ray_fw he hf _ _).trans (h.ray_fw ge hg _ _))).unique ?_
  rw [h.fw_band he (hf.trans hg) a hx, rate_trans h.horiz.duet ge,
    ← a', mul_assoc, ← g, ← g', add_sub_cancel]
  rfl

lemma core_area (b y) :
    area (T.coreH E F b y) = T.H.p.back E F (area y) :=
  (area_smul (x := y) (hor_mk3 _ _)).trans (h.band_sq he hf _)

/-- Back on a core. -/
lemma bw_band {y : AsymptoticVector3} {b} (hz : |T.gain E F (area y) * (y 2 - guideZ b)| ≤ T.h) :
    T.bw false E F y = T.coreH E F b y := by
  let x := T.coreH E F b y
  suffices p : y = T.fw false E F x from
    (congrArg (T.bw false E F) p).trans (h.bw_fw he hf false _)
  have r : Ray y x := ⟨_, csqrt_pos.mpr (h.band_base he hf _).1, hor_mk3 _ _⟩
  refine (r.trans (h.ray_fw he hf _ _)).unique ?_
  have d : x 2 - guideZ b = T.gain E F (area y) * (y 2 - guideZ b) := add_sub_cancel_left _ _
  rw [h.fw_band he hf (h.core_area he hf b y) (by rwa [d]), d,
    gain, mul_inv_cancel_left₀ ((rate_rel h.horiz.duet he hf).pos _).ne', add_sub_cancel]
  rfl

lemma normal_h {x : AsymptoticVector3} {a b} (ha : area x = T.H.p.back E F a)
    (hz : |x 2 - guideZ b| < T.h) :
    jacobianWithin univ (T.fw false E F) x 2 2 = T.H.p.rate E F a := by
  rw [normal_line (h.regular_fw he hf false) x (g := fun z => guideZ b +
      T.H.p.rate E F a * (z - guideZ b))]
  · rw [((HasRegularDerivAlongAt.const _).add
      ((HasRegularDerivAlongAt.const _).mul (HasRegularDerivAlongAt.id.sub (.const _)))).eqn]
    simp
  · filter_upwards
      [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds hz]
      with z hz
    exact congrArg Prod.snd (h.fw_band he hf (x := mk3 (hor x) z) ha
      (show |z - guideZ b| ≤ _ from le_of_lt hz))

end Horizontal

section Vertical

variable [FarApart] {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F)
include he hf

/-- On the vertical core, forward. -/
lemma v_map {x} (l : L x ≤ T.radius) {z} (e : x 2 = T.rise E z) :
    T.fw true E F x =
      mk3 (T.squeeze E F (T.rise F z) • hor x) (T.rise F z) := by
  have p : project (T.fw true E F x) = (T.ratio E z / T.ratio F z * area x, T.rise F z) := by
    rw [h.image_fw he hf, project, e]
    apply h.roll_v_rise he hf
    rw [abs_of_nonneg (area_nonneg _)]
    have a := pow_le_pow_left₀ (L_nonneg _) l 2
    rw [L_area] at a
    exact (le_mul_of_one_le_left (area_nonneg _) one_le_two).trans a
  refine ext_hor ?_ (congrArg Prod.snd p)
  rw [hor_mk3]
  exact (h.ray_fw he hf true x).smul ((h.rel_squeeze he hf).pos _).le (by
    rw [h.squeeze_rise he hf]
    exact congrArg Prod.fst p)

lemma normal_v (x : AsymptoticVector3) (ha : L x ≤ T.radius) {z} (hz : x 2 = T.rise E z) :
    jacobianWithin univ (T.fw true E F) x 2 2 = T.ratio F z / T.ratio E z := by
  rw [normal_line (h.regular_fw he hf true) x (g := T.V.p.back F E)]
  · rw [(h.vert.duet.back_road (he.trans hf) he).dirDerivWithin_eq]
    beta_reduce
    rw [one_mul, hz, rise,
      h.vert.duet.rate_φ he]
    rfl
  · apply Eventually.of_forall
    intro y
    obtain ⟨t, rfl⟩ := (h.vert.duet.road he).bij.2 y
    rw [h.vert.duet.back_φ he]
    exact congrFun (h.v_map he hf (x := mk3 (hor x) (T.rise E t)) ha (z := t) rfl) 2

end Vertical
end Good
end

/-!
## Motions on guide disks

On the horizontal segment the back map on a guide plane is a
radial multiplier, with forward axial response given by the
transition rate in the area coordinate. The vertical segment
has a particularly simple guide-disk mechanism: the motion is
a homothety, with spatially constant axial response.
-/

lemma disk_act (r : 𝓡) (b y) (g : O2) :
    atGuide r b (g.act2 y) = g.act (atGuide r b y) := by
  simp [atGuide]

lemma disk_area (r : 𝓡) (b y) : area (atGuide r b y) = r ^ 2 * (y ⬝ᵥ y) / 2 := by
  rw [← sq_clen, eq_div_iff_mul_eq two_ne_zero, mul_comm _ 2, ← L_area, L, hor_atGuide,
    clen_smul, mul_pow, sq_abs]

lemma Good.disk_inj {T : Turn} (h : T.Good) (b) : Injective (atGuide T.radius b) :=
  fun _ _ e => smul_right_injective _ h.radius_pos.ne' (by simpa using congrArg hor e)

lemma regular_disk (T : Turn) (b) : Regular (atGuide T.radius b) :=
  RegOn.mk3 ((RegularOn.const T.radius).smul .id) (.const (guideZ b))

variable [Params]

/-- Backward map on the guides, using disk coordinates (`atGuide`).
Horizontal: induced from the global diffeomorphism. Vertical: identity,
since on the disk the motion itself accounts precisely for the change in disk radius. -/
def slide (T : Turn) (v : Bool) (E F : 𝓡) (b : Bool) (y : AsymptoticVector2) :=
  if v then y else T.radius⁻¹ • hor (T.bw false E F (atGuide T.radius b y))

/-- Axial response: vertical-vertical entry of the forward Jacobian
at the slid point within the disk. -/
def hit (T : Turn) (v : Bool) (E F : 𝓡) (b : Bool) (y : AsymptoticVector2) :=
  if v then F / E else T.H.p.rate E F (area (atGuide T.radius b y))

lemma slide_act (T : Turn) (v E F b y) (g : O2) :
    T.slide v E F b (g.act2 y) = g.act2 (T.slide v E F b y) := by
  cases v
  · simp [slide, disk_act, bw_act]
  · rfl

lemma hit_act (T : Turn) (v E F b y) (g : O2) :
    T.hit v E F b (g.act2 y) = T.hit v E F b y := by
  simp [hit, disk_act, area_act]

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

lemma family_guide (v b) :
    Family (fun E F => T.slide v E F b) ∧ Family (fun E F => T.hit v E F b) := by
  cases v
  · have d : Regular (fun p : (𝓡 × 𝓡) × AsymptoticVector2 => atGuide T.radius b p.2) :=
      (T.regular_disk b).after RegularOn.id.snd
    have w := (h.family_bw false).after (RegularOn.id.fst.prod d)
    have r := h.horiz.duet.regular_rate regular_pe regular_pf ge_pe
      (fun _ => (ge_pe _).trans (ge_pf _))
    have m := r.after (RegularOn.id.fst.prod (Asymptotic.RegOn.area d))
    exact ⟨(RegularOn.const T.radius⁻¹).smul (w.clm hor), m⟩
  · have r := regular_pf.div regular_pe (fun _ _ => (zero_lt_one.trans_le (ge_pe _)).ne')
    exact ⟨RegularOn.id.snd, r.after RegularOn.id.fst⟩

variable {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F)
include he hf

lemma disk_slide (b y) :
    atGuide T.radius b (T.slide false E F b y) = T.bw false E F (atGuide T.radius b y) := by
  refine ext_hor ?_ ?_
  · rw [hor_atGuide]
    exact smul_inv_smul₀ h.radius_pos.ne' _
  · refine ((h.guide_fw he hf false _ b).mp ?_).symm
    rw [h.fw_bw he hf]
    rfl

lemma disk_fw (b y) :
    T.fw false E F (atGuide T.radius b (T.slide false E F b y)) = atGuide T.radius b y := by
  rw [h.disk_slide he hf, h.fw_bw he hf]

lemma slide_bij (v b) : Bijective (T.slide v E F b) := by
  cases v
  · constructor
    · intro x y e
      have r := congrArg (fun y => T.fw false E F (atGuide T.radius b y)) e
      exact h.disk_inj b (by simpa only [h.disk_fw he hf] using r)
    · intro y
      let x := T.radius⁻¹ • hor (T.fw false E F (atGuide T.radius b y))
      have r : atGuide T.radius b x = T.fw false E F (atGuide T.radius b y) := ext_hor
        (by rw [hor_atGuide]; exact smul_inv_smul₀ h.radius_pos.ne' _)
        ((h.guide_fw he hf _ _ b).mpr rfl).symm
      exact ⟨x, h.disk_inj b (by rw [h.disk_slide he hf, r, h.bw_fw he hf])⟩
  · exact bijective_id

lemma disk_core (b y) :
    atGuide T.radius b (T.slide false E F b y) = T.coreH E F b (atGuide T.radius b y) := by
  rw [h.disk_slide he hf]
  exact h.bw_band he hf (by simpa using h.h_pos.le)

lemma slide_h (b y) :
    T.slide false E F b y = T.bandScale E F (area (atGuide T.radius b y)) • y := by
  have d := congrArg hor (h.disk_core he hf b y)
  rw [hor_atGuide, coreH, hor_mk3, hor_atGuide, smul_comm _ T.radius] at d
  exact smul_right_injective _ h.radius_pos.ne' d

lemma slide_area (b y) :
    area (atGuide T.radius b (T.slide false E F b y)) =
      T.H.p.back E F (area (atGuide T.radius b y)) := by
  rw [h.disk_core he hf, h.core_area he hf]

omit hf in
lemma slide_self (v b y) : T.slide v E E b y = y := by
  cases v
  · apply h.disk_inj b
    rw [h.disk_slide he le_rfl, h.bw_self he]
  · rfl

omit hf in
lemma hit_self (v b y) : T.hit v E E b y = 1 := by
  cases v
  · exact h.horiz.duet.rate_same he _
  · exact div_self (zero_lt_one.trans_le he).ne'

lemma slide_trans {G} (hg : F ≤ G) (v b y) :
    T.slide v E G b y = T.slide v E F b (T.slide v F G b y) := by
  cases v
  · apply h.disk_inj b
    refine LeftInverse.injective (h.bw_fw he (hf.trans hg) false) ?_
    rw [h.disk_fw he (hf.trans hg), h.band_trans he hf hg (b := b), h.disk_fw he hf,
      h.disk_fw (he.trans hf) hg]
    · simpa using h.h_pos.le
    · rw [h.disk_fw he hf]
      simpa using h.h_pos.le
  · simp [slide]

lemma hit_trans {G} (hg : F ≤ G) (v b y) :
    T.hit v E G b y = T.hit v F G b y * T.hit v E F b (T.slide v F G b y) := by
  have d := he.trans hf
  cases v
  · simp only [hit, Bool.false_eq_true, ↓reduceIte, h.slide_area d hg]
    exact rate_trans h.horiz.duet d _
  · show G / E = G / F * (F / E)
    exact (div_mul_div_cancel₀ (zero_lt_one.trans_le d).ne').symm

omit hf [Params] [FarApart] in
lemma core_disk (b) {y} (hy : y ⬝ᵥ y ≤ 1) :
    L (atGuide (T.radius * rim true E) b y) ≤ T.radius := by
  have p := mul_nonneg h.radius_pos.le (rim_pos he true).le
  rw [L, hor_atGuide, clen_smul, abs_of_nonneg p]
  rw [← sq_clen, ← one_pow 2] at hy
  exact (mul_le_of_le_one_right p (le_of_sq_le_sq hy zero_le_one)).trans
    (mul_le_of_le_one_right h.radius_pos.le (rim_le he true))

/-- Forward transport matches the guide maps. -/
lemma fw_slide (v b y) (hy : y ⬝ᵥ y ≤ 1) :
    T.fw v E F (atGuide (T.radius * rim v E) b (T.slide v E F b y)) =
      atGuide (T.radius * rim v F) b y := by
  cases v
  · simp only [rim_false, mul_one]
    exact h.disk_fw he hf b y
  · simp only [slide, ↓reduceIte]
    let d := he.trans hf
    have s := h.squeeze_trans le_rfl he hf (guideZ b)
    rw [h.rise_guide he, h.rise_guide d, h.squeeze_guide he, h.squeeze_guide d] at s
    rw [h.v_map he hf (h.core_disk he b hy) (h.rise_guide he b).symm, h.rise_guide d,
      hor_atGuide, smul_smul, mul_comm, mul_assoc, ← s]
    rfl

/-- Forward vertical response at the transported point. -/
lemma fw_normal (v b y) (hy : y ⬝ᵥ y ≤ 1) :
    jacobianWithin univ (T.fw v E F) (atGuide (T.radius * rim v E) b (T.slide v E F b y)) 2 2 =
      T.hit v E F b y := by
  cases v
  · rw [rim_false, mul_one]
    exact h.normal_h he hf (h.slide_area he hf b y) (b := b) (by simpa using h.h_pos)
  · have e := h.normal_v he hf _ (h.core_disk he b hy) (h.rise_guide he b).symm
    rw [h.ratio_guide he, h.ratio_guide (he.trans hf)] at e
    exact e

private lemma off_disk (b y) (hy : 0.01 ≤ y ⬝ᵥ y) :
    T.slide false E F b y = y ∧ T.hit false E F b y = 1 := by
  have l : T.radius / 200 ≤ area (atGuide T.radius b y) := by
    rw [disk_area]
    linarith only [h.radius_sq,
      mul_le_mul_of_nonneg_left hy (sq_nonneg T.radius)]
  have k (i) : T.H.p.r.W ≤ |area (atGuide T.radius b y) - T.H.p.c i| := by
    refine le_trans ?_ (le_abs_self _)
    change T.w / 2 ≤ _ - T.center i
    change (10 ^ 6 * T.R) / 200 ≤ _ at l
    linarith only [l, h.one_le, h.upper i, h.w_small]
  rw [h.slide_h he hf,
    band_off (h.horiz.duet.back_out he (he.trans hf) k), one_smul]
  exact ⟨rfl, h.horiz.duet.rate_out E (he.trans hf) k⟩

lemma slide_id (v b y) (hy : 0.01 ≤ y ⬝ᵥ y) : T.slide v E F b y = y := by
  cases v
  · exact (h.off_disk he hf b y hy).1
  · rfl

private lemma jet_h (b y) :
    JetBound (dirs 1) (fun x => T.slide false E F b x - x) y 1 ∧
    JetBound (dirs 1) (T.hit false E F b) y 1 := by
  rcases lt_or_ge 1 ‖y‖ with big | hy
  · have ex : ∀ᶠ x in 𝓝 y,
        T.slide false E F b x = x ∧ T.hit false E F b x = 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds big] with x hx
      change 1 < ‖x‖ at hx
      apply h.off_disk he hf
      rw [← sq_clen]
      refine (show (0.01 : 𝓡) ≤ 1 by norm_num).trans ?_
      ctrop (mode := fine) [hx, norm_clen x, sq_nonneg (clen x)]
    exact ⟨((JetBound.const 0).mono (by simp)).congr (ex.mono fun _ e => sub_eq_zero.mpr e.1),
      (JetBound.const_of (y := 1) norm_one.le).congr (ex.mono fun _ e => e.2)⟩
  have i : JetBound (dirs 1) (fun x => x) y 1 := .id_box hy
  have a : JetBound (dirs 1) (fun x => area (atGuide T.radius b x)) y 1 := by
    simp_rw [disk_area, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    jets
    trop [h.radius_n]
  have m := a.map
  simp_rw [h.slide_h he hf]
  exact ⟨(((h.jet_band he hf _).comp m).smul_one_left i).sub_same i,
    ((h.horiz.duet.jet_rate he hf _).comp m).mono (h.horiz.duet.rate_hi he hf _)⟩

lemma jet_slide_hit (v b y) :
    JetBound (dirs 1) (fun x => T.slide v E F b x - x) y 1 ∧
    JetBound (dirs 1) (T.hit v E F b) y (‖rim v E / rim v F‖ ^ 2) := by
  cases v
  · simpa [rim_false] using h.jet_h he hf b y
  · rw [← norm_pow, rim_ratio he (he.trans hf)]
    constructor
    · simp only [slide, ↓reduceIte, sub_self]
      exact .const_of (by simp)
    · exact JetBound.const (F / E)

end Good
end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
