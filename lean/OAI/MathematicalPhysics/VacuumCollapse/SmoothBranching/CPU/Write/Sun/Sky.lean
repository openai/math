module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Mantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Synthesis of the launch at ramp crossing

Cs5 (and the kick identification of Cs4), and completion of Writer's
`Realise` contract: match the kicks `toss` from the slab field against
the emitted launch. Recall these are sums of integrals, indexed
by palette harmonics; the launch is prescribed via action of
explicit Weyl words from Cast.

1. Vertical synthesis. Pages have short warp (`rat`) relative
   to the whole stack. Read out the words by vertical Fourier
   inversion in stack units; the integrands (`echo`) split as a
   sum over stencil points, on a narrow vertical band. Each point
   reads out, by Taylor's theorem, a shifted density with phase
   (gloss ≈ gleam). This is in the comoving box, with coordinates
   computed via zoom.
2. Angular synthesis by stamping. For each kick integrand per
   harmonic, use the finite stencil to transfer dependence
   on frequency and palette jets into physical shifts on the
   harmonic times its tint value. Sum over harmonics afterwards;
   the palette synthesis formula is now used undifferentiated!
   We now have the same shifted density with phase.
3. Integrating. Off box there is nothing (if necessary use
   nonstationarity in each harmonic); on box combine the two
   syntheses **at zoom-computed coordinates**, paying the
   innocuous coordinate error already at the kick integrand
   stage. `Folio.toll` is the comparison, for kicks versus
   words action (times a stack normalization), on the whole
   elongated neighborhood.
4. Sending. Account for the actual pulse prescription: using
   only first variation in the reads; slab time ramp and pulse
   normalization. Thus the arrival matches the obligation
   `crossing` left to pay in Mantle. This gives `casting`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

section

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open Micro (cis)
open Filter MeasureTheory
open scoped Topology ContDiff

open Weyl
open scoped Weyl.Fast

section

lemma putV_succ (z : V 3) (ξ : ℝ) (j : Fin 2) :
    putV z ξ j.succ = z j.succ := by simp [putV]

namespace Input

variable [Device] [Playback]

variable [UIdx] (i : Input) (p : ℤ)

def lag : ℝ := cal.time p - origin i.k
def warp : V 3 := Bridge.shift (cal.labelStack i.k) (i.lag p)
def rat : V 3 := (rates (cal.labelStack i.k)).dil (i.lag p)

/-- Dual warp: invert vertical only. -/
def dual : V 3 := putV (i.rat p) (i.rat p 0)⁻¹

lemma rat_pos (j) : 0 < i.rat p j := Real.exp_pos _

lemma rat_cancel (z : V 3) : (i.rat p)⁻¹ * (i.rat p * z) = z := by
  ext j; exact inv_mul_cancel_left₀ (i.rat_pos p j).ne' _

lemma dual_zero : i.dual p 0 = (i.rat p 0)⁻¹ := putV_zero ..

lemma dual_succ (j : Fin 2) : i.dual p j.succ = i.rat p j.succ := putV_succ ..

lemma rat_mul [WriterMap] [Ribbons] :
    (rates (cal.labelStack i.k)).dil (cal.time p - gateTime i.k i.l) = i.rat p * i.dil := by
  rw [← sub_add_sub_cancel (cal.time p) (origin i.k), Frame.Rates.dil_add]
  rfl

lemma k_mul [WriterMap] [Ribbons] :
    K i.k i.l p = i.rat p 0 * i.dil 0 := by
  rw [← Pi.mul_apply, ← i.rat_mul]
  unfold K pageK lam Frame.Rates.dil
  rw [Frame.Rates.speed_zero]

variable [Low.Program]

/-- The scalar packet in stack coordinates, including the page-to-stack change. -/
def leaf : Profile Unit := Weyl.dilate (i.warp p) (scalar i.k i.l p)

/-- Dz times word, evaluated on this leaf. -/
def answer (z : V 3) : Shot →ₗ[ℝ] (SymIx → ℝ) where
  toFun W := (Bridge.Dz * W).act (i.leaf p) z
  map_add' u v := by rw [WOp.mul_add, WOp.act_add]; rfl
  map_smul' c u := by rw [WOp.mul_smul, WOp.act_smul]; rfl

lemma band_leaf (z : V 3) : Dict.band (i.leaf p) z =
    (i.rat p 0)⁻¹ • Dict.band (scalar i.k i.l p) (i.dual p * z) := by
  have eq : dilation (putV (i.warp p) (-i.warp p 0)) z = i.dual p * z := by
    ext j; refine Fin.cases ?_ ?_ j
    · rw [dilation_apply, putV_zero, Real.exp_neg, Pi.mul_apply, dual_zero]; rfl
    · intro k; rw [dilation_apply, putV_succ, Pi.mul_apply, dual_succ]; rfl
  unfold Dict.band leaf
  rw [vertHat_dilate, Real.exp_neg, smul_apply, Pi.smul_apply, Weyl.dilate_apply, eq]
  rfl

variable [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]

lemma density_band (ha : 0 < i.a) (t : ℝ) (Y : V 2) :
    density i.k i.l p t Y = (2 * Real.pi * i.stretch)⁻¹ •
      Dict.band (i.leaf p) (tx (t / i.stretch) (sp i.dil * Y)) := by
  have hd : 0 < i.dil 0 := Real.exp_pos _
  have hr := i.rat_pos p 0
  have hh := h_pos i.k
  have eq : i.dual p * tx (t / i.stretch) (sp i.dil * Y) =
      tx (i.a*t / (h i.k * K i.k i.l p)) (fun j =>
        (rates (cal.labelStack i.k)).dil (cal.time p - gateTime i.k i.l) j.succ * Y j) := by
    ext j; refine Fin.cases ?_ ?_ j
    · rw [Pi.mul_apply, dual_zero, tx_zero, tx_zero, stretch, i.k_mul]
      field_simp
    · intro k
      rw [Pi.mul_apply, dual_succ, tx_succ, Pi.mul_apply, tx_succ,
        i.rat_mul, Pi.mul_apply, mul_assoc]; rfl
  have coef : (2 * Real.pi * i.stretch)⁻¹ * (i.rat p 0)⁻¹ =
      |i.a| / (2 * Real.pi * (h i.k * K i.k i.l p)) := by
    rw [stretch, abs_of_pos ha, i.k_mul]
    field_simp
  rw [band_leaf, eq, smul_smul, coef]
  rfl

end Input
end

-- Grouped contexts matching inputs to the main estimate.

set_option linter.unusedSectionVars false

section
variable [Scale] [Fact Scale.Ok] [Device] [Playback] [DatesOk] [FlightOk]

namespace Folio

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} (f : Folio i p q)

include f

-- As in Bridge.Emit, using the short window for all pages.

lemma warp {z : Hy Mono} (hz : Ev (z.depth ≤ giant 1277)) :
    Real.exp (-z.gain (i.warp p)) ≲[sub] hh ^ (-(q0/100)) := by
  have yr : AliveStack i.k := f.job.year
  have h : Ev (|i.lag p| ≤ 3 * stackSpan) := by
    change Ev (|cal.time p - edge (dest i.k)| ≤ _)
    filter_upwards [(DatesOk.span (DatesOk.dates yr).dest_alive).pages_lag f.page] with _ h
    linarith only [h, abs_nonneg (cal.time p - edge (dest i.k))]
  exact (FlightOk.at_plate yr.plate).small h z hz

lemma rat : Cost (-q0) (i.rat p) := by
  apply Cost.sunPi
  intro j
  have h := f.warp (z := Mono.D j) (by simp only [Mono.depth_D]; upar)
  simp only [Mono.gain_D, neg_neg] at h
  exact (Cost.of_real h).mono (by upar)

lemma inv_rat : Cost (-q0) (i.rat p)⁻¹ := by
  apply Cost.sunPi
  intro j
  have h := f.warp (z := Mono.X j) (by simp only [Mono.depth_X]; upar)
  simp only [Mono.gain_X, Real.exp_neg] at h
  exact (Cost.of_real h).mono (by upar)

lemma dual : Cost (-q0) (i.dual p) := by
  refine .sunPi (Fin.cases ?_ ?_)
  · simp only [Input.dual_zero]; exact f.inv_rat.sunAp 0
  · intro j
    simp only [Input.dual_succ]; exact f.rat.sunAp j.succ

variable [Low.Program] [PayloadOk]

lemma good : GoodPage (-12) (scalar i.k i.l p) := PayloadOk.good f.job f.page

lemma leaf : Ev (∀ N, Mom N (i.leaf p)) :=
  f.good.mom.mono fun h N => (h N).dilate _

lemma band_typed (z : Hy (V 3)) : Typed q0 (-13) (Dict.band (i.leaf p)) z := by
  have ctr : Typed q0 0 (fun y => i.dual p * y - i.dual p * z) z := by
    simp only [← mul_sub]
    simpa only [neg_add_cancel] using!
      (Typed.sunLit f.dual).mul (Typed.id_sub (x := z) (p := q0))
  have band : Typed q0 (-12) (fun y => Dict.band (scalar i.k i.l p) (i.dual p * y)) z :=
    ((f.good.vert.typed _).comp_centered (f := fun y => i.dual p * y) ctr).apply ()
  exact (((Typed.sunLit (f.inv_rat.sunAp 0)).smul band).mono_cost (by upar)).sunEq
    (.of_forall (funext fun y => (i.band_leaf p y).symm))

lemma answer_bounds {W : Hy Shot} {a : Hy ℝ}
    (h : Cost a W) (d : Ev (W.depth ≤ giant 1276)) (z : Hy (V 3)) :
    Cost (a-13) (i.answer p z W) ∧
    (¬Box z → Cost (a + 10*A) (i.answer p z W)) := by
  have one : Dz.depth ≤ 1 := (WOp.depth_letter _).trans (Mono.depth_D _).le
  have md : Ev ((Dz * W).depth ≤ giant 1277) := by
    have g : Ev (1 + giant 1276 ≤ giant 1277) := by upar
    filter_upwards [g, d] with _ g d
    exact (Dz.depth_mul_le W).trans ((add_le_add one d).trans g)
  have dc : Std YY W.depth := .of_le (by upar) d
  have smd : Std YY (Dz * W).depth := .of_le (by upar) md
  have cw : Cost a (Dz * W) := by
    simpa only [zero_add] using!
      cost_word_mul f.ok (Cost.const Dz) h (.const _) dc
  have sp : SpotPrice (-(q0/100)) (i.warp p) (Dz * W) := by
    rw [spotPrice_iff]
    intro m _ hm
    exact f.warp ((hm.and md).mono fun g => (WOp.le_depth g.1).trans g.2)
  let g : Hy (Profile SymIx) :=
    ((Dz * W).scale (i.warp p)).act (scalar i.k i.l p)
  have fine : Fine (a-13) g := by
    have b := cost_word_scale f.ok cw smd sp
    exact (f.good.fine.act f.ok (by simpa only [WOp.depth_scale]) b).mono f.ok (by
      have l : Ev (q0/100 ≤ 1) := by upar
      filter_upwards [l] with _ hl
      linarith only [hl])
  have e : Ev (g (i.rat p * z) = i.answer p z W) := by
    filter_upwards [f.good.mom] with _ hm
    symm
    change (Dz * W).act (Weyl.dilate _ _) _ = _
    rw [WOp.act_dilate _ _ (hm _), Weyl.dilate_apply]
    rfl
  refine ⟨Cost.congr (fine.value _) e, fun hz => ?_⟩
  have far : hh ^ (-(0.005*α^2)) ≲[sub] ‖i.rat p * z‖ := by
    refine (Budget.total _ _ _).resolve_right ?_
    intro c
    have small := (f.inv_rat.mul (show Cost _ _ from c)).congr (.of_forall (i.rat_cancel p z))
    exact hz ⟨(small.sunAp 0).mono (by upar), small.sunSp.mono (by upar)⟩
  refine ((fine.typed_far f.ok far (N := giant 1203) (by upar)).sunVal.mono ?_).congr e
  have l : Ev (13 + 10*(A:ℝ) ≤ giant 1203 * (0.005*α^2)) := by upar
  filter_upwards [l] with _ hl
  linarith only [hl]

end Folio
end

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]
variable [DatesOk] [FlightOk] [PayloadOk]

variable [Scale] [Fact Scale.Ok]

namespace Folio

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} (f : Folio i p q)

include f

lemma rat_stretch : i.rat p 0 * i.stretch ≐[sub] hh ^ (1-q) := by
  simp only [Input.stretch]
  have t := (f.span.mul f.aPrice.inv).same
  simp only [Input.k_mul, neg_zero, add_zero] at t
  simpa only [mul_assoc, mul_left_comm] using! t

lemma band_dead (z : Hy (V 3)) {ξ : Hy ℝ}
    (h : ¬Band q (i.stretch * ξ)) :
    Ev (Dict.band (i.leaf p) =ᶠ[𝓝 (putV z ξ)] 0) := by
  have g : Ev (i.dual p * putV z ξ ∉ tsupport (vertHat (scalar i.k i.l p))) := by
    refine ev_not.mpr fun hb => h ?_
    have u := (f.good.band' _ hb).1
    simp only [Pi.mul_apply, Input.dual_zero, putV_zero] at u
    have t := f.rat_stretch.mul ((Budget.SameOrder.abs_self _).symm.trans u)
    have e [UIdx] : i.rat p 0 * i.stretch * ((i.rat p 0)⁻¹ * ξ) = i.stretch * ξ := by
      rw [mul_comm _ i.stretch, mul_assoc, mul_inv_cancel_left₀ (i.rat_pos p 0).ne']
    simpa only [mul_one, e] using! t
  filter_upwards [g] with _ g
  have tend : ContinuousAt (fun y => i.dual p * y) (putV z ξ) := by fun_prop
  filter_upwards [tend.eventually (notMem_tsupport_iff_eventuallyEq.mp g)] with y hy
  rw [Input.band_leaf, Dict.band, hy]
  simp

lemma freq_cost {ξ : Hy ℝ} (h : Band q (i.stretch * ξ)) : Cost (-0.015 * α) ξ :=
  ((f.inv_stretch.mul h.cost).mono (by upar [f.bounds])).congr
    (f.stretch_pos.mono fun h => inv_mul_cancel_left₀ h.ne' _)

lemma density_support {t : Hy ℝ} {Y : Hy (V 2)}
    (h : Ev (density i.k i.l p t Y ≠ 0)) :
    Cost (-q0) (sp i.dil * Y) := by
  let z : Hy (V 3) := tx (t / i.stretch) (sp i.dil * Y)
  have nz : Ev (vertHat (scalar i.k i.l p) (i.dual p * z) ≠ 0) := by
    filter_upwards [h, f.mark.a_pos] with _ h ha
    intro b
    apply h
    rw [i.density_band p ha, i.band_leaf, Dict.band, b]
    simp
  have c : Cost 0 (sp (i.dual p * z)) := .of_one (f.good.band _ nz).2.1
  refine (f.inv_rat.sunSp.mul_right c).congr ?_
  filter_upwards with _
  ext j
  simp [sp, z, Input.dual_succ, (i.rat_pos p j.succ).ne']

end Folio
end

/-! ## Vertical comparison -/

open Complex (I)

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Low.Program]

namespace Input

variable [UIdx] (i : Input)

/-- Factor multiplying density in the synthesis integral. -/
def glow (t : ℝ) (d : V 4) : ℂ :=
  i.osc t * i.ia * cis (i.sound (emitAt t d))

/-- Density reading at stencil point. -/
def gleam (p : ℤ) (t : ℝ) (d : V 4) (j : Stamp.Node) : ℂ :=
  i.glow t d * density i.k i.l p (t + i.jog j 0) (i.look (emitAt t d) (i.jog j))

/-- Replay version of glow, stripped of the cis phase error and
including the density inversion factor. -/
def rayFactor (z : V 3) (ξ : ℝ) : ℂ :=
  (i.dil 0 * i.stretch⁻¹ : ℝ) * (Dict.ker z ξ * (I * ξ))

/-- Replay version of gleam, with Taylor series. -/
def gloss (p : ℤ) (s : ℝ) (z : V 3) (ξ : ℝ) (j : Stamp.Node) : ℂ :=
  let u := Dict.args s z ξ
  i.rayFactor z ξ * spin (i.turn u) *
    Taylor.cut turns (fun v => Dict.band (i.leaf p) (putV z ξ + v)) (i.glide j u)

def say (b : Bool) (s : ℝ) : Shot := Dict.say length (i.word (i.kick b)) s

/-- Integrand realizing action of the launch word. -/
def echo (p : ℤ) (b : Bool) (s : ℝ) (z : V 3) (c : SymIx) (t : ℝ) : ℂ :=
  (i.dil 0 * i.stretch⁻¹) • Dict.kernel turns (i.scroll (i.kick b)) s (i.leaf p) z c (t/i.stretch)

lemma echo_expand (p : ℤ) (b : Bool) (s : ℝ) (z : V 3) (c : SymIx) (t : ℝ) :
    i.echo p b s z c t = ∑ j ∈ rack,
      i.take (i.kick b) j c (Dict.args s z (t/i.stretch)) * i.gloss p s z (t/i.stretch) j := by
  simp only [echo, Dict.kernel, scroll, gloss, rayFactor, Taylor.cut, Taylor.part,
    Taylor.poly, Taylor.coeff, Taylor.pds_translate, add_zero, Complex.real_smul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  ring

variable (ha : 0 < i.a)
include ha

lemma glow_eq (s : ℝ) (z : V 3) (ξ : ℝ) :
    i.glow (i.stretch * ξ) (i.venue s z) =
      (I * ξ * i.dil 0) * (cis (z 0 * ξ) * cis (i.turn (Dict.args s z ξ))) := by
  have hh := h_pos i.k
  have f : (i.stretch * ξ) * (h i.k)⁻¹ * i.a = i.dil 0 * ξ := by
    unfold stretch
    field_simp
  rw [glow, ← Micro.cis_add]
  congr 1
  · rw [ia, osc, mul_left_comm, ← Complex.ofReal_mul, f, Complex.ofReal_mul]
    ring
  · congr 1
    change i.a * (i.stretch * ξ) * i.venue s z 1 * (h i.k)⁻¹ =
      z 0 * ξ + (i.dil 0 * i.venue s z 1 - z 0) * ξ
    linear_combination i.venue s z 1 * f

lemma gleam_eq (p : ℤ) (s : ℝ) (z : V 3) (ξ : ℝ) (j : Stamp.Node) :
    i.gleam p (i.stretch * ξ) (i.venue s z) j =
      i.rayFactor z ξ * cis (i.turn (Dict.args s z ξ)) *
        Dict.band (i.leaf p) (putV z ξ + i.glide j (Dict.args s z ξ)) := by
  have hs : 0 < i.stretch :=
    mul_pos (mul_pos (h_pos _) (Real.exp_pos _)) (inv_pos.mpr ha)
  let e := emitAt (i.stretch * ξ) (i.venue s z)
  have shift :
      tx ((i.stretch * ξ + i.jog j 0)/i.stretch) (sp i.dil * i.look e (i.jog j)) =
        putV z ξ + i.glide j (Dict.args s z ξ) := by
    change _ = putV z ξ + i.drift z e (i.jog j)
    ext k; refine Fin.cases ?_ ?_ k
    · rw [drift, tx_zero, Pi.add_apply, putV_zero, tx_zero]
      field_simp
    · intro k
      rw [drift, tx_succ, Pi.add_apply, putV_succ, tx_succ, Pi.sub_apply]
      exact (add_sub_cancel _ _).symm
  rw [gleam, glow_eq _ ha, density_band _ _ ha, shift, rayFactor, Dict.ker, Complex.real_smul]
  push_cast
  simp only [mul_inv_rev, one_div]
  ring

end Input
end

section
variable [Scale] [Fact Scale.Ok]

lemma cisPrice (t : Hy ℝ) : Cost 0 (cis t) :=
  .of_norm (by simp only [Micro.norm_cis]; exact .const _)

/-- The only use of the pointwise analytic remainder for phase modulation. -/
lemma spin_error {t : Hy ℝ} (ht : Cost (0.02*α) t) :
    Cost (40 * A) (cis t - spin t) := by
  let fee (n : ℕ) : ℝ := n.succ * ((n.factorial : ℝ) * n)⁻¹
  have n : Std YY (fun [_] => turns + 1 : Hy ℕ) := by upar
  have e := ht.ofReal.mul_right (.const I)
  have he := e.norm_lt (.const zero_lt_one) (by upar) (by upar) (by upar)
  refine .of_norm_le (((e.norm.pow n).mul_right (.std (n.map fee))).mono (by upar)) ?_
  filter_upwards [he] with _ he
  unfold cis spin
  rw [mul_comm I]
  exact (Complex.exp_bound he.le (Nat.succ_pos _)).trans (le_abs_self _)

/-- Taylor expansion of the band. -/
lemma band_error {g : Hy (V 3 → ℂ)} (hg : ∀ z : Hy (V 3), Typed q0 (-13) g z)
    {d : Hy (V 3)} (hd : Cost (0.04*α) d) (z : Hy (V 3)) :
    Cost (40 * A) (g (z+d) - Taylor.cut turns (fun v => g (z+v)) d) := by
  refine (cost_cut (n := turns) (f := fun v => g (z+v)) (by upar) hd (q := q0) (r := -13) ?_).mono (by upar)
  intro t _
  apply ((hg _).comp_centered (f := fun v => z+v) ?_) _ (by upar)
  simp only [add_sub_add_left_eq_sub]
  exact .id_sub

lemma phase_product {r g g' : Hy ℂ} {t : Hy ℝ}
    (hr : Cost (-2) r) (ht : Cost (0.02*α) t)
    (hg : Cost (-13) g) (he : Cost (40 * A) (g - g')) :
    Cost (20 * A) (r * cis t * g - r * spin t * g') := by
  have c := spin_error ht
  have p := (cisPrice t).of_diff (c.symm.mono (by upar))
  refine .tri ?_ (y := r * spin t * g) ?_
  · exact (((hr.mul c).mul hg).mono (by upar)).congr
      (.of_forall (by intro; rw [mul_sub, sub_mul]))
  · exact (((hr.mul p).mul he).mono (by upar)).congr (.of_forall (mul_sub ..))

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]
variable [DatesOk] [FlightOk] [PayloadOk]

namespace Folio
open SmoothBranching.Extensions

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} (f : Folio i p q) (b : Bool)
variable {s : Hy ℝ} {z : Hy (V 3)}

include f

lemma gleam_error (hs : Cost 0 s) (hz : Box z)
    {ξ : Hy ℝ} (ht : Band q (i.stretch * ξ)) {j : Hy Stamp.Node} (hj : Std YY j) :
    Cost (20 * A) (i.gleam p (i.stretch * ξ) (i.venue s z) j - i.gloss p s z ξ j) := by
  have w := f.venue hs hz
  have k := f.freq_cost ht
  have phase : Cost (0.02*α) (i.turn (Dict.args s z ξ)) :=
    (w.beat.mul k).mono (by upar)
  have slide : Cost (0.04*α) (i.glide j (Dict.args s z ξ)) :=
    w.drift (ht.cost.mono (by upar [f.bounds])) (f.jog hj)
  have factor : Cost (-2) (i.rayFactor z ξ) := by
    have d : Cost 0 (Dict.ker z ξ) := (Cost.const _).mul_left (cisPrice _)
    exact ((f.arena.pitch.long.mul f.inv_stretch).ofReal.mul
      (d.mul_left ((Cost.const I).mul_left k.ofReal))).mono (by upar)
  have cut := band_error f.band_typed slide (putV z ξ)
  refine (phase_product factor phase (f.band_typed _).sunVal cut).congr ?_
  filter_upwards [f.mark.a_pos] with _ ha
  rw [i.gleam_eq ha]; rfl

lemma echo_dead (s : Hy ℝ) (z : Hy (V 3)) (c : Hy SymIx) {t : Hy ℝ}
    (h : ¬Band q t) :
    Ev (i.echo p b s z c t = 0) := by
  have hb : ¬Band q (i.stretch * (t/i.stretch)) := by
    intro g
    apply h
    have e : Ev (i.stretch * (t/i.stretch) = t) := by
      filter_upwards [f.stretch_pos] with _ hs; field_simp
    exact (Budget.SameOrder.of_ev_eq e).symm.trans g
  filter_upwards [f.band_dead z hb] with _ g
  have r (m : List (Fin 3)) :
      pds m (Dict.band (i.leaf p)) (putV z (t/i.stretch)) = 0 := by
    rw [(g.pds m).eq_of_nhds, pds_zero]
  simp [Input.echo, Dict.kernel, r]

lemma echo_int (s : Hy ℝ) (z : Hy (V 3)) (c : Hy SymIx) :
    Ev (Integrable (i.echo p b s z c) ∧
      2 * (∫ t, i.echo p b s z c t).re = i.dil 0 * i.answer p z (i.say b s) c) := by
  filter_upwards [f.stretch_pos, f.leaf, f.scroll_poly b] with _ hp h g
  obtain ⟨u, v⟩ := Dict.integral_kernel g h s z c
  refine ⟨(u.comp_div hp.ne').smul (i.dil 0 * i.stretch⁻¹), ?_⟩
  have d : i.dil 0 * i.stretch⁻¹ * i.stretch = i.dil 0 := by field_simp
  unfold Input.echo
  rw [integral_smul, Measure.integral_comp_div, abs_of_pos hp, smul_smul, d, Complex.real_smul,
    Complex.re_ofReal_mul, mul_left_comm, v]
  rfl

lemma say (hs : Cost 0 s) : Cost 0 (i.say b s) := by
  have n : Std YY length := by upar
  apply Cost.sum (n.map (fun a => Finset.range (a+1)))
  intro k hk
  have st := n.of_le (hk.mono fun h => Nat.le_of_lt_succ (Finset.mem_range.mp h))
  exact ((hs.pow st).mono (.of_forall (zero_mul _).ge)).smul_left (f.word b k)

lemma far (hs : Cost 0 s) (hz : ¬ Box z) :
    Cost (8 * A) (i.dil 0 • i.answer p z (i.say b s)) := by
  have d : Ev ((i.say b s).depth ≤ giant 1276) := by
    have m : Ev (pulseDepth ≤ giant 1276) := by upar
    filter_upwards [depth_word, m] with _ d m
    exact (Dict.depth_say (d i (i.kick b)) s).trans m
  exact (f.arena.pitch.long.smul ((f.answer_bounds (f.say b hs) d z).2 hz)).mono (by upar)

end Folio
end

/-! ## Stamping -/

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Low.Program] [Palette]

namespace Input

variable [UIdx] (i : Input)

/-- Slots not occupied by the tint. -/
def selvage (t : ℝ) (d : V 4) : Tags :=
  fun j l => if j = 0 then Stamp.delta 0 l
    else iteratedDeriv l wheel (i.send j (emitAt t d) / i.w .cut)

def inset (b : Bool) (t : ℝ) (d : V 4) (c : SymIx) :=
  i.strip (i.kick b) c (d 0) (emitAt t d) (i.w .pole / t)

/-- Weight in the angular stencil. -/
def stencil (b : Bool) (t : ℝ) (d : V 4) (c : SymIx) (j : Stamp.Node) :=
  Stamp.press load pins j (Stamp.slice (i.inset b t d c) (i.selvage t d))

/-- The entire kick integrand. -/
def flash (p : ℤ) (b : Bool) (d : V 4) (t : ℝ) :=
  ∑ n ∈ harmonics i.k, i.kickAt p n (i.kick b) d t

/-- One palette frequency contributing to a density. -/
def chip (p : ℤ) (n : Harm) (t : ℝ) (Y : V 2) : ℂ :=
  cis (freq n ⬝ᵥ (Y + i.offsetAt t)) * i.B p n t

def glint (p : ℤ) (n : Harm) (t : ℝ) (d : V 4) (j : Stamp.Node) : ℂ :=
  i.glow t d * i.chip p n (t + i.jog j 0) (i.look (emitAt t d) (i.jog j))

def fringe (n : Harm) (t : ℝ) (d : V 4) : ℂ :=
  i.glow t d * cis (freq n ⬝ᵥ i.aim (emitAt t d))

def peg (n : Harm) := i.w .tag • freq n

variable (p : ℤ) (n : Harm) (b : Bool) (t : ℝ) (d : V 4)

lemma phase_split (e : V 4) :
    i.phase n e = i.sound e + freq n ⬝ᵥ i.aim e := by
  rw [phase, aim, dotProduct_add, dotProduct_smul, dotProduct_comm _ (slope _), sound, Q]
  simp only [smul_eq_mul]; ring

lemma tags_eq :
    i.tags p n (emitAt t d) =
      Function.update (i.selvage t d) 0 (Stamp.tag (i.B p n) t (i.w .tag)) := by
  funext j l
  by_cases h : j = 0
  · subst j
    simp [tags, thread, pinArg, Stamp.tag, emitAt, Complex.real_smul]
  · simp [tags, thread, pinArg, selvage, h]

lemma kick_eq (c : SymIx) :
    i.kickAt p n (i.kick b) d t c =
      i.fringe n t d *
      Stamp.slice (i.inset b t d c) (i.selvage t d) (i.peg n) (Stamp.tag (i.B p n) t (i.w .tag)) := by
  simp only [kickAt, Ray.sample, ray, location_atTime, Pi.smul_apply, smul_eq_mul]
  rw [← emitAt, phase_split, Micro.cis_add, tags_eq, fringe, glow]
  simp only [mul_assoc]
  rfl

lemma glint_eq (j : Stamp.Node) :
    i.glint p n t d j =
      i.fringe n t d * Stamp.wave (i.peg n) t (i.w .tag) (i.B p n) (Taylor.node j) := by
  have e : emitAt t d 0 = t := tx_zero ..
  have s : sp (i.jog j) = i.w .tag • Stamp.tail (Taylor.node j) := rfl
  rw [glint, chip, look, e, sub_add_cancel, s, dotProduct_add, Micro.cis_add, dotProduct_smul,
    fringe, Stamp.wave, peg, smul_dotProduct, mul_assoc, mul_assoc]
  rfl

lemma stencil_eq_take (s : ℝ) (z : V 3) (c : SymIx) (j : Stamp.Node)
    (hs : 0 < i.stretch) (h : i.selvage t (i.venue s z) = white) :
    i.stencil b t (i.venue s z) c j =
      i.take (i.kick b) j c (Dict.args s z (t/i.stretch)) := by
  have e : i.there (Dict.args s z (t/i.stretch)) = emitAt t (i.venue s z) := by
    change emitAt (i.stretch * (t/i.stretch)) (i.venue s z) = _
    congr 1
    field_simp
  have r : i.reciprocal (Dict.args s z (t/i.stretch)) = i.w .pole / t := by
    change _ * (t/i.stretch)⁻¹ = _
    rw [div_eq_mul_inv t, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_assoc,
        inv_mul_cancel_left₀ hs.ne']
  rw [take, e, r, stencil, h]; rfl
end Input
end

variable [Scale] [Fact Scale.Ok]

lemma wheel_deriv_price {n : Hy ℕ} (hn : Std YY n) (u : Hy ℝ) :
    Cost 0 (iteratedDeriv n wheel u) := by
  simpa using (iter_type (.of_forall wheel_smooth) (wheel_typed u) hn).sunVal

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {t : Hy ℝ} {d : Hy (V 4)}

lemma selvage_price (l : Hy ℕ) (j : Hy (Fin 4)) {n : Hy ℕ} (hn : Std YY n) :
    Cost 0 (Function.update (i.selvage t d) 0 (Stamp.delta l) j n) := by
  by_cases h : Ev (j = 0)
  · refine .of_norm_le (.const (1:ℂ)) ?_
    filter_upwards [h] with _ e
    rw [e, Function.update_self, Stamp.delta, Pi.single_apply]
    split <;> simp
  · refine (wheel_deriv_price hn (i.send j (emitAt t d) / i.w .cut)).congr ?_
    filter_upwards [ev_not.mpr h] with _ e
    simp [e, Input.selvage]

namespace Folio
variable (f : Folio i p q) (hd : Slit d) (ht : Band q t) (b : Bool)
include f hd ht

lemma inset (c : Hy SymIx) :
    Quality 1243 Finset.univ 0 (i.inset b t d c) := by
  have e (j : Fin 4) : Cost (Sun.price (scaleAt j)) (emitAt t d j) := by
    simpa only [emitAt, location_atTime] using (hd.at_pass ht).emission f.season j
  have u : Cost 0 (i.w .pole / t) := by
    simp only [div_eq_mul_inv]
    exact ((f.width _).cost.mul ht.inv).mono (by upar [f.bounds])
  have g : VGood f.test 0 (i.coil (d 0) (emitAt t d) (i.w .pole / t)) :=
    f.stage.coil (p := fun _ => emitAt t d) (k := fun x => x)
      (.const hd.time.ofReal) (fun j => .const (e j).ofReal)
      (.const u.ofReal) (fun j => .proj j)
  exact ((f.stage.kick b c).comp g.ap).quality

lemma shape (c : Hy SymIx) :
    Ev (Shape load Finset.univ (i.inset b t d c)) := by
  obtain ⟨r, st, g⟩ := (f.inset hd ht b c).1
  filter_upwards [g, st.lt_giant (by decide : 1243 < 1244)] with _ g l
  exact g.mono l.le

lemma stencil (c : Hy SymIx) (j : Hy Stamp.Node) (hj : Ev (j ∈ rack)) :
    Cost 0 (i.stencil b t d c j) := by
  refine Stamp.ok_press (T := costTest f.ok le_rfl)
    (p := Stamp.slice (i.inset b t d c) (i.selvage t d))
    (r := 0) (d := load) (by upar) (n := pins) (by upar) hj ?_
  intro m hm l
  exact (f.inset hd ht b c).2 (Cost.std (hm.map Taylor.node)).bound_one
    (fun a _ hn => (selvage_price l a (hn.mono (by decide))).bound_one)

end Folio

lemma Folio.glow (f : Folio i p q) (ht : Band q t) (d : Hy (V 4)) :
    Cost (-1) (i.glow t d) := by
  have tick : Cost 0 t := ht.cost.mono (by upar [f.bounds])
  have osc : Cost (-1) (i.osc t) := (tick.mul_left f.hCost.inv.cost).ofReal
  have ia : Cost 0 i.ia := (Cost.const I).mul_left f.aPrice.cost.ofReal
  exact (osc.mul_right ia).mul_right (cisPrice _)

/-- A single harmonic: inject the stencil into physical space. -/
lemma Tone.glints {n : Hy Harm} (r : Tone i p q n) (hd : Slit d) (ht : Band q t)
    (b : Bool) (c : Hy SymIx) :
    Cost (60*A) (i.kickAt p n (i.kick b) d t c -
      ∑ j ∈ rack, i.stencil b t d c j * i.glint p n t d j) := by
  have hk : Cost (1.9*α) (i.peg n) :=
    ((r.width .tag).cost.smul r.note).mono (by upar)
  have wave := Stamp.typed_wave
    (fun x => Typed.cis (φ := fun y => y) Typed.id_sub) r.tint_type
    (k := i.peg n) (fun j => hk.sunAp j)
    ((r.width .tag).cost.mono (by upar)) t
  have a := Stamp.approx (n := pins) (by upar) (d := load) (by upar)
    (r.shape hd ht b c) (Finset.mem_univ _) (τ := i.selvage t d)
    (r.stencil hd ht b c) r.smooth wave
  have fringe : Cost (-1) (i.fringe n t d) := (r.glow ht d).mul_right (cisPrice _)
  refine ((fringe.mul a).mono (by upar)).congr ?_
  filter_upwards with _
  rw [mul_sub, Finset.mul_sum, i.kick_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [i.glint_eq, mul_left_comm (i.stencil ..)]
  rfl

namespace Folio
variable (f : Folio i p q)
include f

lemma look_small (hd : Slit d) (ht : Band q t) (hv : Cost (1-1.11*α) (d 1))
    {j : Hy Stamp.Node} (hj : Std YY j) :
    Ev (‖i.look (emitAt t d) (i.jog j)‖ ≤ 2) := by
  let e : Hy (V 4) := emitAt t d
  have tc : Cost 0 t := ht.cost.mono (by upar [f.bounds])
  have x : Cost ρ (rayOffset i.k i.l e) := by
    have diff : Cost ρ (e - tx t 0) := by
      simp only [e, emitAt, pack_sub, sub_self, sub_zero]
      exact .sunTx .zero hd.size.sunSp
    have ce : Cost 0 e := tc.sunTx (hd.size.sunSp.mono (by upar))
    refine (f.stage.angular.lip ce (tc.sunTx .zero) diff).congr ?_
    filter_upwards [f.arena.offset_eq] with _ eq
    rw [rayOffset, eq]; rfl
  have cs : Cost (-(1.11*α)) (((jobCanvas i.k i.l).a * e 0 * e 1) / h i.k) := by
    simp only [div_eq_mul_inv]
    exact (((f.aPrice.cost.mul_left tc).mul_left hv).mul f.hCost.inv.cost).mono (by upar)
  have s : Cost (0.02-3*α) (slope i.k) :=
    .of_bound ((slope_bound f.job.year).mono level_le_sub)
  have ck : Cost ρ (screen i.k i.l e) := x.add ((cs.smul s).mono (by upar))
  have g := ck.of_diff ((f.look_screen (e := e) tc (f.jog hj)).mono (by upar))
  exact (g.norm_lt (y := 2) (.const (by norm_num)) (by upar) (by upar) (by upar)).mono le_of_lt

lemma glint_sum (hd : Slit d) (ht : Band q t) (hv : Cost (1-1.11*α) (d 1))
    {j : Hy Stamp.Node} (hj : Std YY j) :
    Cost (50*A) ((∑ n ∈ harmonics i.k, i.glint p n t d j) - i.gleam p t d j) := by
  let Y : Hy (V 2) := i.look (emitAt t d) (i.jog j)
  let u : Hy ℝ := t + i.jog j 0
  have g : Cost (60*A) ((∑ n ∈ harmonics i.k, i.chip p n u Y) - density i.k i.l p u Y) :=
    f.ok.negl_iff.mp
      (PaletteOK.synthesis f.job f.page u (f.look_small hd ht hv hj))
      _ (by upar)
  refine (((f.glow ht d).mul g).mono (by upar)).congr ?_
  filter_upwards with _
  rw [mul_sub, Finset.mul_sum]; rfl

/-- Pointwise angular synthesis of the kicks. -/
lemma stamp (hd : Slit d) (ht : Band q t) (hv : Cost (1-1.11*α) (d 1))
    (b : Bool) (c : Hy SymIx) :
    Cost (50*A) (i.flash p b d t c -
      ∑ j ∈ rack, i.stencil b t d c j * i.gleam p t d j) := by
  apply Cost.tri (y := ∑ j ∈ rack,
    i.stencil b t d c j * ∑ n ∈ harmonics i.k, i.glint p n t d j)
  · have g := f.count.sum_big_diff
      (f := fun n => i.kickAt p n (i.kick b) d t c)
      (g := fun n => ∑ j ∈ rack, i.stencil b t d c j * i.glint p n t d j)
      (fun n hn => (f.tone hn).glints hd ht b c)
    refine (g.mono (by upar)).congr ?_
    filter_upwards with _
    simp only [Input.flash, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have st := rack_std (by decide : 1246 ≤ YY)
    apply Cost.sum_diff st
    intro j hj
    simp only [← mul_sub]
    exact (f.stencil hd ht b c j hj).mul_left
      (f.glint_sum hd ht hv (.of_mem_fs st hj))

lemma no_selvage {z : Hy (V 3)} (w : Window i z d) (ht : Band q t) :
    Ev (i.selvage t d = white) := by
  have hd : Cost (0.95*δ) (sp d) := by
    refine Cost.sunPi (Fin.cases (w.vertical.mono (by upar)) ?_)
    exact fun j => (w.lateral.sunAp j).mono (by upar)
  have he : Cost (0.95*δ) (emitAt t d) :=
    .sunTx (ht.cost.mono (by upar [f.bounds])) hd
  have x : Ev (∀ j, |i.send j (emitAt t d) / i.w .cut| < 1) := by
    refine ev_finite fun j => ?_
    have h0 : Ev (sendU i.k i.l j 0 = 0) := by
      filter_upwards [f.arena.back_zero, f.arena.U_zero] with _ hb hu
      rw [sendU, hb, hu]
    have c : Cost (0.95*δ) (i.send j (emitAt t d)) :=
      ((f.arena.send_poly j).lip_zero h0 (he.mono (by upar)).bound_one).trans he
    simp only [div_eq_mul_inv]
    exact (c.mul (f.width .cut).inv.cost).norm_lt
      (.const zero_lt_one) (by upar) (by upar) (by upar)
  filter_upwards [x] with _ x
  funext j l
  rw [Input.selvage]
  split
  · rfl
  · rw [(wheel_center (x j)).iteratedDeriv_eq]
    simp [white, Pi.one_def, Stamp.delta, Pi.single_apply, iteratedDeriv_const]

lemma flash_dead (b : Bool) (d : Hy (V 4)) (ht : ¬Band q t) :
    Ev (i.flash p b d t = 0) := by
  have z : Ev (∀ n ∈ harmonics i.k, i.kickAt p n (i.kick b) d t = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
      (f.tone hn).kick_support (f.stage.kick b) ht
  exact z.mono fun z => Finset.sum_eq_zero z

end Folio

lemma Window.slit {z : Hy (V 3)} (w : Window i z d) : Slit d :=
  ⟨w.size.sunAp 0, w.vertical.mono (by upar), w.lateral.mono (by upar)⟩

variable [DatesOk] [FlightOk] [PayloadOk]

namespace Folio

variable (f : Folio i p q) (b : Bool)
include f

/-- Pointwise comparison in the zoom (everything evaluated there). -/
lemma flash_echo {z : Hy (V 3)} (hz : Box z) {s : Hy ℝ} (hs : Cost 0 s)
    (c : Hy SymIx) (t : Hy ℝ) :
    Cost (20*A) (i.flash p b (i.venue s z) t c - i.echo p b s z c t) := by
  let d : Hy (V 4) := i.venue s z
  by_cases ht : Band q t; swap
  · apply Cost.of_zero
    filter_upwards [f.flash_dead b d ht, f.echo_dead b s z c ht] with _ h g
    rw [g, h]; simp
  have hξ : Band q (i.stretch * (t/i.stretch)) := by
    refine (Budget.SameOrder.of_ev_eq ?_).trans ht
    filter_upwards [f.stretch_pos] with _ hg
    field_simp
  have w : Window i z d := f.venue hs hz
  refine Cost.tri ((f.stamp w.slit ht w.vertical b c).mono (by upar)) ?_
  simp only [Input.echo_expand]
  have st := rack_std (by decide : 1246 ≤ YY)
  apply Cost.sum_diff st
  intro j hj
  have err := f.gleam_error hs hz hξ (.of_mem_fs st hj)
  refine ((f.stencil w.slit ht b c j hj).mul_left err).congr ?_
  filter_upwards [f.no_selvage w ht, f.stretch_pos] with _ h hg
  have e : i.stretch * (t/i.stretch) = t := by field_simp
  rw [e, mul_sub, ← i.stencil_eq_take b t s z c j hg h]

/-- Pointwise off-box, unless so far vertically that we can use
nonstationarity instead. -/
lemma flash_dark {x : Hy (V 4)} (hx : Cost ρ x)
    (hd : Slit (tvy i.k i.l x)) (hv : Cost (1-blur) (tvy i.k i.l x 1))
    (o : ¬ Box (observe i.k (gateMark i.k i.l + x))) (c : Hy SymIx) (t : Hy ℝ) :
    Cost (20*A) (i.flash p b (tvy i.k i.l x) t c) := by
  let d : Hy (V 4) := tvy i.k i.l x
  by_cases ht : Band q t; swap
  · exact .of_zero ((f.flash_dead b d ht).mono fun g => congrFun g c)
  let e : Hy (V 4) := emitAt t d
  have dead : Ev (∀ j ∈ rack, i.gleam p t d j = 0) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    by_contra h
    have den : Ev (density i.k i.l p (t + i.jog j 0) (i.look e (i.jog j)) ≠ 0) := by
      filter_upwards [ev_not.mpr h] with _ h
      intro g; apply h
      rw [Input.gleam, g, mul_zero]
    have angle := f.density_support den
    have tiny := f.look_screen (e := e) (ht.cost.mono (by upar [f.bounds]))
      (f.jog (.of_mem_fs (rack_std (by decide)) hj))
    apply o
    refine f.arena.capture_screen (hx.mono (by upar)) (hx.sunAp 0)
      (ht.cost.mono (by upar [f.bounds])) ((f.arena.pitch.long.mul hv).mono (by upar)) ?_
    apply (angle.mono (by upar)).of_diff
    exact ((f.arena.pitch.angle.mul tiny.symm).mono (by upar)).congr (.of_forall (mul_sub ..))
  refine ((f.stamp hd ht (hv.mono (by upar)) b c).mono (by upar)).congr ?_
  filter_upwards [dead] with _ g
  rw [Finset.sum_eq_zero, sub_zero]
  intro j hj; rw [g j hj, mul_zero]

end Folio

/-! ## Integrating the kicks -/

abbrev Input.eye [UIdx] (i : Input) (x : V 4) := observe i.k (i.mark + x)

abbrev Input.whenAt [UIdx] (i : Input) (x : V 4) := i.clock ((i.mark + x) 0)

namespace Folio
variable (f : Folio i p q) (b : Bool)
include f

lemma flash_int (d : Hy (V 4)) (c : Hy SymIx) :
    Ev (Integrable (fun t => i.flash p b d t c) ∧
      2 * (∫ t, i.flash p b d t c).re = i.toss p b d c) := by
  have n : Ev (∀ n ∈ harmonics i.k, Integrable (i.kickAt p n (i.kick b) d)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
      (f.tone hn).kick_integrable (f.stage.kick b)
  filter_upwards [n] with _ g
  let P : (SymIx → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj c
  have u : Integrable (i.flash p b d) := integrable_finsetSum _ g
  refine ⟨P.integrable_comp u, ?_⟩
  change 2 * (∫ t, P (i.flash p b d t)).re = _
  rw [P.integral_comp_comm u]
  unfold Input.flash
  rw [integral_finsetSum _ g]; rfl

lemma band_integrate {g : Hy (ℝ → ℂ)}
    (dead : ∀ t : Hy ℝ, ¬Band q t → Ev (g t = 0))
    (cheap : ∀ t : Hy ℝ, Cost (20*A) (g t)) :
    Cost (20*A) (2 * (∫ t, g t).re) := by
  suffices h : Cost (20*A) (∫ t, g t) from (Cost.const _).mul_left h.re
  apply Cost.integral (s := Set.Icc (-1) 1) (.of_forall measure_Icc_lt_top)
  · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => dead t (fun h => ev_not.mp ht ?_)
    filter_upwards [h.quarter f.season] with _ h
    exact abs_le.mp (h.le.trans (by norm_num))
  · exact fun t _ => (Cost.const _).mul_left (cheap t).norm

variable {x : Hy (V 4)}

lemma dark_toss (l : Local i x) (o : ¬Box (i.eye x)) :
    Cost (8*A) (i.toss p b (i.obs x)) := by
  have hd := l.slit f.toValid
  by_cases hv : Cost (1-blur) (i.obs x 1)
  · refine Cost.sunPi fun c => ?_
    have k := f.band_integrate (g := fun t => i.flash p b (i.obs x) t c)
      (fun _ ht => (f.flash_dead b _ ht).mono fun e => congrFun e c)
      (f.flash_dark b l.size hd hv o c)
    exact (k.mono (by upar)).congr (f.flash_int b (i.obs x) c).right
  · apply twice_price
    refine (f.count.sum_big (a := 10*A) ?_).mono (by upar)
    intro n hn
    exact f.ok.negl_iff.mp
      (fun e => hv ((f.tone hn).near (f.stage.kick b) hd e)) _ (by upar)

theorem toll (l : Local i x) :
    Cost (8*A) (i.toss p b (i.obs x) -
      i.dil 0 • i.answer p (i.eye x) (i.say b (i.whenAt x))) := by
  let z : Hy (V 3) := i.eye x
  let s : Hy ℝ := i.whenAt x
  have time := l.size.sunAp 0
  have hs : Cost 0 s := by
    simp only [s, Input.whenAt, Input.clock_add, div_eq_mul_inv]
    exact (time.mul (f.width .ramp).inv.cost).mono (by upar)
  by_cases hz : Box z; swap
  · exact (f.dark_toss b l hz).sub (f.far b hs hz)
  let d : Hy (V 4) := i.venue s z
  have e : Cost (100*A) (i.obs x - d) := by
    refine (f.arena.focus time hz).zoom_err.symm.congr ?_
    filter_upwards [(f.width .ramp).pos] with _ h
    have r : i.w .ramp * i.whenAt x = x 0 := by rw [Input.whenAt, Input.clock_add]; field_simp
    unfold d s Input.venue
    rw [r]
  refine Cost.sunPi fun c => ?_
  let g : Hy (ℝ → ℂ) := fun t => i.flash p b (i.obs x) t c - i.echo p b s z c t
  have dead (t : Hy ℝ) (ht : ¬Band q t) : Ev (g t = 0) := by
    filter_upwards [f.flash_dead b (i.obs x) ht, f.echo_dead b s z c ht] with _ h k
    unfold g; rw [h, k]; simp
  have cheap (t : Hy ℝ) : Cost (20*A) (g t) := by
    refine Cost.tri ?_ (f.flash_echo b hz hs c t)
    have jump : Cost (20*A) (i.flash p b (i.obs x) t - i.flash p b d t) := by
      unfold Input.flash
      refine (f.count.sum_big_diff (a := 90*A) ?_).mono (by upar)
      exact fun n hn => (f.tone hn).kick_move (f.stage.kick b) (f.venue hs hz).slit e t
    exact jump.sunAp c
  refine ((f.band_integrate dead cheap).mono (by upar)).congr ?_
  filter_upwards [f.flash_int b (i.obs x) c, f.echo_int b s z c] with _ j k
  rw [integral_sub j.1 k.1, Complex.sub_re, mul_sub, j.2, k.2]; rfl

end Folio

end

/-! ## Sending -/

-- Common contexts as above

set_option linter.unusedSectionVars false

section
open scoped Ultra.Grow

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open Micro (cis)
open Filter MeasureTheory
open scoped Topology ContDiff
open Weyl
open scoped Weyl.Fast

attribute [local instance] castPulse eraser

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Low.Program] [Palette]

namespace Input
variable [UIdx] (i : Input)

abbrev stack := cal.labelStack i.k
abbrev gt := gateTime i.k i.l

def turnBack (t : ℝ) :=
  RedRead.mixed i.stack t * Real.exp (-(Timeline.drift i.k * (t - i.gt)))

def ink (p : ℤ) := K i.k i.l p ^ (-(rates i.stack).m)

def launchAmp (p : ℤ) (t : ℝ) := i.turnBack t * i.ink p * i.dil 0

/-- Pulse with fictional access to the full readout. -/
def ideal : ℝ → Shot :=
  Timeline.pulse i.k i.gt length (score i.k i.l i.m)

/-- Actual pulse used by the bridge. -/
def fieldPulse (n : Fld) (t : ℝ) : Shot :=
  Pulse.nom i.k i.l t + Pulse.var i.k i.l n t

def sentPart (p : ℤ) (x : V 4) (b : Bool) :=
  i.dil 0 • i.answer p (i.eye x) (i.say b (i.whenAt x))

def arrival (p : ℤ) (x : V 4) :=
  (i.w .ramp)⁻¹ •
    (tick (i.whenAt x) • i.sentPart p x false + tock (i.whenAt x) • i.sentPart p x true)

lemma unwind (t : ℝ) (h : RedRead.mixed i.stack t ≠ 0) :
    i.turnBack t * Timeline.factor i.k i.gt t = 1 := by
  unfold turnBack Timeline.factor
  rw [Real.exp_neg, mul_mul_mul_comm, mul_inv_cancel₀ h, inv_mul_cancel₀ (Real.exp_pos _).ne',
    mul_one]

lemma ideal_arrival (p : ℤ) (x : V 4) (h : RedRead.mixed i.stack ((i.mark+x) 0) ≠ 0) :
    i.launchAmp p ((i.mark+x) 0) • i.answer p (i.eye x) (i.ideal ((i.mark+x) 0)) =
      i.multiplier p • i.arrival p x := by
  let t := (i.mark+x) 0
  have amp : i.launchAmp p t *
      ((Timeline.span i.k)⁻¹ * (Timeline.factor i.k i.gt t * darkScale i.k i.l)) =
        i.multiplier p * ((i.w .ramp)⁻¹ * i.dil 0) := by
    change i.turnBack t * i.ink p * i.dil 0 *
      ((i.w .ramp)⁻¹ * (Timeline.factor i.k i.gt t * darkScale i.k i.l)) =
      i.ink p * darkScale i.k i.l * ((i.w .ramp)⁻¹ * i.dil 0)
    linear_combination i.ink p * i.dil 0 * (i.w .ramp)⁻¹ * darkScale i.k i.l * i.unwind t h
  have sc : score i.k i.l i.m = darkScale i.k i.l • i.raw := rfl
  rw [ideal, Timeline.pulse_apply, sc, Lines.chime_smul,
    smul_smul (Timeline.factor ..), smul_smul, map_smul, smul_smul, amp]
  rw [mul_smul, mul_smul, Lines.chime, map_add, map_smul, map_smul,
    smul_add (i.dil 0), smul_comm (i.dil 0) (tick _), smul_comm (i.dil 0) (tock _)]
  rfl

lemma stack_dil :
    i.dil 0 = lam i.stack (origin i.k - i.gt) := by
  unfold dil stackDil Frame.Rates.dil
  rw [Frame.Rates.speed_zero]; rfl

lemma amp_eq (p : ℤ) (t : ℝ)
    (h : Timeline.drift i.k = (1 - (rates i.stack).m) * (rates i.stack).κ) :
    i.launchAmp p t =
      vol i.stack (cal.time p - t) * (RedRead.mixed i.stack t * lam i.stack (origin i.k - t)) := by
  rw [launchAmp, turnBack, h, i.stack_dil, mul_assoc (RedRead.mixed ..),
    mul_assoc (RedRead.mixed ..), mul_left_comm (vol ..)]
  congr 1
  have ii : i.ink p = vol i.stack (cal.time p - i.gt) := rfl
  rw [ii]
  unfold vol lam
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Input
end

section
variable [Scale]

lemma cash (r : Hy ℝ) (g : ℝ → ℝ) (h : Continuous g) (k : Lim r) : Cost 0 (g r) := by
  have t : Lim ‖r‖ := by unfold Lim at *; ugrow [k]
  exact .of_one (((Warm.of_lim t).limited (.const g)
    (.of_forall fun _ _ => h.continuousAt)).mono level_le_sub)

lemma both_cash (r : Hy ℝ) : Cost 0 (tick r) ∧ Cost 0 (tock r) := by
  by_cases h : Ev (r ∈ slit)
  · have e : Ev (|r| ≤ 2) := h.mono fun g => abs_le.mpr ⟨(by norm_num : (-2:ℝ) ≤ 1).trans g.1,g.2⟩
    have k : Lim r := by unfold Lim; ugrow [e]
    exact ⟨cash _ _ tick_smooth.continuous k, cash _ _ tock_smooth.continuous k⟩
  · exact ⟨.of_zero ((ev_not.mpr h).mono tick_zero), .of_zero ((ev_not.mpr h).mono tock_zero)⟩

end

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]
variable [StampOK] [ListenAPI] [Glow] [GlowOK] [TraceOK] [Quartic] [Quad.DriverAgrees]
variable [Drum] [StencilAccurate]
variable [DatesOk] [FlightOk] [PayloadOk] [RatesOk] [RedOK] [ArenaSlot] [Sent]

section
variable [Scale] [Fact Scale.Ok]

namespace Folio

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ}
variable {n : Hy Fld} {x : Hy (V 4)}
variable (f : Folio i p q)

include f

lemma stack : AlivePlate i.stack := AliveStack.plate f.job.year

lemma red : OnRed i.stack := RedOK.geom f.stack

lemma cut {X : Hy (V 4)} (mic : Mic (0.3*ρ) i.mark X) :
    Ev (RedRead.cut i.stack (sp (RedRead.unchart i.stack X)) = 1) := by
  let g : Hy (V 4 → V 3) := fun y => sp (RedRead.unchart i.stack y)
  have c : Ev (i.mark = RedRead.chart i.stack (tx i.gt 0)) :=
    (ArenaSlot.aligned f.job).center
  have e : Ev (0 = g i.mark) := by
    filter_upwards [c, f.red.left] with _ c l
    unfold g
    rw [c, l, sp_tx]
  have pos : Warm (fun _ => True) (sp i.mark) := by
    refine (Warm.of_lim (f.red.chart.pos (x := tx i.gt 0) ?_)).congr
      (c.mono fun c => congrArg _ c.symm)
    simp only [sp_tx, norm_zero, Lim]; ugrow []
  have m : Mic (0.3*ρ) (g i.mark) (g X) :=
    mic.of_jet (fun _ h => (f.red.unchart.jet (pos.perturb h.sp.tiny).lim).of_le (by upar))
      (by upar) (by upar) (by upar)
  exact f.red.cut_one ((Mic.of_eq e).trans m.zero)

lemma amp {t : Hy ℝ} (l : Lim (t - i.gt)) :
    Cost (q*S - 14) (i.launchAmp p t) := by
  have k : Lim (-(Timeline.drift i.k * (t - i.gt))) := by
    have g := Timeline.drift_lim f.job.year
    unfold Lim at *
    ugrow [g,l]
  have m : Cost 0 (RedRead.mixed i.stack t) := .of_real (by
    simpa only [Real.rpow_zero] using (f.red.mixed t).1.mono level_le_sub)
  have j : Cost (q*S - 12) (i.ink p) := .of_real
    (Pitch.amplitude f.stack f.wave.pos f.wave.same (by
      change Ev (0 ≤ q ∧ q ≤ 1)
      upar [f.bounds])).1
  have c : Cost 0 (i.turnBack t) := m.mul_left (cash _ _ Real.continuous_exp k)
  exact ((c.mul_left j).mul f.arena.pitch.long).mono (by upar [f.bounds])

lemma signal (a : Actual i n) (t : Hy ℝ) :
    Cost (1.91*A) (i.fieldPulse n t - i.ideal t) ∧
    Ev ((i.fieldPulse n t - i.ideal t).depth ≤ giant 1276) := by
  have g := score_good f.job
  have c := g.compare (by upar) f.job a.valid i.gt t
  have u := g.var_depth f.job (ListenAPI.valid_reads a.valid)
  constructor
  · refine (c.symm.mono (by upar)).congr ?_
    filter_upwards [a.reader] with _ he
    rw [← he]; rfl
  · have d : Ev (pulseDepth ≤ giant 1276) := by upar
    filter_upwards [d, g.depth, g.nom_depth, u] with _ d e o v
    exact (WOp.depth_sub_le
      (WOp.depth_add_le (Timeline.pulse_depth i.k i.gt t o) (Timeline.pulse_depth i.k i.gt t v))
      (Timeline.pulse_depth i.k i.gt t (e i.m))).trans d

lemma receives (mic : Mic (0.3*ρ) i.mark (i.mark+x)) :
    Ev (source i.k i.l p n (i.mark+x) =
      i.launchAmp p ((i.mark+x) 0) • i.answer p (i.eye x) (i.fieldPulse n ((i.mark+x) 0))) := by
  filter_upwards [Sent.formula f.job f.page, Timeline.drift_eq f.job.year, f.cut mic] with _ s h c
  rw [i.amp_eq _ _ h]
  have z := s n (i.mark + x)
  dsimp only at z
  unfold Input.stack at c
  rw [c, one_mul] at z
  exact z

lemma source_approx (a : Actual i n) (mic : Mic (0.3*ρ) i.mark (i.mark+x)) :
    Cost (q*S + 1.90*A)
      (source i.k i.l p n (i.mark+x) - i.multiplier p • i.arrival p x) := by
  let t : Hy ℝ := (i.mark+x) 0
  have l : Lim (t-i.gt) := mic.time.lim
  obtain ⟨b, d⟩ := f.signal a t
  have g := (f.answer_bounds b d (i.eye x)).1
  refine (((f.amp l).smul g).mono (by upar [f.bounds])).congr ?_
  have nz := (f.red.mixed t).2.nz (.of_forall one_ne_zero)
  filter_upwards [f.receives (n := n) mic, nz] with _ h nz
  rw [h, map_sub, smul_sub, ← i.ideal_arrival p x nz]

/-- The arrival identifies with the slab kick on the entire elongated
neighborhood used for erasure. -/
lemma passes (l : Local i x) :
    Cost (7*A) (i.arrival p x - i.crossing p ((i.mark+x) 0) (i.obs x)) := by
  have h (b : Bool) : Cost (8*A) (i.sentPart p x b - i.toss p b (i.obs x)) :=
    (f.toll b l).symm
  obtain ⟨u,v⟩ := both_cash (i.whenAt x)
  have k := (u.smul_left (h false)).add (v.smul_left (h true))
  refine (((f.width .ramp).inv.cost.smul k).mono (by upar)).congr ?_
  filter_upwards with _
  rw [Input.arrival, Input.crossing, ← smul_sub, smul_sub (tick _), smul_sub (tock _),
    sub_add_sub_comm]

/-- Farther out, there is no arrival. -/
lemma remote (h : ¬Local i x) : Cost (7*A) (i.arrival p x) := by
  let s : Hy ℝ := i.whenAt x
  by_cases k : Ev (s ∈ slit); swap
  · apply Cost.of_zero
    filter_upwards [ev_not.mpr k] with _ k
    unfold s at k
    simp [Input.arrival, tick_zero k, tock_zero k]
  have hs : Cost 0 s := .of_norm_le (.const (2 : ℝ)) (k.mono fun g => by
    have u : 0 ≤ s := zero_le_one.trans g.1
    rw [Real.norm_of_nonneg u, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact g.2)
  have dt : Cost ρ (x 0) := by
    refine ((f.width .ramp).cost.mul_right hs).congr ?_
    filter_upwards [(f.width .ramp).pos] with _ pos
    simp only [s, Input.whenAt, Input.clock_add]
    field_simp
  have o : ¬Box (i.eye x) := by
    intro b
    have focus := f.arena.focus dt b
    have w : Window i (i.eye x) (i.obs x) := ⟨f.toValid, focus.tvy, b⟩
    exact h ⟨focus.size, w.vertical.mono (by upar), w.lateral.mono (by upar)⟩
  obtain ⟨u,v⟩ := both_cash s
  have g := (u.smul_left (f.far false hs o)).add (v.smul_left (f.far true hs o))
  exact ((f.width .ramp).inv.cost.smul g).mono (by upar)

/-- Cancellation against the wave of the slab. -/
lemma local_payment (a : Actual i n) (l : Local i x) :
    Cost (q*S + 1.88*A)
      (lWave n (i.blanket p) (i.mark+x) + source i.k i.l p n (i.mark+x) -
        i.multiplier p • i.target p (i.obs x)) := by
  have mic : Mic (0.3*ρ) i.mark (i.mark+x) := by
    apply Mic.of_pos (by upar) (by upar)
    simp only [add_sub_cancel_left]
    exact l.size.mono (by upar)
  refine (Cost.add ((f.repay l a).mono (by upar [f.bounds]))
    (Cost.add ((f.source_approx a mic).mono (by upar [f.bounds]))
      ((f.multiplier.smul (f.passes l)).mono (by upar [f.bounds])))).congr ?_
  filter_upwards with _
  rw [smul_sub, smul_sub]
  abel

lemma off_payment (a : Actual i n)
    (mic : Mic (0.3*ρ) i.mark (i.mark+x))
    (off : ¬Core i.k i.l (0.875*δ) 0.071 (1.075*δ) (i.mark+x))
    (away : ¬Collar i.k i.l (i.mark+x)) :
    Cost (q*S + 1.88*A)
      (lWave n (i.blanket p) (i.mark+x) + source i.k i.l p n (i.mark+x)) := by
  by_cases l : Local i x
  · refine (f.local_payment a l).congr ?_
    filter_upwards [f.off_core l away off] with _ g
    rw [g, smul_zero, sub_zero]
  · apply Cost.add
    · exact .of_zero (f.dead_wave (fun g => l (g.better f.toValid away)))
    · apply ((f.multiplier.smul (f.remote l)).mono (by upar [f.bounds])).of_diff
      exact (f.source_approx a mic).mono (by upar [f.bounds])

end Folio
end

/-- Rewrite the launch as a quartic bill and a localized wave. -/
theorem casting : Realise where
  mark _ := .of_forall rfl
  page := by
    intro _ k l n p q j valid pages pitch
    have : Fact Scale.Ok := ⟨j.year.ok⟩
    obtain ⟨a,f⟩ := play j valid pages pitch
    let i : Hy Input := player k l n
    have split (X : Hy (V 4)) :
        ∃ x : Hy (V 4), @X = (fun [_] => i.mark+x : Hy (V 4)) :=
      ⟨X-i.mark, by funext; rw [add_sub_cancel]⟩
    constructor
    · exact f.blanket_cd
    · intro X; obtain ⟨x, rfl⟩ := split @X
      exact f.blanket_support
    · intro X; obtain ⟨x, rfl⟩ := split @X
      exact f.blanket_type
    · intro X; obtain ⟨x, rfl⟩ := split @X
      intro c
      obtain ⟨body,loc⟩ := f.core (x := x) c
      exact (f.local_payment a loc).tri (((f.price a body).symm).mono (by upar [f.bounds]))
    · intro X; obtain ⟨x, rfl⟩ := split @X
      exact f.off_payment a

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Sun.casting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
