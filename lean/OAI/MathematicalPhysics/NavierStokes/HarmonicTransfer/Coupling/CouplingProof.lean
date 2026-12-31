module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.Spec
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.Point
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.Coupling

open Analysis.AsymptoticField Packet Frozen
open scoped FastCol FastPack

/-!
## Speed integral

Use three widths (distance to one of three centers) to estimate the
integrated remainder. Thus the quadratic moments are approximated
by the linear stencil. Outside the core this holds trivially by support.
-/

noncomputable section

variable [Scale]

def project (x : (𝓡 × 𝓡) × 𝓡) : TrigonometricField qSlab →L[𝓒] 𝓒 :=
  (K : 𝓒) • ((TrigonometricField.evL x).comp qBand.total)

lemma project_q (x) (f : Qpkt) (i) :
    project x (f i) = ((K : 𝓒) • intQ f) i x := by
  rw [Pack.smul_apply, TrigonometricField.smul_apply, intQ_coeff]
  rfl

lemma project_bound {x} (hx : x ∈ ySlab.dom) (f g : TrigonometricField qSlab)
    (i j k : Label) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ q ∈ qBand.dom, Close (allowance q i j k a b) (f (x, q)) (g (x, q))) :
    Close (cost a b) (project x f) (project x g) := by
  rw [Close, ← ContinuousLinearMap.map_sub]
  change ‖(K : 𝓒) • qBand.total (f - g) x‖ ≤ _
  have hi : ‖qBand.total (f - g) x‖ ≤ triadError a b / ‖K‖ := by
    rw [qBand.total_apply _ hx]
    refine norm_intervalIntegral_le_of_centers (qBand.ni_interval _ hx qBand.lo_mem qBand.hi_mem)
      {center i, center j, center k} fun q hq => ?_
    obtain ⟨c, hc, hd⟩ := nearest q i j k
    have herr := h q (qBand.uIcc_dom hq)
    refine ⟨c, hc, ?_⟩
    rw [TrigonometricField.sub_apply]
    unfold Close at herr
    trop [herr, hd, ha, hb]
  unfold cost
  trop [hi, ha, hb]

lemma vanishes {f : Ypk} (hf : Macro .wide f) {i} (hi : Wave i)
    {t z y} (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom) (hz : ¬CentralZ z) :
    f i ((t, z), y) = 0 := by
  refine hf.core.short hi.isK ⟨⟨ht, trivial⟩, hy⟩ ?_
  exact lt_of_lt_of_le (by trop) (le_of_not_ge hz)

variable [Data]

namespace Source

variable (x : Source)

/-- Linear moment including free grating. -/
def mom (s) := moment s (x.lv s) + (K : 𝓒) • liftY (x.gr s)

lemma mom_eq [KPop] [GratingSpectrum] [GrateGood] [Formula] (s) :
    x.mom s = (K : 𝓒) • intQ (x.n s) := by
  rw [mom, n, Formula.moment_eq, waves, map_add, smul_add, (x.compile s).frost_moment]

lemma mom_spin [Frozen.Model] : x.mom .spin = outer x.p := by
  rw [mom, lv, gr, map_zero, smul_zero, add_zero, Model.outer_eq]

lemma macro_mom [Moves] (s) : Macro .wide (x.mom s) :=
  ((x.sharp_lv s).moment s).macro.add ((x.sharp_gr s).liftY.macro.csmul _)

end Source

lemma Budget.mom [Sizes] {r t a} (h : Budget r t a) (s) :
    YAt (r.mom s) t r.l (Real.exp (10 * Ex.b) * a) := by
  refine (Sizes.moment_at s h.ht (r.lv_at h.ht h.pres s)).add (fun z y hy => ?_)
  rw [Pack.smul_apply, TrigonometricField.smul_apply]
  trop [(h.gr s).lift h.ht z y hy, h.nonneg]

/-- Quadratic moment, unscreened. -/
def Source.raw (x : Source) (s) :=
  kp (cross s (x.lv s, x.gr s) (x.lv s))

lemma Source.raw_eq (x : Source) (s) {i} (hi : Wave i) :
    x.raw s i = cross s (x.lv s, x.gr s) (x.lv s) i := by
  rw [raw, kp_apply, ite_eq_left hi.isK]

namespace Play

variable (d : Play) (s : Bank) {z y : 𝓡}

/-- Stencil applied to the linear moments. -/
def stencil (z y : 𝓡) : 𝓒 :=
  d.spread z (fun r => r.mom s r.l ((d.t, z), y))

variable [Moves]

lemma far (hy : y ∈ yBand.dom) (hz : ¬CentralZ z) :
    Close (cost d.S d.M)
      (d.src.raw s d.I ((d.t, z), y)) (d.stencil s z y) := by
  have p := (d.src.sharp_lv s).macro
  have b := d.src.sharp_gr s
  have hf := Moves.cross_macro s p b.macro b.proj p
  rw [d.src.raw_eq s d.waveI, vanishes hf d.waveI d.ht hy hz]
  have hv (r : Request) : r.mom s r.l ((d.t, z), y) = 0 :=
    vanishes (r.macro_mom s) r.wave d.ht hy hz
  simp only [Close, stencil, spread, blend, hv, smul_zero, add_zero, Finset.sum_const_zero,
    sub_self, norm_zero]
  exact d.cost0

variable [Sizes] [KPop] [KPopBounds]
  [GratingSpectrum] [GrateGood] [Formula]

lemma piece_moment (hy : y ∈ yBand.dom) (hz : CentralZ z) (e) :
    Close (cost d.S d.M)
      (project ((d.t, z), y) (d.piece s e d.I))
      (d.blend e z (fun r => r.mom s r.l ((d.t, z), y))) := by
  simp only [Source.mom_eq, ← project_q]
  rw [← d.map_blend e z _ (fun r => r.n s r.l)]
  have hx : ((d.t, z), y) ∈ ySlab.dom := ⟨⟨d.ht, trivial⟩, hy⟩
  refine project_bound hx _ _ d.I (d.J e) (d.L e) d.S0 d.M0 fun q hq => ?_
  change Close _ _ (TrigonometricField.evL (((d.t, z), y), q) (d.blend e z (fun r => r.n s r.l)))
  rw [d.map_blend]
  exact d.piece_close e ⟨y, q, hy, hq⟩ s hz

theorem raw_close (hy : y ∈ yBand.dom) :
    Close (cost d.S d.M)
      (d.src.raw s d.I ((d.t, z), y)) (d.stencil s z y) := by
  by_cases hz : CentralZ z
  · rw [d.src.raw_eq s d.waveI, Formula.cross_eq, ← project_q, ← Source.second,
      d.split_second, map_sum]
    exact Close.sum d.cost0 fun e _ => d.piece_moment s hy hz e
  · exact d.far s hy hz

end Play

/-!
## Screen and integrate the moment formula

The outer quadratic contribution is also screened; this changes
it by a negligible amount. We thus obtain the outer coupling formula,
and the two-bank formula with the stencil applied to total linear moments.
-/

def Source.total (x : Source) : Skt :=
  intY .core (x.mom .core) + intY .spin (x.mom .spin)

namespace Play

variable (d : Play)

lemma spread_eval (z y : 𝓡) (f : Request → TrigonometricField ySlab) :
    d.spread z f ((d.t, z), y) = d.spread z (fun r => f r ((d.t, z), y)) :=
  d.map_spread z (TrigonometricField.evL _) f

lemma int_close (z : 𝓡) (s : Bank) (b : Block) (f : Ypk)
    (h : ∀ y, y ∈ yBand.dom → Close (cost d.S d.M) (f d.I ((d.t, z), y)) (d.stencil s z y)) :
    Close (cost d.S d.M) (intY b f d.I (d.t, z))
      (d.spread z (fun r => intY b (r.mom s) r.l (d.t, z))) := by
  simp only [intY_coeff]
  have he := d.map_spread z ((TrigonometricField.evL (d.t, z)).comp (yBand.integ 0 b.len))
    (fun r => r.mom s r.l)
  simp only [ContinuousLinearMap.comp_apply, TrigonometricField.evL_apply] at he
  rw [← he, Close, ← TrigonometricField.sub_apply, ← ContinuousLinearMap.map_sub]
  have hx : (d.t, z) ∈ slab.dom := ⟨d.ht, trivial⟩
  refine yBand.point_integ _ hx (fun y hy => ?_) _ _
  rw [TrigonometricField.sub_apply, d.spread_eval]
  exact h y hy

lemma stencil_spin [Frozen.Model] (z y : 𝓡) :
    d.stencil .spin z y = outerApprox d.p d.i d.n d.σ d.t z y := by
  unfold stencil spread outerApprox
  dsimp only
  rw [d.sum_edges]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [blend_eq, Source.mom_spin]
  rfl

variable [Sizes] [Moves] [KPop] [KPopBounds]
  [GratingSpectrum] [GrateGood] [Formula]

lemma raw_bound (s) : YAt (d.src.raw s) d.t d.I
    (Real.exp (10 * Ex.b) * (‖K‖ / ‖D‖) ^ 2 * d.S * d.M) := by
  intro z y hy
  refine um_pass (le_trans (d.raw_close s hy) ?_) ?_
  · unfold cost
    trop
  · exact d.spread_bound z _ (Real.exp_pos _).le
      (fun _ _ h => h.mom s z y hy)

variable [Frozen.Model]

lemma spin_close (z y : 𝓡) (hy : y ∈ yBand.dom) :
    Close (cost d.S d.M) (outBil d.p d.p d.I ((d.t, z), y)) (d.stencil .spin z y) := by
  have he : outBil d.p d.p = screen (d.src.raw .spin) := by
    rw [Model.outBil_eq, Source.raw, Source.lv, Source.gr, src]
  rw [he]
  refine um_trans ?_ (d.raw_close .spin hy)
  have h := Sizes.screen_sub d.ht (d.raw_bound .spin) z y hy
  rw [Pack.sub_apply, TrigonometricField.sub_apply] at h
  exact h.trans (by unfold cost; trop)

theorem outer_close (z y : 𝓡) (hy : y ∈ yBand.dom) :
    Close (cost d.S d.M) (outBil d.p d.p d.I ((d.t, z), y))
      (outerApprox d.p d.i d.n d.σ d.t z y) := by
  rw [← d.stencil_spin]
  exact d.spin_close z y hy

theorem total_close (z : 𝓡) :
    Close (cost d.S d.M) (quad d.p d.b d.I (d.t, z))
      (d.spread z (fun r => r.total r.l (d.t, z))) := by
  have he : quad d.p d.b =
      intY .core (d.src.raw .core) + intY .spin (outBil d.p d.p) := by
    rw [quad, Model.bil_eq, Source.raw, Source.lv, Source.gr, src]
  simp only [he, Source.total, Pack.add_apply, TrigonometricField.add_apply]
  rw [← d.spread_add]
  exact Close.add
    (d.int_close z .core .core _ (fun _ hy => d.raw_close .core hy))
    (d.int_close z .spin .spin _ (d.spin_close z))

end Play

/-!
## The coupling formula for pressure mismatch

Here we use the linear mismatch hypothesis on the neighbor and controller.
After the three-center calculation, two of the three coefficients from
eliminating linear moments cancel; the third gives the coupling.
-/

omit [Data] in
lemma Triad.coupling {i j k c} (h : Triad i j k c)
    {x y d m n r : 𝓒} {S M : ℝ}
    (hx : ‖x‖ ≤ S) (hy : ‖y‖ ≤ M)
    (hm : Close (S * M / ‖D‖) m (d - vacuum i • (x * y)))
    (hn : Close (S / ‖D‖) n (-(vacuum j • x)))
    (hr : Close (M / ‖D‖) r (-(vacuum k • y))) :
    Close (cost S M)
      (γ i j k • m + γ j i k • (n * y) + γ k i j • (r * x))
      (γ i j k • d + c • (x * y)) := by
  have he :
      γ i j k • (d - vacuum i • (x * y)) +
      γ j i k • (-(vacuum j • x) * y) +
      γ k i j • (-(vacuum k • y) * x) =
      γ i j k • d + c • (x * y) := by
    rw [smul_sub, smul_smul, h.coeff.1, neg_smul, sub_neg_eq_add]
    simp only [neg_mul, smul_mul_assoc, smul_neg, smul_smul]
    rw [mul_comm y, add_assoc, ← neg_add, ← add_smul, h.cancel, zero_smul, neg_zero, add_zero]
  rw [← he]
  refine Close.add (Close.add ?_ ?_) ?_
  all_goals rw [Close, cost, ← smul_sub]
  · trop [hx, hy, hm]
  · rw [← sub_mul]; trop [hx, hy, hn]
  · rw [← sub_mul]; trop [hx, hy, hr]

variable [Frozen.Model]

lemma Source.total_eq (x : Source) : x.total = disp x.p + (K : 𝓒) • x.b - impOp x.p := by
  simp only [total, mom_spin, Model.disp_eq]
  simp only [mom, lv, gr, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    intY_lift_one .core rfl]
  rw [add_assoc, add_comm ((K : 𝓒) • x.b), ← add_assoc, add_assoc (impOp x.p),
    add_assoc (impOp x.p), add_sub_cancel_left]

lemma Budget.total {r t a} (h : Budget r t a) (z) :
    Close (a / ‖D‖) (r.total r.l (t, z))
      (disp r.p r.l (t, z) + K • r.b r.l (t, z) - vacuum r.l • r.p r.l (t, z)) := by
  rw [Close, Source.total_eq, Pack.sub_apply, TrigonometricField.sub_apply,
    Pack.add_apply, TrigonometricField.add_apply,
    Pack.smul_apply, TrigonometricField.smul_apply, algebraMap_smul,
    sub_sub_sub_cancel_left, norm_sub_rev]
  exact (impOp_approx_line r.sharp_p.macro.z r.wave.isK h.ht h.pres z).trans
    (by trop [h.nonneg])

lemma Budget.resonant {r t a} (h : Budget r t a) (hc : Charge r.p r.b t r.l a) (z) :
    Close (a / ‖D‖) (r.total r.l (t, z)) (-(vacuum r.l • r.p r.l (t, z))) := by
  refine um_trans (h.total z) ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact hc.mismatch z

namespace Play

variable (d : Play)

lemma mixed_total (e z) :
    Close (d.S * d.M / ‖D‖) ((d.mixed e).total d.I (d.t, z))
      (disp (d.mixed e).p d.I (d.t, z) -
        vacuum d.I • (d.p (d.J e) (d.t, z) * d.p (d.L e) (d.t, z))) := by
  rw [← mixed_eq]
  have h := (d.budgetMixed e).total z
  rw [show (d.mixed e).b = 0 from rfl, Pack.zero_apply, TrigonometricField.zero_apply,
    smul_zero, add_zero] at h
  exact h

lemma spread_total (z) :
    Close (cost d.S d.M)
      (d.spread z (fun r => r.total r.l (d.t, z)))
      (quadApprox d.p d.i d.n d.σ d.t z) := by
  simp only [spread, quadApprox, cue, map_sum, Pack.sum_apply,
    TrigonometricField.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [d.sum_edges]
  refine Close.sum d.cost0 (fun e _ => ?_)
  rw [strike_apply, TrigonometricField.smul_apply, TrigonometricField.mul_apply, strike, map_smul,
    Pack.smul_apply, TrigonometricField.smul_apply]
  rw [smul_eq_mul, ← mul_assoc,
    sub_eq_add_neg, add_comm, ← neg_mul, ← forward (d.adj e), ← Algebra.smul_def, blend_eq]
  exact (d.triad e).coupling ((d.chargeJ e).pres z) ((d.chargeL e).pres z)
    (d.mixed_total e z)
    ((d.budgetWing e).resonant (d.chargeJ e) z)
    ((d.budgetCtrl e).resonant (d.chargeL e) z)

variable [Sizes] [Moves] [KPop] [KPopBounds]
  [GratingSpectrum] [GrateGood] [Formula]

theorem quad_close (z) :
    Close (cost d.S d.M)
      (quad d.p d.b d.I (d.t, z))
      (quadApprox d.p d.i d.n d.σ d.t z) :=
  um_trans (d.total_close z) (d.spread_total z)

end Play

end

/-! ## Package -/

private lemma Play.conclude [Scale] [Data] [Sizes] [Moves]
    [KPop] [KPopBounds] [GratingSpectrum] [GrateGood]
    [Formula] [Frozen.Model]
    (d : Play) : Formulas d.p d.b d.t d.i d.n d.σ d.S d.M where
  quad := d.quad_close
  outer := d.outer_close
  energy {_} hz {q} hq hr {y} hy :=
    d.energy_close ⟨y, q, hy, hq⟩ hz (by
      rw [w_eq_detune d.waveI]
      exact max_eq_left (um_pass (Width.wide.detuning_gap _ (norm_of_mem_qBand hq).le) hr))

public theorem proof :
    WStep (KPopBounds GrateGood Formula
      Frozen.Model Sizes Moves) (: Theory) := by
  filter_upwards
  intros
  exact {
    formulas := fun hp hb hc => Play.conclude ⟨_, _, _, _, _, _, _, _, _, hp, hb, hc⟩
  }

end HarmonicTransfer.Coupling

end OAI.MathematicalPhysics.NavierStokes
