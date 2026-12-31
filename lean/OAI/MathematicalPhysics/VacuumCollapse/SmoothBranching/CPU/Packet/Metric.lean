module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketNarrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Metric-adapted packets

Finish the narrow packet calculus of Ch7.
The bend (`bend`) is now specific to the drum: it uses
the principal part of the equation with zero displacement.
Measuring in these coordinates greatly improves resolution
of the characteristic set. The symbol is stationary at
the center in adapted coordinates and changes by the square
of the box width (at fixed coordinate momentum).
We will also use that displacements in the allowed ball
have very small effect on the symbol.

Providers for `BoxChartAPI` and `NarrowAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Param Ultra
open scoped ContDiff Topology
open EAlg WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

section
open scoped Ultra.Grow Ultra.UPar

/-- Principal coefficient in the drum. -/
def topCoeff [Clock] [Drum] : Hy (Fld → V 4 → Mat 4 4) :=
  fun n x => (lc n x).a

/-- Assemble derivative from partials. -/
def cols {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Fin 4 → E) →L[ℝ] V 4 →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.proj i)).comp
    (ContinuousLinearMap.proj i)

lemma cols_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (x : V 4) :
    cols (j1 f x).2 = fderiv ℝ f x := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [cols, sum_apply, fderiv_apply_eq_sum_pd]
  rfl

lemma lim_fderiv {f : Hy Fld} {x : Hy (V 4)} (h : Firm f x) :
    Lim ‖fderiv ℝ f x‖ := by
  simp only [← cols_eq]
  exact (Warm.of_lim h.prior.lim).limited (.const (fun v : Jet1 (Ten ℝ) => cols v.2))
    (.of_forall fun _ _ => (cols.continuous.comp continuous_snd).continuousAt)

section Top

variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]
variable [Scale] {n : Hy Fld} {x : Hy (V 4)} (hn : ValidN n) (hx : InCh x)
include hn hx

lemma top_typed : Typed b0 0 (topCoeff n) x :=
  letI := hx.ok.fact
  (hn.atZ hx).lc_typed.fst

lemma top_jet : Jet 2 0 0 (topCoeff n) x :=
  letI := hx.ok.fact
  ((hn.atZ hx).lc_jet.of_le (by upar)).fst

lemma top_eq : Ev (topCoeff n =ᶠ[𝓝 x] (Reduced.psym ∘ Z n)) := by
  filter_upwards [(hn.atZ hx).lc_germ, lin_eq] with i l e
  filter_upwards [l] with y h
  change (lc n y).a = _
  rw [h, e, Reduced.lin_a]
  rfl

lemma top_good : Ev (GoodA (topCoeff n x)) := by
  filter_upwards [top_eq hn hx, (hn.atZ hx).firm.good.ev_good] with i e g
  rw [e.eq_of_nhds]
  exact g.goodA

lemma top_warm :
    Warm (fun v => GoodA v.1) (topCoeff n x, fderiv ℝ (topCoeff n) x) := by
  have wf := (hn.atZ hx).firm
  have w := wf.good.prodMk (Warm.of_lim (lim_fderiv wf))
  let f (v : Ten ℝ × (V 4 →L[ℝ] Ten ℝ)) :=
    (Reduced.psym v.1, (fderiv ℝ Reduced.psym v.1).comp v.2)
  refine (w.image (.const f) (.of_forall ?_)).congr ?_
  · intro i v h
    have c : ContDiffAt ℝ ∞ Reduced.psym v.1 := Reduced.psym_cd contDiffAt_id h.1
    exact ⟨h.1.goodA, (c.continuousAt.comp continuousAt_fst).prodMk
      (((c.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_comp continuousAt_snd)⟩
  · filter_upwards [top_eq hn hx, wf.good.ev_good, wf.cd] with i e g c
    rw [e.eq_of_nhds, e.fderiv_eq, fderiv_comp x (Reduced.psym_diff g)
      (c.differentiableAt (by decide))]
    rfl

omit hn

lemma bend_lim : Lim ‖bend x‖ := by
  unfold bend
  exact without_expected_type (top_warm .zero hx).limited (.const (Function.uncurry Bend.ofMetric))
    (.of_forall fun _ g => (Bend.smooth_ofMetric g.1.det_ne).continuousAt)

lemma bend_jet : Jet 1 0 0 bend x := by
  have := hx.ok.fact
  have j := top_jet .zero hx
  have jp : Jet 1 0 0 (fun z => (topCoeff 0 z, fderiv ℝ (topCoeff 0) z)) x :=
    (j.of_le (.of_forall (by intro; decide))).prodMk
      ((Jet.fderiv (k := 1) j).congr_cost (.of_forall (sub_zero _)))
  unfold bend
  exact without_expected_type
    (((top_warm .zero hx).typed (.const (Function.uncurry Bend.ofMetric))
      (.of_forall fun _ g => Bend.smooth_ofMetric g.1.det_ne)).jet (.const 1)).comp
        (f := fun z => (topCoeff 0 z, fderiv ℝ (topCoeff 0) z)) jp (.const _)

lemma bend_diff {y : Hy (V 4)} {p : Hy ℝ} (m : Mic p x y) :
    ‖bend y - bend x‖ ≲[sub] hh ^ p := by
  have v := m.mean_value (b := sub) (A := 1) (f := bend) (by
    intro z hz
    have j := bend_jet (hx.mic hz)
    exact ⟨j.cd.mono (fun c => c.differentiableAt (by simp)),
      by simpa using (Jet.fderiv (k := 0) j).val⟩)
  simp only [one_mul] at v
  exact v.trans m.bound

end Top

section
variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]

lemma slow [Scale] {x : Hy (V 4)} (hx : InCh x) :
    Slow 0 x (home (bend x) x) :=
  letI := hx.ok.fact
  home_slow (bend_lim hx)

lemma slow' [Scale] {x : Hy (V 4)} (hx : InCh x) :
    Slow x 0 (home (bend x) x).symm :=
  letI := hx.ok.fact
  symm_home_slow (bend_lim hx)

theorem makeBoxChartAPI : BoxChartAPI where
  isChart := Bend.chart_ok
  zero := .of_forall (fun x => home_zero (bend x) x)
  smooth := .of_forall (fun x => home_smooth (bend x) x)
  lim_bend := bend_lim
  mic hx hz := (slow hx).mic hz
  typed hx hz := (slow hx).typed hz
  pulled_typed_iff := by
    intro _ E _ _ f p a x z hx hz _ hp _
    have := hx.ok.fact
    exact (slow hx).typed_iff (f := @f) (slow' hx) hz hp
  pulled_typed_zero := by
    intro _ E _ _ f p a x hx _ hp _
    have := hx.ok.fact
    have t := (slow hx).typed_iff (a := @a) (f := @f) (slow' hx) (.refl _) hp
    simp only [home_zero] at t
    exact t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeBoxChartAPI

end

/-! ## Symbol -/

section
variable {B : Budget}

lemma norm_bilinear {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (m : E →L[ℝ] F →L[ℝ] G) (v : Hy E) (w : Hy F) :
    ‖m v w‖ ≲[B] ‖v‖ * ‖w‖ :=
  B.of_bound (.of_at ‖m‖ (.of_forall (by
    intro
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity), ← mul_assoc]
    exact m.le_opNorm₂ _ _)))

lemma norm_bil {m : Hy (Mat 4 4)} (hm : ‖m‖ ≲[B] 1) (v w : Hy (V 4)) :
    bil m v w ≲[B] ‖v‖ * ‖w‖ := by
  have h := (norm_bilinear (B := B) mulVecB m w).trans (hm.mul .rfl)
  simp only [one_mul] at h
  have t : ‖bil m v w‖ ≲[B] ‖v‖ * ‖w‖ :=
    (norm_bilinear dotProductB v (mulVecB m w)).trans ((Budget.Bound.refl _).mul h)
  ugrow [t]
lemma diff_bil (m : Mat 4 4) (v w : V 4) :
    bil m v v - bil m w w = bil m (v - w) v + bil m w (v - w) := by
  simp only [bil, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_add_sub_cancel]

lemma norm_diff_bil {m : Hy (Mat 4 4)} (hm : ‖m‖ ≲[B] 1) (v w : Hy (V 4)) :
    bil m v v - bil m w w ≲[B] ‖v - w‖ * (‖v‖ + ‖w‖) := by
  simp only [diff_bil]
  ugrow [norm_bil hm (v - w) v, norm_bil hm w (v - w)]

end

section
variable [Scale] [Fact Scale.Ok] {p a d : Hy ℝ} {y : Hy (V 4)}
variable {m : Hy (V 4 → Mat 4 4)} {g : Hy (V 4 → V 4)}

lemma jet_sym {k : Hy ℕ} (sk : Std YY k)
    (hm : Jet k p a m y) (hg : Jet k p d g y) :
    Jet k p (a + 2*d) (fun z => bil (m z) (g z) (g z)) y :=
  (hg.bilinear dotProductB (hm.bilinear mulVecB hg sk) sk).congr_cost
    (.of_forall (by intro; ring))

lemma typed_sym (hm : Typed p a m y) (hg : Typed p d g y) :
    Typed p (a + 2*d) (fun z => bil (m z) (g z) (g z)) y :=
  fun _ sk => jet_sym sk (hm.jet sk) (hg.jet sk)

lemma grad_typed {f : Hy (V 4 → ℝ)} (hf : Typed p a f y) :
    Typed p (a - p) (grad f) y :=
  .pi fun i => hf.pd i

end

variable [Clock] [Drum]

/-- Symbol across a quadratic packet, for displacement `n`. -/
def packetSym : Hy (Fld → Bend → Beam → V 4 → ℝ) :=
  fun n γ b y => bil (topCoeff n y) (grad (boxPhase γ b) y) (grad (boxPhase γ b) y)

lemma center_sym (γ : Hy Bend) (b : Hy Beam) :
    Ev (packetSym 0 γ b b.x = beamSym b) :=
  .of_forall (by intro; rw [packetSym, grad_base]; rfl)

variable [ClockOK] [DrumOK] [CbLow]

section
variable [Scale] {x y : Hy (V 4)} {b : Hy Beam} {p r : Hy ℝ} {γ : Hy Bend}

lemma top_bound {n : Hy Fld} (hn : ValidN n) (hx : InCh x) :
    ‖topCoeff n x‖ ≲[sub] 1 := by
  simpa only [Real.rpow_zero] using (top_typed hn hx).val

lemma sym_bound (hx : InCh b.x) : beamSym b ≲[sub] b.freq ^ 2 := by
  simp only [sq]
  exact norm_bil (top_bound .zero hx) b.k b.k

lemma packet_sym (hx : InCh b.x) (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ (-r))
    (hy : Mic 0 b.x y) :
    Typed b0 (-(2*r)) (packetSym 0 γ b) y ∧ Jet 2 0 (-(2*r)) (packetSym 0 γ b) y := by
  have := hx.ok.fact
  have g := grad_typed (Bend.phase_typed_bound hg hb hy)
  have hc : Ev ((0 + 2*(-r-0)) = -(2*r)) := .of_forall (by intro; ring)
  exact
    ⟨(typed_sym (top_typed .zero (hx.mic hy)) (g.mono_p (by upar))).congr_cost hc,
     (jet_sym (.const 2) (top_jet .zero (hx.mic hy)) (g.jet (.const _))).congr_cost hc⟩

lemma packet_stationary (hx : InCh b.x) :
    Ev (fderiv ℝ (packetSym 0 (bend b.x) b) b.x = 0) := by
  unfold bend
  filter_upwards [(top_jet .zero hx).cd, top_good .zero hx] with i c g
  exact Bend.stationary (c.differentiableAt (by decide)) g.1.isSymm g.1.det_ne

lemma packet_adapted (hx : InCh b.x) (hb : ‖b.k‖ ≲[sub] hh ^ (-r))
    (hy : Mic (1/3) b.x y) :
    Typed (1/3) (2/3 - 2*r)
      (fun z => packetSym 0 (bend b.x) b z - beamSym b) y := by
  have := hx.ok.fact
  have t := stationary_gain hy (fun _ hz => packet_sym hx (bend_lim hx) hb hz.zero)
    (by upar) (packet_stationary hx)
  refine (t.congr_cost (.of_forall (by intro; ring))).congr ?_
  exact (center_sym (bend b.x) b).mono fun e => .of_forall fun _ => by rw [e]

end

/-! ## Symbol on close beams -/

section
omit [Clock] [ClockOK] [Drum] [DrumOK] [CbLow]

def normal (b : Beam) : Beam :=
  ⟨b.x, b.freq⁻¹ • b.k⟩

lemma normal_norm (b : Beam) : ‖(normal b).k‖ ≤ 1 := by
  by_cases z : b.k = 0
  · simp [normal, z]
  · simp [normal, Beam.freq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]

lemma smul_normal (b : Beam) : b.freq • (normal b).k = b.k := by
  by_cases z : b.k = 0
  · simp [normal, z]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr z) _

lemma grad_normal (γ : Bend) (b : Beam) (y : V 4) :
    grad (boxPhase γ b) y = b.freq • grad (boxPhase γ (normal b)) y := by
  rw [Bend.grad_phase, Bend.grad_phase, smul_add, ← Bend.shift_smul_k, smul_normal]
  rfl

lemma bil_scale (m : Mat 4 4) (k : V 4) (r : ℝ) :
    bil m (r • k) (r • k) = r ^ 2 * bil m k k := by
  rw [bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, sq]
  rfl

end

section
variable [Scale] {b c : Hy Beam} {y : Hy (V 4)}

omit [Clock] [ClockOK] [Drum] [DrumOK] [CbLow] in
lemma normal_bound (b : Hy Beam) :
    ‖(normal b).k‖ ≲[sub] hh ^ (-(0:ℝ)) := by
  simp only [neg_zero, Real.rpow_zero]
  exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (normal_norm _))

lemma adapted_grad_bound (hx : InCh b.x) (hy : Mic 0 b.x y) :
    ‖grad (boxPhase (bend b.x) b) y‖ ≲[sub] b.freq := by
  have := hx.ok.fact
  have v := (grad_typed (Bend.phase_typed_bound (b := normal b)
    (bend_lim hx) (normal_bound b) hy)).val
  refine .trans (.of_ev_eq (.of_forall (congrArg norm (grad_normal (bend b.x) b y)))) ?_
  simp only [neg_zero, sub_zero, Real.rpow_zero] at v
  simp only [norm_smul]
  ugrow [v]

lemma adapted_sym_bound (hx : InCh b.x) (hy : Mic (1/3) b.x y) :
    packetSym 0 (bend b.x) b y - beamSym b ≲[sub] b.freq ^ 2 * hh ^ (2/3 : ℝ) := by
  have v := (packet_adapted (b := normal b) hx (normal_bound b) hy).val
  simp only [mul_zero, sub_zero] at v
  have h : packetSym 0 (bend b.x) (normal b) y - beamSym (normal b) ≲[sub]
      hh ^ (2/3 : ℝ) := by
    change ‖packetSym 0 (bend b.x) (normal b) y - beamSym (normal b)‖ ≲[sub]
      hh ^ (2/3 : ℝ) at v
    ugrow [v]
  refine .trans (.of_ev_eq (.of_forall ?_)) ((Budget.Bound.refl _).mul h)
  intro
  rw [packetSym, grad_normal, bil_scale, mul_sub]
  congr 1
  rw [beamSym, beamSym, ← bil_scale, smul_normal]
  rfl

lemma symbol_close (h : BeamClose b c) (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹) :
    beamSym c - beamSym b ≲[sub] hh ^ (-(1/3 : ℝ)) * (b.freq + c.freq) := by
  have g := adapted_grad_bound hx h.mic.zero
  have d : beamSym c - packetSym 0 (bend b.x) b c.x ≲[sub]
      hh ^ (-(1/3 : ℝ)) * (b.freq + c.freq) := by
    refine (norm_diff_bil (top_bound .zero (h.inCh hx)) c.k
      (grad (boxPhase (bend b.x) b) c.x)).trans (h.2.mul ?_)
    unfold Beam.freq at g ⊢
    ugrow [g]
  have t := (adapted_sym_bound hx h.mic)
  unfold Beam.freq at hb d t ⊢
  refine .trans (.of_ev_eq (.of_forall (sub_add_sub_cancel _ _ _).symm))
    (d.add (t.trans ?_))
  ugrow [hb, hx.ok.pos]

end

/-! ## Movement and narrow provider -/

section
variable [Scale] {b c d : Hy Beam}

omit [Scale] [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] in
lemma third_nn : Ev ((0:ℝ) ≤ 1/3) := .of_forall (by intro; positivity)

lemma align (h : BeamClose b c) (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹) :
    Aligned (1/3) (bend b.x) b (bend c.x) c :=
  letI := hx.ok.fact
  .of_close third_nn (bend_lim hx) (bend_lim (h.inCh hx)) h.mic
    (bend_diff (h.inCh hx) h.mic.symm)
    (hb.trans (by ugrow [hx.ok.pos])) h.2

lemma close_symm (h : BeamClose b c) (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹) :
    BeamClose c b :=
  letI := hx.ok.fact
  ⟨h.mic.symm, (align h hx hb).symm.close⟩

lemma close_trans [TestAPI] [BoxChartAPI] (h : BeamClose b c) (g : BeamClose c d)
    (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹) :
    BeamClose b d := by
  have := hx.ok.fact
  have hc := h.bound hx (.const 1) (.of_forall (by intro; norm_num))
    (hb.trans (by ugrow [hx.ok.pos]))
  exact ⟨h.mic.trans g.mic, ((align h hx hb).trans
    (align g (h.inCh hx) (hc.trans (by ugrow [hx.ok.pos])))).close⟩

omit [ClockOK] [DrumOK] [CbLow]

lemma close_here {k : Hy (V 4)} :
    BeamClose b ⟨b.x, k⟩ ↔ ‖k - b.k‖ ≲[sub] hh ^ (-(1/3:ℝ)) := by
  simp [BeamClose, grad_base, Mic.refl]

lemma close_neg (h : BeamClose b c) : BeamClose b.neg c.neg := by
  refine ⟨h.mic, .trans (.of_ev_eq (.of_forall ?_)) h.2⟩
  intro
  have g : grad (boxPhase (bend b.x) b.neg) c.x = -grad (boxPhase (bend b.x) b) c.x :=
    by
      rw [show boxPhase (bend b.x) b.neg = -boxPhase (bend b.x) b from funext (boxPhase_neg _ _)]
      exact funext fun _ => pd_neg
  change ‖-c.k - grad (boxPhase (bend b.x) b.neg) c.x‖ = _
  rw [g, neg_sub_neg, norm_sub_rev]

end

theorem makeNarrowAPI [BoxChartAPI] [TestAPI] [FocusTheory] : NarrowAPI where
  narrow_iff_pair hx sa hf :=
    letI := hx.ok.fact
    without_expected_type (found_pull_iff (bend_lim hx) third_nn hf.1).trans
      (found_bent_iff (.const _) third_nn sa hf)
  conj h hx :=
    letI := hx.ok.fact
    without_expected_type Bent.conj h
  at_x_iff _ := close_here
  symm := close_symm
  trans := close_trans
  neg h _ := close_neg h
  beamSym_bound := sym_bound
  symbol := symbol_close
  moved v hx hb h :=
    letI := hx.ok.fact
    (align h hx hb).bent v
  move v hx _ hb hf h :=
    letI := hx.ok.fact
    without_expected_type
      (align h hx hb).move (bend_lim hx) (bend_lim (h.inCh hx)) third_nn hf.1 v
  of_pd := by
    intro _ 𝕜 _ _ E _ _ _ b i a w f v hx hw hb hf
    have := hx.ok.fact
    exact without_expected_type (slow hx).of_pd (𝕜 := 𝕜) (a := @a) (f := @f)
      (k := b.k) (i := @i) (slow' hx) (.const _) third_nn v hw hb hf
  plane v hx sa fr hu hf :=
    letI := hx.ok.fact
    plane (bend_lim hx) (.const _) third_nn sa fr hu hf v
  box := by
    intro _ 𝕜 _ _ E _ _ x k a u f h hx sa fr hu hf
    have := hx.ok.fact
    exact without_expected_type box (b := ⟨x, k⟩) (bend_lim hx) (.const _) third_nn sa fr hu hf h
  carrier := by
    intro _ E _ _ _ b a u c h φ f v hx sa su _ sc hh' ht
    have := hx.ok.fact
    exact carrier (k := b.k) (φ := @φ) (f := @f) (bend_lim hx) v sa su sc hh' ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeNarrowAPI

/-! ## Orthogonality -/

section
omit [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]
variable [Scale] {s a : Hy ℝ}

lemma substantial (ok : Scale.Ok) (sa : Std YY a) (h : hh ^ a ≲[sub] s) :
    1 ≲[powb] s :=
  (ok.powb_rpow sa).2.trans (h.mono sub_le_powb)

lemma cost_exists (ok : Scale.Ok) (h : 1 ≲[powb] s) :
    ∃ a : Hy ℝ, Std YY a ∧ hh ^ a ≲[sub] s := by
  by_contra! hn
  have g : s ≺[powb] 1 := ok.powb_strict_iff.mpr (fun t st => by
    have b : s ≺[sub] hh ^ t := hn t st
    ugrow [b, ok.pos])
  exact g h

end

section
variable [FocusTheory] [Scale] {b c : Hy Beam} {X Y : Hy CFld} {a : Hy ℝ}

lemma narrow_close (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹)
    (hy : NarrowTest c Y) (sa : Std YY a) (h : Narrow Y b a) :
    BeamClose b c := by
  have := hx.ok.fact
  have m : Mic (1/3) b.x c.x := bent_mic (bend_lim hx) hy h
  let d : Hy Beam := ⟨c.x, grad (boxPhase (bend b.x) b) c.x⟩
  have bd : BeamClose b d := by
    refine ⟨m, ?_⟩
    simp only [d, sub_self, norm_zero]
    exact .zero
  have hg := bend_lim (hx.mic m)
  have hf : MicCont (1/3) Y b.x :=
    fun _ _ => (Bent.smooth hy).mono fun g => g.continuous.continuousAt
  have v : Narrow Y d a := (align bd hx hb).move (bend_lim hx) hg third_nn hf h
  have fr := bent_freq (k := d.k) hg (.const _) third_nn sa hy v
  exact ⟨m, .trans (.of_ev_eq (.of_forall (norm_sub_rev _ _))) fr⟩

lemma pair_close (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹)
    (ht : NarrowTest b X) (hy : NarrowTest c Y) (h : 1 ≲[powb] ‖pair X Y‖) :
    BeamClose b c := by
  have := hx.ok.fact
  obtain ⟨a, sa, v⟩ := cost_exists hx.ok h
  exact narrow_close hx hb hy sa (pair_found (bend_lim hx) third_nn ht
    (fun _ _ => (Bent.smooth hy).mono fun g => g.continuous.continuousAt) v)

end

/-! ## Displacement in the ball -/

section
variable [Scale] {b : Hy Beam} {γ : Hy Bend} {y : Hy (V 4)} {p r : Hy ℝ} {n : Hy Fld}

omit [Scale] [ClockOK] [DrumOK] [CbLow] in
lemma packet_sym_sub :
    Ev ((fun z => packetSym n γ b z - packetSym 0 γ b z) = fun z =>
      bil (topCoeff n z - topCoeff 0 z)
        (grad (boxPhase γ b) z) (grad (boxPhase γ b) z)) := by
  refine .of_forall ?_
  intro
  funext z
  simp only [packetSym, bil, Matrix.sub_mulVec, dotProduct_sub]

lemma packet_displacement (hn : ValidN n) (hx : InCh b.x)
    (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ (-r)) (hy : Mic 0 b.x y) :
    Typed b0 (nCost - 2*r) (fun z => packetSym n γ b z - packetSym 0 γ b z) y := by
  have := hx.ok.fact
  have g := grad_typed (Bend.phase_typed_bound hg hb hy)
  have m : Typed b0 nCost (fun z => topCoeff n z - topCoeff 0 z) y :=
    ((hn.atZ (hx.mic hy)).lc_sub_typed (ValidN.zero.atZ (hx.mic hy))).fst
  exact ((typed_sym m (g.mono_p (by upar))).congr_cost (.of_forall (by intro; ring))).congr
    (packet_sym_sub.mono fun e => .of_forall (congrFun e))

lemma packet_error {s : Hy ℝ} (hn : ValidN n) (hx : InCh b.x)
    (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ (-r)) (hy : Mic p b.x y)
    (hp : Ev (b0 ≤ p)) (hs : Ev (s ≤ nCost))
    (h : Typed p (s - 2*r) (fun z => packetSym 0 γ b z - beamSym b) y) :
    Typed p (s - 2*r) (fun z => packetSym n γ b z - beamSym b) y := by
  have := hx.ok.fact
  have d := packet_displacement hn hx hg hb hy.zero
  simpa only [sub_add_sub_cancel] using
    (d.mono hp (hs.mono fun le => sub_le_sub_right le _)).add h

lemma packet_error_adapted (hn : ValidN n) (hx : InCh b.x)
    (hb : ‖b.k‖ ≲[sub] hh ^ (-r)) (hy : Mic (1/3) b.x y) :
    Typed (1/3) (2/3 - 2*r)
      (fun z => packetSym n (bend b.x) b z - beamSym b) y :=
  packet_error hn hx (bend_lim hx) hb hy (by upar) (by upar) (packet_adapted hx hb hy)

lemma packet_error_thin (hn : ValidN n) (hx : InCh b.x)
    (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ (-r)) (hy : Mic thinWidth b.x y) :
    Typed thinWidth (thinWidth/2 - 2*r) (fun z => packetSym n γ b z - beamSym b) y := by
  have := hx.ok.fact
  refine packet_error hn hx hg hb hy (by upar) (by upar) ?_
  refine (hy.typed_center_finer (fun _ hz => (packet_sym hx hg hb hz.zero).1)
    (by upar) ?_).congr ?_
  · exact .of_forall (by intro; unfold thinWidth b0 Param.b; linarith only)
  · exact (center_sym γ b).mono fun e => .of_forall fun _ => by rw [e]

end

/-! ## Ellipticity gaps -/

section
omit [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]

def axial (k : V 4) : V 4 := Pi.single 0 (k 0)

lemma axial_bil (k : V 4) (m : Mat 4 4) (h : m 0 0 = -1) :
    bil m (axial k) (axial k) = -‖axial k‖^2 := by
  simp [bil, axial, h, Pi.norm_single, sq]

lemma norm_axial_sub (k : V 4) : ‖axial k - k‖ ≤ ‖sp k‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i using Fin.cases with
  | zero => simp [axial]
  | succ i => simpa [sp, axial] using norm_le_pi_norm (sp k) i

lemma spatial_le (k : V 4) : ‖sp k‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm k i.succ

lemma axial_small [Scale] {k : Hy (V 4)} {r : Hy ℝ}
    (fr : Freq k r) (h : ¬ Freq (sp k) r) :
    ‖axial k - k‖ ≺[sub] hh ^ (-r) := by
  intro e
  apply h
  refine ⟨fr.std, ?_⟩
  have n : Ev (‖axial k - k‖ ≤ ‖sp k‖) := .of_forall (norm_axial_sub _)
  have l : Ev (‖sp k‖ ≤ ‖k‖) := .of_forall (spatial_le _)
  ugrow [n, l, e, fr.same]

end

section
open scoped Ultra.ShowStd
variable [Scale] {b : Hy Beam} {r : Hy ℝ}

lemma temporal_sym (hx : InCh b.x) (fr : Freq b.k r) (hr : Ev (0 < r))
    (h : ¬ Freq (sp b.k) r) :
    beamSym b ≐[sub] hh ^ (-(2*r)) := by
  have e := axial_small fr h
  have k := (fr.perturb e).same_norm hx.ok hr
  have u : -‖axial b.k‖^2 - beamSym b ≲[sub] ‖axial b.k - b.k‖ * (‖axial b.k‖ + ‖b.k‖) :=
    .trans (.of_ev_eq ((top_good .zero hx).mono fun g =>
      congrArg (· - beamSym b) (axial_bil b.k _ g.2).symm))
        (norm_diff_bil (top_bound .zero hx) _ _)
  ugrow [u, e, k, fr.bound, hx.ok.pos]

omit [ClockOK] [DrumOK] [CbLow] in
lemma nearCone_iff (ok : Scale.Ok) (fr : Freq b.k r) :
    NearCone b ↔ beamSym b ≲[sub] hh ^ (-(r + 1/3)) := by
  have t : hh ^ (-(1/3 : ℝ)) * (b.freq + 1) ≐[sub] hh ^ (-(r + 1/3)) := by
    unfold Beam.freq
    ugrow [fr.same, ok.pos]
  exact ⟨fun h => Budget.Bound.trans h t.1, fun h => h.trans t.2⟩

lemma near_spatial (hx : InCh b.x) (fr : Freq b.k r) (hr : Ev (1/3 < r))
    (h : NearCone b) :
    Freq (sp b.k) r := by
  by_contra hn
  have v := temporal_sym hx fr (hr.mono fun l => lt_trans (by norm_num) l) hn
  have le := v.2.trans ((nearCone_iff hx.ok fr).mp h)
  have l := (hx.ok.rpow_le_rpow (by show_std [fr.std]) (by show_std [fr.std])).mp le
  exact (ev_not.mp (hr.mono fun _ => by linarith)) l

lemma off_sym (hx : InCh b.x) (fr : Freq b.k r) (h : ¬NearCone b) :
    ∃ d : Hy ℝ, Std YY d ∧ Ev (r + 1/3 < d) ∧ beamSym b ≐[sub] hh ^ (-d) := by
  have s : Std YY (-(r+1/3)) := by show_std [fr.std]
  have v : hh ^ (-(r+1/3)) ≺[sub] beamSym b := mt (nearCone_iff hx.ok fr).mpr h
  have m : beamSym b ≐[powb] 1 := by
    have t := sym_bound hx
    unfold Beam.freq at t
    exact ⟨(t.mono sub_le_powb).trans (by ugrow [fr.moderate hx.ok]),
      substantial hx.ok s v.bound⟩
  obtain ⟨a, sa, g⟩ := hx.ok.exists_exponent m
  have j := (hx.ok.rpow_lt_rpow s sa).mp (show hh ^ (-(r+1/3)) ≺[sub] hh ^ a by ugrow [v, g])
  exact ⟨-a, sa.map (-·), j.mono (fun _ => by linarith), by simpa⟩

end

end

/-! ## Packet symbol calculus -/

open SmoothBranching.Extensions

variable [Scale] {p a d : Hy ℝ} {x : Hy (V 4)} {b : Hy Beam} {γ : Hy Bend}
variable {X Y : Hy CFld}

/-- Smooth compact field concentrated at a box. -/
structure Disk (p : Hy ℝ) (x : Hy (V 4)) (X : Hy CFld) : Prop where
  cd : Ev (ContDiff ℝ ∞ X)
  supp : MicSupp p x X

namespace Disk

lemma of_zero (c : Ev (ContDiff ℝ ∞ X))
    (h : ∀ y : Hy (V 4), ¬ Mic p x y → Ev (X y = 0)) :
    Disk p x X :=
  ⟨c, fun y hy => Classical.byContradiction fun m => ev_not.mp hy (h y m)⟩

lemma off (h : Disk p x X) {y : Hy (V 4)} (m : ¬ Mic p x y) : Ev (X y = 0) :=
  (h.supp.zero_nhds m).mono fun e => e.eq_of_nhds

lemma congr (h : Disk p x X) (e : Ev (X = Y)) : Disk p x Y := by
  refine of_zero ?_ fun y m => ?_
  · filter_upwards [h.cd, e] with _ c eq
    exact eq ▸ c
  · filter_upwards [h.off m, e] with _ v eq
    exact eq ▸ v

lemma add (h : Disk p x X) (g : Disk p x Y) : Disk p x (X + Y) :=
  of_zero ((h.cd.and g.cd).mono (fun v => v.1.add v.2)) fun _ m =>
    ((h.off m).and (g.off m)).mono fun v => by rw [Pi.add_apply, v.1, v.2, add_zero]

lemma neg (h : Disk p x X) : Disk p x (-X) :=
  of_zero (h.cd.mono fun c => c.neg) fun _ m => (h.off m).mono fun v =>
    by rw [Pi.neg_apply, v, neg_zero]

lemma sub (h : Disk p x X) (g : Disk p x Y) : Disk p x (X - Y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma smul (h : Disk p x X) {φ : Hy (V 4 → ℝ)} (f : Ev (ContDiff ℝ ∞ φ)) :
    Disk p x (fun y => φ y • X y) :=
  of_zero ((f.and h.cd).mono fun g => g.1.smul g.2)
    fun _ m => (h.off m).mono fun v => by rw [v, smul_zero]

lemma csmul (h : Disk p x X) {φ : Hy (V 4 → ℂ)} (f : Ev (ContDiff ℝ ∞ φ)) :
    Disk p x (fun y => φ y • X y) :=
  of_zero ((f.and h.cd).mono fun g => g.1.smul g.2)
    fun _ m => (h.off m).mono fun v => by rw [v, smul_zero]

protected lemma strip (h : Disk p x X) : Disk p x (strip γ b X) :=
  h.csmul (.of_forall (Micro.contDiff_cis.comp (Bend.phase_smooth _ _).neg))

protected lemma pd (h : Disk p x X) (i : Fin 4) : Disk p x (pd i X) :=
  of_zero (h.cd.mono fun c => c.pd i (by simp))
    fun _ m => (h.supp.zero_nhds m).mono fun e => by rw [pd, e.fderiv_eq]; simp

end Disk

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth coefficient with symbol bounds through the box. -/
structure Rate (p : Hy ℝ) (x : Hy (V 4)) (a : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  cd : Ev (ContDiff ℝ ∞ f)
  typed : ∀ y : Hy (V 4), Mic p x y → Typed p a f y

namespace Rate

variable [Fact Scale.Ok] {f : Hy (V 4 → E)}

lemma map (h : Rate p x a f) (m : E →L[ℝ] F) :
    Rate p x a (fun y => m (f y)) :=
  ⟨h.cd.mono fun c => m.contDiff.comp c, fun _ j => (h.typed _ j).map m⟩

lemma const {c : Hy E} (v : ‖c‖ ≲[sub] hh ^ a) : Rate p x a (fun _ => c) :=
  ⟨.of_forall contDiff_const, fun _ _ => .const v⟩

end Rate

end

/-- A packet at a given cost. At cost zero, exactly `Bent`. -/
structure RateBent (γ : Hy Bend) (p : Hy ℝ) (b : Hy Beam) (a : Hy ℝ) (X : Hy CFld) : Prop where
  disk : Disk p b.x X
  typed : ∀ y : Hy (V 4), Mic p b.x y → Typed p a (strip γ b X) y

namespace RateBent

variable [Fact Scale.Ok]

omit [Fact Scale.Ok] in
lemma of_bent (h : Bent γ p b X) : RateBent γ p b 0 X := by
  refine ⟨⟨h.smooth, h.supp⟩, fun y _ => ?_⟩
  obtain ⟨a, ha, e⟩ := h
  exact (ha.small y).congr (e.mono fun E => .of_forall fun z =>
    by beta_reduce at E; rw [strip, E, smul_smul, ← Micro.cis_add, neg_add_cancel, Micro.cis_zero, one_smul])

lemma bent (h : RateBent γ p b 0 X) : Bent γ p b X :=
  let j := h.disk.strip (γ := @γ) (b := @b)
  ⟨strip γ b X, ⟨j.cd, typed_all j.supp h.typed, j.supp⟩, .of_forall (by
    intro _ _
    beta_reduce
    rw [strip, smul_smul, ← Micro.cis_add, add_neg_cancel, Micro.cis_zero, one_smul])⟩

omit [Fact Scale.Ok] in
lemma congr (h : RateBent γ p b a X) (e : Ev (X = Y)) : RateBent γ p b a Y :=
  ⟨h.disk.congr e, fun _ m => (h.typed _ m).congr (e.mono fun E => .of_forall (by rw [E]; simp))⟩

lemma mono (h : RateBent γ p b a X) (e : Ev (d ≤ a)) : RateBent γ p b d X :=
  ⟨h.disk, fun _ m => (h.typed _ m).mono (.of_forall le_rfl) e⟩

lemma zero : RateBent γ p b a 0 :=
  ⟨.of_zero (.of_forall contDiff_const) (fun _ _ => .of_forall rfl),
    fun _ _ => Typed.zero.congr (.of_forall (.of_forall (by simp [strip])))⟩

lemma neg (h : RateBent γ p b a X) : RateBent γ p b a (-X) :=
  ⟨h.disk.neg, fun _ m => (h.typed _ m).neg.congr
    (.of_forall (.of_forall (by simp [strip])))⟩

lemma add (h : RateBent γ p b a X) (g : RateBent γ p b a Y) :
    RateBent γ p b a (X + Y) :=
  ⟨h.disk.add g.disk, fun _ m => ((h.typed _ m).add (g.typed _ m)).congr
    (.of_forall (.of_forall (by simp [strip])))⟩

lemma sum {ι : Type} {f : Hy (ι → CFld)} {s : Finset ι}
    (h : ∀ i : ι, RateBent γ p b a (f i)) :
    RateBent γ p b a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma smul (h : RateBent γ p b a X) {φ : Hy (V 4 → ℝ)} (g : Rate p b.x d φ) :
    RateBent γ p b (d + a) (fun y => φ y • X y) :=
  ⟨h.disk.smul g.cd, fun _ m => ((g.typed _ m).smul (h.typed _ m)).congr
    (.of_forall (.of_forall (by intro; unfold strip; exact smul_comm _ _ _)))⟩

lemma csmul (h : RateBent γ p b a X) {φ : Hy (V 4 → ℂ)} (g : Rate p b.x d φ) :
    RateBent γ p b (d + a) (fun y => φ y • X y) :=
  ⟨h.disk.csmul g.cd, fun _ m => ((g.typed _ m).csmul (h.typed _ m)).congr
    (.of_forall (.of_forall (by intro; unfold strip; exact smul_comm _ _ _)))⟩

end RateBent

/-- Multiplication by i times the phase gradient (coordinate `i`). -/
def vel (γ : Bend) (b : Beam) (i : Fin 4) (y : V 4) : ℂ :=
  Complex.I * pd i (boxPhase γ b) y

def velOn (γ : Bend) (b : Beam) (i : Fin 4) (X : CFld) : CFld :=
  fun y => vel γ b i y • X y

section
omit [Scale]

lemma vel_cd (γ : Bend) (b : Beam) (i : Fin 4) : ContDiff ℝ ∞ (vel γ b i) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((Bend.phase_smooth γ b).pd i (by simp)))

lemma vel_vel (γ : Bend) (b : Beam) (i j : Fin 4) (X : CFld) (y : V 4) :
    velOn γ b i (velOn γ b j X) y =
      -(grad (boxPhase γ b) y i * grad (boxPhase γ b) y j) • X y := by
  rw [velOn, velOn, smul_smul, vel, vel, ← Complex.coe_smul]
  congr 1
  rw [mul_mul_mul_comm, Complex.I_mul_I, Complex.ofReal_neg, Complex.ofReal_mul, neg_one_mul]
  rfl

lemma pd_strip (γ : Bend) (b : Beam) (i : Fin 4) {X : CFld} {y : V 4}
    (h : DifferentiableAt ℝ X y) :
    pd i (strip γ b X) y = strip γ b (pd i X - velOn γ b i X) y := by
  have f : DifferentiableAt ℝ (-boxPhase γ b) y :=
    ((Bend.phase_smooth γ b).differentiable (by simp) y).neg
  let c (z) := Micro.cis ((-boxPhase γ b) z)
  have dc : DifferentiableAt ℝ c y :=
    ((Micro.contDiff_cis (k := 1)).differentiable (by simp) _).comp y f
  have e : pd i (strip γ b X) y = c y • pd i X y + pd i c y • X y := by
    change pd i (fun z => c z • X z) y = _
    rw [pd, fderiv_fun_smul dc h]; rfl
  have v : pd i c y = -(c y * vel γ b i y) := by
    unfold c
    rw [Micro.pd_cis i f, pd_neg, Complex.ofReal_neg, mul_neg, neg_mul, mul_comm]
    rfl
  rw [e, v, neg_smul, ← smul_smul, ← sub_eq_add_neg, ← smul_sub]
  rfl

end

variable {r : Hy ℝ}

structure VelRate (γ : Hy Bend) (p : Hy ℝ) (b : Hy Beam) (r : Hy ℝ) : Prop where
  pos : Ev (0 ≤ p)
  le : Ev (p ≤ r)
  rate (i : Fin 4) : Rate p b.x (-r) (vel γ b i)

variable [Fact Scale.Ok]

lemma VelRate.of_bound (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ (-r))
    (hp : Ev (0 ≤ p)) (hr : Ev (p ≤ r)) :
    VelRate γ p b r := by
  refine ⟨hp, hr, fun i => ⟨.of_forall (vel_cd _ _ _), fun y m => ?_⟩⟩
  exact (((Bend.phase_typed_bound hg hb m.zero).pd i).map
    (Complex.I • Complex.ofRealCLM)).mono hp (.of_forall (by simp))

namespace RateBent

lemma velocity (h : RateBent γ p b a X) (v : VelRate γ p b r) (i : Fin 4) :
    RateBent γ p b (a - r) (velOn γ b i X) :=
  (h.csmul (v.rate i)).mono (.of_forall (by simp [sub_eq_add_neg, add_comm]))

omit [Fact Scale.Ok] in
lemma pd_error (h : RateBent γ p b a X) (i : Fin 4) :
    RateBent γ p b (a - p) (pd i X - velOn γ b i X) :=
  ⟨(h.disk.pd i).sub (h.disk.csmul (.of_forall (vel_cd _ _ _))),
    fun _ m => ((h.typed _ m).pd i).congr (h.disk.cd.mono fun c =>
      .of_forall fun _ => (pd_strip _ _ _ (c.differentiable (by simp) _)).symm)⟩

protected lemma pd (h : RateBent γ p b a X) (v : VelRate γ p b r) (i : Fin 4) :
    RateBent γ p b (a - r) (pd i X) := by
  simpa only [sub_add_cancel] using
    ((h.pd_error i).mono (v.le.mono (sub_le_sub_left · _))).add (h.velocity v i)

lemma second_error (h : RateBent γ p b a X) (v : VelRate γ p b r) (i j : Fin 4) :
    RateBent γ p b (a - r - p) (pd i (pd j X) - velOn γ b i (velOn γ b j X)) := by
  refine (((h.pd v j).pd_error i).add
    (((h.pd_error j).velocity v i).mono (.of_forall (by intro; rw [sub_right_comm])))).congr ?_
  exact .of_forall (by
    intro
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, velOn, smul_sub, sub_add_sub_cancel])

end RateBent

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
