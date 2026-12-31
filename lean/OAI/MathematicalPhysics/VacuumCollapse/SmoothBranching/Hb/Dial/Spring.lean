module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Convergence and construction of the Abel clocks

Jets of the correction converge in scaled coordinates. We include zero scale,
where the correction vanishes. The position input can approach either side
and cross the central layer; the detuning input may go to zero with all others
fixed in this chart, but we differentiate it *relatively*. We then pass the tests for the clock slopes, and by a cutoff
reduce local inputs to this setup on a stable class as required
for `DialAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {m : ℕ} {e : E}
  {G : ι → E → ℝ → ℝ} {g : E → ℝ → ℝ}
  {φ : ℝ → ℝ} {s : End} {k : ℕ} {R η M w d x : ℝ}

/-! ## Jet bound shorthand -/

section
variable {F Z : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private structure Bound (k : ℕ) (f : E → F) (c : ℝ) : Prop where
  cd : ContDiffAt ℝ k f 0
  le : jnorm k f 0 ≤ c

variable {f g : E → F} {b c : ℝ}

private lemma Bound.mono (h : Bound k f b) (hb : b ≤ c) : Bound k f c :=
  ⟨h.cd, h.le.trans hb⟩

private lemma Bound.congr (h : Bound k f b) (hg : g =ᶠ[𝓝 0] f) : Bound k g b :=
  ⟨h.cd.congr_of_eventuallyEq hg, (jnorm_congr hg).trans_le h.le⟩

private lemma Bound.zero (hb : 0 ≤ b) (h : f =ᶠ[𝓝 0] fun _ => 0) : Bound k f b :=
  Bound.congr ⟨contDiffAt_const, by simpa [jnorm_const]⟩ h

private lemma Bound.pair {g : E → Z} (hf : Bound k f b) (hg : Bound k g b) :
    Bound k (fun x => (f x, g x)) b :=
  ⟨hf.cd.prodMk hg.cd, (jnorm_prodMk hf.cd hg.cd).trans_le (max_le hf.le hg.le)⟩

private lemma Bound.smul (a : ℝ) (h : Bound k f b) :
    Bound k (fun x => a • f x) (|a| * b) :=
  ⟨contDiffAt_const.smul h.cd, (jnorm_const_smul a h.cd).trans_le
    (mul_le_mul_of_nonneg_left h.le (abs_nonneg a))⟩

private lemma Bound.add (hf : Bound k f b) (hg : Bound k g c) :
    Bound k (fun x => f x + g x) (b+c) :=
  ⟨hf.cd.add hg.cd, (jnorm_add hf.cd hg.cd).trans (add_le_add hf.le hg.le)⟩

private lemma Bound.chain {g : F → Z} (hg : Bound k g (b / jetFactor k 1))
    (hf : Bound k f 1) (he : f 0 = 0) :
    Bound k (fun x => g (f x)) b := by
  have hc : ContDiffAt ℝ k g (f 0) := he.symm ▸ hg.cd
  refine ⟨hc.comp 0 hf.cd, (jnorm_comp_bound hc hf.cd hf.le).trans ?_⟩
  rw [he]
  exact (le_div_iff₀' (jetFactor_pos k 1)).mp hg.le

private lemma ev_bound {F : ι → E → Z} {f : E → Z} (h : TendsCAt k l F f 0)
    (hb : jnorm k f 0 < b) :
    ∀ᶠ i in l, Bound k (F i) b := by
  have hh (n : ℕ) (hn : n ≤ k) :
      ∀ᶠ i in l, ‖iteratedFDeriv ℝ n (F i) 0‖ ≤ b :=
    ((h.tendsto_jet n (Nat.cast_le.mpr hn)).norm.comp
      (tendsto_id.prodMk tendsto_const_nhds)).eventually
      (ge_mem_nhds ((iteratedFDeriv_le_jnorm hn).trans_lt hb))
  filter_upwards [
    (tendsto_id.prodMk tendsto_const_nhds).eventually (h.eventually_contDiffAt le_rfl (by simp)),
    (Set.finite_Iic k).eventually_all.mpr hh]
    with i hi hi'
  exact ⟨hi, jnorm_le_iff.mpr hi'⟩

private abbrev Osc (k : ℕ) (f : E → F) (b : ℝ) :=
  Bound k (fun z => f z - f 0) b

private lemma Osc.cont (h : Osc k f b) : ContinuousAt f 0 := by
  simpa using h.cd.continuousAt.add_const (f 0)

private lemma Osc.unit (h : Osc k f b) (hb : 0 < b) :
    Bound k (fun z => b⁻¹ • (f z - f 0)) 1 := by
  simpa only [abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne'] using h.smul b⁻¹

end

/-! ## Calibrate the jet bounds on the compact shell

In the normalized coordinates, perturb position by order η and the parameters
by order η². For kick, the remainder after the linearized position response
is little-o of η, smoothly in these perturbations; thus, after calibration,
it's small even after composition with any unit-size jet.
-/

private def perturb (p : State E) (η : ℝ) (u : Joint E) : State E :=
  ((p.1.1 + η^2 • u.1, p.1.2.1, p.1.2.2 + η^2 * u.2.1), p.2 + η * u.2.2)

private def remainder (g : E → ℝ → ℝ) (s : End) (p : State E) (η : ℝ) (u : Joint E) :=
  let H := lift g (fun φ => kick φ s)
  η⁻¹ * (H (perturb p η u) - H p) - lift g (fun φ => response φ s) p * u.2.2

private def Cal (k : ℕ) (s : End) (g : E → ℝ → ℝ) (η M : ℝ) (p : State E) :=
  Bound k (remainder g s p η) (1/1000 / jetFactor k 1) ∧
  Bound k (fun u => lift g (fun φ => charge φ s) (perturb p η u)) (M / jetFactor k 1)

private lemma Cal.mono {M' : ℝ} {p : State E} (h : Cal k s g η M p) (hM : M ≤ M') :
    Cal k s g η M' p :=
  ⟨h.1, h.2.mono (div_le_div_of_nonneg_right hM (jetFactor_pos k 1).le)⟩

private def dir (η : ℝ) (u : Joint E) : State E :=
  ((η • u.1, 0, η * u.2.1), u.2.2)

private lemma perturb_eq (p : State E) (η : ℝ) (u : Joint E) :
    perturb p η u = p + η • dir η u := by
  ext <;> simp [perturb, dir, sq, mul_assoc, mul_smul]

private lemma lin {H : State E → ℝ} {p : State E} (h : DifferentiableAt ℝ H p)
    (u : Joint E) :
    fderiv ℝ H p (dir 0 u) = deriv (fun x => H (p.1, x)) p.2 * u.2.2 := by
  rw [show dir 0 u = u.2.2 • (0, 1) by simp [dir], map_smul, smul_eq_mul,
    mul_comm, deriv, fderiv_slice2 h]
  rfl

private lemma cal_ev [CompleteSpace E] (h : Flow m l G g e) (s : End) {I : Type}
    {L : Filter I} {p : I → State E} {a : I → ℝ} {r : I → ι} (hr : Tendsto r L l)
    (hp : Tendsto p L (𝓝 ((e, w, d), x))) (ho : Off d x)
    (ha : Tendsto a L (𝓝 0)) (ha' : ∀ᶠ i in L, 0 < a i) :
    ∃ M, ∀ᶠ i in L, Cal (m+1) s (G (r i)) (a i) M (p i) := by
  let k := m+1
  let b : State E := ((e, w, d), x)
  have hb := tendsCAt_const (n := (k : ℕ∞ω)) (x := (0 : Joint E)) hp
  have h0 := tendsCAt_const (n := (k : ℕ∞ω)) (x := (0 : Joint E)) ha
  have hd : TendsCAt k L (fun i => dir (a i)) (dir 0) (0 : Joint E) :=
    ((h0.smul tendsCAt_fst).prodMk ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
      (h0.mul tendsCAt_snd.fst))).prodMk tendsCAt_snd.snd
  have ht : TendsCAt k L (fun i => perturb (p i) (a i)) (fun _ => b) 0 :=
    (hb.add (h0.smul hd)).congr (.of_forall fun _ => (perturb_eq ..).symm)
      (.of_forall fun _ => by simp only [zero_smul, add_zero, b])
  have hH := (h.kick s w d x).reindex hr
  have hΔ : TendsCAt k L (fun i => remainder (G (r i)) s (p i) (a i))
      (fun _ => 0) 0 := by
    have hd' : TendsCAt k L (fun i u => (a i)⁻¹ • (perturb (p i) (a i) u - p i))
        (dir 0) 0 := by
      refine hd.congr ?_ .rfl
      filter_upwards [tendsto_fst.eventually ha'] with _ hi
      rw [perturb_eq, add_sub_cancel_left, inv_smul_smul₀ hi.ne']
    have ha := hb.smul_sub_post ht (c := fun i => (a i)⁻¹) hd' hH
      (by rw [← Nat.cast_succ]) (by simp)
    refine (ha.sub ((hb.andThen ((h.response s w d x).reindex hr)).mul
      tendsCAt_snd.snd)).congr (.of_forall fun _ => rfl) (.of_forall fun u => ?_)
    exact sub_eq_zero.mpr (lin (hH.contDiffAt.differentiableAt (by simp)) u)
  have hc := ht.andThen (((h.charge s w ho).reindex hr).of_le (Nat.cast_le.mpr
    (Nat.le_succ _)))
  have hJ := jetFactor_pos k 1
  refine ⟨(jnorm k (fun _ : Joint E => lift g (fun φ => charge φ s) b) 0 + 1) * jetFactor k 1,
    (ev_bound hΔ ?_).and (ev_bound hc ?_)⟩
  · rw [jnorm_const, norm_zero]
    exact div_pos (by norm_num) hJ
  · rw [mul_div_cancel_right₀ _ hJ.ne']
    exact lt_add_one _

private def Calibrated (k : ℕ) (s : End) (g : E → ℝ → ℝ) (R η M : ℝ) (e : E) :=
  ∀ w ∈ Icc 0 R, ∀ d x, (d, x) ∈ shell → Cal k s g η M ((e, w, d), x)

private lemma calibrate [CompleteSpace E] (h : Flow m l G g e) (s : End) (R : ℝ) :
    ∃ η, 0 < η ∧ ∃ M, 0 ≤ M ∧
    ∀ᶠ z in l ×ˢ 𝓝 e, Calibrated (m+1) s (G z.1) R η M z.2 := by
  let L := 𝓝[>] (0:ℝ) ×ˢ (l ×ˢ 𝓝 e)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := R) |>.prod compact_shell).exists_uniform_bound
    (l := L) (p := fun M z =>
      Cal (m+1) s (G z.1.2.1) z.1.1 M ((z.1.2.2, z.2.1, z.2.2.1), z.2.2.2))
    (fun _ _ hle _ hc => hc.mono hle) (by
      rintro ⟨w, d, x⟩ ⟨-, hs⟩
      have hp := tendsto_snd (f := L) (g := 𝓝 (w, d, x))
      have hz := tendsto_snd.comp (tendsto_fst (f := L) (g := 𝓝 (w, d, x)))
      have ha := tendsto_fst.comp (tendsto_fst (f := L) (g := 𝓝 (w, d, x)))
      exact cal_ev h s (tendsto_fst.comp hz)
        (((tendsto_snd.comp hz).prodMk_nhds (hp.fst_nhds.prodMk_nhds
          hp.snd_nhds.fst_nhds)).prodMk_nhds hp.snd_nhds.snd_nhds)
        (shell_off hs) (ha.mono_right nhdsWithin_le_nhds)
        (ha.eventually self_mem_nhdsWithin))
  obtain ⟨η, hη, h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    hM.all_of_nhdsSet.curry).exists
  refine ⟨η, hη, max M 0, le_max_right .., ?_⟩
  filter_upwards [h] with _ hz w hw d x hs
  exact (hz (w, d, x) ⟨hw, hs⟩).mono (le_max_left ..)

/-! ## Follow an orbit -/

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Y : Z → E} {D a : Z → ℝ}

/-- Inputs and calibration that don't change along the orbit. -/
private structure Setup (k : ℕ) (s : End) (g : E → ℝ → ℝ)
    (R η M : ℝ) (Y : Z → E) (D : Z → ℝ) : Prop where
  pos : 0 < η
  mpos : 0 ≤ M
  base : Tune R (g (Y 0))
  shape : ∀ᶠ z in 𝓝 0, Shape (g (Y z))
  nonneg : ∀ᶠ z in 𝓝 0, 0 ≤ D z
  oy : Osc k Y (η^2)
  od : Osc k D (η^2 * D 0)
  cal : Calibrated k s g R η M (Y 0)

private lemma Setup.advance (h : Setup k s g R η M Y D)
    (hw : weight (D 0) (a 0) = w) (hw' : w ∈ Ioc 0 R)
    (hl : Live (D 0) (a 0)) (ha : Osc k a (η*w)) :
    Osc k (fun z => step (g (Y z)) s (D z) (a z))
        (η * weight (D 0) (step (g (Y 0)) s (D 0) (a 0))) ∧
    Bound k (fun z => toll (g (Y z)) s (D z) (a z)) (w^2 * M) := by
  have hd := h.nonneg.self_of_nhds
  have hp := hw'.1
  have hη := h.pos
  have hi : w ∈ Icc 0 R := ⟨hp.le, hw'.2⟩
  let d := D 0 / w
  let x := a 0 / w
  let p : State E := ((Y 0, w, d), x)
  have hs : (d, x) ∈ shell := shell_scale hp hw hd
  have hc := h.cal w hi d x hs
  have hod : Osc k D (η^2*w) :=
    h.od.mono (mul_le_mul_of_nonneg_left ((detune_le_weight hd).trans_eq hw) (sq_nonneg _))
  let u (z : Z) : Joint E :=
    ((η^2)⁻¹ • (Y z - Y 0), (η^2*w)⁻¹ * (D z - D 0), (η*w)⁻¹ * (a z - a 0))
  have hu : Bound k u 1 :=
    (h.oy.unit (by positivity)).pair ((hod.unit (by positivity)).pair (ha.unit (by positivity)))
  have hu0 : u 0 = 0 := by simp [u]
  have hpert (z : Z) : perturb p η (u z) = ((Y z, w, D z / w), a z / w) := by
    ext
    · simp [perturb, p, u, smul_inv_smul₀ (show η^2 ≠ 0 by positivity)]
    · rfl
    all_goals dsimp [perturb, p, u, d, x]; field_simp; ring
  constructor
  · let r := response (g (Y 0)) s w d x
    have hr := h.base.room s hi hs (hl.div hp)
    have hdw (z) := mul_div_cancel₀ (D z) hp.ne'
    have haw (z) := mul_div_cancel₀ (a z) hp.ne'
    have hr' : w * |1 + w * r| + w^2*(1/1000) ≤ weight (D 0)
        (step (g (Y 0)) s (D 0) (a 0)) := by
      simpa only [d, x, hdw, haw] using hr
    refine (((ha.smul (1+w*r)).add
      ((hc.1.chain hu hu0).smul (η*w^2))).mono ?_).congr ?_
    · rw [abs_of_pos (by positivity : 0 < η*w^2)]
      exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hr' hη.le)
    · have hh (z) (hz : Shape (g (Y z))) :
          step (g (Y z)) s (D z) (a z) =
          a z + w^2 * kick (g (Y z)) s w (D z/w) (a z/w) := by
        simpa only [hdw, haw] using hz.step_scale s w (D z/w) (a z/w)
      filter_upwards [h.shape] with z hz
      dsimp only [remainder, smul_eq_mul]
      rw [hh z hz, hh 0 h.base.toShape, hpert]
      dsimp only [lift, u, r, d, x]
      field_simp; ring
  · have hO := (shell_off hs).eventually
      (h.od.cont.tendsto.div_const w) (ha.cont.tendsto.div_const w)
    refine (((hc.2.chain hu hu0).smul (w^2)).mono
      (by rw [abs_of_pos (by positivity : 0 < w^2)])).congr ?_
    filter_upwards [h.shape, hO] with z hz ho
    dsimp only [smul_eq_mul]
    rw [hpert]
    simpa only [mul_div_cancel₀ _ hp.ne'] using hz.toll_scale (s := s) hp.le ho

private lemma Setup.ticks (h : Setup k s g R η M Y D)
    (hs : Start R (D 0) (a 0)) (ha : Osc k a (η*weight (D 0) (a 0))) (j : ℕ) :
    Bound k (fun z => tick (g (Y z)) s (D z) (a z) j) ((20/(j+1))^2 * M) := by
  let p (i : ℕ) (z : Z) := position (g (Y z)) s (D z) (a z) i
  let w (i : ℕ) := weight (D 0) (p i 0)
  let Good (i : ℕ) :=
    Live (D 0) (p i 0) ∧ Osc k (p i) (η*w i) ∨ ∀ᶠ z in 𝓝 0, ¬ Live (D z) (p i z)
  have mk (i) (ho : Osc k (p i) (η*w i)) : Good i := by
    by_cases hl : Live (D 0) (p i 0)
    · exact .inl ⟨hl, ho⟩
    · refine .inr ?_
      filter_upwards [((tendsto_const_nhds.mul ho.cont.tendsto).eventually_lt
        h.od.cont.tendsto.neg (lt_of_not_ge hl))] with _ hz using not_le.mpr hz
  have hw (i) (hl : Live (D 0) (p i 0)) : w i ∈ Ioc 0 R :=
    ⟨h.base.weight_pos hs s i, h.base.weight_le hs hl⟩
  have hj : Good j := by
    induction j with
    | zero => exact mk _ ha
    | succ i ih =>
      rcases ih with ⟨hl, ho⟩|hno
      · apply mk
        simp only [w, p, position_succ]
        exact (h.advance rfl (hw i hl) hl ho).1
      · right
        filter_upwards [hno, h.shape] with _ hn hs using fun hl => hn (hs.live_prev hl)
  have hM := h.mpos
  rcases hj with ⟨hl, ho⟩|hno
  · refine (h.advance rfl (hw j hl) hl ho).2.mono ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw j hl).1.le (h.base.weight_bound hs hl) _) hM
  · refine Bound.zero (by positivity) ?_
    filter_upwards [hno, h.nonneg] with _ hn hd using toll_inactive hd hn

end

/-! ## Small changes of domain -/

private lemma unshrink {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ {f : E → ℝ} {p b}, Bound k (fun z => f (p + δ • z)) b →
      ContDiffAt ℝ k f p ∧ jnorm k f p ≤ C*b := by
  let L : E →L[ℝ] E := δ⁻¹ • ContinuousLinearMap.id _ _
  refine ⟨max 1 ‖L‖ ^ k, by positivity, ?_⟩
  intro f p b h
  constructor
  · have hd : ContDiffAt ℝ k (fun z => f (p + δ • z)) (L (p-p)) := by
      simpa only [sub_self, map_zero] using h.cd
    have hg : ContDiffAt ℝ k (fun z => L (z-p)) p := by fun_prop
    simpa [Function.comp_def, L, smul_inv_smul₀ hδ.ne'] using hd.comp p hg
  · have hd : ContDiffAt ℝ k (fun z => f (p + δ • z)) (L 0) := by
      simpa only [map_zero] using h.cd
    have := jnorm_comp_clm L hd
    rw [map_zero] at this
    have := this.trans (mul_le_mul_of_nonneg_left h.le (by positivity))
    simpa [L, smul_inv_smul₀ hδ.ne', jnorm_comp_add_left] using this

private lemma small_proj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ k f 0) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ δ : ℝ in 𝓝 0, Bound k (fun z => δ • f z) b :=
  ev_bound ((tendsCAt_const tendsto_id).smul hf.tendsCAt) (by simpa [jnorm_const])

/-! ## Uniform bounds in scaled coordinates -/

private structure Fit (R w b t x : ℝ) : Prop where
  left : 0 ≤ w
  right : 0 ≤ b
  pos : 0 < t
  off : Off (b*t) x
  small : w*(b*t) + |w*x| < R/10

variable {b t : ℝ}

private lemma Fit.weight (h : Fit R w b t x) : 0 < weight (b*t) x :=
  h.off.weight (mul_nonneg h.right h.pos.le)

private lemma Fit.neg (h : Fit R w b t x) : Fit R w b t (-x) :=
  ⟨h.left, h.right, h.pos, h.off.signed .unstable, by simpa using h.small⟩

private lemma Fit.start (h : Fit R w b t x) (hw : 0 < w) :
    Start R (w*(b*t)) (w*x) :=
  ⟨mul_nonneg h.left (mul_nonneg h.right h.pos.le), h.small, h.off.scale hw.ne'⟩

private lemma scaled_bound (h : Fit R w b t x) (hη : 0 < η) (hM : 0 ≤ M)
    (htune : ∀ᶠ y in 𝓝 e, Tune R (g y))
    (hc : Calibrated k s g R η M e) {δ : ℝ}
    (h₁ : Bound k (fun z : Joint E => δ • z.1) (η^2))
    (h₂ : Bound k (fun z : Joint E => δ * z.2.1) (η^2*t))
    (h₃ : Bound k (fun z : Joint E => δ * z.2.2) (η*weight (b*t) x))
    (j : ℕ) :
    Bound k (fun z => scaled g s w b j ((e, t, x) + δ • z)) ((20/(j+1))^2 * M) := by
  let Y (z : Joint E) := e + δ • z.1
  have ye : Y 0 = e := by simp [Y]
  have hY : Osc k Y (η^2) := h₁.congr (.of_forall fun _ => by simp [Y])
  have he := hY.cont
  rw [ContinuousAt, ye] at he
  have hshape := he.eventually htune
  rcases h.left.eq_or_lt with heq|hw
  · refine Bound.zero (by positivity) ?_
    filter_upwards [hshape] with z hz
    dsimp only [scaled]
    rw [← heq, zero_mul, zero_mul]
    exact hz.tick_origin ..
  let D (z : Joint E) := w*(b*(t + δ*z.2.1))
  let a (z : Joint E) := w*(x + δ*z.2.2)
  have d0 : D 0 = w*(b*t) := by simp [D]
  have a0 : a 0 = w*x := by simp [a]
  have hs : Setup k s g R η M Y D := by
    refine ⟨hη, hM, hshape.self_of_nhds, hshape.mono (fun _ hz => hz.toShape), ?_, hY, ?_, by rwa [ye]⟩
    · have ht : ContinuousAt (fun z : Joint E => t + δ*z.2.1) 0 := by fun_prop
      filter_upwards [ht.eventually (le_mem_nhds (by simpa using h.pos))] with _ hz
      exact mul_nonneg hw.le (mul_nonneg h.right hz)
    · refine ((h₂.smul (w*b)).mono ?_).congr (.of_forall fun _ => ?_)
      · rw [d0, abs_of_nonneg (mul_nonneg hw.le h.right)]
        exact le_of_eq (by ring)
      · dsimp only [smul_eq_mul]
        rw [d0]
        unfold D; ring
  refine hs.ticks (a := a) (by rw [d0, a0]; exact h.start hw) ?_ j
  refine ((h₃.smul w).mono ?_).congr (.of_forall fun _ => ?_)
  · rw [d0, a0, abs_of_pos hw, weight_scale hw.le]
    exact le_of_eq (by ring)
  · dsimp only [smul_eq_mul]
    rw [a0]
    unfold a; ring

private lemma Fit.eventually (h : Fit R w b t x) {W B T X : ι → ℝ}
    (hW : Tendsto W l (𝓝 w)) (hB : Tendsto B l (𝓝 b))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hp : ∀ᶠ i in l, 0 ≤ B i)
    (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    ∀ᶠ i in l, Fit R (W i) (B i) (T i) (X i) := by
  have hD := hB.mul hT
  filter_upwards [hn, hp, hT.eventually (lt_mem_nhds h.pos), h.off.eventually hD hX,
    ((hW.mul hD).add (hW.mul hX).abs).eventually (gt_mem_nhds h.small)]
    with _ h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private structure Drive (m : ℕ) (R : ℝ) (l : Filter ι) (G : ι → E → ℝ → ℝ)
    (g : E → ℝ → ℝ) (e : E) : Prop where
  run : Series (m+6) l G g e
  tune : ∀ᶠ z in l ×ˢ 𝓝 e, Tune R (G z.1 z.2)
  tune₀ : ∀ᶠ y in 𝓝 e, Tune R (g y)

private lemma Drive.flow (h : Drive m R l G g e) : Flow m l G g e :=
  ⟨h.run, h.tune.mono fun _ hz => hz.toShape, h.tune₀.mono fun _ hz => hz.toShape⟩

private structure Major (k : ℕ) (C : ℝ) (f : ℕ → E → ℝ) (y : E) : Prop where
  cd (j : ℕ) : ContDiffAt ℝ k (f j) y
  bound (j : ℕ) : jnorm k (f j) y ≤ (20/(j+1))^2 * C

private lemma Drive.major [CompleteSpace E] (h : Drive m R l G g e) (s : End)
    (hf : Fit R w b t x) {W B : ι → ℝ}
    (hW : Tendsto W l (𝓝 w)) (hB : Tendsto B l (𝓝 b))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hp : ∀ᶠ i in l, 0 ≤ B i) :
    ∃ C, ∀ᶠ z in l ×ˢ 𝓝 (e, t, x),
      Major (m+1) C (scaled (G z.1) s (W z.1) (B z.1)) z.2 := by
  obtain ⟨η, hη, M, hM, hc⟩ := calibrate h.flow s R
  let k := m+1
  obtain ⟨δ, hδ, h₁, h₂, h₃⟩ := (frequently_gt_nhds (0 : ℝ) |>.and_eventually
    ((small_proj (k := k) (contDiffAt_fst (p := (0 : Joint E))) (sq_pos_of_pos hη)).and
    ((small_proj (k := k) (contDiffAt_snd (p := (0 : Joint E)) |>.fst)
      (mul_pos (sq_pos_of_pos hη) (half_pos hf.pos))).and
    (small_proj (k := k) (contDiffAt_snd (p := (0 : Joint E)) |>.snd)
      (mul_pos hη (half_pos hf.weight)))))).exists
  obtain ⟨C, _, hC⟩ := unshrink (E := Joint E) (k := k) hδ
  refine ⟨C*M, ?_⟩
  have hz := tendsto_snd (f := l) (g := 𝓝 (e, t, x))
  have he := tendsto_fst.prodMk hz.fst_nhds
  have hT := hz.snd_nhds.fst_nhds
  have hX := hz.snd_nhds.snd_nhds
  have hb := hB.comp (tendsto_fst (g := 𝓝 (e, t, x)))
  have hw := weight_cont.continuousAt.tendsto.comp ((hb.mul hT).prodMk_nhds hX)
  filter_upwards [
    hf.eventually (hW.comp tendsto_fst) hb (tendsto_fst.eventually hn)
      (tendsto_fst.eventually hp) hT hX,
    hT.eventually (le_mem_nhds (half_lt_self hf.pos)),
    hw.eventually (le_mem_nhds (half_lt_self hf.weight)),
    he.eventually hc, he.eventually h.tune.eventually_snd]
    with z hf ht hw hc htune
  have hh (j : ℕ) := hC (scaled_bound hf hη hM htune hc h₁
    (h₂.mono (mul_le_mul_of_nonneg_left ht (sq_nonneg _)))
    (h₃.mono (mul_le_mul_of_nonneg_left hw hη.le)) j)
  exact ⟨fun j => (hh j).1, fun j => (hh j).2.trans_eq (by ring)⟩

/-! ## Sum by interpolation -/

section
variable {f : ℕ → E → ℝ} {C C' : ℝ} {y : E}

private def majorant (C : ℝ) (j : ℕ) := (20/(j+1))^2 * C

private lemma summable_majorant (C : ℝ) : Summable (majorant C) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < 2 from by decide))
  refine ((h.mul_left (20^2)).mul_right C).congr fun j => ?_
  rw [majorant, div_pow, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]

private lemma Major.mono (h : Major k C f y) (hC : C ≤ C') : Major k C' f y :=
  ⟨h.cd, fun j => (h.bound j).trans (mul_le_mul_of_nonneg_left hC (sq_nonneg _))⟩

private lemma Major.norm (h : Major k C f y) (j : ℕ) : ‖f j y‖ ≤ majorant C j :=
  (norm_le_jnorm k _ _).trans (h.bound j)

private lemma Major.summable (h : Major k C f y) : Summable (fun j => f j y) :=
  (summable_majorant _).of_norm_bounded h.norm

private lemma Major.test (h : Major (m+1) C f y) :
    Interpolate.Test m (∑' j, majorant C j) (fun n => ∑' j, majorant C (j+n))
      (fun n z => ∑ j ∈ Finset.range n, f j z) (fun z => ∑' j, f j z) y where
  cd n := by
    rw [← Nat.cast_succ]
    exact .sum (fun _ _ => h.cd _)
  bound n := by
    simp only [← Finset.sum_apply]
    exact (jnorm_sum (fun _ _ => h.cd _)).trans ((Finset.sum_le_sum
      (fun j _ => show _ ≤ majorant C j from h.bound j)).trans
      ((summable_majorant _).sum_le_tsum _ fun j _ => (norm_nonneg _).trans (h.norm j)))
  close n := by
    rw [dist_comm, dist_eq_norm_sub, ← h.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
    exact tsum_of_norm_bounded ((summable_nat_add_iff _).mpr (summable_majorant _)).hasSum
      (fun j => h.norm _)

private lemma series_limit {F : ι → ℕ → E → ℝ}
    (ht : ∀ j, TendsCAt m l (fun i => F i j) (f j) y)
    (hF : ∃ C, ∀ᶠ z in l ×ˢ 𝓝 y, Major (m+1) C (F z.1) z.2)
    (hf : ∃ C, ∀ᶠ z in 𝓝 y, Major (m+1) C f z) :
    TendsCAt m l (fun i z => ∑' j, F i j z) (fun z => ∑' j, f j z) y := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hf
  exact TendsCAt.interpolate (b := fun i n z => ∑ j ∈ Finset.range n, F i j z)
    (fun _ => TendsCAt.sum (fun j _ => ht j))
    (tendsto_sum_nat_add (majorant (max A B)))
    (hB.mono fun _ hz => (hz.mono (le_max_right ..)).test)
    (hA.mono fun _ hz => (hz.mono (le_max_left ..)).test)

end

private lemma Drive.fixed (h : Drive m R l G g e) :
    Drive m R (pure ()) (fun _ => g) g e where
  run a := (h.run a).contDiffAt.tendsCAt
  tune := tendsto_snd.eventually h.tune₀
  tune₀ := h.tune₀

private lemma Drive.major₀ [CompleteSpace E] (h : Drive m R l G g e) (s : End)
    (hf : Fit R w b t x) :
    ∃ C, ∀ᶠ z in 𝓝 (e, t, x), Major (m+1) C (scaled g s w b) z := by
  obtain ⟨C, hC⟩ := h.fixed.major s hf tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun _ => hf.left) (.of_forall fun _ => hf.right)
  exact ⟨C, eventually_pure.mp hC.curry⟩

private lemma Tune.drive (h : Tune R φ) :
    Drive 5 R (pure ()) (fun _ (_ : ℝ) => φ) (fun _ => φ) 0 where
  run := h.toShape.flow.run
  tune := .of_forall fun _ => h
  tune₀ := .of_forall fun _ => h

private lemma Tune.summable (h : Tune R φ) (s : End) {D a : ℝ} (ha : Start R D a) :
    Summable (tick φ s D a) := by
  have hf : Fit R 1 D 1 a :=
    ⟨zero_le_one, ha.nonneg, one_pos, by simpa using ha.off, by simpa using ha.small⟩
  obtain ⟨_, hh⟩ := h.drive.major₀ s hf
  simpa only [scaled, mul_one, one_mul] using hh.self_of_nhds.summable

private lemma Drive.total [CompleteSpace E] (h : Drive m R l G g e) (s : End)
    (hf : Fit R w b t x) {W B : ι → ℝ}
    (hW : Tendsto W l (𝓝 w)) (hB : Tendsto B l (𝓝 b))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hp : ∀ᶠ i in l, 0 ≤ B i) :
    TendsCAt m l
      (fun i z => Dial.total (G i z.1) s (W i * (B i*z.2.1)) (W i*z.2.2))
      (fun z => Dial.total (g z.1) s (w * (b*z.2.1)) (w*z.2.2)) (e, t, x) :=
  series_limit (h.flow.scaled s hW hB hn hf.left hf.off)
    (h.major s hf hW hB hn hp) (h.major₀ s hf)

private lemma Drive.correction [CompleteSpace E] (h : Drive m R l G g e)
    (hf : Fit R w b t x) {W B : ι → ℝ}
    (hW : Tendsto W l (𝓝 w)) (hB : Tendsto B l (𝓝 b))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hp : ∀ᶠ i in l, 0 ≤ B i) :
    TendsCAt m l
      (fun i z => Dial.correction (G i z.1) (W i * (B i*z.2.1)) (W i*z.2.2))
      (fun z => Dial.correction (g z.1) (w * (b*z.2.1)) (w*z.2.2)) (e, t, x) := by
  have hu := (h.total .unstable hf.neg hW hB hn hp).sub
    (h.flow.scaled .unstable hW hB hn hf.left hf.neg.off 0)
  have hv := ((tendsCAt_fst (p := (e, t, x))).prodMk
    (tendsCAt_snd.fst.prodMk tendsCAt_snd.snd.neg)).andThen hu
  simp only [scaled, mul_neg] at hv
  exact hv.sub (h.total .stable hf hW hB hn hp)

private lemma Drive.reading [CompleteSpace E] (h : Drive m R l G g e)
    {B : ι → ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hs : Start R (b*t) x) (ho : 0 < b*t ∨ 0 < signed s x)
    (hB : Tendsto B l (𝓝 b)) (hp : ∀ᶠ i in l, 0 ≤ B i) :
    TendsCAt m l
      (fun i z => Dial.reading (G i z.1) s (B i*z.2.1) z.2.2)
      (fun z => Dial.reading (g z.1) s (b*z.2.1) z.2.2) (e, t, x) := by
  have hf : Fit R 1 b t x := ⟨zero_le_one, hb, ht, hs.off, by simpa using hs.small⟩
  have hc := h.correction hf tendsto_const_nhds hB (.of_forall fun _ => zero_le_one) hp
  simp only [one_mul] at hc
  have hq := (tendsCAt_fst (p := (e, t, x))).andThen
    (h.flow.coef.of_le (Nat.cast_le.mpr (Nat.le_add_right m 2)))
  exact ((hq.prodMk (((tendsCAt_const hB).mul tendsCAt_snd.fst).prodMk
    tendsCAt_snd.snd)).post (primitive_cd _ ho)).add hc

/-! ## Final strict tests

The tests below describe a stable set of acceptable global inputs. They
include a bound for a Taylor remainder (for later effective evaluation).
-/

private def Box (u : ℝ) (P : ℝ → ℝ → ℝ → Prop) :=
  ∀ w ∈ Icc 0 u, ∀ d x, (d, x) ∈ shell → P w d x

private lemma box_ev {P : ι → ℝ → ℝ → ℝ → Prop} {U : ι → ℝ} {u : ℝ}
    (hU : Tendsto U l (𝓝 u)) (hp : 0 ≤ u) (hn : ∀ᶠ i in l, 0 < U i)
    (h : ∀ w ∈ Icc 0 u, ∀ d x, (d, x) ∈ shell →
      ∀ {J : Type} {L : Filter J} (r : J → ι) {W D X : J → ℝ},
        Tendsto r L l → Tendsto W L (𝓝 w) → Tendsto D L (𝓝 d) → Tendsto X L (𝓝 x) →
        (∀ᶠ j in L, 0 ≤ W j) → (∀ᶠ j in L, 0 ≤ D j) →
        ∀ᶠ j in L, P (r j) (W j) (D j) (X j)) :
    ∀ᶠ i in l, Box (U i) (P i) := by
  let S := Icc (0:ℝ) 1 ×ˢ shell
  have hs : IsCompact S := isCompact_Icc.prod compact_shell
  have hh : ∀ᶠ i in l, ∀ z ∈ S, P i (U i*z.1) z.2.1 z.2.2 := by
    apply hs.eventually_forall_within
    rintro ⟨t, d, x⟩ ⟨ht, hs⟩
    have hw : u*t ∈ Icc 0 u := ⟨mul_nonneg hp ht.1, mul_le_of_le_one_right hp ht.2⟩
    have ht' := tendsto_snd (f := l) (g := 𝓝[S] (t, d, x))
    have hm := ht'.eventually self_mem_nhdsWithin
    have hz := ht'.mono_right nhdsWithin_le_nhds
    exact h _ hw _ _ hs Prod.fst tendsto_fst ((hU.comp tendsto_fst).mul hz.fst_nhds)
      hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds
      (((tendsto_fst.eventually hn).and hm).mono fun _ hy =>
        mul_nonneg hy.1.le hy.2.1.1) (hm.mono fun _ hy => hy.2.1)
  filter_upwards [hn, hh] with i hi hh w hw d x hs
  simpa only [mul_div_cancel₀ _ hi.ne'] using hh (w/U i, d, x)
    ⟨⟨div_nonneg hw.1 hi.le, (div_le_one hi).mpr hw.2⟩, hs⟩

variable {Φ : ι → ℝ → ℝ}

/-- Parameter-independent flow. -/
private abbrev Static (l : Filter ι) (Φ : ι → ℝ → ℝ) (φ : ℝ → ℝ) :=
  Flow 5 l (fun i (_ : ℝ) => Φ i) (fun _ => φ) 0

private lemma static_of (h : TendsCOn 20 l Φ φ univ)
    (hΦ : ∀ᶠ i in l, Shape (Φ i)) (hφ : Shape φ) :
    Static l Φ φ where
  run a := (tendsCAt_snd (p := ((0 : ℝ), a))).andThen ((h _ trivial).of_le (by decide))
  shape := tendsto_fst.eventually hΦ
  shape₀ := .of_forall fun _ => hφ

private lemma static_const (l : Filter ι) (h : Shape φ) : Static l (fun _ => φ) φ :=
  static_of (fun _ _ => h.cd.contDiffAt.tendsCAt) (.of_forall fun _ => h) h

private lemma static_shape (h : Static l Φ φ) : ∀ᶠ i in l, Shape (Φ i) :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h.shape

private lemma tune_ev (h : Static l Φ φ)
    {U : ι → ℝ} (hU : Tendsto U l (𝓝 R)) (hR : 0 ≤ R)
    (hn : ∀ᶠ i in l, U i ∈ Ioc 0 (1/10))
    (ht : Tune R φ) :
    ∀ᶠ i in l, Tune (U i) (Φ i) := by
  have hh (s : End) : ∀ᶠ i in l, Box (U i) (fun w d x => testErr (Φ i) s w d x < 1/1000) := by
    apply box_ev hU hR (hn.mono fun _ hi => hi.1)
    intro w hw d x hs J L r W D X hr hW hD hX _ _
    have hz := hr.prodMk (((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
      (hW.prodMk_nhds hD)).prodMk_nhds hX)
    have hk := (h.kick s w d x).tendsto.comp hz
    have hl := (h.response s w d x).tendsto.comp hz
    have he : Tendsto (fun j => testErr (Φ (r j)) s (W j) (D j) (X j))
        L (𝓝 (testErr φ s w d x)) :=
      (hk.add ((hX.pow 2).add (hD.pow 2))).abs.max
        (hl.add (tendsto_const_nhds.mul hX)).abs
    exact he.eventually (gt_mem_nhds (ht.err s w hw d x hs))
  filter_upwards [static_shape h, hn, hh .stable, hh .unstable] with i hi hn h₁ h₂
  exact ⟨hi, hn.2, fun s => by cases s; exact h₁; exact h₂⟩

private lemma exists_tune (h : Shape φ) : ∃ R, 0 < R ∧ Tune R φ := by
  have ht : Tune 0 φ := by
    refine ⟨h, by norm_num, ?_⟩
    intro s w hw d x _
    rw [le_antisymm hw.2 hw.1, testErr, h.kick_zero, h.response_zero]
    norm_num
  have hn := Ioc_mem_nhdsGT (show (0 : ℝ) < 1/10 by norm_num)
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (tune_ev (static_const _ h) (tendsto_id.mono_right nhdsWithin_le_nhds)
      le_rfl hn ht)).exists

@[expose] public def testSlope (φ : ℝ → ℝ) (w d x : ℝ) :=
  1 + w * yaw (coef φ) d x + w * rad d x *
    deriv (fun y => correction φ (w*d) (w*y)) x

private abbrev StaticDrive (R : ℝ) (l : Filter ι) (Φ : ι → ℝ → ℝ) (φ : ℝ → ℝ) :=
  Drive 5 R l (fun i (_ : ℝ) => Φ i) (fun _ => φ) 0

private lemma Drive.reindex {J : Type} {L : Filter J} {r : J → ι}
    (h : StaticDrive R l Φ φ) (hr : Tendsto r L l) :
    StaticDrive R L (fun j => Φ (r j)) φ where
  run y := (h.run y).reindex hr
  tune := ((hr.comp tendsto_fst).prodMk tendsto_snd).eventually h.tune
  tune₀ := h.tune₀

private lemma fixed_drive (l : Filter ι) (h : Tune R φ) :
    StaticDrive R l (fun _ => φ) φ :=
  h.drive.reindex (tendsto_pure.mpr (.of_forall fun _ => rfl))

private lemma shell_fit (hR : 0 < R) (hw : w ∈ Icc 0 (R/40)) (hs : (d, x) ∈ shell) :
    Fit R w d 1 x := by
  refine ⟨hw.1, hs.1, one_pos, by simpa using shell_off hs, ?_⟩
  rw [mul_one, abs_mul, abs_of_nonneg hw.1]
  linarith only [hR, hw.2, mul_le_of_le_one_right hw.1 (shell_bounds hs).1,
    mul_le_of_le_one_right hw.1 (shell_bounds hs).2]

private lemma test_limit (h : StaticDrive R l Φ φ) (hR : 0 < R)
    (hw : w ∈ Icc 0 (R/40)) (hs : (d, x) ∈ shell)
    {W D X : ι → ℝ} (hW : Tendsto W l (𝓝 w)) (hD : Tendsto D l (𝓝 d)) (hX : Tendsto X l (𝓝 x))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hp : ∀ᶠ i in l, 0 ≤ D i) :
    Tendsto (fun i => testSlope (Φ i) (W i) (D i) (X i)) l (𝓝 (testSlope φ w d x)) ∧
    Tendsto (fun i => correction (Φ i) (W i*D i) (W i*X i)) l (𝓝 (correction φ (w*d) (w*x))) := by
  have hc := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
    ((tendsCAt_fixed (c := (1 : ℝ))).prodMk (tendsCAt_id (x := x)))).andThen
    (h.correction (shell_fit hR hw hs) hW hD hn hp)
  simp only [mul_one] at hc
  have hcX := hc.tendsto_apply hX
  refine ⟨?_, hcX⟩
  have hq := h.flow.coef.tendsto_apply tendsto_const_nhds
  have hr := (hX.pow 2).add (hD.pow 2)
  have hy := ((hq.mul (hX.pow 3)).div hr (shell_off hs).rad.ne').sub hX
  exact (tendsto_const_nhds.add (hW.mul hy)).add ((hW.mul hr).mul
    ((hc.deriv_right (m := 0) (by decide)).tendsto_apply hX))

private def SlopeOK (L : ℝ) (φ : ℝ → ℝ) :=
  Box L (fun w d x => testSlope φ w d x ∈ Ioo (1/2) 2)

variable {L K : ℝ}

private lemma slope_ev (h : StaticDrive R l Φ φ) (hR : 0 < R)
    {U : ι → ℝ} (hU : Tendsto U l (𝓝 L)) (hL : L ∈ Icc 0 (R/40)) (hn : ∀ᶠ i in l, 0 < U i)
    (ht : SlopeOK L φ) : ∀ᶠ i in l, SlopeOK (U i) (Φ i) := by
  apply box_ev hU hL.1 hn
  intro w hw d x hs J l r W D X hr hW hD hX hn hp
  exact (test_limit (h.reindex hr) hR ⟨hw.1, hw.2.trans hL.2⟩ hs hW hD hX hn hp).1.eventually
    (isOpen_Ioo.mem_nhds (ht w hw d x hs))

public structure Ready (R L K : ℝ) (φ : ℝ → ℝ) : Prop extends Tune R φ where
  radius : 0 < R
  width : L ∈ Ioc 0 (R/40)
  slope_ok : ∀ w ∈ Icc 0 L, ∀ d x, (d, x) ∈ shell → testSlope φ w d x ∈ Ioo (1/2) 2
  small_remnant : ∀ y ∈ Icc (-1) 1, |remnant φ y| < K

private lemma rem_flow (h : Static l Φ φ) (y : ℝ) :
    TendsCAt (↑(5+2 : ℕ)) l (fun i => remnant (Φ i)) (remnant φ) y :=
  ((tendsCAt_fixed (c := (0 : ℝ))).prodMk (tendsCAt_id (x := y))).andThen (h.remnant y)

private lemma Shape.exists_ready (h : Shape φ) : ∃ R L K, Ready R L K φ := by
  obtain ⟨R, hR, hT⟩ := exists_tune h
  have ht : SlopeOK 0 φ := by
    intro w hw d x _
    rw [le_antisymm hw.2 hw.1, testSlope]
    norm_num
  have hn : ∀ᶠ i in 𝓝[>] 0, i ∈ Ioc 0 (R/40) := Ioc_mem_nhdsGT (by positivity)
  obtain ⟨L, hL, hS⟩ := (hn.and (slope_ev (fixed_drive _ hT) hR
    (tendsto_id.mono_right nhdsWithin_le_nhds) ⟨le_rfl, by positivity⟩
    (hn.mono fun _ hi => hi.1) ht)).exists
  have hc : Continuous (fun y => |remnant φ y|) :=
    continuous_iff_continuousAt.mpr fun y =>
      (rem_flow h.flow y).contDiffAt.continuousAt.abs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -1) (b := 1) |>.image hc).bddAbove
  exact ⟨R, L, K+1, hT, hR, hL, hS, fun _ hy => (hK (mem_image_of_mem _ hy)).trans_lt (lt_add_one _)⟩

private lemma Ready.eventually (hr : Ready R L K φ)
    (h : TendsCOn 20 l Φ φ univ) (hΦ : ∀ᶠ i in l, Shape (Φ i)) :
    ∀ᶠ i in l, Ready R L K (Φ i) := by
  have hs := static_of h hΦ hr.toShape
  have ht := tune_ev hs tendsto_const_nhds hr.radius.le
    (.of_forall fun _ => ⟨hr.radius, hr.small⟩) hr.toTune
  have hd : StaticDrive R l Φ φ :=
    ⟨hs.run, tendsto_fst.eventually ht, .of_forall fun _ => hr.toTune⟩
  have hslope := slope_ev hd hr.radius tendsto_const_nhds ⟨hr.width.1.le, hr.width.2⟩
    (.of_forall fun _ => hr.width.1) hr.slope_ok
  have hrem : ∀ᶠ i in l, ∀ y ∈ Icc (-1) 1, |remnant (Φ i) y| < K :=
    isCompact_Icc.eventually_all fun y hy =>
      (rem_flow hs y).tendsto.abs.eventually (gt_mem_nhds (hr.small_remnant y hy))
  filter_upwards [ht, hslope, hrem] with _ ht hs hr'
  exact ⟨ht, hr.radius, hr.width, hs, hr'⟩

variable {D a : ℝ}

private lemma Tune.cd_correction (h : Tune R φ) (ha : Start R D a) :
    ContDiffAt ℝ 5 (correction φ D) a := by
  have hf : Fit R 1 D 1 a :=
    ⟨zero_le_one, ha.nonneg, one_pos, by simpa using ha.off, by simpa using ha.small⟩
  have hc := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
    ((tendsCAt_fixed (c := (1 : ℝ))).prodMk (tendsCAt_id (x := a)))).andThen
    (h.drive.correction hf tendsto_const_nhds tendsto_const_nhds
      (.of_forall fun _ => zero_le_one) (.of_forall fun _ => ha.nonneg))
  simp only [mul_one, one_mul] at hc
  exact hc.contDiffAt

private lemma Tune.cd_reading (h : Tune R φ) (ha : Start R D a)
    (ho : D ≠ 0 ∨ 0 < signed s a) : ContDiffAt ℝ 5 (reading φ s D) a := by
  have hp := primitive_cd (q := coef φ) 5
    (ho.imp_left (fun h => ha.nonneg.lt_of_ne h.symm))
  exact (hp.comp a (f := fun x => (coef φ, D, x))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).add (h.cd_correction ha)

private lemma Tune.slope_eq (h : Tune R φ) (s : End)
    (ha : Start R (w*d) (w*x)) (hw : 0 < w) :
    rad (w*d) (w*x) * deriv (reading φ s (w*d)) (w*x) = testSlope φ w d x := by
  have hc := ((h.cd_correction ha).differentiableAt (by decide)).hasDerivAt
  have hcx : deriv (fun y => correction φ (w*d) (w*y)) x =
      deriv (correction φ (w*d)) (w*x) * (w*1) :=
    (hc.comp x ((hasDerivAt_id' x).const_mul w)).deriv
  have hr : HasDerivAt (reading φ s (w*d)) _ (w*x) :=
    (primitive_deriv (q := coef φ) (s := s) ha.off).add hc
  rw [hr.deriv, mul_add, mul_div_cancel₀ _ ha.off.rad.ne', rad_scale,
    yaw_scale hw.ne', testSlope, hcx]
  ring

private lemma Ready.slope_reading (h : Ready R L K φ) (s : End) (ha : Start R D a)
    (hL : weight D a ≤ L) :
    (a^2 + D^2) * deriv (reading φ s D) a ∈ Icc (1/2) 2 := by
  let w := weight D a
  have hw : 0 < w := ha.off.weight ha.nonneg
  have hx := h.slope_ok w ⟨hw.le, hL⟩ _ _ (shell_scale hw rfl ha.nonneg)
  have hd := mul_div_cancel₀ D hw.ne'
  have he := mul_div_cancel₀ a hw.ne'
  rw [← h.slope_eq s (by rw [hd, he]; exact ha) hw, hd, he] at hx
  exact Ioo_subset_Icc_self hx

private lemma Tune.asymptotic (h : Tune R φ) (hR : 0 < R) (s : End) :
    Tendsto (fun a => a^2 * deriv (reading φ s 0) a)
      (𝓝[{a | 0 < signed s a}] 0) (𝓝 1) ∧
    Tendsto (fun a => reading φ s 0 a + 1/a - (coef φ - 1) * Real.log |a|)
      (𝓝[{a | 0 < signed s a}] 0) (𝓝 0) := by
  let l := 𝓝[{a | 0 < signed s a}] 0
  let x := signed s 1
  have hs : (0, x) ∈ shell := by cases s <;> norm_num [shell, x, signed, weight]
  have hn : ∀ᶠ a in l, 0 < signed s a := self_mem_nhdsWithin
  have hW : Tendsto (signed s) l (𝓝 0) := by
    have hz : signed s 0 = 0 := by cases s <;> simp [signed]
    simpa only [hz] using ((signed_cd s 0).continuous.continuousAt
      (x := 0)).tendsto.mono_left (show l ≤ _ from nhdsWithin_le_nhds)
  have hWx (a) : signed s a * x = a := by cases s <;> simp [x, signed]
  obtain ⟨ht, hc⟩ := test_limit (fixed_drive l h) hR ⟨le_rfl, by positivity⟩ hs hW
    tendsto_const_nhds tendsto_const_nhds (hn.mono fun _ hi => hi.le)
    (.of_forall fun _ => le_rfl)
  constructor
  · rw [show testSlope φ 0 0 x = 1 by simp [testSlope]] at ht
    refine ht.congr' ?_
    filter_upwards [hn, hW.eventually (ge_mem_nhds (show 0 < R/40 by positivity))] with a ha hb
    have hstart := (shell_fit hR ⟨ha.le, hb⟩ hs).start ha
    rw [mul_one] at hstart
    rw [← h.slope_eq s hstart ha, hWx, mul_zero]
    simp [rad]
  · rw [mul_zero, zero_mul, h.correction_origin] at hc
    refine hc.congr' (.of_forall fun a => ?_)
    dsimp only
    rw [mul_zero, hWx, reading, primitive_zero]
    ring

/-! ## Localizing the input

Globalize by adding to identity the nonlinear displacement evaluated at
a smoothly clipped input. `ρ` will be fixed positive rational advice.
-/

variable {ρ : ℝ} {f : ℝ → ℝ}

@[expose] public def clipUnit (x : ℝ) :=
  x * Real.smoothTransition (2 - x^2)

@[expose] public def clip (ρ x : ℝ) := ρ * clipUnit (x/ρ)

@[expose] public def extend (ρ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x + (f (clip ρ x) - f 0 - clip ρ x)

private lemma clipUnit_cd (k : ℕ) : ContDiff ℝ k clipUnit :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))

private lemma clip_cd (ρ : ℝ) (k : ℕ) : ContDiff ℝ k (clip ρ) :=
  contDiff_const.mul ((clipUnit_cd k).comp (contDiff_id.div_const _))

private lemma clip_far (h : 2 ≤ |x|) : clipUnit x = 0 := by
  rw [clipUnit, Real.smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith only [h, sq_abs x]

private lemma clip_small (hρ : 0 < ρ) (h : |x| ≤ ρ) : clip ρ x = x := by
  have hh : |x/ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).mpr h
  rw [clip, clipUnit, Real.smoothTransition.one_of_one_le, mul_one, mul_div_cancel₀ _ hρ.ne']
  nlinarith only [hh, sq_abs (x/ρ), abs_nonneg (x/ρ)]

private lemma extend_small (hρ : 0 < ρ) (h : |x| ≤ ρ) : extend ρ f x = f x - f 0 := by
  rw [extend, clip_small hρ h]; ring

private lemma deriv_extend (hρ : 0 < ρ) : deriv (extend ρ f) =ᶠ[𝓝 0] deriv f := by
  have he : extend ρ f =ᶠ[𝓝 0] fun x => f x - f 0 := by
    filter_upwards [Icc_mem_nhds (neg_neg_of_pos hρ) hρ] with x hx using
      extend_small hρ (abs_le.mpr hx)
  exact he.deriv.trans (.of_forall fun _ => deriv_sub_const ..)

@[expose] public def band (ρ : ℝ) := Icc (-(2*ρ)) (2*ρ)

public lemma clip_mem (hρ : 0 < ρ) (x : ℝ) : clip ρ x ∈ band ρ := by
  have h (u) : |clipUnit u| ≤ 2 := by
    rcases le_total 2 |u| with hu|hu
    · simp [clip_far hu]
    · rw [clipUnit, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hu
  rw [band, mem_Icc, ← abs_le, clip, abs_mul, abs_of_pos hρ, mul_comm 2]
  gcongr; exact h _

public lemma zero_mem_band (hρ : 0 < ρ) : (0 : ℝ) ∈ band ρ :=
  ⟨neg_nonpos.mpr (by positivity), by positivity⟩

private lemma cd_deriv {x : ℝ} (h : ContDiffAt ℝ 20 f x) :
    ContDiffAt ℝ 19 (deriv f) x :=
  ((h.tendsCAt (l := pure ())).deriv_right (m := 19) (by decide)).contDiffAt

private lemma clip_bound : ∃ M, ∀ x, |deriv clipUnit x| ≤ M := by
  have hc : Continuous (fun x => |deriv clipUnit x|) := continuous_iff_continuousAt.mpr
    fun x => (cd_deriv (clipUnit_cd 20).contDiffAt).continuousAt.abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -2) (b := 2) |>.image hc).bddAbove
  refine ⟨max 0 M, fun x => ?_⟩
  rcases le_or_gt |x| 2 with hx|hx
  · exact (hM (mem_image_of_mem _ (abs_le.mp hx))).trans (le_max_right ..)
  · have he : clipUnit =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_abs.continuousAt.eventually (le_mem_nhds hx)).mono fun _ hi => clip_far hi
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_left ..

private lemma extend_far (hρ : 0 < ρ) (h : 2*ρ ≤ |x|) : extend ρ f x = x := by
  have hx : 2 ≤ |x/ρ| := by rw [abs_div, abs_of_pos hρ]; exact (le_div_iff₀ hρ).mpr h
  simp [extend, clip, clip_far hx]

public structure Local (ρ M : ℝ) (f : ℝ → ℝ) : Prop where
  rho : 0 < ρ
  control : ∀ x, |deriv clipUnit x| ≤ M
  normal : Normal f
  good : ∀ x ∈ band ρ, ContDiffAt ℝ 20 f x ∧
    |deriv f x - 1| * M < 1/2 ∧ deriv (deriv f) x < 0

private lemma Local.diff (h : Local ρ M f) (hx : x ∈ band ρ) :
    DifferentiableAt ℝ f x :=
  (h.good x hx).1.differentiableAt (by decide)

private lemma Local.below (h : Local ρ M f) (hx : x ∈ band ρ) :
    f x - f 0 ≤ x := by
  have ha : AntitoneOn (deriv f) (band ρ) :=
    (strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x hx => (cd_deriv (h.good x hx).1).continuousAt.continuousWithinAt)
      (fun x hx => (h.good x (interior_subset hx)).2.2)).antitoneOn
  have hz := zero_mem_band h.rho
  have mv {x y} (hx : x ∈ band ρ) (hy : y ∈ band ρ) (hxy : x < y) :
      ∃ c ∈ Ioo x y, c ∈ band ρ ∧ deriv f c = (f y - f x)/(y-x) := by
    have hs : Icc x y ⊆ band ρ := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope f hxy
      (fun _ hx => (h.diff (hs hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (h.diff (hs (Ioo_subset_Icc_self hx))).differentiableWithinAt)
    exact ⟨c, hc, hs (Ioo_subset_Icc_self hc), hc'⟩
  rcases lt_trichotomy x 0 with hn|rfl|hn
  · obtain ⟨c, hc, hm, hd⟩ := mv hx hz hn
    have := (le_div_iff₀ (sub_pos.mpr hn)).mp ((ha hm hz hc.2.le).trans_eq hd)
    rw [h.normal.1] at this
    linarith only [this]
  · exact (sub_self _).le
  · obtain ⟨c, hc, hm, hd⟩ := mv hz hx hn
    exact (div_le_one hn).mp (by
      have := ha hz hm hc.1.le
      rwa [hd, sub_zero, h.normal.1] at this)

private lemma clip_deriv (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (clip ρ) (deriv clipUnit (x/ρ)) x := by
  refine ((((clipUnit_cd 1).differentiable (by decide) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const ρ)).const_mul ρ).congr_deriv ?_
  field_simp

private lemma Local.shape (h : Local ρ M f) : Shape (extend ρ f) := by
  have hc : ContDiff ℝ 20 (extend ρ f) := by
    have hc : ContDiff ℝ 20 (clip ρ) := clip_cd _ 20
    exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_id.add
      ((((h.good _ (clip_mem h.rho x)).1.comp x hc.contDiffAt).sub contDiffAt_const).sub
        hc.contDiffAt)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extend_small h.rho (by simpa using h.rho.le), sub_self]
  · have he := deriv_extend (f := f) h.rho
    exact ⟨he.eq_of_nhds.trans h.normal.1, he.deriv_eq.trans h.normal.2⟩
  · intro x
    have hm := clip_mem h.rho x
    have hd : HasDerivAt (extend ρ f)
        (1 + (deriv f (clip ρ x) - 1) * deriv clipUnit (x/ρ)) x := by
      have hc := clip_deriv h.rho x
      rw [sub_mul, one_mul]
      exact (hasDerivAt_id' x).add ((((h.diff hm).hasDerivAt.comp x hc).sub_const _).sub hc)
    have hb : |(deriv f (clip ρ x) - 1) * deriv clipUnit (x/ρ)| < 1/2 :=
      (abs_mul ..).trans_lt ((mul_le_mul_of_nonneg_left (h.control _) (abs_nonneg _)).trans_lt
        (h.good _ hm).2.1)
    rw [hd.deriv]
    constructor <;> linarith only [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  · intro x
    exact add_le_of_nonpos_right (sub_nonpos.mpr (h.below (clip_mem h.rho x)))
  · intro y
    let u := max |y| (2*ρ)
    have hy : y ∈ Icc (-u) u := abs_le.mp (le_max_left ..)
    have hu : 2*ρ ≤ |u| := (le_max_right ..).trans (le_abs_self u)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (hy.1.trans hy.2)
      hc.continuous.continuousOn (a := -u) (b := u) (by
        rw [extend_far h.rho hu, extend_far h.rho (by simpa using hu)]
        exact hy)
    exact ⟨x, hx⟩

private lemma good_ev (h : TendsCAt 20 l Φ φ x) (h₁ : |deriv φ x - 1| * M < 1/2)
    (h₂ : deriv (deriv φ) x < 0) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ 20 (Φ z.1) z.2 ∧
      |deriv (Φ z.1) z.2 - 1| * M < 1/2 ∧ deriv (deriv (Φ z.1)) z.2 < 0 := by
  have hd := h.deriv_right (m := 1) (by decide)
  exact (h.eventually_contDiffAt le_rfl (by decide)).and
    ((((hd.tendsto.sub tendsto_const_nhds).abs.mul tendsto_const_nhds).eventually
      (gt_mem_nhds h₁)).and ((hd.deriv_right (m := 0) (by decide)).tendsto.eventually
        (gt_mem_nhds h₂)))

private lemma Local.eventually (h : Local ρ M φ)
    (ht : TendsCOn 20 l Φ φ (band ρ)) (hn : ∀ᶠ i in l, Normal (Φ i)) :
    ∀ᶠ i in l, Local ρ M (Φ i) := by
  have hg : ∀ᶠ i in l, ∀ x ∈ band ρ, ContDiffAt ℝ 20 (Φ i) x ∧
      |deriv (Φ i) x - 1| * M < 1/2 ∧ deriv (deriv (Φ i)) x < 0 :=
    isCompact_Icc.eventually_all fun x hx =>
      good_ev (ht x hx) (h.good x hx).2.1 (h.good x hx).2.2
  filter_upwards [hn, hg] with _ hn hg using ⟨h.rho, h.control, hn, hg⟩

private lemma exists_local {r : ℝ} (hr : 0 < r) (hc : ContDiffAt ℝ 20 f 0)
    (hn : Normal f) : ∃ ρ : ℚ, ∃ M, 2*(ρ:ℝ) ≤ r ∧ Local ρ M f := by
  obtain ⟨M, hM⟩ := clip_bound
  have hg := good_ev (M := M) (hc.tendsCAt (l := pure ()))
    (by rw [hn.1]; norm_num) (by rw [hn.2]; norm_num)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (eventually_pure.mp hg.curry)
  obtain ⟨ρ, hρ, hle⟩ := exists_rat_btwn (half_pos (lt_min hδ hr))
  rw [lt_div_iff₀' (by norm_num), lt_min_iff] at hle
  refine ⟨ρ, M, hle.2.le, hρ, hM, hn, fun x hx => hs ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
    (abs_le.mpr hx).trans_lt hle.1

/-! ## Build the dial -/

@[expose] public section

structure Advice where
  rho : ℚ
  M : ℝ
  R : ℝ
  L : ℝ
  K : ℝ

variable {A : Advice}

def Advice.dial (A : Advice) : Dial where
  input := 2*A.rho
  accepts f := Local A.rho A.M f ∧ Ready A.R A.L A.K (extend A.rho f)
  r := min A.rho (A.L/10)
  clock f := reading (extend A.rho f)

lemma Advice.start (hf : A.dial.accepts f) (ha : A.dial.On s D a) : Start A.R D a := by
  refine ⟨ha.1.1, ?_, ha.2.2.imp_right signed_ne⟩
  have hr : A.dial.r ≤ A.L/10 := min_le_right ..
  linarith only [hf.2.width.2, hf.2.radius, hr, ha.1.2, ha.2.1]

@[instance_reducible] def recipe : DialRecipe := ⟨fun q => ∃ A : Advice, q = A.dial⟩

end

variable {A : Advice}

private lemma Advice.laws (hf : A.dial.accepts f) : A.dial.Laws f where
  cd ha := hf.2.cd_reading (start hf ha) ha.2.2
  slip hd _ _ := reading_slip hd
  slope {s D a} ha := by
    refine hf.2.slope_reading _ (start hf ha) (max_le ?_ ?_)
    all_goals
      have hr : A.dial.r ≤ A.L/10 := min_le_right ..
      obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha.2.1
      linarith only [hr, ha₁, ha₂, ha.1.2]
  abel {s D a} ha hb := by
    have he : f a - f 0 - D^2 = step (extend A.rho f) .stable D a := by
      rw [step, extend_small hf.1.rho (ha.2.1.trans (min_le_left ..))]
    rw [he] at hb ⊢
    exact hf.2.reading_abel s (start hf ha).off (hf.2.summable _ (start hf ha))
      (hf.2.summable _ (start hf hb).neg)
  zero_slope s := (hf.2.asymptotic hf.2.radius s).1
  asymptote s := by
    have he := deriv_extend (f := f) hf.1.rho
    rw [← he.deriv.deriv_eq, ← hf.2.coef_eq]
    exact (hf.2.asymptotic hf.2.radius s).2

private lemma Advice.works (hf : A.dial.accepts f) (n : ℕ) : A.dial.Works n where
  pos := lt_min hf.1.rho (div_pos hf.2.width.1 (by norm_num))
  lt := lt_of_le_of_lt (min_le_left ..) (by
    change (A.rho:ℝ) < 2*A.rho
    linarith only [hf.1.rho])
  laws := laws
  accepts {ι l F f} ha ht hn := by
    have hl := ha.1.eventually ht hn
    have he : TendsCOn 20 l (fun i => extend A.rho (F i)) (extend A.rho f) univ := by
      intro x _
      have hc := (clip_cd A.rho 20).contDiffAt.tendsCAt (x := x) (l := l)
      exact tendsCAt_id.add (((hc.andThen (ht _ (clip_mem ha.1.rho x))).sub
        ((tendsCAt_fixed (c := 0)).andThen (ht _ (zero_mem_band ha.1.rho)))).sub hc)
    exact hl.and (ha.2.eventually he (hl.mono fun _ hi => hi.shape))
  regular {ι E _ _ _ m l F f e} _ h ha hb {_ B b t a} hs hn ht ho := by
    have hd : Drive m A.R l (fun i y => extend A.rho (F i y))
        (fun y => extend A.rho (f y)) e := by
      refine ⟨?_, hb.mono fun _ hy => hy.2.toTune, ha.mono fun _ hy => hy.2.toTune⟩
      intro x
      have hm : (↑(m+6) : ℕ∞ω) ≤ m + 20 := by
        exact_mod_cast (show m+6 ≤ m+20 by omega)
      have hx := tendsCAt_snd (l := l) (p := (e, x)) (n := ↑(m+6))
      have hc := hx.post (clip_cd A.rho (m+6)).contDiffAt
      have hz := (tendsCAt_fst.prodMk hc).andThen
        ((h _ (clip_mem hf.1.rho x)).of_le hm)
      have h0 := ((tendsCAt_fst (p := (e, x))).prodMk
        (tendsCAt_fixed (c := (0 : ℝ)))).andThen ((h _ (zero_mem_band hf.1.rho)).of_le hm)
      exact hx.add ((hz.sub h0).sub hc)
    exact hd.reading ht (nonneg_of_mul_nonneg_left ho.1.1 ht)
      (start hf ho) (ho.2.2.imp_left (lt_of_le_of_ne ho.1.1 <| Ne.symm ·)) hs hn

attribute [local instance] recipe in
public theorem api : @DialAPI recipe where
  make n {f _} hr hc hn := by
    obtain ⟨ρ, M, hle, hl⟩ := exists_local hr hc hn
    obtain ⟨R, L, K, hk⟩ := hl.shape.exists_ready
    let A : Advice := ⟨ρ, M, R, L, K⟩
    have ha : A.dial.accepts f := ⟨hl, hk⟩
    exact ⟨A.dial, Advice.works ha n, ⟨A, rfl⟩, hle, ha⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Dial.recipe SmoothBranching.Hb.Dial.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
