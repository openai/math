module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Retarded primitives in tube continuation

Wavelet calculus; divergence inverses; Cartan homotopy on the retarded slab.
See the ADS manuscript (aprobe, atube).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped DecArith RealArith

open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

/-!
# Compactly supported integrals

Regularity, continuity and Minkowski. We don't impose countability on the
parameter space.
-/

section
variable {E X Y : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [MeasurableSpace Y]

/-- A finite measure carried on a compact set. -/
structure Tank (μ : Measure X) : Prop where
  finite : IsFiniteMeasure μ
  cp : ∃ s : Set X, IsCompact s ∧ ∀ᵐ x ∂μ, x ∈ s

namespace Tank

variable {μ : Measure X} {ν : Measure Y}

lemma restrict (h : Tank μ) (s : Set X) : Tank (μ.restrict s) := by
  have := h.finite
  obtain ⟨k,hk,ha⟩ := h.cp
  exact ⟨inferInstance, k, hk, ae_restrict_of_ae ha⟩

lemma prod (h : Tank μ) (g : Tank ν) : Tank (μ.prod ν) := by
  have := h.finite
  have := g.finite
  obtain ⟨s,hs,ha⟩ := h.cp
  obtain ⟨t,ht,hb⟩ := g.cp
  exact ⟨inferInstance, _, hs.prod ht,
    (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae hb)⟩

variable [OpensMeasurableSpace X]

lemma of_cp [IsFiniteMeasureOnCompacts μ] {s : Set X} (hs : IsCompact s) :
    Tank (μ.restrict s) :=
  ⟨⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩,
    s, hs, ae_restrict_mem hs.measurableSet⟩

lemma int {f : X → E} (h : Tank μ) (hf : Continuous f) : Integrable f μ := by
  have := h.finite
  obtain ⟨s,hs,ha⟩ := h.cp
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hf.continuousOn.integrableOn_compact hs

variable [NormedSpace ℝ E]

lemma cont {P : Type*} [TopologicalSpace P]
    (h : Tank μ) {f : P → X → E}
    (hf : Continuous (fun z : P × X => f z.1 z.2)) :
    Continuous (fun p => ∫ x, f p x ∂μ) := by
  have := h.finite
  have hi p : Integrable (f p) μ := h.int (hf.comp (continuous_const.prodMk continuous_id))
  obtain ⟨s,hs,ha⟩ := h.cp
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hle⟩ : ∃ δ > 0, δ * μ.real Set.univ < ε :=
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)
      (((continuous_id.mul continuous_const).continuousAt.continuousWithinAt).tendsto.eventually
        (gt_mem_nhds (by change 0 * μ.real Set.univ < ε; rwa [zero_mul])))).exists
  have hu : ∀ᶠ q in 𝓝 p, ∀ x ∈ s, ‖f q x - f p x‖ ≤ δ :=
    hs.eventually_forall_of_forall_eventually fun x _ =>
      (hf.sub (hf.comp ((continuous_const (y := p)).prodMk continuous_snd))).norm.continuousAt
        (ge_mem_nhds (by simpa only [Pi.sub_apply,Function.comp_apply,sub_self,norm_zero]))
  filter_upwards [hu] with q hq
  rw [dist_eq_norm, ← integral_sub (hi _) (hi _)]
  exact (norm_integral_le_of_norm_le_const (ha.mono hq)).trans_lt hle

lemma swap [OpensMeasurableSpace Y] [SecondCountableTopologyEither X Y]
    (h : Tank μ) (g : Tank ν) {f : X → Y → E}
    (hf : Continuous (fun z : X × Y => f z.1 z.2)) :
    ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν := by
  have := h.finite
  have := g.finite
  exact integral_integral_swap ((h.prod g).int hf)

variable [NormedSpace ℝ X]

lemma cd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : Tank μ) {f : P → X → E}
    (hf : ContDiff ℝ ∞ (fun z : P × X => f z.1 z.2)) :
    ContDiff ℝ ∞ (fun p => ∫ x, f p x ∂μ) := by
  have := h.finite
  obtain ⟨s,hs,ha⟩ := h.cp
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact hs (fun _ _ => hf.contDiffAt) (by simp)

lemma deriv (h : Tank μ) {f : ℝ → X → E}
    (hf : ContDiff ℝ ∞ (fun z : ℝ × X => f z.1 z.2)) {p : ℝ} {g : X → E}
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) p) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) p := by
  have := h.finite
  obtain ⟨s,hs,ha⟩ := h.cp
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  simpa only [(hd _).deriv] using hasDerivAt_setIntegral_compact (x := p) (f := f) (μ := μ)
    hs (fun _ _ => (hf.of_le (by simp)).contDiffAt)

protected lemma pd (h : Tank μ) {f : V 4 → X → E}
    (hf : ContDiff ℝ ∞ (fun z : V 4 × X => f z.1 z.2)) (i : Fin 4) (p : V 4) :
    pd i (fun z => ∫ x, f z x ∂μ) p = ∫ x, pd i (fun z => f z x) p ∂μ := by
  let l : ℝ → V 4 := fun t => p + t • Pi.single i 1
  have hc : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd : HasDerivAt l (Pi.single i 1) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single i 1 : V 4)).const_add p
  rw [← show l 0 = p by simp [l]]
  refine ((((h.cd hf).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ hd).unique
    (h.deriv (f := fun t => f (l t)) (hf.comp ((hc.comp contDiff_fst).prodMk contDiff_snd)) ?_)
  intro x
  have c : ContDiff ℝ ∞ (fun z => f z x) := hf.comp (contDiff_id.prodMk contDiff_const)
  exact (c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd

end Tank

variable [Setup] [UIdx] {s : Set (V 4)} {Λ : ℝ}

lemma svol_tank : Tank svol := .of_cp compact_cell

lemma localMass.cont {P : Type*} [TopologicalSpace P]
    {f : P → Fld E} (hf : Continuous (fun z : P × V 4 => f z.1 z.2)) :
    Continuous (fun p => localMass s Λ (f p)) := by
  apply Continuous.sqrt
  apply (svol_tank.restrict s).cont
  exact (((cont_wt Λ).comp continuous_snd).mul hf.norm).pow _

variable [NormedSpace ℝ E]

lemma Family.cont_mass {f : Par → Fld E} (hf : Family f) :
    Continuous (fun p => mass Λ (f p)) :=
  localMass.cont hf.cts.joint

lemma Family.cont_burden {k : ℕ} {f : Par → Fld E} (hf : Family f) :
    Continuous (fun p => burden k (f p)) :=
  continuous_finsetSum _ fun l _ => (hf.pds l).cont_mass

lemma localMass.integral [OpensMeasurableSpace X] {μ : Measure X} (h : Tank μ)
    {f : X → Fld E} (hf : Continuous (fun z : X × V 4 => f z.1 z.2)) :
    localMass s Λ (fun x => ∫ p, f p x ∂μ) ≤ ∫ p, localMass s Λ (f p) ∂μ := by
  have cf p : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  have c : Continuous (fun x => ∫ p, f p x ∂μ) := h.cont (hf.comp continuous_swap)
  refine test c (integral_nonneg fun _ => nonneg) fun a ha => ?_
  let g x p := height Λ a x * height Λ (f p) x
  have cg : Continuous (fun z : V 4 × X => g z.1 z.2) :=
    ((cont_height Λ ha).comp continuous_fst).mul
      (((cont_wt Λ).comp continuous_fst).mul (hf.comp continuous_swap).norm)
  refine (integral_local_mono ((cont_height Λ ha).mul (cont_height Λ c))
    (h.cont cg) ?_).trans ?_
  · intro x _ _
    rw [Pi.mul_apply]
    simp only [g,height,integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (wt_pos ..).le)
      height_nonneg
  · have hs := svol_tank.restrict s
    rw [hs.swap h cg, ← integral_const_mul]
    exact integral_mono (h.int (hs.cont (cg.comp continuous_swap)))
      (h.int (continuous_const.mul (cont hf))) fun p => cauchy ha (cf p)

end

/-!
# Qualitative wavelet calculus

Smoothness, parameter continuity, retardation, commutation. The same calculus
applies to a scale range (`run`, `send`) and to a point scale (`skim`).
We expose this uniformity as `Wavelet.act`, where a `Mode` selects point or range.
-/

section
inductive Mode
  | point (s : ℝ)
  | range (R : ℝ)

namespace Mode

def radius : Mode → ℝ
  | .point s | .range s => s

def law : Mode → Measure ℝ
  | .point s => Measure.dirac s
  | .range R => volume.restrict (Set.Icc 0 R)

lemma tank_law (m : Mode) : Tank m.law := by
  cases m with
  | point s =>
    rw [law]
    exact ⟨inferInstance, {s}, isCompact_singleton, ae_eq_dirac _⟩
  | range => exact .of_cp isCompact_Icc

instance (m : Mode) : IsFiniteMeasure m.law := m.tank_law.finite

lemma ae_law {m : Mode} (h : 0 ≤ m.radius) :
    ∀ᵐ s ∂m.law, s ∈ Set.Icc 0 m.radius := by
  cases m with
  | point => simpa [law,radius] using h
  | range => exact ae_restrict_mem measurableSet_Icc

end Mode

lemma reach_pos : 0 < reach := by unfold reach; rarith

variable [Setup]

lemma compact_drum : IsCompact drum := isCompact_closedBall ..

lemma drum_tank : Tank (volume.restrict drum) := .of_cp compact_drum

lemma drum_time {v : V 4} (hv : v ∈ drum) : 0.99 ≤ v 0 ∧ v 0 ≤ 1.01 := by
  have h : |v 0 - 1| ≤ sail/2 :=
    (norm_le_pi_norm (v - tx 1 0) 0).trans (mem_closedBall_iff_norm.mp hv)
  exact ⟨by darith [sail_le,(abs_le.mp h).1], by darith [sail_le,(abs_le.mp h).2]⟩

lemma drum_earlier {s : ℝ} (hs : 0 ≤ s) {v : V 4} (hv : v ∈ drum)
    (x : V 4) : Earlier (x - s • v) x := by
  have h := (dist_sp_le _ _).trans hv
  rw [sp_tx,dist_zero_right] at h
  rw [Earlier, sp_sub, sp_smul, norm_sub_rev, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel,
    mul_left_comm sail]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hs
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by darith [(drum_time hv).1]) sail_pos.le

abbrev Beat := ℝ × V 4

def Mode.join (m : Mode) : Measure Beat := m.law.prod (volume.restrict drum)

lemma Mode.tank (m : Mode) : Tank m.join := m.tank_law.prod drum_tank

instance (m : Mode) : IsFiniteMeasure m.join := m.tank.finite

namespace Wavelet

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (W : Wavelet E F) {f g : Fld E}

def play : Mode → Fld E → Fld F
  | .point s => W.scale s
  | .range R => W.raw R

def act [UIdx] (m : Mode) (f : Fld E) := W.play m (trim f)

lemma act_point [UIdx] (s : ℝ) : W.act (.point s) = W.skim s := rfl
lemma act_range [UIdx] (R : ℝ) : W.act (.range R) = W.run R := rfl
lemma act_send [UIdx] : W.act (.range reach) = W.send := rfl

variable [CompleteSpace F]

lemma play_law (m : Mode) (f : Fld E) (x : V 4) :
    W.play m f x = ∫ s, W.scale s f x ∂m.law := by
  cases m with
  | point => rw [Mode.law,integral_dirac]; rfl
  | range => rw [play,raw]; rfl

/-- Locality for playing a wavelet. -/
lemma play_eq {m : Mode} (hm : 0 ≤ m.radius) {x : V 4}
    (h : ∀ s ∈ Set.Icc 0 m.radius, ∀ v ∈ drum, f (x - s • v) = g (x - s • v)) :
    W.play m f x = W.play m g x := by
  simp only [play_law,scale]
  exact integral_congr_ae ((Mode.ae_law hm).mono fun _ hs =>
    setIntegral_congr_fun compact_drum.measurableSet fun _ hv => by rw [h _ hs _ hv])

lemma play_zero (m : Mode) : W.play m 0 = 0 := by
  funext x
  simp only [play_law,scale,Pi.zero_apply,map_zero,integral_zero]

lemma act_zero [UIdx] (m : Mode) : W.act m 0 = 0 := by
  rw [act,show trim (0 : Fld E) = 0 from funext fun _ => smul_zero _,play_zero]

lemma act_congr [UIdx] {m : Mode} (hm : 0 ≤ m.radius)
    {s} (hs : Start s) (h : Set.EqOn f g s) :
    Set.EqOn (W.act m f) (W.act m g) s := by
  intro x hx
  refine W.play_eq hm fun _ ht _ hv => ?_
  have he := drum_earlier ht.1 hv x
  rcases le_total firstTime _ with h₁ | h₁
  · rw [trim,trim,h (hs.down he ⟨h₁, he.time.trans (hs.sub hx).2⟩ hx)]
  · rw [trim_le h₁,trim_le h₁]

lemma still_act [UIdx] {m : Mode} (hm : 0 ≤ m.radius)
    (hf : Quiet f) {x : V 4} (hx : x 0 ≤ rest) : W.act m f x = 0 :=
  (W.play_eq hm (fun _ ht _ hv => hf.trim_le_rest ((drum_earlier ht.1 hv x).time.trans hx))).trans
    (congrFun (W.play_zero m) x)

lemma trim_act [UIdx] {m : Mode} (hm : 0 ≤ m.radius)
    (hf : Quiet f) : trim (W.act m f) = W.act m f := by
  funext x
  rw [trim]
  rcases le_total (x 0) rest with hx | hx
  · rw [W.still_act hm hf hx, smul_zero]
  · rw [Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr first_rest)).mpr (sub_le_sub hx le_rfl)), one_smul]

/-! ## Integral formula and smoothness -/

def note (f : Fld E) (x : V 4) (z : Beat) :=
  W.density z.2 (f (x - z.1 • z.2))

omit [CompleteSpace F] in
lemma cont_note (hf : Continuous f) (x : V 4) :
    Continuous (W.note f x) :=
  (W.cd.continuous.comp continuous_snd).clm_apply
    (hf.comp (continuous_const.sub (continuous_fst.smul continuous_snd)))

lemma play_integral (m : Mode) (hf : Continuous f) (x : V 4) :
    W.play m f x = ∫ z, W.note f x z ∂m.join := by
  simp only [play_law,scale]
  exact (integral_prod _ (m.tank.int (W.cont_note hf x))).symm

omit [CompleteSpace F] in
lemma cd_note (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : V 4 × Beat => W.note f z.1 z.2) :=
  (W.cd.comp contDiff_snd.snd).clm_apply
    (hf.comp (contDiff_fst.sub (contDiff_snd.fst.smul contDiff_snd.snd)))

lemma cd_play (m : Mode) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (W.play m f) := by
  rw [funext (W.play_integral m hf.continuous)]
  exact m.tank.cd (W.cd_note hf)

lemma fine_play (m : Mode) (hf : Fine f) : Fine (W.play m f) := by
  refine ⟨W.cd_play m hf.cd, fun x k => ?_⟩
  simp only [W.play_integral m hf.cont, note, add_sub_right_comm x, hf.periodic _ k]

lemma play_pd (m : Mode) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    W.play m (pd i f) = pd i (W.play m f) := by
  rw [funext (W.play_integral m hf.continuous)]
  funext x
  rw [m.tank.pd (W.cd_note hf), W.play_integral m (hf.pd (m := ∞) i (by simp)).continuous]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h := (((hf.differentiable (by simp)) (x - z.1 • z.2)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const (z.1 • z.2))
  exact ((W.density z.2).hasFDerivAt.comp x h).pd.symm

lemma play_pds (m : Mode) (hf : ContDiff ℝ ∞ f) (l : Word) :
    W.play m (pds l f) = pds l (W.play m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pds_cons,pds_cons,W.play_pd m (hf.pds l (by exact_mod_cast (le_top : (⊤ : ℕ∞) + l.length ≤ ⊤))),ih]

lemma family_play (m : Mode) {f : Par → Fld E} (hf : Family f) :
    Family (fun p => W.play m (f p)) := by
  have h p := W.fine_play m (hf.fine p)
  refine .mk' (.ofJoint (fun p => (h p).cd) fun l => ?_) h
  simp only [← W.play_pds m (hf.fine _).cd,
    W.play_integral m ((hf.fine _).pds l).cont]
  apply m.tank.cont
  exact (W.cd.continuous.comp continuous_snd.snd).clm_apply
    ((hf.cts.pds l).joint.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.sub (continuous_snd.fst.smul continuous_snd.snd))))

section
variable [UIdx]

lemma fine_act (m : Mode) (hf : Fine f) : Fine (W.act m f) :=
  W.fine_play m hf.trim

lemma quiet_act {m : Mode} (hm : 0 ≤ m.radius) (hf : Quiet f) : Quiet (W.act m f) :=
  ⟨W.fine_act _ hf.toFine, fun _ hx => W.still_act hm hf hx.2⟩

lemma family_act (m : Mode) {f : Par → Fld E} (hf : Family f) :
    Family (fun p => W.act m (f p)) :=
  W.family_play m hf.trim

lemma act_pd (m : Mode) (hf : Quiet f) (i : Fin 4) :
    W.act m (pd i f) = pd i (W.act m f) := by
  rw [act,act,hf.trim_pd,W.play_pd _ hf.trim.cd]

lemma act_pds (m : Mode) (hf : Quiet f) (l : Word) :
    W.act m (pds l f) = pds l (W.act m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pds_cons,pds_cons,W.act_pd m (hf.pds l),ih]

end

/-! ## Linearity -/

lemma play_add (m : Mode) (hf : Continuous f) (hg : Continuous g) :
    W.play m (f+g) = W.play m f + W.play m g := by
  funext x
  rw [Pi.add_apply, W.play_integral m (hf.add hg), W.play_integral m hf, W.play_integral m hg,
    ← integral_add (m.tank.int (W.cont_note hf x)) (m.tank.int (W.cont_note hg x))]
  simp only [note, Pi.add_apply, map_add]

lemma play_smul (m : Mode) (hf : Continuous f) (a : ℝ) :
    W.play m (a • f) = a • W.play m f := by
  funext x
  rw [Pi.smul_apply, W.play_integral m (hf.const_smul a), W.play_integral m hf]
  simp only [note, Pi.smul_apply, map_smul, integral_smul]

section
variable [UIdx]

lemma act_add (m : Mode) (hf : Fine f) (hg : Fine g) :
    W.act m (f+g) = W.act m f + W.act m g := by
  rw [act, show trim (f+g) = trim f + trim g from funext fun _ => smul_add ..]
  exact W.play_add m hf.trim.cont hg.trim.cont

lemma act_smul (m : Mode) (hf : Fine f) (a : ℝ) :
    W.act m (a • f) = a • W.act m f := by
  rw [act, show trim (a • f) = a • trim f from funext fun _ => smul_comm ..]
  exact W.play_smul m hf.trim.cont a

lemma act_neg (m : Mode) (hf : Fine f) : W.act m (-f) = -W.act m f := by
  simpa only [neg_smul, one_smul] using W.act_smul m hf (-1)

lemma act_sub (m : Mode) (hf : Fine f) (hg : Fine g) :
    W.act m (f-g) = W.act m f - W.act m g := by
  rw [sub_eq_add_neg, W.act_add m hf hg.neg, W.act_neg m hg, sub_eq_add_neg]

lemma act_sum (m : Mode) {ι : Type} (p : Finset ι) {f : ι → Fld E} (hf : ∀ i ∈ p, Fine (f i)) :
    W.act m (∑ i ∈ p, f i) = ∑ i ∈ p, W.act m (f i) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,act_zero]
  | @insert _ _ hi ih =>
    have h i hm := hf i (Finset.mem_insert_of_mem hm)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      W.act_add m (hf _ (Finset.mem_insert_self ..)) (.sum h), ih h]

end

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma play_map (m : Mode) (V : Wavelet G H) (L : E →L[ℝ] G) (M : F →L[ℝ] H)
    (h : ∀ v a, V.density v (L a) = M (W.density v a)) (hf : Continuous f) :
    V.play m (fun x => L (f x)) = fun x => M (W.play m f x) := by
  funext x
  rw [W.play_integral m hf, ← M.integral_comp_comm (m.tank.int (W.cont_note hf x)),
    V.play_integral m (f := fun x => L (f x)) (L.continuous.comp hf)]
  exact integral_congr_ae (.of_forall fun _ => h ..)

lemma act_map [UIdx] (m : Mode) (V : Wavelet G H) (L : E →L[ℝ] G) (M : F →L[ℝ] H)
    (h : ∀ v a, V.density v (L a) = M (W.density v a)) (hf : Fine f) :
    V.act m (fun x => L (f x)) = fun x => M (W.act m f x) := by
  have he : trim (fun x => L (f x)) = fun x => L (trim f x) :=
    funext fun _ => (map_smul L _ _).symm
  rw [act, he]
  exact W.play_map m V L M h hf.trim.cont

/-! ## Nested action -/

variable (U : Wavelet F H)

lemma cont_play (m : Mode) (hf : Continuous f) : Continuous (W.play m f) := by
  rw [funext (W.play_integral m hf)]
  exact m.tank.cont ((W.cd.continuous.comp continuous_snd.snd).clm_apply
    (hf.comp (continuous_fst.sub (continuous_snd.fst.smul continuous_snd.snd))))

lemma play_play (m n : Mode) (hf : Continuous f) (x : V 4) :
    U.play n (W.play m f) x = ∫ z, ∫ y,
      U.density z.2 (W.density y.2 (f (x - z.1 • z.2 - y.1 • y.2))) ∂m.join ∂n.join := by
  rw [U.play_integral n (W.cont_play m hf)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  rw [note,W.play_integral m hf]
  exact ((U.density z.2).integral_comp_comm (m.tank.int (W.cont_note hf _))).symm

lemma play_play' (m n : Mode) (hf : Continuous f) (x : V 4) :
    U.play n (W.play m f) x = ∫ y, ∫ z,
      U.density z.2 (W.density y.2 (f (x - z.1 • z.2 - y.1 • y.2))) ∂n.join ∂m.join := by
  rw [play_play W U m n hf]
  exact n.tank.swap m.tank
    ((U.cd.continuous.comp continuous_fst.snd).clm_apply
      ((W.cd.continuous.comp continuous_snd.snd).clm_apply (hf.comp
        (((continuous_const.sub (continuous_fst.fst.smul continuous_fst.snd))).sub
          (continuous_snd.fst.smul continuous_snd.snd)))))

omit [CompleteSpace H] in
lemma act_act [UIdx] {m : Mode} (hm : 0 ≤ m.radius) (n : Mode) (hf : Quiet f) :
    U.act n (W.act m f) = U.play n (W.play m (trim f)) := by
  rw [act, W.trim_act hm hf]
  rfl

lemma act_swap [UIdx] [CompleteSpace G] {m n : Mode}
    (hm : 0 ≤ m.radius) (hn : 0 ≤ n.radius)
    (U' : Wavelet E G) (W' : Wavelet G H)
    (he : ∀ v w a, U.density v (W.density w a) = W'.density w (U'.density v a))
    (hf : Quiet f) :
    U.act n (W.act m f) = W'.act m (U'.act n f) := by
  funext x
  rw [W.act_act U hm _ hf, U'.act_act W' hn _ hf, W.play_play' U _ _ hf.trim.cont,
    U'.play_play W' _ _ hf.trim.cont]
  exact integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [he,sub_right_comm x (z.1 • z.2)]))

lemma act_antisym [UIdx] {m : Mode} (hm : 0 ≤ m.radius)
    (he : ∀ v w a, U.density v (W.density w a) = -U.density w (W.density v a))
    (hf : Quiet f) :
    U.act m (W.act m f) = 0 := by
  funext x
  rw [W.act_act U hm _ hf,Pi.zero_apply]
  have h {a : H} (h : -a = a) : a = 0 :=
    (smul_eq_zero.mp (show (2 : ℝ) • a = 0 by
      rw [two_smul, ← neg_add_cancel a, h])).resolve_left (by rarith)
  apply h
  conv_lhs => rw [W.play_play' U _ _ hf.trim.cont]
  rw [W.play_play U _ _ hf.trim.cont, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [he,sub_right_comm x (z.1 • z.2), neg_neg])

variable [UIdx]

lemma act_brick [CompleteSpace E] {m n : Mode} (hm : 0 ≤ m.radius) (hn : 0 ≤ n.radius)
    (i : Fin 4) (hf : Quiet f) :
    W.act m ((brick i).act n f) = (brick i).act n (W.act m f) :=
  (brick i).act_swap W hn hm W (brick i) (fun _ _ _ => map_smul _ _ _) hf

lemma act_muff [CompleteSpace E] {m n : Mode} (hm : 0 ≤ m.radius) (hn : 0 ≤ n.radius)
    (hf : Quiet f) :
    W.act m (muff.act n f) = muff.act n (W.act m f) :=
  muff.act_swap W hn hm W muff (fun _ _ _ => map_smul _ _ _) hf

/-! ## Wrappers

We use the `Mode` API for `skim` and `run`: rewrite as `act` by
`← Wavelet.act_point`, `← Wavelet.act_range`.
-/

lemma fine_send (hf : Fine f) : Fine (W.send f) :=
  W.fine_act (.range reach) hf

lemma quiet_send (hf : Quiet f) : Quiet (W.send f) :=
  W.quiet_act (m := .range reach) reach_pos.le hf

lemma family_send {f : Par → Fld E} (hf : Family f) : Family (fun p => W.send (f p)) :=
  W.family_act (.range reach) hf

lemma send_pd (hf : Quiet f) (i : Fin 4) : W.send (pd i f) = pd i (W.send f) :=
  W.act_pd (.range reach) hf i

lemma send_pds (hf : Quiet f) (l : Word) : W.send (pds l f) = pds l (W.send f) :=
  W.act_pds (.range reach) hf l

lemma send_zero : W.send 0 = 0 := W.act_zero (.range reach)

lemma send_add (hf : Fine f) (hg : Fine g) : W.send (f+g) = W.send f + W.send g :=
  W.act_add (.range reach) hf hg

lemma send_neg (hf : Fine f) : W.send (-f) = -W.send f := W.act_neg (.range reach) hf

lemma send_sub (hf : Fine f) (hg : Fine g) : W.send (f-g) = W.send f - W.send g :=
  W.act_sub (.range reach) hf hg

lemma send_smul (hf : Fine f) (a : ℝ) : W.send (a • f) = a • W.send f :=
  W.act_smul (.range reach) hf a

lemma send_sum {ι : Type} (p : Finset ι) {f : ι → Fld E} (hf : ∀ i ∈ p, Fine (f i)) :
    W.send (∑ i ∈ p, f i) = ∑ i ∈ p, W.send (f i) :=
  W.act_sum (.range reach) p hf

lemma send_congr {s} (hs : Start s) (h : Set.EqOn f g s) :
    Set.EqOn (W.send f) (W.send g) s :=
  W.act_congr (m := .range reach) reach_pos.le hs h

lemma send_brick [CompleteSpace E] (i : Fin 4) (hf : Quiet f) :
    W.send ((brick i).send f) = (brick i).send (W.send f) :=
  W.act_brick (m := .range reach) (n := .range reach) reach_pos.le reach_pos.le i hf

end Wavelet

variable [UIdx] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {f : Fld E}

lemma brick_act_lin (m : Mode) (i : Fin 4) (L : E →L[ℝ] F) (hf : Fine f) :
    (brick i).act m (fun x => L (f x)) = fun x => L ((brick i).act m f x) :=
  (brick i).act_map m (brick i) L L (fun v a => (map_smul L (v i * beatDensity v) a).symm) hf

lemma muff_act_lin (m : Mode) (L : E →L[ℝ] F) (hf : Fine f) :
    muff.act m (fun x => L (f x)) = fun x => L (muff.act m f x) :=
  muff.act_map m muff L L (fun v a => (map_smul L (beatDensity v) a).symm) hf

lemma brick_lin (i : Fin 4) (L : E →L[ℝ] F) (hf : Fine f) :
    (brick i).send (fun x => L (f x)) = fun x => L ((brick i).send f x) :=
  brick_act_lin (.range reach) i L hf

omit [UIdx] in
lemma contract_play (m : Mode) (c : Fin 4 → E →L[ℝ] F) (hf : Continuous f) (x : V 4) :
    (contract c).play m f x = ∑ i, c i ((brick i).play m f x) := by
  have hi i := m.tank.int ((brick i).cont_note hf x)
  simp only [Wavelet.play_integral _ m hf,
    ← (c _).integral_comp_comm (hi _)]
  rw [← integral_finsetSum _ fun i _ => (c i).integrable_comp (hi i)]
  simp only [Wavelet.note, contract, brick, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul]

lemma contract_act (m : Mode) (c : Fin 4 → E →L[ℝ] F) (hf : Fine f) (x : V 4) :
    (contract c).act m f x = ∑ i, c i ((brick i).act m f x) :=
  contract_play m c hf.trim.cont x

lemma contract_send (c : Fin 4 → E →L[ℝ] F) (hf : Fine f) (x : V 4) :
    (contract c).send f x = ∑ i, c i ((brick i).send f x) :=
  contract_act (.range reach) c hf x

end

/-!
# Divergence identity

A single fundamental theorem calculation both for the basic wavelet and for
the symmetric current kernel.
-/

section
variable [Setup] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Wavelet

variable (W : Wavelet E F) {f : Fld E}

lemma scale_eq (s : ℝ) (f : Fld E) (x : V 4) :
    W.scale s f x = ∫ v in drum, W.note f x (s,v) := by rw [scale]; rfl

lemma cont_scale (hf : Continuous f) (x : V 4) :
    Continuous (fun s => W.scale s f x) := by
  simp only [scale_eq]
  exact drum_tank.cont (W.cont_note hf x)

/-- Velocity component wavelet. -/
def coord (i : Fin 4) : Wavelet E F where
  density v := v i • W.density v
  cd := (contDiff_apply ℝ ℝ i).smul W.cd
  off v h := by rw [W.off v h,smul_zero]

lemma scale_deriv (hf : ContDiff ℝ ∞ f) (x : V 4) (s : ℝ) :
    HasDerivAt (fun t => W.scale t f x) (-(∑ i, (W.coord i).scale s (pd i f) x)) s := by
  have hi i : Integrable (fun v => (W.coord i).note (pd i f) x (s,v)) (volume.restrict drum) :=
    drum_tank.int (((W.coord i).cont_note (hf.pd (m := ∞) i (by simp)).continuous x).comp
      (continuous_const.prodMk continuous_id))
  simp only [scale_eq]
  rw [← integral_finsetSum _ fun i _ => hi i, ← integral_neg]
  refine drum_tank.deriv ((W.cd_note hf).comp (contDiff_const.prodMk contDiff_id)) fun v => ?_
  have hd : HasDerivAt (fun t : ℝ => x - t • v) (-v) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_sub x
  have h := (W.density v).hasFDerivAt.comp_hasDerivAt s
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd)
  rw [map_neg,map_neg,fderiv_apply_eq_sum_pd,map_sum] at h
  simp only [map_smul] at h
  exact h

variable [CompleteSpace F]

lemma div_raw (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R) (x : V 4) :
    ∑ i, (W.coord i).raw R (pd i f) x = W.scale 0 f x - W.scale R f x := by
  have c i := (W.coord i).cont_scale (hf.pd (m := ∞) i (by simp)).continuous x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun s _ => W.scale_deriv hf x s)
    ((continuous_finsetSum _ fun i _ => c i).neg.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le hR, ← integral_Icc_eq_integral_Ioc, integral_neg,
    integral_finsetSum _ fun i _ => (c i).integrableOn_Icc, neg_eq_iff_eq_neg, neg_sub] at h
  simp only [raw]
  exact h

omit [CompleteSpace F] in
lemma skim_reach [UIdx] (h : Span) (f : Fld E) {x : V 4} (hx : x ∈ slab) :
    W.skim reach f x = 0 := by
  have he v (hv : v ∈ drum) : (x - reach • v) 0 ≤ firstTime := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reach]
    darith [h.length,hx.2,(drum_time hv).1]
  rw [skim,scale, ← show ∫ _v in drum, (0 : F) = 0 from integral_zero ..]
  exact setIntegral_congr_fun compact_drum.measurableSet fun v hv => by rw [trim_le (he v hv),map_zero]

lemma div_run [UIdx] (hf : Quiet f) {R : ℝ} (hR : 0 ≤ R) (x : V 4) :
    ∑ i, (W.coord i).run R (pd i f) x = W.skim 0 f x - W.skim R f x := by
  simp only [run,hf.trim_pd, W.div_raw hf.trim.cd hR, skim]

end Wavelet

lemma drumCore_closed : IsClosed drumCore := Metric.isClosed_closedBall
lemma core_sub : drumCore ⊆ drum :=
  Metric.closedBall_subset_closedBall (by rarith [sail_pos])

lemma integral_beat : ∫ v in drum, beatDensity v = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v h =>
    beat_off v (fun hv => h (core_sub hv)))]
  exact ContDiffBump.integral_normed _

lemma muff_coord (i : Fin 4) : muff.coord i = (brick i : Wavelet E E) := by
  simp only [Wavelet.coord, muff, brick, smul_smul]

section
variable [CompleteSpace E] {f : Fld E}

lemma muff_scale_zero (f : Fld E) : muff.scale 0 f = f := by
  funext x
  simp only [Wavelet.scale,muff,smul_apply,ContinuousLinearMap.id_apply,zero_smul,sub_zero,
    integral_smul_const,integral_beat,one_smul]

lemma brick_raw (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R) (x : V 4) :
    ∑ i, (brick i).raw R (pd i f) x = f x - muff.scale R f x := by
  simp only [← muff_coord, muff.div_raw hf hR, muff_scale_zero]

variable [UIdx]

lemma brick_run {R : ℝ} (hR : 0 ≤ R) (hf : Quiet f) {x : V 4} (hx : x ∈ slab) :
    ∑ i, (brick i).run R (pd i f) x = f x - muff.skim R f x := by
  simp only [← muff_coord, muff.div_run hf hR, Wavelet.skim, muff_scale_zero,hf.trim_ge hx.1]

lemma brick_send (h : Span) (hf : Quiet f) {x : V 4} (hx : x ∈ slab) :
    ∑ i, (brick i).send (pd i f) x = f x := by
  simp only [Wavelet.send,brick_run reach_pos.le hf hx,muff.skim_reach h f hx,sub_zero]

lemma brick_div (h : Span) (hf : Quiet f) {x : V 4} (hx : x ∈ slab) :
    ∑ i, pd i ((brick i).send f) x = f x := by
  simp only [← Wavelet.send_pd _ hf,brick_send h hf hx]

end

/-! ## Velocity integration by parts -/

lemma off_pd {f : Fld E} (h : ∀ v ∉ drumCore, f v = 0)
    (i : Fin 4) (v : V 4) (hv : v ∉ drumCore) : pd i f v = 0 := by
  have he : f =ᶠ[𝓝 v] 0 := (drumCore_closed.isOpen_compl.eventually_mem hv).mono h
  rw [he.pd_eq,pd_zero]

lemma drum_pd {f : Fld E} (hf : ContDiff ℝ ∞ f) (h : ∀ v ∉ drumCore, f v = 0) (i : Fin 4) :
    ∫ v in drum, pd i f v = 0 := by
  let g (x : V 4) := ∫ v in drum, f (x+v)
  have hg : g =ᶠ[𝓝 0] fun _ => ∫ v, f v := by
    have hn : ∀ᶠ x : V 4 in 𝓝 0, ‖x‖ < sail/4 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0 : V 4)‖ < sail/4 by rw [norm_zero]; rarith [sail_pos]))
    filter_upwards [hn] with x hx
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (integral_add_left_eq_self ..)
    intro v hv
    refine h _ fun he => hv ((dist_triangle v (x+v) _).trans ?_)
    rw [dist_comm v,dist_eq_norm,add_sub_cancel_right]
    have he' : dist (x+v) (tx 1 0) ≤ sail/4 := he
    rarith [hx,he']
  have hd := drum_tank.pd (f := fun x v => f (x+v))
    (hf.comp (contDiff_fst.add contDiff_snd)) i 0
  change pd i g 0 = _ at hd
  rw [hg.pd_eq,pd_const] at hd
  simpa only [pd,fderiv_comp_add_right,zero_add] using hd.symm

lemma beat_moment (j k : Fin 4) :
    (∫ v in drum, -v j * pd k beatDensity v) = if j=k then 1 else 0 := by
  let f : Fld ℝ := fun v => v j
  have c : ContDiff ℝ ∞ f := contDiff_apply ℝ ℝ j
  have h := drum_pd (f := f * beatDensity) (c.mul beat_cd)
    (fun v hv => by rw [Pi.mul_apply, beat_off v hv, mul_zero]) k
  have he v : pd k f v = if j=k then 1 else 0 :=
    ((hasFDerivAt_apply j v).pd).trans (Pi.single_apply ..)
  simp only [pd_mul (c.differentiable (by simp) _) (beat_cd.differentiable (by simp) _), he] at h
  rw [integral_add] at h
  · simp only [neg_mul,integral_neg]
    rw [integral_const_mul,integral_beat,mul_one] at h
    exact neg_eq_of_add_eq_zero_left h
  · exact drum_tank.int (continuous_const.mul beat_cd.continuous)
  · exact drum_tank.int (c.continuous.mul (beat_cd.pd (m := ∞) k (by simp)).continuous)

/-! ## The symmetric right inverse -/

namespace Grout
open ContinuousLinearMap

def slot (k : Fin 4) : HP →L[ℝ] (ℝ × ℝ) := (proj k).prodMap (proj k)

def box (j : Fin 4) : (ℝ × ℝ) →L[ℝ] HP :=
  (ContinuousLinearMap.single ℝ (fun _ => ℝ) j).prodMap (ContinuousLinearMap.single ℝ (fun _ => ℝ) j)

omit [Setup] in
lemma ext {a b : HP} (h : ∀ j, slot j a = slot j b) : a = b :=
  Prod.ext (funext fun j => congrArg Prod.fst (h j)) (funext fun j => congrArg Prod.snd (h j))

omit [Setup] in
lemma slot_box (j l : Fin 4) (p : ℝ × ℝ) :
    slot j (box l p) = if j = l then p else 0 := by
  change ((Pi.single l p.1 : V 4) j, (Pi.single l p.2 : V 4) j) = _
  simp only [Pi.single_apply]
  split <;> rfl

def root : Wavelet HP HP where
  density v := ∑ j, ∑ k, (-v j * pd k beatDensity v) • (box j).comp (slot k)
  cd := ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    ((contDiff_apply ℝ ℝ j).neg.mul (beat_cd.pd k (by simp))).smul contDiff_const
  off v hv := by
    simp only [off_pd beat_off _ v hv,mul_zero,zero_smul,Finset.sum_const_zero]

lemma root_slot (j : Fin 4) (v : V 4) (a : HP) :
    slot j (root.density v a) = ∑ k, (-v j * pd k beatDensity v) • slot k a := by
  simp only [root, sum_apply, smul_apply, comp_apply, map_sum, map_smul, slot_box, smul_ite,
    smul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma density (v : V 4) (a : HP) (i : Fin 4) :
    grout.density v a i = v i • root.density v a := by
  have he r j k : groutBasis r j k a i = if i = r then box j (slot k a) else 0 := by
    change (Pi.single r (box j (slot k a)) : Tri HP) i = _
    rw [Pi.single_apply]
  simp only [grout, root, sum_apply, Finset.sum_apply, smul_apply, Pi.smul_apply, he,
    smul_ite, smul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.smul_sum, smul_smul, comp_apply]

lemma sym (v : V 4) (a : HP) (i j : Fin 4) :
    slot j (grout.density v a i) = slot i (grout.density v a j) := by
  simp only [density,map_smul,root_slot,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· • _) (by rarith)

lemma root_zero (f : Fld HP) (x : V 4) : root.scale 0 f x = f x := by
  apply ext
  intro j
  simp only [Wavelet.scale,zero_smul,sub_zero]
  rw [← (slot j).integral_comp_comm
    (drum_tank.int (root.cd.continuous.clm_apply continuous_const))]
  simp only [root_slot]
  rw [integral_finsetSum]
  · simp only [integral_smul_const,beat_moment,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · exact fun k _ => drum_tank.int (((continuous_apply j).neg.mul
      (beat_cd.pd (m := ∞) k (by simp)).continuous).smul continuous_const)

end Grout

open Grout ContinuousLinearMap

variable [UIdx] {f : Fld HP}

lemma grout_sym (hf : Fine f) (x : V 4) (i j : Fin 4) :
    (grout.send f x i).1 j = (grout.send f x j).1 i ∧
    (grout.send f x i).2 j = (grout.send f x j).2 i := by
  suffices h : (slot j).comp (proj i) (grout.send f x) =
      (slot i).comp (proj j) (grout.send f x) from
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hi := (Mode.range reach).tank.int (grout.cont_note hf.trim.cont x)
  rw [← Wavelet.act_send,Wavelet.act,grout.play_integral _ hf.trim.cont,
    ← integral_comp_comm _ hi, ← integral_comp_comm _ hi]
  exact integral_congr_ae (.of_forall fun _ => Grout.sym ..)

lemma grout_row (hf : Fine f) (x : V 4) (i : Fin 4) :
    grout.send f x i = (root.coord i).send f x :=
  (congrFun (grout.act_map (.range reach) (root.coord i) (.id ℝ HP) (proj i)
    (fun _ _ => (Grout.density ..).symm) hf) x).symm

lemma grout_div (h : Span) (hf : Quiet f) :
    Set.EqOn (edge₃ (grout.send f)) f slab := by
  intro x hx
  rw [edge₃,d₃, sum4]
  have he : (∑ i, parts (grout.send f) x i i) = f x := by
    simp only [parts, ← grout.send_pd hf, grout_row (hf.toFine.pd _)]
    simp only [Wavelet.send]
    rw [root.div_run hf reach_pos.le, root.skim_reach h f hx, Wavelet.skim,
      Grout.root_zero, hf.trim_ge hx.1, sub_zero]
  rwa [Fin.sum_univ_four] at he

end

/-!
# Cartan homotopy

In the concrete CEFE convention for exterior differentiation.
-/

section
open CEFE.FormCalc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Incidence and contraction tables -/

lemma int₂_apply (i : Fin 4) (x : Two E) (j : Fin 4) :
    int₂ i x j = x.get i j := by
  fin_cases i <;> fin_cases j <;> rfl

private def third (x : Tri E) : Fin 4 → Two E :=
  row4
    (0, row3 (-x 1) (-x 2) (-x 3))
    (row3 0 (x 3) (-x 2), row3 (x 0) 0 0)
    (row3 (-x 3) 0 (x 1), row3 0 (x 0) 0)
    (row3 (x 2) (-x 1) 0, row3 0 0 (x 0))

private lemma int₃_eq (i : Fin 4) (x : Tri E) : int₃ i x = third x i := by
  apply Prod.ext <;> funext j <;> fin_cases i <;> fin_cases j <;> rfl

lemma int₄_apply (i : Fin 4) (x : E) (j : Fin 4) : int₄ i x j = if j=i then x else 0 := by
  change (if j=i then ContinuousLinearMap.id ℝ E else 0) x = _
  split <;> rfl

lemma cliff₁ (i : Fin 4) (p : Frm (Frm E)) :
    alt₀ (fun j => int₁ i (p j)) + int₂ i (alt₁ p) = p i := by
  funext j
  rw [Pi.add_apply,int₂_apply,alt₁_eq,get_d₁]
  exact add_sub_cancel _ _

private lemma forall3 (p : Fin 3 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl
private lemma forall4 (p : Fin 4 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

lemma cliff₂ (i : Fin 4) (p : Frm (Two E)) :
    alt₁ (fun j => int₂ i (p j)) + int₃ i (alt₂ p) = p i := by
  rw [alt₁_eq,int₃_eq,alt₂_eq,show (fun j => int₂ i (p j)) = (fun j => (p j).get i)
    from funext fun _ => funext fun _ => int₂_apply ..]
  apply Prod.ext <;> apply funext <;> revert i <;> simp only [forall3,forall4] <;>
    dsimp [third,d₁,d₂,two,tail,cyc,tri,Two.get,CEFE.join,row3,row4]
  all_goals repeat' apply And.intro
  all_goals abel

lemma cliff₃ (i : Fin 4) (p : Frm (Tri E)) :
    alt₂ (fun j => int₃ i (p j)) + int₄ i (alt₃ p) = p i := by
  funext j
  simp only [Pi.add_apply,int₃_eq,int₄_apply,alt₂_eq,alt₃_eq]
  revert i j
  simp only [forall4]
  dsimp [third,d₂,d₃,sum4,cyc,tri,Two.get,CEFE.join,row3,row4]
  repeat' apply And.intro
  all_goals abel

lemma cliff₄ (i : Fin 4) (p : Frm E) :
    alt₃ (fun j => int₄ i (p j)) = p i := by
  have he (a : Frm E) : sum4 a = ∑ j, a j := (Fin.sum_univ_four _).symm
  simp only [alt₃_eq,d₃,he,int₄_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma int₁₂ (i j : Fin 4) (a : Two E) : int₁ i (int₂ j a) = -int₁ j (int₂ i a) := by
  change int₂ j a i = -int₂ i a j
  rw [int₂_apply,int₂_apply]
  exact Two.get_flip ..

lemma int₂₃ (i j : Fin 4) (a : Tri E) : int₂ i (int₃ j a) = -int₂ j (int₃ i a) := by
  funext k
  rw [Pi.neg_apply,int₂_apply,int₂_apply,int₃_eq,int₃_eq]
  revert i j k
  simp only [forall4]
  dsimp [third,Two.get,CEFE.join,row3,row4]
  simp only [neg_zero,neg_neg,true_and]

lemma int₃₄ (i j : Fin 4) (a : E) : int₃ i (int₄ j a) = -int₃ j (int₄ i a) := by
  have he k : int₄ k a = fun l => if l=k then a else 0 := funext fun _ => int₄_apply ..
  rw [int₃_eq,int₃_eq,he,he]
  apply Prod.ext <;> apply funext <;> revert i j <;> simp only [forall4,forall3] <;>
    dsimp [third,row3,row4] <;> simp only [neg_zero,neg_neg,true_and]

/-! ## First-order constant coefficient operators -/

variable [FiniteDimensional ℝ E] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

def extD (d : Frm E →ₗ[ℝ] F) (f : Fld E) := fun x => d (parts f x)

variable (d : Frm E →ₗ[ℝ] F) {f g : Fld E}

protected lemma Fine.extD (hf : Fine f) : Fine (extD d f) :=
  hf.parts.lin d.toContinuousLinearMap

protected lemma Quiet.extD [Setup] [UIdx] (hf : Quiet f) : Quiet (extD d f) :=
  hf.parts.lin d.toContinuousLinearMap

protected lemma Family.extD [Setup] {f : Par → Fld E} (hf : Family f) :
    Family (fun p => extD d (f p)) :=
  hf.parts.lin d.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
lemma extD_congr (hf : Fine f) (hg : Fine g) {s} (hs : UniqueDiffOn ℝ s)
    (h : Set.EqOn f g s) : Set.EqOn (extD d f) (extD d g) s :=
  fun _ hx => congrArg d (funext fun i => hf.eq_pd hg hs h i hx)

lemma extD_pds (hf : Fine f) (l : Word) :
    extD d (pds l f) = pds l (extD d f) := by
  unfold extD
  rw [hf.parts.pdsMap d.isLinear, hf.pdsParts]

omit [FiniteDimensional ℝ E] in
lemma extD_add (hf : Fine f) (hg : Fine g) :
    extD d (f+g) = extD d f + extD d g := by
  funext x
  simp only [extD,Pi.add_apply,← map_add]
  exact congrArg d (funext fun _ => pd_add (hf.diff x) (hg.diff x))

omit [FiniteDimensional ℝ E] in
lemma extD_sub (hf : Fine f) (hg : Fine g) :
    extD d (f-g) = extD d f - extD d g := by
  funext x
  simp only [extD,Pi.sub_apply,← map_sub]
  exact congrArg d (funext fun _ => pd_sub (hf.diff x) (hg.diff x))

variable [Setup] [UIdx]

lemma brick_parts (m : Mode) (i : Fin 4) (hf : Quiet f) :
    (brick i).act m (parts f) = parts ((brick i).act m f) := by
  funext x j
  exact (congrFun (brick_act_lin m i (.proj j) hf.toFine.parts) x).symm.trans
    (congrFun ((brick i).act_pd m hf j) x)

lemma brick_extD [FiniteDimensional ℝ F] (m : Mode) (i : Fin 4) (hf : Quiet f) :
    (brick i).act m (extD d f) = extD d ((brick i).act m f) :=
  (brick_act_lin m i d.toContinuousLinearMap hf.toFine.parts).trans (by
    rw [brick_parts m i hf]
    rfl)

end

/-! ## Cartan identities -/

section
variable [Setup] [UIdx] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {f : Fld E}

omit [FiniteDimensional ℝ G] in
private lemma left (c : Fin 4 → E →L[ℝ] F) (d : Frm F →ₗ[ℝ] G)
    (m : Mode) (hf : Quiet f) (x : V 4) :
    extD d ((contract c).act m f) x =
      ∑ i, d (fun j => c i (parts ((brick i).act m f) x j)) := by
  rw [extD, ← map_sum]
  refine congrArg d (funext fun j => ?_)
  rw [Finset.sum_apply]
  simp only [parts,← Wavelet.act_pd _ m hf,contract_act _ _ (hf.toFine.pd _)]

private lemma right (d : Frm E →ₗ[ℝ] F) (c : Fin 4 → F →L[ℝ] G)
    (m : Mode) (hf : Quiet f) (x : V 4) :
    (contract c).act m (extD d f) x =
      ∑ i, c i (d (parts ((brick i).act m f) x)) := by
  simp only [contract_act _ _ (hf.toFine.extD d),brick_extD d _ _ hf]
  rfl

private lemma cartan
    (a : Frm F →ₗ[ℝ] E) (d : Frm E →ₗ[ℝ] G)
    (c : Fin 4 → E →L[ℝ] F) (b : Fin 4 → G →L[ℝ] E)
    (h : ∀ i (p : Frm E), a (fun j => c i (p j)) + b i (d p) = p i)
    (m : Mode) (hf : Quiet f) (x : V 4) :
    extD a ((contract c).act m f) x + (contract b).act m (extD d f) x =
      ∑ i, (brick i).act m (pd i f) x := by
  rw [left c a m hf, right d b m hf, ← Finset.sum_add_distrib]
  simp only [h]
  simp only [parts,Wavelet.act_pd _ m hf]

section
omit [FiniteDimensional ℝ E] [Setup] [UIdx]
lemma edge₀_eq : (edge₀ (E := E)) = extD alt₀ := rfl
lemma edge₁_eq : (edge₁ (E := E)) = extD alt₁ := rfl
lemma edge₂_eq : (edge₂ (E := E)) = extD alt₂ := rfl
lemma edge₃_eq : (edge₃ (E := E)) = extD alt₃ := rfl
end
lemma cartan_act₀ (m : Mode) (hf : Quiet f) (x : V 4) :
    H₁.act m (edge₀ f) x = ∑ i, (brick i).act m (pd i f) x :=
  (right alt₀ int₁ m hf x).trans (by simp only [Wavelet.act_pd _ m hf]; rfl)

lemma cartan_act₄ (m : Mode) (hf : Quiet f) (x : V 4) :
    edge₃ (H₄.act m f) x = ∑ i, (brick i).act m (pd i f) x := by
  rewrite [edge₃_eq,H₄,left _ _ m hf]
  simp only [cliff₄]
  simp only [parts,Wavelet.act_pd _ m hf]

lemma cartan_act₁ {f : Fld (Frm E)} (m : Mode) (hf : Quiet f) (x : V 4) :
    edge₀ (H₁.act m f) x + H₂.act m (edge₁ f) x =
      ∑ i, (brick i).act m (pd i f) x := by
  rewrite [edge₀_eq,edge₁_eq,H₁,H₂]
  exact cartan _ _ _ _ cliff₁ m hf x

lemma cartan_act₂ {f : Fld (Two E)} (m : Mode) (hf : Quiet f) (x : V 4) :
    edge₁ (H₂.act m f) x + H₃.act m (edge₂ f) x =
      ∑ i, (brick i).act m (pd i f) x := by
  rewrite [edge₁_eq,edge₂_eq,H₂,H₃]
  exact cartan _ _ _ _ cliff₂ m hf x

lemma cartan_act₃ {f : Fld (Tri E)} (m : Mode) (hf : Quiet f) (x : V 4) :
    edge₂ (H₃.act m f) x + H₄.act m (edge₃ f) x =
      ∑ i, (brick i).act m (pd i f) x := by
  rewrite [edge₂_eq,edge₃_eq,H₃,H₄]
  exact cartan _ _ _ _ cliff₃ m hf x

end

section
variable [Setup] [UIdx]

lemma cartan₀ {f : Fld E} (h : Span) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    H₁.send (edge₀ f) x = f x := by
  simp only [← Wavelet.act_send, cartan_act₀ _ hf]
  simp only [Wavelet.act_send, brick_send h hf hx]

lemma cartan₁ {f : Fld (Frm E)} (h : Span) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₀ (H₁.send f) x + H₂.send (edge₁ f) x = f x := by
  simp only [← Wavelet.act_send, cartan_act₁ _ hf]
  simp only [Wavelet.act_send, brick_send h hf hx]

lemma cartan₂ {f : Fld (Two E)} (h : Span) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₁ (H₂.send f) x + H₃.send (edge₂ f) x = f x := by
  simp only [← Wavelet.act_send, cartan_act₂ _ hf]
  simp only [Wavelet.act_send, brick_send h hf hx]

lemma cartan₃ {f : Fld (Tri E)} (h : Span) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₂ (H₃.send f) x + H₄.send (edge₃ f) x = f x := by
  simp only [← Wavelet.act_send, cartan_act₃ _ hf]
  simp only [Wavelet.act_send, brick_send h hf hx]

lemma cartan₄ {f : Fld E} (h : Span) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₃ (H₄.send f) x = f x := by
  simp only [← Wavelet.act_send, cartan_act₄ _ hf]
  simp only [Wavelet.act_send, brick_send h hf hx]

lemma cartan_run₀ {f : Fld E} {R : ℝ} (hr : 0 ≤ R) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    H₁.run R (edge₀ f) x = f x - muff.skim R f x := by
  simp only [← Wavelet.act_range, cartan_act₀ _ hf]
  simp only [Wavelet.act_range, brick_run hr hf hx]

lemma cartan_run₁ {f : Fld (Frm E)} {R : ℝ} (hr : 0 ≤ R) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₀ (H₁.run R f) x + H₂.run R (edge₁ f) x = f x - muff.skim R f x := by
  simp only [← Wavelet.act_range, cartan_act₁ _ hf]
  simp only [Wavelet.act_range, brick_run hr hf hx]

lemma cartan_run₂ {f : Fld (Two E)} {R : ℝ} (hr : 0 ≤ R) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₁ (H₂.run R f) x + H₃.run R (edge₂ f) x = f x - muff.skim R f x := by
  simp only [← Wavelet.act_range, cartan_act₂ _ hf]
  simp only [Wavelet.act_range, brick_run hr hf hx]

lemma cartan_run₃ {f : Fld (Tri E)} {R : ℝ} (hr : 0 ≤ R) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₂ (H₃.run R f) x + H₄.run R (edge₃ f) x = f x - muff.skim R f x := by
  simp only [← Wavelet.act_range, cartan_act₃ _ hf]
  simp only [Wavelet.act_range, brick_run hr hf hx]

lemma cartan_run₄ {f : Fld E} {R : ℝ} (hr : 0 ≤ R) (hf : Quiet f)
    {x : V 4} (hx : x ∈ slab) :
    edge₃ (H₄.run R f) x = f x - muff.skim R f x := by
  simp only [← Wavelet.act_range, cartan_act₄ _ hf]
  simp only [Wavelet.act_range, brick_run hr hf hx]

end

/-! ## Square zero -/

section
variable [Setup] [UIdx]

omit [FiniteDimensional ℝ E] in
private lemma twice {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (c : Fin 4 → E →L[ℝ] F) (b : Fin 4 → F →L[ℝ] G)
    (h : ∀ i j a, b i (c j a) = -b j (c i a))
    {f : Fld E} {m : Mode} (hm : 0 ≤ m.radius) (hf : Quiet f) :
    (contract b).act m ((contract c).act m f) = 0 := by
  refine (contract c).act_antisym (contract b) hm (fun v w a => ?_) hf
  simp only [contract,sum_apply,smul_apply,map_sum,map_smul,Finset.smul_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [h,smul_neg,smul_neg,smul_comm]

lemma twice_act₁ {f : Fld (Two E)} {m : Mode} (hm : 0 ≤ m.radius) (hf : Quiet f) :
    H₁.act m (H₂.act m f) = 0 := by
  rewrite [H₁,H₂]
  exact twice _ _ int₁₂ hm hf

lemma twice₁ {f : Fld (Two E)} (hf : Quiet f) :
    H₁.send (H₂.send f) = 0 := by
  simp only [← Wavelet.act_send]
  exact twice_act₁ reach_pos.le hf

lemma twice_act₂ {f : Fld (Tri E)} {m : Mode} (hm : 0 ≤ m.radius) (hf : Quiet f) :
    H₂.act m (H₃.act m f) = 0 := by
  rewrite [H₂,H₃]
  exact twice _ _ int₂₃ hm hf

lemma twice₂ {f : Fld (Tri E)} (hf : Quiet f) :
    H₂.send (H₃.send f) = 0 := by
  simp only [← Wavelet.act_send]
  exact twice_act₂ reach_pos.le hf

lemma twice_act₃ {f : Fld E} {m : Mode} (hm : 0 ≤ m.radius) (hf : Quiet f) :
    H₃.act m (H₄.act m f) = 0 := by
  rewrite [H₃,H₄]
  exact twice _ _ int₃₄ hm hf

lemma twice₃ {f : Fld E} (hf : Quiet f) :
    H₃.send (H₄.send f) = 0 := by
  simp only [← Wavelet.act_send]
  exact twice_act₃ reach_pos.le hf

end

omit [FiniteDimensional ℝ E] in
lemma dd₀ {f : Fld E} (hf : Fine f) : edge₁ (edge₀ f) = 0 := by
  rewrite [edge₁_eq]
  exact funext fun _ => (HasD.dd0 (hf.low (n := 2))).val

lemma dd₁ {f : Fld (Frm E)} (hf : Fine f) : edge₂ (edge₁ f) = 0 := by
  rewrite [edge₂_eq]
  exact funext fun _ => (HasD.dd1 (hf.low (n := 2))).val

lemma dd₂ {f : Fld (Two E)} (hf : Fine f) : edge₃ (edge₂ f) = 0 := by
  rewrite [edge₃_eq]
  exact funext fun _ => (HasD.dd2 (hf.low (n := 2))).val

/-! ## Regularity of exterior derivatives -/

protected lemma Fine.edge₀ {f : Fld E} (hf : Fine f) : Fine (edge₀ f) := by
  rewrite [edge₀_eq]
  exact hf.extD _

protected lemma Quiet.edge₀ [Setup] [UIdx] {f : Fld E} (hf : Quiet f) : Quiet (edge₀ f) := by
  rewrite [edge₀_eq]
  exact hf.extD _

protected lemma Family.edge₀ [Setup] {f : Par → Fld E} (hf : Family f) :
    Family (fun p => edge₀ (f p)) := by
  rewrite [edge₀_eq]
  exact hf.extD _

protected lemma Fine.edge₁ {f : Fld (Frm E)} (hf : Fine f) : Fine (edge₁ f) := by
  rewrite [edge₁_eq]
  exact hf.extD _

protected lemma Quiet.edge₁ [Setup] [UIdx] {f : Fld (Frm E)} (hf : Quiet f) : Quiet (edge₁ f) := by
  rewrite [edge₁_eq]
  exact hf.extD _

protected lemma Family.edge₁ [Setup] {f : Par → Fld (Frm E)} (hf : Family f) :
    Family (fun p => edge₁ (f p)) := by
  rewrite [edge₁_eq]
  exact hf.extD _

protected lemma Fine.edge₂ {f : Fld (Two E)} (hf : Fine f) : Fine (edge₂ f) := by
  rewrite [edge₂_eq]
  exact hf.extD _

protected lemma Quiet.edge₂ [Setup] [UIdx] {f : Fld (Two E)} (hf : Quiet f) : Quiet (edge₂ f) := by
  rewrite [edge₂_eq]
  exact hf.extD _

protected lemma Family.edge₂ [Setup] {f : Par → Fld (Two E)} (hf : Family f) :
    Family (fun p => edge₂ (f p)) := by
  rewrite [edge₂_eq]
  exact hf.extD _

protected lemma Fine.edge₃ {f : Fld (Tri E)} (hf : Fine f) : Fine (edge₃ f) := by
  rewrite [edge₃_eq]
  exact hf.extD _

protected lemma Quiet.edge₃ [Setup] [UIdx] {f : Fld (Tri E)} (hf : Quiet f) : Quiet (edge₃ f) := by
  rewrite [edge₃_eq]
  exact hf.extD _

protected lemma Family.edge₃ [Setup] {f : Par → Fld (Tri E)} (hf : Family f) :
    Family (fun p => edge₃ (f p)) := by
  rewrite [edge₃_eq]
  exact hf.extD _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
