module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDiffeo
import Mathlib.MeasureTheory.Integral.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP
import Mathlib.MeasureTheory.Function.Floor

/-!
# Proofs for torus and cylinder transfer

The packet argument is dual: pullbacks by our changes of variables
preserve speed directly; testing for a much lower frequency,
we transfer by the transpose. It preserves speed as well; thus
the pairing is negligible by spectral separation.

For tariffs we transfer on slices, using boundedness of the same
kind of pullback on spatial ℓ².

This covers shear and also transitions between films. To move
between one film and the cylinder we use transition between the
film and individual shells; at most subpower many shells can
participate.

At the end, we also prove the LP stencil estimate used on the torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

noncomputable section

section
namespace Fording

open Ultra Micro Cyl Filter MeasureTheory
open scoped FastInstances FastInstances.Normed

variable {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A p : Hy ℝ} {b : Budget} {α : Prop}

/-! ## Packet duality -/

theorem nice_osc {p : Hy ℝ} {b : Budget} (hp : Ev (p ≠ 0))
    {k : Hy (Λ n)} (hk : ‖freq k‖ ≲[b] p) :
    Nice b p 1 (osc k) := by
  refine fun x => .of_pds hp (fun _ => .of_forall (contDiff_osc _).contDiffAt) fun l => ?_
  simp only [pds_osc, norm_mul, norm_osc, mul_one, one_mul]
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_diffWord ..))) (hk.pow _)

section
variable [Freq] [PacketAPI] [FiniteDimensional ℝ E]
  {f g : Hy (V n → E)}

theorem dual (hf : Bundle α p f) (hp : Scale p)
    (hper : Ev (TPer g))
    (hfwd : ∀ U : Hy ℝ, Nice subpow p U f → Nice subpow p U g)
    (hadj : ∀ (q : Hy ℝ) (v : Hy (V n → ℂ)), Scale q → Nice subpow q 1 v →
      Ev (TPer v) → Ev (Continuous v) →
      ∃ w : Hy (V n → ℂ), Nice subpow q 1 w ∧ Ev (TPer w) ∧
        ∀ B : ℂ →L[ℝ] E →L[ℝ] ℂ,
        Ev ((∫ x, B (v x) (g x) ∂tvol) = ∫ x, B (w x) (f x) ∂tvol)) :
    Bundle α p g := by
  obtain ⟨U, hU, h⟩ := hf.low.speed hp
  have hg : Low p g := Speed.low ⟨U, hU, hfwd U h⟩ hp hper
  refine ⟨hg, fun a hi => ⟨hg.reg, fun k hk => ⟨hg.spect hk, ?_⟩⟩⟩
  let q : Hy ℝ := max 1 ‖freq k‖
  have hq : Scale q :=
    ⟨.of_forall (lt_of_lt_of_le zero_lt_one (le_max_left ..)),
     .of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..)),
     (hp.lower.max (hg.spect hk)).trans hp.upper⟩
  obtain ⟨w, hn, hw, he⟩ := hadj q (osc (-k)) hq (nice_osc hq.tame.nz (by
    simp only [freq_neg, norm_neg]
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))))
    (.of_forall (tper_osc _)) (.of_forall (continuous_osc _))
  have hw' : Low q w := Speed.low ⟨1, .one, hn⟩ hq hw
  obtain ⟨L, hL⟩ := hk
  let B : ℂ →L[ℝ] E →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (.id ℝ ℂ) L
  have hdc : Spect (fun x => B (w x) (f x)) 0 := by
    refine ⟨.id ℝ ℂ, fun hu => hL ?_⟩
    change Tiny ‖analyze (fun x => B (w x) (f x)) 0‖ at hu
    have he' : Ev (analyze (L ∘ g) k = analyze (fun x => B (w x) (f x)) 0) := by
      filter_upwards [he B, hg.reg.cont, (hw'.reg.bilinear B hf.low.reg).cont] with _ e h1 h2
      rw [analyze_eq (integrable_tvol (L.continuous.comp h1)), analyze_eq (integrable_tvol h2)]
      simp only [neg_zero, osc_zero, one_mul]
      exact e
    fgrow [he'.mono (fun e => congrArg norm e), hu]
  obtain ⟨l, hw0, hf0⟩ := hdc.bilinear B hw'.reg hf.low.reg
  have hv := (hf.packet a hi).spect hf0
  simp only [zero_sub, freq_neg, norm_neg] at hv
  have hu := hv.2.trans (hw'.spect hw0)
  have hm : Ev (q = 1 ∨ q = ‖freq k‖) := .of_forall (max_choice ..)
  rcases ev_or.mp hm with he|he
  · fgrow [he, hu, hi.large]
  · fgrow [he, hu]

end

variable {I : Hy Type} [Testable I] {ι : Type} [Fintype ι]

theorem cost_by_op [Freq] [PacketAPI] {t : Tariff b I}
    {f g : Family (I → V n → ι → ℂ)} {T : Hy (Op (Λ n) (Λ n))}
    (hf : t.FieldCost f A) (hT : OBd b 1 1 T 1)
    (he : ∀ (i : Family I) (j : ι),
      Ev (T (analyze (fun x => f i x j)) = analyze (fun x => g i x j))) :
    t.FieldCost g A :=
  Tariff.fieldCost_iff.mpr ⟨hf.nz, fun j =>
    ((hf.component j).map₁ hT).congr (Pay.family_ext fun i => he i j)⟩

/-! ## Periodic time shear -/

section
open Set

-- cf RigM.Spaces.WaveAPI

abbrev qvol : Measure ℝ := volume.restrict (Icc 0 1)

lemma volume_tx : MeasurePreserving (txCLE n) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have e : ⇑(txCLE n) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    ext z i
    change Fin.cons (α := fun _ => ℝ) z.1 z.2 i = Fin.insertNth (α := fun _ => ℝ) 0 z.1 z.2 i
    simp
  rw [e]
  exact h

lemma tvol_tx : MeasurePreserving (txCLE n) (qvol.prod tvol) tvol := by
  have e : txCLE n ⁻¹' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨h, g⟩
      exact ⟨⟨h 0, g 0⟩, fun i => h i.succ, fun i => g i.succ⟩
    · rintro ⟨⟨h, g⟩, h', g'⟩
      constructor <;> intro i <;> cases i using Fin.cases
      · exact h
      · exact h' _
      · exact g
      · exact g' _
  unfold qvol tvol
  rw [Measure.prod_restrict, ← e]
  exact volume_tx.restrict_preimage measurableSet_Icc

theorem int_tx {f : V (n+1) → E} (hf : Continuous f) :
    (∫ y, f y ∂tvol) = ∫ x, (∫ t, f (tx t x) ∂qvol) ∂tvol := by
  rw [← tvol_tx.integral_comp (txCLE n).toHomeomorph.measurableEmbedding f]
  have h := integrable_tvol hf
  exact integral_prod_symm _ ((tvol_tx.integrable_comp h.aestronglyMeasurable).mpr h)

open intervalIntegral in
theorem int_shift {f : ℝ → E} (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t) (a : ℝ) :
    (∫ t, f (t + a) ∂qvol) = ∫ t, f t ∂qvol := by
  have h := integral_comp_add_right (a := 0) (b := a) f 1
  simp only [hp, zero_add, add_comm a (1 : ℝ)] at h
  simp only [qvol, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_comp_add_right, zero_add]
  apply add_left_cancel (a := (∫ t in 0..a, f t))
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),
    h, add_comm (∫ t in 1..1+a, f t),
    integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]

theorem int_shear {f : V (n+1) → E} {ϕ : V n → ℝ}
    (hf : Continuous f) (hp : TPer f) (hϕ : Continuous ϕ) :
    (∫ y, f (shear ϕ y) ∂tvol) = ∫ y, f y ∂tvol := by
  rw [int_tx (hf.comp' (continuous_shear hϕ)), int_tx hf]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [shear_tx]
  refine int_shift (f := fun t => f (tx t x))
    (hf.comp ((txCLE n).continuous.comp (continuous_id.prodMk continuous_const))) ?_ _
  intro t
  let k : Λ (n+1) := Pi.single 0 1
  have h : tx (t+1) x = tx t x + grid k := by
    ext i
    cases i using Fin.cases <;> simp [grid, k]
  rw [h]
  exact hp _ _

def shearAnalyze (ϕ : V n → ℝ) : (V (n+1) → ℂ) →ₗ[ℂ] Arr (Λ (n+1)) :=
  analyze.comp (show (V (n+1) → ℂ) →ₗ[ℂ] (V (n+1) → ℂ) from
    { toFun := fun f => f ∘ shear ϕ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

def shearOp (ϕ : V n → ℝ) : Op (Λ (n+1)) (Λ (n+1)) :=
  freqTransfer synth (shearAnalyze ϕ)

theorem shear_op {ϕ : V n → ℝ} (hϕ : Continuous ϕ) :
    Bd 1 1 (shearOp ϕ) 1 ∧
    ∀ f, TPer f → Continuous f → shearOp ϕ (analyze f) = analyze (f ∘ shear ϕ) := by
  refine freqTransfer_cont (T := shearAnalyze ϕ) ?_
  intro f hp hc r h
  have hi := int_shear (hc.norm.pow 2) (hp.map (fun z => ‖z‖ ^ 2)) hϕ
  simp only [Pi.pow_apply] at hi
  rw [ball_analyze_iff (memLp_tvol hc _), ← hi] at h
  rw [one_mul]
  exact (ball_analyze_iff (memLp_tvol (hc.comp (continuous_shear hϕ)) _)).mpr h

variable [Freq] [PacketAPI] {ϕ : Hy (V n → ℝ)}

theorem cost_shear {t : Tariff b I} {f : Family (I → V (n+1) → ι → ℂ)}
    (h : t.FieldCost f A)
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hp : ∀ i : Family I, Ev (TPer (f i))) (hϕ : Ev (Continuous ϕ)) :
    t.FieldCost (fun i => f i ∘ shear ϕ) A := by
  refine cost_by_op (T := shearOp ϕ) h ?_ ?_
  · exact ⟨1, hϕ.mono (fun g => (shear_op g).1), .rfl⟩
  · intro i j
    filter_upwards [hp i, hc i, hϕ] with _ hp hc g
    exact (shear_op g).2 _ (hp.map (· j)) ((continuous_apply j).comp hc)

theorem bundle_shear [FiniteDimensional ℝ E] {f : Hy (V (n+1) → E)}
    (h : Bundle α p f) (hp : Scale p)
    (hϕ : Nice subpow 1 1 ϕ) (hper : Ev (TPer ϕ)) :
    Bundle α p (f ∘ shear ϕ) := by
  have per := h.low.reg.per
  refine dual h hp ((per.and hper).mono (fun hh => tPer_shear hh.1 hh.2))
    (fun _ hn => hn.comp_shear hp.lower hϕ) ?_
  intro q v hq hv pv cv
  refine ⟨v ∘ shear (-ϕ), hv.comp_shear hq.lower hϕ.neg,
    (pv.and hper).mono (fun hh => tPer_shear hh.1 hh.2.neg), fun B => ?_⟩
  filter_upwards [pv, cv, per, h.low.reg.cont, hper, hϕ.cd (.of_forall one_ne_zero) 0]
    with _ pv cv pf cf hper hϕ
  have pw := tPer_shear pv hper.neg
  rw [← int_shear (f := fun x => B ((v ∘ shear (-ϕ)) x) (f x)) ?_ ?_ hϕ.continuous]
  · simp only [Function.comp_apply, shear_neg_shear]
  · exact (B.continuous.comp (cv.comp (continuous_shear hϕ.continuous.neg))).clm_apply cf
  · intro x k; beta_reduce; rw [pw, pf]

end

/-! ## Film transitions -/

theorem jet_det {φ : Hy (V n → V n)} {x : Hy (V n)}
    (h : AllJetAt b 1 φ x) :
    AllJetAt b 1 (fun y => (jacmat φ y).det) x := by
  simp only [Matrix.det_apply', jacmat, Matrix.of_apply]
  apply AllJetAt.sum
  intro σ _
  have prod (s : Finset (Fin n)) : AllJetAt b 1 (fun y => ∏ i ∈ s, pd i φ y (σ i)) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const (.const _)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      simpa only [one_mul] using ((h.pd i).apply (σ i)).mul ih
  refine (AllJetAt.mul (AllJetAt.const (.const _)) (prod _)).mono ?_
  simp only [one_mul]
  exact .rfl

theorem jet_abs {f : Hy (V n → ℝ)} {x : Hy (V n)}
    (h : AllJetAt b 1 f x) (hne : Ev (f x ≠ 0)) :
    AllJetAt b 1 (fun y => |f y|) x := by
  have hc := (h 0).cd
  rcases ev_or.mp (hne.mono lt_or_gt_of_ne) with hx|hx
  · refine h.neg.congr ((hx.and hc).mono fun hh => ?_)
    exact (hh.2.continuousAt.eventually (gt_mem_nhds hh.1)).mono fun _ => abs_of_neg
  · refine h.congr ((hx.and hc).mono fun hh => ?_)
    exact (hh.2.continuousAt.eventually (lt_mem_nhds hh.1)).mono fun _ => abs_of_pos

def route (d e : Film) := e.coords ∘ d.phys

def gate (d e : Film) (y : V 4) := d.cut y * e.cut (route d e y)

section
variable [Freq] {d e : Hy Film} (hd : Film.Good d) (he : Film.Good e)
include hd he

theorem inverse : Ev (Function.LeftInverse (route e d) (route d e)) := by
  filter_upwards [hd.left, he.right] with _ h g y
  unfold route
  rw [Function.comp_apply, Function.comp_apply, g, h]

theorem gate_route : Ev (∀ y, gate e d (route d e y) = gate d e y) := by
  filter_upwards [inverse hd he] with _ h y
  unfold gate
  rw [h, mul_comm]

theorem cd : Ev (ContDiff ℝ 1 (route d e)) := by
  filter_upwards [he.cd_coords 1, hd.cd_phys 1] with _ h g
  exact h.comp g

omit he in
theorem short : Ev (Short (gate d e)) :=
  hd.screen.short.mono fun h => h.of_vanish (fun y hy => by rw [gate, hy, zero_mul])

variable [Later]

theorem jet {x : Hy (V 4)} (hx : Ev (x ∈ tsupport (gate d e))) :
    AllJetAt subpow 1 (route d e) x := by
  have h : Ev (x ∈ tsupport d.cut) := hx.mono fun hy => tsupport_mul_subset_left hy
  have k : Ev (route d e x ∈ tsupport e.cut) := by
    filter_upwards [hx, cd hd he] with _ hy hc
    exact tsupport_comp_subset_preimage e.cut hc.continuous (tsupport_mul_subset_right hy)
  exact NiceAt.one_iff.mp (hd.pre_phys le_rfl .rfl h (he.coords_soft k))

theorem nice : Nice subpow 1 1 (gate d e) := by
  have hk := he.pushed_cut.mono_budget sharp_le
  have hn := hd.screen.nice.mask fun y hy =>
    hd.pre_phys le_rfl .rfl hy (hk.niceAt (hd.phys_ne hy))
  simp only [one_mul] at hn
  exact hn

theorem change :
    Ev (MaskChange 0 Set.univ Set.univ (route d e) (route e d) (gate d e)) := by
  filter_upwards [cd hd he, cd he hd, inverse hd he, inverse he hd,
    (nice hd he).cd (.of_forall one_ne_zero) 0, short (e := e) hd]
    with _ h1 h2 h3 h4 h5 h6
  exact .global h1 h2 h3 h4 h5.continuous h6

omit he [Later] in
theorem pull_eq (f : Hy (V 4 → E)) :
    Ev (d.pull (e.push f) = pullMask (route d e) (gate d e) f) := by
  filter_upwards [short (e := e) hd] with _ hs
  have h : Short (fun y => gate d e y • f (route d e y)) :=
    hs.of_vanish (fun y hy => by rw [hy, zero_smul])
  rw [Film.pull_def, pullMask, h.periodSum_eq]
  simp only [Film.push_apply, gate, route, Function.comp_apply, mul_smul]

/-- The transpose applied to an input of controlled speed. -/
theorem adj_nice {f : Hy (V 4 → ℂ)} (hf : Nice subpow p 1 f) (hp : Scale p) :
    Nice subpow p 1
      (pullMask (route e d) (adjMask Set.univ (route e d) (gate d e)) f) := by
  let g : Hy (V 4 → ℂ) := fun y => |(jacmat (route e d) y).det| • f (route e d y)
  have one : Ev ((1:ℝ) ≠ 0) := .of_forall one_ne_zero
  have hg (x : Hy (V 4)) (hx : Ev (x ∈ tsupport (gate e d))) : NiceAt subpow p 1 g x := by
    have hj := jet he hd hx
    have hdet := (NiceAt.one_iff.mpr (jet_abs (jet_det hj)
      ((change hd he).mono fun h => h.det_ne (Set.mem_univ x)))).mono_freq one hp.lower
    have hy : NiceAt subpow p 1 (f ∘ route e d) x := by
      suffices NiceAt subpow (p/1) 1 (f ∘ route e d) x by simpa only [div_one]
      exact NiceAt.change (by simpa only [div_one] using hf _) one one hp.lower
        (by simpa only [div_one] using (NiceAt.one_iff.mpr hj).center)
    simpa only [one_mul, g, Function.comp_apply] using hdet.smul hy
  have hs : Ev (Short (fun y => gate e d y • g y)) :=
    (short he).mono fun h => h.of_vanish fun y hy => by rw [hy, zero_smul]
  have hn := (((nice he hd).mono_freq one hp.lower).mask hg).wrap hs
  simp only [one_mul] at hn
  apply hn.congr
  filter_upwards [hs, gate_route he hd] with _ hs hk
  rw [← hs.periodSum_eq, pullMask, MaskChange.adjMask_univ]
  simp only [g, hk, mul_smul, smul_comm (gate e d _)]

theorem transition_bundle [PacketAPI] [FiniteDimensional ℝ E]
    {f : Hy (V 4 → E)} (hf : Bundle α p f) (hp : Scale p) :
    Bundle α p (d.pull (e.push f)) := by
  refine dual hf hp (.of_forall (d.tPer_pull _)) (fun _ h =>
    hd.pull_nice le_rfl hp.lower (he.push_nice le_rfl hp.lower h)) ?_
  intro q v hq hv pv cv
  refine ⟨_, adj_nice hd he hv hq, .of_forall (tper_periodSum _), fun B => ?_⟩
  filter_upwards [change hd he, pv, cv, hf.low.reg.per, hf.low.reg.cont,
    pull_eq (e := e) hd f] with _ h pv cv pf cf hfg
  rw [hfg]
  exact h.adjoint B cv cf pv pf

end

/-! ## Slices of transitions -/

def tick (r : ℝ) := r - ⌊r + 1/2⌋

theorem wrap_time (r : ℝ) (x : V 3) :
    wrap (tx r x) = tx (tick r) (wrap x) := by
  ext i
  cases i using Fin.cases <;> rfl

theorem cd_tx (s : ℝ) : ContDiff ℝ 1 (tx s : V 3 → V 4) :=
  (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)

def track (d e : Film) (s : ℝ) := sp ∘ route d e ∘ tx s

def veil (d e : Film) (s : ℝ) := gate d e ∘ tx s

section
variable {d e : Hy Film} {s t : Hy ℝ}

def Match (d e : Hy Film) (s t : Hy ℝ) : Prop :=
  Ev (∀ x, tx t (track d e s x) = route d e (tx s x))

theorem match_of (hd : Ev d.Level) (he : Ev e.Level)
    (x : Hy (V 3)) (hx : Ev (route d e (tx s x) 0 = t)) :
    Match d e s t := by
  filter_upwards [hd, he, hx] with _ hd he hx y
  have h : route d e (tx s y) 0 = route d e (tx s x) 0 := he.2 _ _ (hd.1 _ _ rfl)
  rw [← hx, ← h]
  exact tx_sp _

variable [Freq] (hd : Film.Good d) (he : Film.Good e)
include hd he

theorem track_cd (s : Hy ℝ) : Ev (ContDiff ℝ 1 (track d e s)) :=
  (cd hd he).mono fun h => (spCLM 3).contDiff.comp (h.comp (cd_tx s))

theorem matched (ld : Ev d.Level) (le : Ev e.Level) (s : Hy ℝ) :
    ∃ t : Hy ℝ, Match d e s t ∧ Match e d t s := by
  let t : Hy ℝ := route d e (tx s 0) 0
  have h := match_of (s := s) (t := t) ld le 0 (.of_forall rfl)
  refine ⟨t, h, match_of le ld (track d e s 0) ?_⟩
  filter_upwards [h, inverse hd he] with _ h k
  rw [h, k]
  exact tx_zero ..

theorem track_inverse (h : Match d e s t) :
    Ev (Function.LeftInverse (track e d t) (track d e s)) := by
  filter_upwards [h, inverse hd he] with _ h k x
  change sp (route e d (tx t _)) = _
  rw [h, k, sp_tx]

theorem veil_track (h : Match d e s t) :
    Ev (∀ x, veil e d t (track d e s x) = veil d e s x) := by
  filter_upwards [h, gate_route hd he] with _ h k x
  unfold veil
  rw [Function.comp_apply, Function.comp_apply, h, k]

omit he in
theorem veil_short (s : Hy ℝ) : Ev (Short (veil d e s)) := by
  filter_upwards [short (e := e) hd] with _ h x hx
  rw [← sp_tx s x]
  exact (norm_sp_le _).trans (h hx)

variable [Later]

theorem track_change (h : Match d e s t) (k : Match e d t s) :
    Ev (MaskChange 0 Set.univ Set.univ (track d e s) (track e d t) (veil d e s)) := by
  filter_upwards [track_cd hd he s, track_cd he hd t,
    track_inverse hd he h, track_inverse he hd k, veil_short (e := e) hd s,
    (nice hd he).cd (.of_forall one_ne_zero) 0] with _ h1 h2 h3 h4 h5 h6
  exact .global h1 h2 h3 h4 (h6.continuous.comp (cd_tx s).continuous) h5

theorem veil_bd (s : Hy ℝ) (x : Hy (V 3)) : veil d e s x ≲ₛ 1 := by
  have h : ‖veil d e s x‖ ≲ₛ 1 :=
    (NiceAt.one_iff.mp (nice hd he (tx s x))).val
  fgrow [h]

theorem veil_det (s : Hy ℝ) (x : Hy (V 3)) :
    (jacmat (track d e s) x).det * veil d e s x ≲ₛ 1 := by
  by_cases hx : Ev (veil d e s x = 0)
  · fgrow [hx]
  have h := jet hd he (x := tx s x)
    ((ev_not.mpr hx).mono fun h => subset_tsupport _ h)
  have hu : AllJetAt subpow 1 (track d e s) x :=
    (NiceAt.one_iff.mp (NiceAt.one_iff.mpr h).slice).map (spCLM 3)
  have hk := (jet_det hu).val
  fgrow [hk, veil_bd hd he s x]

theorem op_bd (hb : subpow ≤ b) (h : Match d e s t) (k : Match e d t s) :
    OBd b 1 1 (pullMaskK (track d e s) (veil d e s)) 1 := by
  obtain ⟨A, hA, hp, h1⟩ := subpow.uniform (fun _ => True)
    (veil d e s) (fun _ => 1) (fun x _ => veil_bd hd he s x)
  obtain ⟨B, hB, hq, h2⟩ := subpow.uniform (fun _ => True)
    (fun x => (jacmat (track e d t) x).det * veil e d t x)
    (fun _ => 1) (fun x _ => veil_det he hd t x)
  refine ⟨√(A*B), ?_, ?_⟩
  · filter_upwards [track_change hd he h k, veil_track hd he h,
      veil_short (e := e) hd s, veil_short (e := d) he t, h1, h2]
      with _ hc hv hs ht h1 h2
    simp only [abs_mul, abs_one, mul_one, true_implies] at h1 h2
    refine hc.bd_short hs (fun x hx => ht (by rwa [hv])) h1 (fun x => ?_)
    rw [← hv x]
    exact h2 _
  · apply Budget.Bound.mono _ hb
    fgrow [hp, hq, subpow.bound_one.mpr hA, subpow.bound_one.mpr hB]

theorem transition_cost [PacketAPI] {τ : Tariff b I} {f : Family (I → V 4 → ι → ℂ)}
    (ld : Ev d.Level) (le : Ev e.Level) (hb : subpow ≤ b)
    (hf : τ.SliceCost f A) (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hp : ∀ i : Family I, Ev (TPer (f i))) :
    τ.SliceCost (fun i => d.pull (e.push (f i))) A := by
  intro r
  let s : Hy ℝ := tick r
  obtain ⟨t, h, k⟩ := matched hd he ld le s
  refine cost_by_op (hf t) (op_bd hd he hb h k) ?_
  intro i j
  filter_upwards [track_change hd he h k, h, veil_short (e := e) hd s, hc i, hp i]
    with _ hu hx hs hc hp
  let g := fun x => f i (tx t x) j
  have cg : Continuous g :=
    (continuous_apply j).comp (hc.comp (cd_tx t).continuous)
  have pg : TPer g := (slicePer hp t).map (· j)
  refine (hu.pullMaskK_analyze pg cg).trans (congrArg _ ?_)
  have hs' : Short (fun x => veil d e s x • g (track d e s x)) :=
    hs.of_vanish fun _ h => by rw [h, zero_smul]
  rw [pullMask, hs'.periodSum_eq]
  funext x
  rw [Film.pull_apply, wrap_time, Film.push_apply]
  change veil d e s (wrap x) • f i (tx t (track d e s (wrap x))) j = _
  rw [hx]
  simp only [Pi.smul_apply, s, veil, gate, route, Function.comp_apply, mul_smul]

end

/-! ## Resolve into shells -/

variable [Freq] {d : Hy Film}

theorem resolve (hd : Film.Good d) :
    ∃ s : Hy (Finset ℤ), ↑s.card ≲ₛ 1 ∧
      Ev (∀ f : V 4 → E,
        ∑ j ∈ s, d.pull ((Film.shell j spotOut).push (spot j f)) = d.pull f) := by
  obtain ⟨s, hs, h⟩ := hd.window
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, hd.away] with _ h ha f
  simp only [Film.shell_push, ← map_sum]
  change d.pull (∑ j ∈ s, putSpot j (spot j f)) = _
  funext y
  rw [Film.pull_apply, Film.pull_apply]
  by_cases hy : d.cut (wrap y) = 0
  · simp only [hy, zero_smul]
  have hw := subset_tsupport _ hy
  simp only [Finset.sum_apply, putSpot_spot, ← Finset.sum_smul]
  rw [spot_sum (ha _ hw), one_smul]
  refine fun j hj => h _ hw j ?_
  exact support_spotMask hj

end Fording
end

section

open Ultra Cyl Fording
open scoped FastInstances FastInstances.Normed

public theorem bridge_impl [PacketAPI] : BridgeAPI where
  bundle_shear := bundle_shear
  cost_shear := cost_shear
  pull_bundle := by
    intro _ _ d E _ _ _ α p f hd hp hf
    obtain ⟨s, hs, he⟩ := resolve (E := E) hd
    have h := Bundle.hsum (hs.mono subpow_le_poly)
      (f := fun j => d.pull ((Film.shell j spotOut).push (spot j f)))
      (fun j _ => transition_bundle hd (Film.shell_good j mask_spotOut) (hf.spot j) hp)
    exact h.congr (he.mono fun e => e f)
  push_bundle hd hp hf := by
    refine .of_spot (hd.push_zero _) fun j => ?_
    simpa only [Film.shell_pull, spot] using
      transition_bundle (Film.shell_good j mask_spotIn) hd hf hp
  pull_cost := by
    intro _ _ d I _ ι _ b τ f A hd ld hb hf hc
    obtain ⟨s, hs, he⟩ := resolve (E := ι → ℂ) hd
    have h := Tariff.SliceCost.hsum₁ hf.nz (hs.mono hb)
      (f := fun j i => d.pull ((Film.shell j spotOut).push (spot j (f i))))
      (fun j _ => transition_cost hd (Film.shell_good j mask_spotOut) ld
        (.of_forall (Film.shell_level ..)) hb (hf.spot j)
        (fun i => (hc i).mono fun c => (c.contDiff_spot bot_le j).continuous)
        (fun _ => .of_forall (tPer_spot j _)))
    refine h.congr (he.mono fun e => funext fun i => ?_)
    simpa only [Finset.sum_apply] using e (f i)
  push_cost hd ld hb hf hc hp j := by
    simpa only [Film.shell_pull, spot] using
      transition_cost (Film.shell_good j mask_spotIn) hd
        (.of_forall (Film.shell_level ..)) ld hb hf hc hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.bridge_impl

/-!
# Short shifts for LP

Represent the LP projection by its rescaled kernel. We bin the kernel
to get a finite stencil, with shifts at most the natural length
times subpower losses. Binning is extremely fine; the approximation
error on regular fields is negligible to all standard orders. The
subpower cutoff on shifts is chosen diagonally: kernel moments of
a slowly growing unbounded order are still controlled.
-/

section

open Ultra Micro MeasureTheory

variable {n : ℕ}

structure Bins (n : ℕ) (R : ℝ) (d : ℕ) where
  read : V n → Λ n
  meas : Measurable read
  s : Finset (Λ n)
  center : Λ n → V n
  mem (x) : read x ∈ s
  size (k) : k ∈ s → ‖center k‖ ≤ R + 1
  error (x) : ‖center (read x) - x‖ ≤ brk x ^ (d+1) / R ^ d

def bins (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (d : ℕ) : Bins n R d := by
  let t := R ^ d
  have ht : 1 ≤ t := one_le_pow₀ hR
  have hp : 0 < t := one_pos.trans_le ht
  let f : V n → Λ n := fun x => if ‖x‖ ≤ R then (fun i => ⌊t * x i⌋) else 0
  let z : Λ n → V n := fun k => t⁻¹ • grid k
  have he (x) (hx : ‖x‖ ≤ R) : ‖z (f x) - x‖ ≤ 1 / t := by
    rw [le_div_iff₀ hp, mul_comm, ← Real.norm_of_nonneg hp.le, ← norm_smul]
    dsimp only [z]
    rw [smul_sub, smul_inv_smul₀ hp.ne', pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [f, ite_eq_left hx, Pi.sub_apply, grid, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [Int.floor_le (t * x i), Int.lt_floor_add_one (t * x i)]
  have ho (x) (hx : ¬ ‖x‖ ≤ R) : z (f x) = 0 := by simp [z, f, hx]
  let s := freqBall n ((2 * Real.pi) * (t * (R+1)))
  have hs (k) : k ∈ s ↔ ‖z k‖ ≤ R + 1 := by
    have hc : 0 < 2 * Real.pi := by positivity
    rw [mem_freqBall, show freq k = (2 * Real.pi) • grid k from rfl]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc,
      norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  refine ⟨f, ?_, s, z, ?_, fun k hk => (hs k).mp hk, ?_⟩
  · exact Measurable.ite (measurableSet_le (continuous_norm.measurable) measurable_const)
      (Measurable.of_eval fun i => Int.measurable_floor.comp
        ((continuous_const.mul (continuous_apply i)).measurable)) measurable_const
  · intro x
    rw [hs]
    by_cases hx : ‖x‖ ≤ R
    · exact sub_le_iff_le_add'.mp ((sub_le_sub_left hx _).trans
        ((norm_sub_norm_le ..).trans ((he x hx).trans ((div_le_one hp).mpr ht))))
    · rw [ho x hx, norm_zero]; positivity
  · intro x
    by_cases hx : ‖x‖ ≤ R
    · exact (he x hx).trans (div_le_div_of_nonneg_right (one_le_pow₀ (one_le_brk x)) hp.le)
    · rw [ho x hx, zero_sub, norm_neg, le_div_iff₀ hp, pow_succ']
      exact mul_le_mul (norm_le_brk x)
        (pow_le_pow_left₀ (zero_le_one.trans hR)
          ((le_of_not_ge hx).trans (norm_le_brk x)) _) hp.le (zero_le_one.trans (one_le_brk x))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Bins

variable {R : ℝ} {d : ℕ} (b : Bins n R d)

def weight (m : V n → ℂ) (k : Λ n) : ℝ :=
  ∫ x, {x | b.read x = k}.indicator (fun y => (ift m y).re) x

def kept (m : V n → ℂ) := b.s.filter (fun k => b.weight m k ≠ 0)

variable {m : V n → ℂ}

theorem formula (hm : IsProfile m) (f : Λ n → E) :
    Integrable (fun x => (ift m x).re • f (b.read x)) ∧
    (∑ k ∈ b.kept m, b.weight m k • f k) =
      ∫ x, (ift m x).re • f (b.read x) := by
  let g := fun k x => {x | b.read x = k}.indicator (fun y => (ift m y).re) x • f k
  have hi (k) : Integrable (g k) :=
    (hm.kernel.re.indicator (b.meas (measurableSet_singleton k))).smul_const _
  rw [show (fun x => (ift m x).re • f (b.read x)) = fun x => ∑ k ∈ b.s, g k x by
    funext x; simp [g, Set.indicator, ite_smul, b.mem]]
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k), kept, Finset.sum_filter]
  congr 1
  funext k
  rw [show (∫ x, g k x) = b.weight m k • f k from integral_smul_const ..]
  split
  · rfl
  · next h => rw [not_ne_iff.mp h, zero_smul]

theorem mass (hm : IsProfile m) :
    (∑ k ∈ b.kept m, |b.weight m k|) ≤ ∫ x, ‖ift m x‖ := by
  let s := fun t : ℝ => if t < 0 then (-1 : ℝ) else 1
  have hs (t) : t * s t = |t| := by
    unfold s
    split
    · rw [abs_of_neg ‹_›, mul_neg_one]
    · rw [abs_of_nonneg (le_of_not_gt ‹_›), mul_one]
  have hb (t) : |s t| ≤ 1 := by unfold s; split <;> simp
  have e := (b.formula hm (fun k => s (b.weight m k))).2
  simp only [smul_eq_mul, hs] at e
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hm.kernel.norm (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans
    (Complex.abs_re_le_norm _)

def shift (p : ℝ) (k : Λ n) : V n := -(p⁻¹ • b.center k)

theorem estimate (hm : IsProfile m) {f : V n → E} (hc : Continuous f)
    (ht : TPer f) {L p : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    (hf : ∀ y z, ‖f y - f z‖ ≤ L * ‖y - z‖) (x : V n) :
    dist (∑ k ∈ b.kept m, b.weight m k • f (b.shift p k + x))
      (Physical.lift (profOp m p) f x) ≤
      profileMass m (d+1) * (L * p⁻¹ / R ^ d) := by
  obtain ⟨hi, he⟩ := b.formula hm (fun k => f (b.shift p k + x))
  rw [he, hm.lift_eq ht hc hp, dist_eq_norm]
  have hj : Integrable (fun y => (ift m y).re • f (x - p⁻¹ • y)) := by
    obtain ⟨C, hC⟩ := ht.exists_bound hc
    exact hm.kernel.re.smul_bdd C (hc.comp (continuous_const.sub
      (continuous_id.const_smul p⁻¹))).aestronglyMeasurable (.of_forall fun _ => hC _)
  rw [← integral_sub hi hj, profileMass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hm.integrable_mass _).mul_const _) (.of_forall fun y => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  refine mul_le_mul (Complex.abs_re_le_norm _) ((hf _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)
  rw [show b.shift p (b.read y) + x - (x - p⁻¹ • y) =
      -(p⁻¹ • (b.center (b.read y) - y)) by rw [shift, smul_sub]; abel,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (b.error y) (by positivity)).trans_eq (by ring)

end Bins

variable [Freq]
local notation "N" => Freq.N

open Filter in
theorem calibration (M : ℕ → ℝ) :
    ∃ d : Hy ℕ, ∃ R : Hy ℝ, (∀ [_i : UIdx], 1 ≤ R) ∧
      R ≲ₛ 1 ∧ M (d+1) ≲[poly] 1 ∧ Tiny ((R ^ d)⁻¹) := by
  obtain ⟨k, hu, hm⟩ := overspill (fun k => |M (k*k + 1)| < N)
    (fun k => Freq.huge _ (.const _))
  have hk : Huge 0 (fun [_i : UIdx] => (k : ℝ)) := by
    intro x hx
    obtain ⟨a, h⟩ := std_zero_iff.mp hx
    obtain ⟨n, hn⟩ := exists_nat_gt a
    have he : Ev (n ≤ k) := hu.eventually (eventually_ge_atTop n)
    filter_upwards [h, he] with _ e hk
    exact e.trans_lt (hn.trans_le (Nat.cast_le.mpr hk))
  refine ⟨k*k, (max 1 N) ^ (k : ℝ)⁻¹, fun [_i : UIdx] =>
    Real.one_le_rpow (le_max_left ..) (by positivity), ?_, by fgrow [hm, Freq.tame], ?_⟩
  · refine Freq.huge.bound_subpow_iff.mpr fun ε hε hp => ?_
    filter_upwards [hk _ (hε.map Inv.inv), hk.pos, hp, Freq.huge.one_lt] with _ he hk hp hn
    rw [max_eq_right hn.le, abs_one, mul_one, abs_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hn.le) _)]
    exact Real.rpow_le_rpow_of_exponent_le hn.le ((inv_le_comm₀ hk hp).mpr he.le)
  · refine Freq.huge.strict_poly_iff.mpr fun x hx => ?_
    filter_upwards [hk x hx, hk.pos, Freq.huge.one_lt] with _ he hk hn
    have hp : 0 < N := one_pos.trans hn
    rw [max_eq_right hn.le, abs_one, pow_mul, Real.rpow_inv_natCast_pow hp.le
      (Nat.cast_ne_zero.mp hk.ne'), abs_of_pos (by positivity), mul_inv_lt_iff₀ (pow_pos hp _),
      one_mul, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hn he

omit [FiniteDimensional ℝ E] in
theorem lips {f : Hy (V n → E)} (hf : TReg f) :
    ∃ L : Hy ℝ, L ≲[poly] 1 ∧ Ev (0 ≤ L ∧ ∀ y z, ‖f y - f z‖ ≤ L * ‖y - z‖) := by
  obtain ⟨L, hb, hp, h⟩ := poly.uniform (fun _ => True)
    (fun x => ‖fderiv ℝ f x‖) (fun _ => 1) (fun x _ => (hf.mod x).fderiv.val)
  refine ⟨L, poly.bound_one.mpr hb, ?_⟩
  filter_upwards [hf.cd 1, hp, h] with _ hc hp h
  refine ⟨hp.le, fun y z => convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => ?_) trivial trivial⟩
  simpa using h x trivial

omit [Freq] in
theorem choose_profile (p : Hy ℝ) :
    ∃ m : V n → ℂ, IsProfile m ∧ Ev (lpBandC p = profOp m p) := by
  by_cases h : Ev (p = 1)
  · refine ⟨lowProfile, isProfile_low, ?_⟩
    filter_upwards [h] with _ h
    rw [h, lpBandC_one, lpLowC_profOp]
  · exact ⟨bandProfile, isProfile_band, (ev_not.mpr h).mono fun h => lpBandC_profOp h⟩

omit [Freq] in
public theorem lp_impl : LPAPI := by
  refine ⟨?_⟩
  intro _ n p hp
  obtain ⟨m, hm, he⟩ := choose_profile (n := n) p
  obtain ⟨d, R, hpR, hR, hM, ht⟩ := calibration (profileMass m)
  let b : ∀ [_i : UIdx], Bins n R d := bins n hpR d
  refine ⟨b.kept m, b.weight m, b.shift p, ?_, ?_, ?_, ?_⟩
  · exact (Bound.of_le (.of_forall (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (.of_forall (b.mass hm))).trans (.const _)
  · exact fun k hk => hk.mono fun h => (Finset.mem_filter.mp h).2
  · intro k hk
    have hx : Ev (‖b.center k‖ ≤ R + 1) := hk.mono fun h => b.size k (Finset.mem_filter.mp h).1
    simp only [Bins.shift, norm_neg, norm_smul]
    fgrow [hx, hR]
  · intro E _ _ _ f hf x
    obtain ⟨L, hL, h⟩ := lips hf
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Tiny.of_bound (x := profileMass m (d+1) * (L * p⁻¹ / R ^ d)) ?_
      (.of_le (.of_forall dist_nonneg) ?_)
    · simp only [div_eq_mul_inv]
      fgrow [ht, hM, hL, hp.tame]
    · filter_upwards [hf.per, hf.cd 0, hp.pos, h, he] with _ hf hc hp h he
      rw [tLP_lift, he]
      exact b.estimate hm hc.continuous hf hp h.1 h.2 x

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.lp_impl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
