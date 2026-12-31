module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Press.ExtractingBudgetsAndSupport
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Chart
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.ElemBasic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # From the printed representatives to the material layer

Fixing a member of the sequences, we verify the laws including
transport exactly. It will suffice to check equation residuals only
on the rack. Elsewhere both equations are locally vacuous by support.
This gives `verify`, reducing to the assertions for each time slice
(`Hour`).

Then the representative calculus for precision applies just on the
band, including its time boundary. We combine all the time-slice
assertions, which hold eventually simultaneously. Final statement
`step` returns the induced velocities as well as the layer law.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative Stress
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer.Press

open Analysis.AsymptoticField Set Function Filter
open Transfer Event Slot
open scoped FastCol FastVector Topology ContDiff

open Slab Tape Weather

section
wvariable Lead Foil Tape VelSeq Weather PreludeSeq PortsSeq Spec

/-- Actual spatial points in the inner material tube at this time. -/
def zone (i : ℕ) (s : ℝ) := path i s '' rack

def Precise (i : ℕ) (s : ℝ) (x : R3) (f : ℝ → R3 → R3) : Prop :=
  ∀ j ≤ Spec.k, ‖iteratedFDeriv ℝ j (uncurry f) (s, x)‖ ≤ (tempos i).fine

structure InTune (i : ℕ) (s : ℝ) (x : R3) : Prop where
  base : Precise i s x ((pages i).residual (vels i) (v i))
  variation : Precise i s x ((pages i).residual1 (plans i).gamma (vels i) (v i))

/-- Facts in the reals, uniform in time. -/
structure Data (i : ℕ) : Prop where
  first : First i
  second : Second i
  image : Image (path i)
  ready : ReadyTape i
  incident : Prescribed (tempos i) (plans i) (ports i) (v i)

/-- Facts to verify at each time slice, including precision on the inner
tube. Outside that tube the equations are vacuous; cf. `vacuous`. -/
structure Hour (i : ℕ) (s : ℝ) : Prop where
  cores : Cores i s
  clear : Clear i s
  sound : ∀ q ∈ rack, Sound i s q
  rate : ∀ x ∈ zone i s, Rate i s x
  tune : ∀ x ∈ zone i s, InTune i s x
  favorable : ∀ q ∈ rack, Favorable i s q
  induced : ∀ x, ‖x‖ ≤ (tempos i).n →
    Budget (tempos i) (vels i).b s x ∧ Budget (tempos i) (vels i).b1 s x

end

/-! ## Vacuum -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : ℝ} {x : R3} {f : ℝ → R3 → E}

def Vacuum (f : ℝ → R3 → E) (s : ℝ) (x : R3) :=
  ∀ᶠ p in 𝓝 (s, x), f p.1 p.2 = 0

omit [NormedSpace ℝ E] in
lemma Vacuum.space (h : Vacuum f s x) : f s =ᶠ[𝓝 x] 0 :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually h

omit [NormedSpace ℝ E] in
lemma Vacuum.eq (h : Vacuum f s x) : f s x = 0 :=
  h.space.eq_of_nhds

lemma Vacuum.time (h : Vacuum f s x) : deriv (f · x) s = 0 := by
  have e : (f · x) =ᶠ[𝓝 s] (fun _ => 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  rw [e.deriv_eq, deriv_const']

omit [NormedSpace ℝ E] in
lemma Vacuum.eventually (h : Vacuum f s x) :
    ∀ᶠ p in 𝓝 (s, x), Vacuum f p.1 p.2 :=
  eventually_eventually_nhds.mpr h

lemma Vacuum.dx (h : Vacuum f s x) : fderiv ℝ (f s) x = 0 := by
  rw [h.space.fderiv_eq, fderiv_zero]
  rfl

lemma Vacuum.jet (h : Vacuum f s x) (j : ℕ) :
    iteratedFDeriv ℝ j (uncurry f) (s, x) = 0 := by
  have e : uncurry f =ᶠ[𝓝 (s, x)] 0 := h
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero]
  rfl

lemma Vacuum.budget [Params] [Spec] (h : Vacuum f s x) (u : Regime) : Budget u f s x where
  joint _ _ _ _ := by
    rw [h.jet, zero_apply, norm_zero]
    exact (u.P_pos _).le
  lip j _ _ _ := by
    have e : (fun y => deriv (f · y) s) =ᶠ[𝓝 x] 0 :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually h.eventually).mono
        (fun _ hy => hy.time)
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
      zero_apply, norm_zero]
    exact (u.P_pos _).le

omit [NormedSpace ℝ E] in
lemma off [Lead] [Foil] {i : ℕ} {r : ℝ}
    (h : Core (pages i) s r f) (hr : r ≤ 8) (hx : x ∉ zone i s) :
    Vacuum f s x :=
  notMem_tsupport_iff_eventuallyEq.mp
    (fun e => hx (image_mono (slab_le hr) (h x e)))

end

section
variable {L : Body} {s : ℝ} {x : R3}

lemma Vacuum.force (h : Vacuum L.a s x) : Vacuum L.force s x :=
  h.mono fun _ e => by rw [Body.force, e]; simp

lemma vacuous (h : Vacuum L.ω s x) (h1 : Vacuum L.ω1 s x) (ha : Vacuum L.a s x)
    (γ : ℝ → ℝ) (b : Vel) (u : ℝ → R3 → R3) :
    Vacuum (L.residual b u) s x ∧ Vacuum (L.residual1 γ b u) s x := by
  constructor
  · filter_upwards [h.eventually] with p hp
    rw [Body.residual, hp.time, curl_op.congr (g := 0) _, curl_op.zero]
    · exact sub_zero _
    · filter_upwards [hp.space] with y hy
      rw [hy, Pi.zero_apply, cross_zero_right]
  · filter_upwards [h.eventually, h1.eventually, ha.force.eventually] with p hp hp1 hf
    rw [Body.residual1, hp1.time, curl_op.congr (g := 0) _, curl_op.zero]
    · exact sub_zero _
    · filter_upwards [hp.space, hp1.space, hf.space] with y hy hy1 hyf
      rw [hy, hy1, hyf, Pi.zero_apply, cross_zero_right, cross_zero_right,
        add_zero, smul_zero, add_zero]

lemma force_smooth (ha : ContDiff ℝ ∞ (uncurry L.a)) (hw : ContDiff ℝ ∞ (uncurry L.W))
    (hn : L.W s x ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry L.force) (s, x) := by
  let w (p : ℝ × R3) := L.W p.1
  have wz : ContDiffAt ℝ ∞ (uncurry w) ((s, x), x) :=
    (hw.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  have dir : ContDiffAt ℝ ∞ (uncurry (fun p y => ‖w p y‖⁻¹ • w p y)) ((s, x), x) :=
    ((wz.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul wz
  exact (ha.contDiffAt.pow 2).smul ((dir.fderiv contDiffAt_snd (by simp)).clm_apply hw.contDiffAt)

end

/-! ## Exact transport -/

lemma along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} (h : ContDiff ℝ ∞ (uncurry f))
    {x : ℝ → R3} {s v} (hx : HasDerivAt x v s) :
    HasDerivAt (fun t => f t (x t))
      (deriv (f · (x s)) s + fderiv ℝ (f s) (x s) v) s := by
  have d := h.differentiable (by simp) (s, x s)
  rw [deriv, ← fderiv_uncurry_add d]
  exact d.hasFDerivAt.comp_hasDerivAt s (f := fun t => (t, x t)) ((hasDerivAt_id' s).prodMk hx)

section
variable {u Y : ℝ → R3 → R3}

lemma diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} (h : ContDiff ℝ ∞ (uncurry f)) (s x) :
    DifferentiableAt ℝ (f s) x :=
  ((h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x

/-- The pushforward of a time-independent density transports
at each image point with zero velocity divergence. Use the deformation-
gradient equation and its induced equation on determinants, rather than
assuming our motion preserves volume everywhere. -/
lemma carried (hf : ContDiff ℝ ∞ (uncurry u)) (h : Image Y)
    (hm : ∀ t q, HasDerivAt (Y · q) (u t (Y t q)) t)
    {f W} (hw : VecPrint Y 9 (fun _ => f) W)
    (s) {q} (hq : q ∈ slab 9.5) (hd : coordDivergence (u s) (Y s q) = 0) :
    let x := Y s q
    deriv (W · x) s + fderiv ℝ (W s) x (u s x) =
      fderiv ℝ (u s) x (W s x) := by
  let F := fderiv ℝ (u s) (Y s q)
  let J t := fderiv ℝ (Y t) q
  intro x
  have dj : HasDerivAt J (F * J s) s := hasDerivAt_deformation h.smooth hf hm s q
  have dj' : HasDerivAt (fun t => (J t).det) (coordDivergence (u s) x * (J s).det) s :=
    (hasDerivWithinAt_det_mul dj.hasDerivWithinAt).hasDerivAt univ_mem
  rw [hd, zero_mul] at dj'
  have dh : HasDerivAt (fun t => (J t).det⁻¹) 0 s := by
    simpa using! dj'.inv (h.det s q hq)
  apply (along hw.smooth (hm s q)).unique
  show HasDerivAt (fun t => W t (Y t q)) (F (W s (Y s q))) s
  simp_rw [hw.formula _ q hq, map_smul]
  simpa using! dh.smul (dj.clm_apply (hasDerivAt_const s (f q)))

end

/-! ## Applying at a fixed time -/

lemma inner : rack ⊆ shelf :=
  slab_le (by norm_num)

lemma wider : shelf ⊆ slab 9.5 :=
  slab_le (by norm_num)

section
wvariable Lead Foil Tape VelSeq Weather PreludeSeq PortsSeq
variable {i : ℕ} {s : ℝ}

abbrev ratio (i : ℕ) (s : ℝ) (q : R3) :=
  clockRep i q / (fderiv ℝ (path i s) q).det

lemma direction (d : Data i) {q} (hq : q ∈ shelf) :
    tangent i s (path i s q) = ratio i s q • partialDeriv 1 (path i s) q := by
  rw [d.second.tension.formula _ _ (wider hq), needle, map_smul, smul_smul, inv_mul_eq_div]
  rfl

lemma along_zero (d : Data i) {q} (hq : q ∈ shelf) :
    fderiv ℝ (weight i s) (path i s q) (tangent i s (path i s q)) = 0 := by
  have ho : IsOpen (slab 9.5) := isOpen_slab
  have e : (weight i s ∘ path i s) =ᶠ[𝓝 q] pieceRep i :=
    (ho.eventually_mem (wider hq)).mono fun _ hz => d.second.profile.formula s _ hz
  have dz : fderiv ℝ (weight i s ∘ path i s) q (unitVec 1) = 0 := by
    rw [e.fderiv_eq, motif_zero d.ready.profile]
  rw [fderiv_comp q (diff d.second.profile.smooth s _) (diff d.image.smooth s q)] at dz
  rw [direction d hq, map_smul]
  exact (congrArg (_ • ·) dz).trans (smul_zero _)

variable [Spec]

lemma transport (d : Data i) (h : Hour i s) (x : R3) :
    let W := tangent i
    let a := weight i
    let u := velocity i s
    deriv (W · x) s + fderiv ℝ (W s) x (u x) = fderiv ℝ u x (W s x) ∧
      deriv (a · x) s + fderiv ℝ (a s) x (u x) = 0 ∧
      fderiv ℝ (a s) x (W s x) = 0 := by
  intro W a u
  by_cases hx : x ∈ path i s '' shelf
  · obtain ⟨q, hq, rfl⟩ := hx
    have inc := d.incident.pot s _ (workspace (h.clear q hq))
    refine ⟨carried d.first.flow.2 d.image d.second.motion d.second.tension s (wider hq) ?_,
      ?_, along_zero d hq⟩
    · rw [show velocity i s = (fun y => v i s y + (vels i).b s y) from rfl,
          coordDivergence_op.add (diff d.incident.smooth s _) (diff d.first.induced.smooth s _),
          d.first.induced.div, add_zero]
      exact inc.coordDivergence_eq.self_of_nhds
    · apply (along d.second.profile.smooth (d.second.motion s q)).unique
      simp_rw [d.second.profile.formula _ q (wider hq)]
      exact hasDerivAt_const ..
  · have va : Vacuum a s x :=
      off h.cores.profile (by norm_num) (fun hx' => hx (image_mono inner hx'))
    have vw : Vacuum W s x :=
      notMem_tsupport_iff_eventuallyEq.mp (fun e => hx (h.cores.tangent x e))
    rw [va.time, va.dx, vw.time, vw.dx, vw.eq]
    simp

lemma local_laws (d : Data i) (h : Hour i s) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (pages i).force) (s, x) ∧
    weight i s x ∈ Icc 0 1 ∧ InTune i s x ∧
    Budget (tempos i) (vort i) s x ∧ Budget (tempos i) (varied i) s x ∧
      Budget (tempos i) (weight i) s x := by
  by_cases hx : x ∈ zone i s
  · have r := h.rate x hx
    refine ⟨force_smooth d.second.profile.smooth d.second.tension.smooth ?_,
      ?_, h.tune x hx, r.base, r.variation, r.scale⟩
    · obtain ⟨q, hq, rfl⟩ := hx
      exact norm_pos_iff.mp
        ((inv_pos.mpr ((tempos i).P_pos 980)).trans_le (h.sound q hq).speed)
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [d.second.profile.formula _ _ (wider (inner hq))]
      exact d.ready.range q
  · have va : Vacuum (pages i).a s x := off h.cores.profile (by norm_num) hx
    have v0 : Vacuum (pages i).ω s x := off h.cores.base (by norm_num) hx
    have v1 : Vacuum (pages i).ω1 s x := off h.cores.variation (by norm_num) hx
    obtain ⟨v0', v1'⟩ := vacuous v0 v1 va (plans i).gamma (vels i) (v i)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq va.force, ?_, ⟨?_, ?_⟩,
      v0.budget _, v1.budget _, va.budget _⟩

    · rw [show weight i s x = 0 from va.eq]
      exact left_mem_Icc.mpr zero_le_one
    · intro j _
      rw [v0'.jet, norm_zero]
      exact (tempos i).fine_pos.le
    · intro j _
      rw [v1'.jet, norm_zero]
      exact (tempos i).fine_pos.le

lemma laws (d : Data i) (h : Hour i s) :
    OnTube (tempos i) (plans i) (vels i) (v i) (pages i) s where
  deck _ hq _ hz := d.image.deck s _ (wider (inner hq)) _ (wider (inner hz))
  det q hq := (h.sound q hq).det
  motion q _ := (d.second.motion s q).deriv
  inside q hq := h.clear q (inner hq)
  tangent q hq := ⟨ratio i s q, (h.sound q hq).ratio, direction d (inner hq)⟩
  speed q hq := (h.sound q hq).speed
  range x := (local_laws d h x).2.1
  plateau q hq :=
    have hq' : |q 2| < 3.5 := hq
    (d.second.profile.formula s q (slab_le (by norm_num) hq)).trans
      (d.ready.core q (hq'.le.trans (by norm_num)))
  small_core := h.cores.base
  weight_core := h.cores.profile
  variation_core := h.cores.variation
  extension x hx :=
    let ⟨q, hq, e⟩ := h.cores.tangent x hx
    e ▸ h.clear q hq
  transport x := (transport d h x).1
  transport_weight x := (transport d h x).2.1
  alignment x := (transport d h x).2.2
  force x := (local_laws d h x).1
  base x := (local_laws d h x).2.2.1.base
  variation x := (local_laws d h x).2.2.1.variation
  budgets x := (local_laws d h x).2.2.2
  induced_budgets := h.induced
  tube q hq :=
    let r := h.rate _ ⟨q, hq, rfl⟩
    ⟨r.tangent, r.incident⟩
  work := h.favorable
  chart q hq := (h.sound q hq).chart

theorem verify (d : Data i)
    (hcold : ∀ x, ‖vort i (plans i).launch x‖ ≤ ((tempos i).P 248)⁻¹)
    (hours : ∀ t ∈ spanR i, Hour i t) :
    LayerOK (tempos i) (plans i) (ports i) (vels i) := by
  have outside {t x} (ht : t ∈ spanR i) (hx : ¬region (tempos i) t x) : x ∉ zone i t := by
    rintro ⟨q, hq, rfl⟩
    exact hx ((hours t ht).clear q (inner hq))
  exact {
    smooth := d.first.induced.smooth
    smooth1 := d.first.induced1.smooth
    div := d.first.induced.div
    div1 := d.first.induced1.div
    vortex := fun t ht x hx => (congrFun (d.first.induced.curl_eq t) x).trans
      (off (hours t ht).cores.base (by norm_num) (outside ht hx)).eq
    vortex1 := fun t ht x hx => (congrFun (d.first.induced1.curl_eq t) x).trans
      (off (hours t ht).cores.variation (by norm_num) (outside ht hx)).eq
    data := ⟨_, d.incident, pages i, {
      vorticity := d.first.base.smooth
      variation := d.first.variation.smooth
      tangent := d.second.tension.smooth
      weight := d.second.profile.smooth
      chart := d.image.smooth
      div := d.first.base.div
      div1 := d.first.variation.div
      solenoidal := d.second.tension.div
      induced := d.first.induced.formula
      induced1 := d.first.induced1.formula
      curl_eq := d.first.induced.curl_eq
      curl_eq1 := d.first.induced1.curl_eq
      cold := hcold
      laws := fun t ht => laws d (hours t ht) }⟩ }

end

/-! ## Smooth representatives of the equations

We only need these on the band. -/

open scoped Matrix

section
variable [Scale]
variable {f u : ℕ → ℝ → R3 → R3} {F U : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {S : Set (𝓡 × AsymptoticVector3)}

lemma unit_rep (h : SV f F S) (hne : ∀ t x, (t, x) ∈ S → F t x ≠ 0) :
    SV (fun i t x => ‖f i t x‖⁻¹ • f i t x) (fun t x => Raw.dir (F t x)) S := by
  have sq : SS (fun i t x => ‖f i t x‖ ^ 2) (fun t x => F t x ⬝ᵥ F t x) S :=
    ⟨(CEu.sm_sq.comp_univ h).tameOn, fun _ _ hp hy => VRep.norm_sq (h.repOn hp hy)⟩
  have pos (t x) (hx : (t, x) ∈ S) : 0 < F t x ⬝ᵥ F t x :=
    asymptoticVector_dot_self_pos (hne t x hx)
  have len := sq.csqrt (fun _ hp => pos _ _ hp)
  simp only [uncurry, Real.sqrt_sq (norm_nonneg _)] at len
  exact (len.inv (fun _ hp => (csqrt_pos.mpr (pos _ _ hp)).ne')).smul h

lemma residual_rep (w : Wide S) (h : SV f F S)
    (hd : ∀ p ∈ S, DifferentiableAt 𝓡 (uncurry F) p)
    (hu : SV u U S)
    (eq : ∀ t x, (t, x) ∈ S → dirDerivWithin univ 1 (F · x) t = ccurl univ (U t) x) :
    SV (fun i t x => deriv (f i · x) t - curl (u i t) x) (fun _ _ => 0) S := by
  refine ((time_dirDerivWithin h w.joint).sub (hu.curl_snd w.slice)).congr ?_
  rintro ⟨t, x⟩ hx
  symm
  apply sub_eq_zero.mpr
  change dirDerivWithin S (1, 0) (uncurry F) (t, x.toVc) = ccurl univ (U t) x.toVc
  change (t, x.toVc) ∈ S at hx
  rw [← eq _ _ hx, dirDerivWithin_univ]
  have d := hasDerivAt_dirDerivWithin_left (hd _ hx)
  rw [dirDerivWithin, (hd _ hx).fderivWithin (w.joint _ hx), ← dirDerivWithin_univ]
  exact d.deriv.symm

end

section
wvariable Proper SlabLaw ChartNote Foundation WeatherLaw VelRep Primed Printed PreludeRep

/-- Both residuals smoothly represent zero on the band. In particular
the tension here is the actual tension, not just a proxy. -/
lemma accurate :
    SV (fun i => (pages i).residual (vels i) (v i)) (fun _ _ => 0) band ∧
    SV (fun i => (pages i).residual1 (plans i).gamma (vels i) (v i)) (fun _ _ => 0) band := by
  let u (t x) := (body t).vel (ambient t) 1 x
  have vel : SV velocity u band := by
    unfold u Raw.vel
    simp only [one_smul]
    exact band_incident.add (VelRep.b.mono band_sub)
  -- The unit direction represents thanks to nonvanishing here.
  have force : SV (fun i => (pages i).force) (fun t => (body t).force) band := by
    have nz : ∀ t x, (t, x) ∈ band → (body t).W x ≠ 0 := by
      rintro t x ⟨ht, q, hq, he⟩
      change sheet t q = x at he
      subst x
      exact tangent_ne ht (cslab_mono (by norm_num) hq)
    exact ((Printed.profile.mono band_sub).pow 2).smul
      ((unit_rep Printed.tension nz).dirDerivWithin_snd_apply
        (f := fun t (x : CEu 3) => CEu.ofVc (Raw.dir ((body t).W x.toVc)))
        wide_band.slice Printed.tension)
  have gamma : SS (fun i t _ => (plans i).gamma t) (fun t _ => Nominal.gamma t) band :=
    PreludeRep.gamma.comp_univ SMRepOn.id.fst
  have w : SV vort (fun t => (body t).ω) band := Primed.base.mono band_sub
  have v : SV varied omega1 band := Primed.variation.mono band_sub
  have e := Foundation.equations
  have d : ∀ p ∈ band, domain ×ˢ univ ∈ 𝓝 p :=
    fun _ hp => (e.isOpen.prod isOpen_univ).mem_nhds ⟨Foundation.interval hp.1, trivial⟩

  constructor
  · exact residual_rep wide_band w (fun _ hp => e.reg.fst.diff.differentiableAt (d _ hp))
      (u := fun i t x => cross (velocity i t x) (vort i t x))
      (U := fun t x => u t x ⨯₃ (body t).ω x)
      (vel.cross w) (fun t x hx => by
        simpa only [mul_zero, zero_smul, add_zero] using
          (e.base t (Foundation.interval hx.1)).vort x)
  · exact residual_rep wide_band v (fun _ hp => e.regδω.diff.differentiableAt (d _ hp))
      (u := fun i t x => cross (velocity i t x) (varied i t x) +
        cross ((vels i).b1 t x) (vort i t x) + (plans i).gamma t • (pages i).force t x)
      (U := fun t x => (u t x ⨯₃ omega1 t x) + (b1 t x ⨯₃ (body t).ω x) +
        Nominal.gamma t • (body t).force x)
      (((vel.cross v).add ((VelRep.b1.mono band_sub).cross w)).add (gamma.smul force))
      (fun t x hx => e.var t (Foundation.interval hx.1) x)

end

/-! ## Read off precision -/

section
variable [Scale] [Spec]

lemma precise {S} (hS : Wide S) {f} (h : SV f (fun _ _ => 0) S)
    {s : ℕ → ℝ} {t : 𝓡} {x : ℕ → R3} {y : CEu 3}
    (hz : (t, y) ∈ S) (hs : Represents s t) (hx : Represents x y) :
    Ev i, Precise i (s i) (x i) (f i) := by
  refine test_range fun j _ => ?_
  exact rapid_iff_le_scalePower.mp
    (SMRepOn.iteratedFDeriv_rapid h hS.joint hz (hs.prod hx) j) (-Spec.a)

wvariable Proper SlabLaw ChartNote Foundation WeatherLaw VelRep Primed Printed PreludeRep

lemma tune {s : ℕ → ℝ} {t : 𝓡} {x : ℕ → R3} {y : CEu 3}
    (hz : (t, y) ∈ band) (hs : Represents s t) (hx : Represents x y) :
    Ev i, InTune i (s i) (x i) := by
  filter_upwards [precise wide_band accurate.1 hz hs hx, precise wide_band accurate.2 hz hs hx]
    with i h h'
  exact ⟨h, h'⟩

end

/-! ## Assembly -/

section
wvariable FarApart Spec Proper Foundation Fields SlabLaw ChartNote TapeLaw
  PreludeRep Tuning Work WeatherLaw VelRep Primed Printed

theorem conclusion : Law := by
  have hours : Ev i, ∀ t ∈ spanR i, Hour i t := by
    refine test_Icc PreludeRep.launch represents_last fun s t hs ht _ => ?_
    have g := test_rack_image hs ht (P := fun i x => Rate i (s i) x ∧ InTune i (s i) x)
      (fun _ _ hx hz => (read_band hz hs hx).and (tune hz hs hx))
    filter_upwards [cores hs ht, clear hs ht, sound hs ht, g, work hs ht,
      induced_estimate hs ht]
      with i cores clear sound on_rack favorable induced
    exact ⟨cores, clear, sound, forall_mem_image.mpr (fun q hq => (on_rack q hq).1),
      forall_mem_image.mpr (fun q hq => (on_rack q hq).2), favorable, induced⟩
  constructor
  filter_upwards [Primed.first, Printed.second, Printed.envelope.image, TapeLaw.ready,
    WeatherLaw.real, cold, hours] with i f g y r v c h
  exact verify ⟨f, g, y, r, v⟩ c h

end

public theorem step [KernelTheory] [NearlyInternal.ColKernelTheory] :
    WStep
      (FarApart Spec Proper Foundation Fields SlabLaw ChartNote TapeLaw PreludeRep
        Tuning Work WeatherLaw)
      (VelSeq VelRep : Law) := by
  filter_upwards
  intros
  obtain ⟨lead, winds, primed, reps⟩ := prime
  obtain ⟨foil, printed⟩ := finish_printing
  exact ⟨winds, reps, conclusion⟩

end HarmonicTransfer.PhysicalTransfer.Layer.Press

end

end OAI.MathematicalPhysics.NavierStokes
