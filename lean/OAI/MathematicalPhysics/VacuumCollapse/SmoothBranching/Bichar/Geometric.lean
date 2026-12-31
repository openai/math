module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Geometric rays and conformal changes

The description `GeoPath` in terms of the spacetime metric (null velocity
parallel along the path) is equivalent to following Hamilton rays. This
permits working with arbitrary parameters and changing charts, without
giving up a simple slice-time flow for most applications.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {g : Met} {s t : ℝ} {e : Phase} {I : Set ℝ}

/-! ## Arbitrary parameters -/

/-- Path in phase space, with time component; following the Hamilton
field times some scalar (no regularity assumed on the derivative). -/
structure HamPath (g : Met) (I : Set ℝ) (τ : ℝ → ℝ) (f : ℝ → Phase) : Prop where
  dom : ∀ r ∈ I, (τ r, f r) ∈ domain g
  deriv : ∀ r ∈ I, ∃ a : ℝ, HasDerivWithinAt τ a I r ∧
    HasDerivWithinAt f (a • field g (τ r, f r)) I r

namespace HamPath

variable {τ : ℝ → ℝ} {f : ℝ → Phase}

/-- The path follows a single slice-time ray, even if its clock turns. -/
lemma endpoint (h : HamPath g I τ f) (hI : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    Lives g (τ s) (f s) (τ t) ∧ ray g (τ s) (f s) (τ t) = f t := by
  -- This is an equivalence relation. It suffices to prove it locally.
  let R (s t : ℝ) := Lives g (τ s) (f s) (τ t) ∧ ray g (τ s) (f s) (τ t) = f t
  have sym {s t} (hst : R s t) : R t s := by
    unfold R
    rw [← hst.2]
    exact ⟨hst.1.rev, hst.1.back⟩
  have trans {s t u} (hst : R s t) (htu : R t u) : R s u := by
    unfold R at htu
    rw [← hst.2] at htu
    have hl := hst.1.trans htu.1
    exact ⟨hl, (hst.1.comp hl).symm.trans htu.2⟩
  refine hI.induction₂ R ?_ (fun _ _ _ _ _ _ => trans) (fun _ _ _ _ => sym) hs ht
  intro r hr
  obtain ⟨_, dτ, df⟩ := h.deriv r hr
  have hev : ∀ᶠ u in 𝓝[I] r, Lives g (τ u) (f u) (τ r) :=
    (dτ.continuousWithinAt.tendsto.prodMk_nhds
      (df.continuousWithinAt.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
      (lives_refl (h.dom r hr)).eventually
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let J := Metric.ball r ε ∩ I
  -- Transport back to the reference time: a constant by differentiation.
  have hd (u) (hu : u ∈ J) :
      HasDerivWithinAt (fun v => ray g (τ v) (f v) (τ r)) 0 J u := by
    have hl : Lives g (τ u) (f u) (τ r) := hb hu
    obtain ⟨a, hτ, hf⟩ := h.deriv u hu.2
    have hc := (hl.cd1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt u
      (hτ.prodMk (hf.prodMk (hasDerivWithinAt_const _ _ (τ r))))
    rw [hl.fderiv_ray, sub_self, map_zero, zero_smul, zero_add] at hc
    exact hc.mono inter_subset_right
  refine Metric.mem_nhdsWithin_iff.mpr ⟨ε, he, fun u hu => sym ⟨hb hu, ?_⟩⟩
  have hj : Convex ℝ J := (convex_ball _ _).inter hI.convex
  have hz := hj.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f' := fun _ => 0) hd (by simp)
    (show r ∈ J from ⟨Metric.mem_ball_self he, hr⟩) hu
  simpa [sub_eq_zero] using hz

lemma through (h : HamPath g I τ f) (hI : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    {U : Set (V 4)} (hm : ∀ u ∈ I, tx (τ u) (f u).1 ∈ U) :
    Through g U (τ s) (f s) (τ t) := by
  refine ⟨(h.endpoint hI hs ht).1, fun v hv => ?_⟩
  have hc : ContinuousOn τ I := fun _ hu => (h.deriv _ hu).choose_spec.1.continuousWithinAt
  obtain ⟨u, hu, rfl⟩ :=
    (hI.image τ hc).ordConnected.uIcc_subset (mem_image_of_mem τ hs) (mem_image_of_mem τ ht) hv
  rw [(h.endpoint hI hs hu).2]
  exact hm _ hu

lemma sol (h : HamPath g I τ f) (ht : ∀ u ∈ I, τ u = u) :
    (rays g).Sol f I := by
  intro u hu
  obtain ⟨a, hτ, hf⟩ := h.deriv u hu
  have hd := h.dom u hu
  rw [ht u hu] at hd hf
  refine ⟨hd, ?_⟩
  have hz := hf.add (((hasDerivWithinAt_id u I).sub hτ).smul_const (field g (u, f u)))
  rw [← add_smul, add_sub_cancel, one_smul] at hz
  apply hz.congr_of_mem ?_ hu
  intro y hy
  simp [ht y hy]

end HamPath

/-! ## Beam vector -/

/-- Future null vector corresponding to spatial momentum. -/
def light (G : Mat 4 4) (p : V 3) : V 4 :=
  -(G⁻¹ *ᵥ wav G p)

/-- Beam vector at a phase point. -/
def beam (g : Met) (s : ℝ) (e : Phase) : V 4 :=
  light (g (tx s e.1)) e.2

variable {G : Mat 4 4} {p : V 3} {v : V 4} {n : ℕ∞ω}

lemma light_time (G : Mat 4 4) (p : V 3) : light G p 0 = -aff G p := rfl

lemma light_eq (h : Sliced G) (hp : p ≠ 0) :
    light G p = light G p 0 • tang G p := by
  rw [light_time, light, raise_wav h hp, neg_smul]

lemma light_pos (h : Sliced G) (hp : p ≠ 0) : 0 < light G p 0 :=
  neg_pos.mpr (aff_neg h hp)

lemma light_null (h : Sliced G) (hp : p ≠ 0) :
    bil G (light G p) (light G p) = 0 := by
  rw [light_eq h hp, bil_smul_left, bil_smul_right, tang_null h hp]
  simp

lemma light_mom (h : Sliced G) (hv : bil G v v = 0) (ht : 0 < v 0) :
    light G (mom G v) = v := by
  rw [light, wav_mom h hv ht, Matrix.mulVec_neg, inv_mulVec_mulVec₀ h.det_ne, neg_neg]

lemma mom_light (h : Sliced G) (p : V 3) : mom G (light G p) = p := by
  rw [mom, light, Matrix.mulVec_neg, mulVec_inv_mulVec₀ h.det_ne, neg_neg, sp_wav]

lemma light_smul (G : Mat 4 4) (p : V 3) {r : ℝ} (hr : 0 ≤ r) :
    light G (r • p) = r • light G p := by
  rw [light, light, wav_smul G p hr, Matrix.mulVec_smul, smul_neg]

lemma cd_light (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => light d.1 d.2) (G, p) :=
  ((contDiffAt_fst.matrix_inv h.det_ne).matrix_mulVec (cd_wav h hp)).neg

lemma cd_mom : ContDiff ℝ n (fun d : Mat 4 4 × V 4 => mom d.1 d.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => (contDiffAt_fst.matrix_mulVec contDiffAt_snd).neg.sp

lemma beam_null (h : (s, e) ∈ domain g) :
    bil (g (tx s e.1)) (beam g s e) (beam g s e) = 0 :=
  light_null h.1.sliced h.2

lemma beam_pos (h : (s, e) ∈ domain g) : 0 < beam g s e 0 :=
  light_pos h.1.sliced h.2

def launchPhase (g : Met) (z v : V 4) : Phase :=
  (sp z, mom (g z) v)

lemma launchPhase_beam (h : (s, e) ∈ domain g) :
    launchPhase g (tx s e.1) (beam g s e) = e :=
  Prod.ext (sp_tx s e.1) (mom_light h.1.sliced e.2)

lemma beam_launchPhase {z : V 4} (h : Sliced (g z)) (hv : bil (g z) v v = 0) (ht : 0 < v 0) :
    beam g (z 0) (launchPhase g z v) = v := by
  simp [beam, launchPhase, light_mom h hv ht]

lemma cd_launchPhase {z : V 4} (h : ContDiffAt ℝ n g z) (v : V 4) :
    ContDiffAt ℝ n (fun y => launchPhase g y.1 y.2) (z, v) :=
  contDiffAt_fst.sp.prodMk
    (cd_mom.contDiffAt.comp _ ((h.comp (z,v) contDiffAt_fst).prodMk contDiffAt_snd))

/-! ## Geometric paths -/

open Coord (christApply)

/-- Null path and parallel null tangent field, in any parameter. -/
structure GeoPath (g : Met) (I : Set ℝ) (z V : ℝ → SmoothBranching.V 4) : Prop where
  regular : ∀ t ∈ I, Regular g (z t)
  null : ∀ t ∈ I, bil (g (z t)) (V t) (V t) = 0
  pos : ∀ t ∈ I, 0 < V t 0
  deriv : ∀ t ∈ I, ∃ a : ℝ, HasDerivWithinAt z (a • V t) I t ∧
    HasDerivWithinAt V (-christApply g (z t) (a • V t) (V t)) I t

section

variable [CurvatureAPI]

/-- The beam vector is parallel along a ray. -/
lemma Lives.parallel (h : Lives g s e t) :
    HasDerivAt (fun u => beam g u (ray g s e u))
      (-christApply g (event g s e t)
        (tang (g (event g s e t)) (ray g s e t).2) (beam g t (ray g s e t))) t := by
  let z := event g s e
  let p u := (ray g s e u).2
  let v u := tang (g (z u)) (p u)
  let w u := aff (g (z u)) (p u) • v u
  have j : Spin.RayJet g z p t := Spin.rayJet_of_lives h
  have hw : DifferentiableAt ℝ w t := j.diff_aff.smul j.diff_tang
  have hd := j.affine
  rw [Spin.covariant, j.dz.deriv] at hd
  have he : (fun u => beam g u (ray g s e u)) =ᶠ[𝓝 t] (fun u => -w u) :=
    h.eventually_end.mono fun _ hu => congrArg Neg.neg (raise_wav hu.finish.1.sliced hu.finish.2)
  have hd' := hw.hasDerivAt.neg
  rw [eq_neg_of_add_eq_zero_left hd] at hd'
  have hb : beam g t (ray g s e t) = -w t := he.self_of_nhds
  rw [hb, Coord.christApply_neg_right]
  exact hd'.congr_of_eventuallyEq he

lemma Lives.path (h : Lives g s e t) :
    GeoPath g (uIcc s t) (event g s e) (fun u => beam g u (ray g s e u)) where
  regular _ hu := (h.sub hu).finish.1
  null _ hu := beam_null (h.sub hu).finish
  pos _ hu := beam_pos (h.sub hu).finish
  deriv u hu := by
    have hl := h.sub hu
    have he := light_eq hl.finish.1.sliced hl.finish.2
    refine ⟨(beam g u (ray g s e u) 0)⁻¹, ?_⟩
    rw [show (beam g u (ray g s e u) 0)⁻¹ • beam g u (ray g s e u) =
        tang (g (event g s e u)) (ray g s e u).2 from
      (congrArg (_ • ·) he).trans (inv_smul_smul₀ (beam_pos hl.finish).ne' _)]
    exact ⟨hl.base_deriv.hasDerivWithinAt, hl.parallel.hasDerivWithinAt⟩

private lemma deriv_launchPhase {z : V 4}
    (h : Regular g z) (hv : bil (g z) v v = 0) (ht : 0 < v 0) (a : ℝ) :
    fderiv ℝ (fun y => launchPhase g y.1 y.2) (z, v)
      (a • v, -christApply g z (a • v) v) =
        (a • v) 0 • field g (z 0, launchPhase g z v) := by
  let s := z 0
  let e := launchPhase g z v
  let f := ray g s e
  let L := fderiv ℝ (fun y => launchPhase g y.1 y.2) (z, v)
  let w := tang (g z) e.2
  have he : tx s e.1 = z := tx_sp z
  have hl : Lives g s e s :=
    lives_refl ⟨(by simpa only [Prod.fst, Prod.snd, he]), mom_ne h.sliced hv ht⟩
  have hz : event g s e s = z := by simpa [event]
  have hb : beam g s (f s) = v := by
    simpa [f] using beam_launchPhase h.sliced hv ht
  have hd := hl.base_deriv
  have hp := hl.parallel
  rw [ray_self, he] at hd
  rw [hb, hz, ray_self] at hp
  have h₁ : HasFDerivAt (fun y => launchPhase g y.1 y.2) L
      (event g s e s, beam g s (f s)) := by
    rw [hz, hb]
    exact ((cd_launchPhase h.cd v).differentiableAt (by decide)).hasFDerivAt
  have h₂ := h₁.comp_hasDerivAt s (hd.prodMk hp)
  have hi : L (w, -christApply g z w v) = field g (s, e) := by
    have hr := hl.deriv
    rw [ray_self] at hr
    refine (h₂.congr_of_eventuallyEq ?_).unique hr
    exact hl.eventually_end.mono fun _ hu => (launchPhase_beam hu.finish).symm
  change L _ = (a • v) 0 • field g (s, e)
  have hw : v 0 • w = v := tang_mom h.sliced hv ht
  rw [← hi, ← map_smul, Prod.smul_mk, smul_neg, ← Coord.christApply_smul_left,
    Pi.smul_apply, smul_eq_mul, mul_smul, hw]

namespace GeoPath

variable {z W : ℝ → V 4}

lemma ham (h : GeoPath g I z W) :
    HamPath g I (fun u => z u 0) (fun u => launchPhase g (z u) (W u)) where
  dom u hu :=
    ⟨(by simpa [launchPhase] using h.regular u hu),
      mom_ne (h.regular u hu).sliced (h.null u hu) (h.pos u hu)⟩
  deriv u hu := by
    obtain ⟨a, hz, hW⟩ := h.deriv u hu
    have hd := (cd_launchPhase (h.regular u hu).cd (W u)).differentiableAt (by decide)
    refine ⟨(a • W u) 0, ?_, ?_⟩
    · exact (hasDerivWithinAt_pi.mp hz) 0
    · rw [← deriv_launchPhase (h.regular u hu) (h.null u hu) (h.pos u hu)]
      exact hd.hasFDerivAt.comp_hasDerivWithinAt u (hz.prodMk hW)

lemma endpoint (h : GeoPath g I z W) (hI : IsPreconnected I)
    (hs : s ∈ I) (ht : t ∈ I) :
    Through g (z '' I) (z s 0) (launchPhase g (z s) (W s)) (z t 0) ∧
      ray g (z s 0) (launchPhase g (z s) (W s)) (z t 0) = launchPhase g (z t) (W t) :=
  ⟨h.ham.through hI hs ht (fun u hu => by simpa [launchPhase] using mem_image_of_mem z hu),
    (h.ham.endpoint hI hs ht).2⟩

lemma sol (h : GeoPath g I z W) (hz : ∀ u ∈ I, z u 0 = u) :
    (rays g).Sol (fun u => launchPhase g (z u) (W u)) I :=
  h.ham.sol hz

end GeoPath

end

/-! ## Changes and base convergence

Provides methods implementing `ChangeAPI`; for those also used internally,
we append primes to distinguish from the exports. -/

variable {h : Met} {C : Change} {z : V 4}

namespace Change

lemma cd_metric' (C : Change)
    (hf : ContDiffAt ℝ (n + 1) C.f z) (hw : ContDiffAt ℝ n C.w z)
    (hh : ContDiffAt ℝ n h (C.f z)) :
    ContDiffAt ℝ n (C.metric h) z :=
  (hh.comp z (hf.of_le (by simp))).pull (hw.smul (hf.jacmat le_rfl))

variable {ι : Type*} {l : Filter ι} {Ci : ι → Change} {hi : ι → Met}

lemma TendsAt.of_le {m : ℕ∞ω} (hc : TendsAt n l Ci C z) (hm : m ≤ n) :
    TendsAt m l Ci C z :=
  ⟨hc.map.of_le (by gcongr), hc.weight.of_le hm, hc.sign⟩

lemma TendsAt.tends_jac (hc : TendsAt n l Ci C z) :
    TendsCAt n l (fun i => (Ci i).jac) C.jac z := by
  have eq (c : Change) : c.jac = (matCL 4 4).symm ∘ fderiv ℝ c.f :=
    funext fun x => ((matCL 4 4).symm_apply_eq.mpr (matCL_jacmat c.f x).symm).symm
  simp_rw [eq]
  exact (hc.map.fderiv_right le_rfl).post (matCL 4 4).symm.contDiff.contDiffAt

lemma tends_metric' (C : Change) (hc : TendsAt n l Ci C z)
    (ht : TendsCAt n l hi h (C.f z)) :
    TendsCAt n l (fun i => (Ci i).metric (hi i)) (C.metric h) z :=
  (((hc.map.of_le (by simp)).andThen ht).prodMk (hc.weight.smul hc.tends_jac)).post
    (contDiffAt_fst.pull contDiffAt_snd)

lemma Positive.stable (hp : C.Positive h z) {zi : ι → V 4}
    (hj : Tendsto (fun i => (Ci i).jac (zi i)) l (𝓝 (C.jac z)))
    (hs : ∀ᶠ i in l, (Ci i).σ = C.σ)
    (ht : Tendsto (fun i => hi i (zi i)) l (𝓝 (h z))) :
    ∀ᶠ i in l, (Ci i).Positive (hi i) (zi i) := by
  obtain ⟨v, ⟨hn, hv⟩, hd⟩ := hp
  have he := tendsto_pi_nhds.mp (hj.matrix_mulVec (tendsto_const_nhds (x := v))) 0
  filter_upwards [hs, (he.const_mul C.σ).eventually (lt_mem_nhds hd),
    (ht.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hn)]
    with i hs hu hb
  exact ⟨v, ⟨hb, hv⟩, hs.symm ▸ hu⟩

lemma At.eventually' (ha : C.At g h z) :
    ∀ᶠ x in 𝓝 z, C.At g h x := by
  have hj : ContDiffAt ℝ 1 C.jac z := ha.cd.jacmat le_rfl
  have hp := ha.positive.stable (Ci := fun _ => C) (hi := fun _ => g)
    (zi := id) hj.continuousAt.tendsto (Eventually.of_forall fun _ => rfl)
    ha.source.cd.continuousAt.tendsto
  filter_upwards [ha.source.eventually,
    ha.cd.continuousAt.tendsto.eventually ha.target.eventually,
    ha.cd.eventually (by decide), ha.cd_w.eventually (by decide),
    ha.cd_w.continuousAt.tendsto.eventually (lt_mem_nhds ha.pos),
    ha.eqn.eventually_nhds, hp] with _ a b c d e f h
  exact ⟨a, b, c, d, e, ha.sign, f, h⟩

lemma Ready.toAt' (ha : C.Ready h z) : C.At (C.metric h) h z where
  source := by
    have hc := cd_metric' C ha.cd ha.cd_w ha.target.cd
    refine ⟨hc, hc.continuousAt.tendsto.eventually_sliced ha.sliced ?_⟩
    exact (ha.cd.continuousAt.tendsto.eventually ha.target.sliced_near).mono
      fun _ hx => hx.isSymm.pull _
  target := ha.target
  cd := ha.cd.of_le (by decide)
  cd_w := ha.cd_w.of_le (by decide)
  pos := ha.pos
  sign := ha.sign
  eqn := EventuallyEq.rfl
  positive := ha.positive

lemma Ready.eventually' (ha : C.Ready h z) :
    ∀ᶠ x in 𝓝 z, C.Ready h x := by
  filter_upwards [ha.toAt'.eventually', ha.cd.eventually (by decide),
    ha.cd_w.eventually (by decide)] with _ b d w
  exact ⟨b.target, d, w, b.pos, ha.sign, b.source.sliced, b.positive⟩

lemma Ready.stable' (ha : C.Ready h z) {W : Set (V 4)}
    (hc : TendsAt 2 l Ci C z) (ht : BaseLimit l hi h W) (hm : C.f z ∈ W) :
    ∀ᶠ y in l ×ˢ 𝓝 z, (Ci y.1).Ready (hi y.1) y.2 := by
  have hr : ∀ᶠ y in l ×ˢ 𝓝 z, Regular (hi y.1) ((Ci y.1).f y.2) :=
    (tendsto_fst.prodMk hc.map.tendsto).eventually (ht.eventually_regular _ hm)
  have hg := (tends_metric' C (hc.of_le (by decide)) (ht.metric _ hm)).tendsto
  have hs := tendsto_fst.eventually (l₁ := l ×ˢ 𝓝 z) hc.sign
  have hp := ha.positive.stable (l := l ×ˢ 𝓝 z) (Ci := fun y => Ci y.1)
    (hi := fun y => (Ci y.1).metric (hi y.1)) (zi := Prod.snd)
    hc.tends_jac.tendsto hs hg
  filter_upwards [hr, hc.map.eventually_contDiffAt le_rfl (by decide),
    hc.weight.eventually_contDiffAt le_rfl (by decide),
    hc.weight.tendsto.eventually (lt_mem_nhds ha.pos), hs,
    hg.eventually_sliced ha.sliced (hr.mono fun _ h => h.sliced.isSymm.pull _), hp]
    with _ r d e p s b c
  exact ⟨r, d, e, p, (congrArg (· ^ 2) s).trans ha.sign, b, c⟩

end Change

lemma BaseLimit.change {ι : Type*} {l : Filter ι} {hi : ι → Met} {W : Set (V 4)}
    (ht : BaseLimit l hi h W) {U : Set (V 4)} (ho : IsOpen U) (hm : MapsTo C.f U W)
    (hr : ∀ z ∈ U, C.Ready h z)
    {Ci : ι → Change} (hc : ∀ z ∈ U, Change.TendsAt 2 l Ci C z) :
    BaseLimit l (fun i => (Ci i).metric (hi i)) (C.metric h) U where
  op := ho
  regular _ hz := (hr _ hz).toAt'.source
  eventually_regular _ hz := ((hr _ hz).stable' (hc _ hz) ht (hm hz)).mono
    fun _ ha => ha.toAt'.source
  metric _ hz := C.tends_metric' ((hc _ hz).of_le (by decide)) (ht.metric _ (hm hz))

/-! ## Inverses -/

namespace Change

lemma jac_mulVec (C : Change) (z v : V 4) :
    C.jac z *ᵥ v = fderiv ℝ C.f z v := jacmat_mulVec ..

lemma metric_eq (C : Change) (h : Met) (z : V 4) :
    C.metric h z = C.w z ^ 2 • pull (h (C.f z)) (C.jac z) := pull_smul ..

namespace At

lemma pull_jac' (ha : C.At g h z) :
    g z = C.w z ^ 2 • pull (h (C.f z)) (C.jac z) :=
  ha.eqn.self_of_nhds.trans (C.metric_eq ..)

lemma det_ne (ha : C.At g h z) : (C.jac z).det ≠ 0 := by
  have hd := ha.source.sliced.det_ne
  rw [ha.pull_jac', ← smul_pull] at hd
  exact (pull_det_ne_iff.mp hd).2

lemma invertible (ha : C.At g h z) : (fderiv ℝ C.f z).IsInvertible := by
  have hb : Function.Bijective (fderiv ℝ C.f z) := by
    rw [← show (C.jac z).mulVec = (fderiv ℝ C.f z) from funext (C.jac_mulVec _)]
    exact ⟨mulVec_injective_iff_det_ne.mpr ha.det_ne,
      mulVec_surjective_iff_det_ne.mpr ha.det_ne⟩
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ C.f z) hb).toContinuousLinearEquiv, rfl⟩

lemma map_nhds (ha : C.At g h z) : map C.f (𝓝 z) = 𝓝 (C.f z) := by
  obtain ⟨A, hA⟩ := ha.invertible
  have hd := ha.cd.hasStrictFDerivAt (by decide)
  rw [← hA] at hd
  exact hd.map_nhds_eq_of_equiv

lemma exists_leftInv (ha : C.At g h z) :
    ∃ φ, ContDiffAt ℝ 2 φ (C.f z) ∧ ∀ᶠ x in 𝓝 z, φ (C.f x) = x := by
  obtain ⟨A, hA⟩ := ha.invertible
  have hd := ha.cd.hasStrictFDerivAt (by decide)
  rw [← hA] at hd
  exact ⟨_, ha.cd.to_localInverse hd.hasFDerivAt (by decide), hd.eventually_left_inverse⟩

lemma σ_mul (ha : C.At g h z) (r : ℝ) : C.σ * (C.σ * r) = r := by
  rw [← mul_assoc, ← sq, ha.sign, one_mul]

lemma jac_bil (ha : C.At g h z) (v w : V 4) :
    bil (g z) v w = C.w z ^ 2 * bil (h (C.f z)) (C.jac z *ᵥ v) (C.jac z *ᵥ w) := by
  rw [ha.pull_jac', smul_bil, bil_pull]

variable {φ : V 4 → V 4}

lemma inverse_jac (ha : C.At g h z) (hφ : ContDiffAt ℝ 2 φ (C.f z))
    (hl : ∀ᶠ x in 𝓝 z, φ (C.f x) = x) :
    (C.inverse φ).jac (C.f z) = (C.jac z)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  have he : φ ∘ C.f =ᶠ[𝓝 z] id := hl
  exact (jacmat_comp (hφ.differentiableAt (by decide))
      (ha.cd.differentiableAt (by decide))).symm.trans (he.jacmat_eq.trans jacmat_id)

lemma inverse' (ha : C.At g h z) (hφ : ContDiffAt ℝ 2 φ (C.f z))
    (hl : ∀ᶠ x in 𝓝 z, φ (C.f x) = x) :
    (C.inverse φ).At h g (C.f z) where
  source := ha.target
  target := by simpa [Change.inverse, hl.self_of_nhds] using ha.source
  cd := hφ
  cd_w := by
    have hw : ContDiffAt ℝ 1 C.w (φ (C.f z)) := by
      rw [hl.self_of_nhds]; exact ha.cd_w
    exact (hw.comp _ (hφ.of_le (by decide))).inv (by simpa [hl.self_of_nhds] using ha.pos.ne')
  pos := by simpa [Change.inverse, hl.self_of_nhds] using ha.pos
  sign := ha.sign
  eqn := by
    rw [← ha.map_nhds]
    apply eventually_map.mpr
    filter_upwards [ha.eventually',
      ha.cd.continuousAt.tendsto.eventually (hφ.eventually (by decide)), hl.eventually_nhds]
      with y a b l
    rw [metric_eq, a.inverse_jac b l]
    simp only [Change.inverse, l.self_of_nhds]
    rw [a.pull_jac', smul_pull, pull_pull_inv _ a.det_ne, inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ a.pos.ne')]
  positive := by
    obtain ⟨v, ⟨hn, hv⟩, hj⟩ := ha.positive
    refine ⟨C.σ • (C.jac z *ᵥ v), ⟨?_, hj⟩, ?_⟩
    · rw [bil_smul_smul, ha.sign, one_mul]
      rw [ha.jac_bil] at hn
      exact neg_of_mul_neg_right hn (sq_nonneg _)
    · rw [ha.inverse_jac hφ hl, Matrix.mulVec_smul, inv_mulVec_mulVec₀ ha.det_ne]
      exact (ha.σ_mul _).symm ▸ hv

lemma push_inverse' (ha : C.At g h z) (hφ : ContDiffAt ℝ 2 φ (C.f z))
    (hl : ∀ᶠ x in 𝓝 z, φ (C.f x) = x) :
    (C.inverse φ).push h (C.f z) = C.back h z := by
  funext q
  rw [push, ha.inverse_jac hφ hl, mat_inv_inv ha.det_ne]; rfl

end At

/-! ## Regularity of momentum maps -/

lemma push_smul' (C : Change) (g : Met) (z : V 4) {r : ℝ} (hr : 0 ≤ r) (p : V 3) :
    C.push g z (r • p) = r • C.push g z p := by
  rw [push, wav_smul _ _ hr, Matrix.mulVec_smul, smul_comm, sp_smul]; rfl

lemma back_smul' (C : Change) (h : Met) (z : V 4) {r : ℝ} (hr : 0 ≤ r) (q : V 3) :
    C.back h z (r • q) = r • C.back h z q := by
  rw [back, wav_smul _ _ hr, Matrix.mulVec_smul, smul_comm, sp_smul]; rfl

variable {ι : Type*} {l : Filter ι} {Ci : ι → Change} {gi hi : ι → Met}

lemma TendsAt.tendsto_σ (hc : TendsAt n l Ci C z) :
    Tendsto (fun i => (Ci i).σ) l (𝓝 C.σ) :=
  tendsto_const_nhds.congr' (EventuallyEq.symm hc.sign)

private lemma tends_spWav {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {si : ι → ℝ} {s : ℝ} {Gi Ji : ι → X → Mat 4 4} {G J : X → Mat 4 4} {p : X → V 3}
    (hs : Tendsto si l (𝓝 s)) (hj : TendsCAt n l Ji J x) (hg : TendsCAt n l Gi G x)
    (hp : ContDiffAt ℝ n p x) (h : Sliced (G x)) (hne : p x ≠ 0) :
    TendsCAt n l (fun i y => sp (si i • ((Ji i y)ᵀ *ᵥ wav (Gi i y) (p y))))
      (fun y => sp (s • ((J y)ᵀ *ᵥ wav (G y) (p y)))) x :=
  let hw := (hg.prodMk hp.tendsCAt).post (cd_wav h hne)
  ((tendsCAt_const hs).smul ((hj.prodMk hw).post
    (contDiffAt_fst.matrix_transpose.matrix_mulVec contDiffAt_snd))).post contDiffAt_id.sp

lemma At.tends_push (ha : C.At g h z) (hc : TendsAt n l Ci C z)
    (hg : TendsCAt n l gi g z) (hp : p ≠ 0) :
    TendsCAt n l (fun i y => (Ci i).push (gi i) y.1 y.2)
      (fun y => C.push g y.1 y.2) (z, p) :=
  let hj := hc.tends_jac.post (contDiffAt_id.matrix_inv ha.det_ne)
  tends_spWav hc.tendsto_σ (hj.fst' (y := p)) hg.fst' contDiffAt_snd ha.source.sliced hp

lemma At.tends_back (ha : C.At g h z) (hc : TendsAt n l Ci C z)
    (hh : TendsCAt n l hi h (C.f z)) (hp : p ≠ 0) :
    TendsCAt n l (fun i y => (Ci i).back (hi i) y.1 y.2)
      (fun y => C.back h y.1 y.2) (z, p) :=
  let hg := (hc.map.of_le (by simp)).andThen hh
  tends_spWav hc.tendsto_σ (hc.tends_jac.fst' (y := p)) hg.fst' contDiffAt_snd ha.target.sliced hp

lemma At.tends_push_vert (ha : C.At g h z) {zi : ι → V 4}
    (hs : Tendsto (fun i => (Ci i).σ) l (𝓝 C.σ))
    (hj : Tendsto (fun i => (Ci i).jac (zi i)) l (𝓝 (C.jac z)))
    (hg : Tendsto (fun i => gi i (zi i)) l (𝓝 (g z))) (hp : p ≠ 0) :
    TendsCAt n l (fun i => (Ci i).push (gi i) (zi i)) (C.push g z) p :=
  tends_spWav hs ((tendsCAt_const hj).post (contDiffAt_id.matrix_inv ha.det_ne))
    (tendsCAt_const hg) contDiffAt_id ha.source.sliced hp

lemma At.tends_back_vert (ha : C.At g h z) {zi : ι → V 4}
    (hs : Tendsto (fun i => (Ci i).σ) l (𝓝 C.σ))
    (hj : Tendsto (fun i => (Ci i).jac (zi i)) l (𝓝 (C.jac z)))
    (hh : Tendsto (fun i => hi i ((Ci i).f (zi i))) l (𝓝 (h (C.f z)))) (hp : p ≠ 0) :
    TendsCAt n l (fun i => (Ci i).back (hi i) (zi i)) (C.back h z) p :=
  tends_spWav hs (tendsCAt_const hj) (tendsCAt_const hh) contDiffAt_id ha.target.sliced hp

lemma At.cd_push' (ha : C.At g h z) (hf : ContDiffAt ℝ (n + 1) C.f z)
    (hg : ContDiffAt ℝ n g z) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun y => C.push g y.1 y.2) (z, p) :=
  let hj : ContDiffAt ℝ n C.jac z := hf.jacmat le_rfl
  (tends_spWav (l := (⊤ : Filter Unit)) (tendsto_const_nhds (x := C.σ))
    ((hj.matrix_inv ha.det_ne).tendsCAt.fst' (y := p)) hg.tendsCAt.fst'
    contDiffAt_snd ha.source.sliced hp).contDiffAt

lemma At.cd_back' (ha : C.At g h z) (hf : ContDiffAt ℝ (n + 1) C.f z)
    (hh : ContDiffAt ℝ n h (C.f z)) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun y => C.back h y.1 y.2) (z, p) :=
  let hj : ContDiffAt ℝ n C.jac z := hf.jacmat le_rfl
  let hg := hh.comp z (hf.of_le (by simp))
  (tends_spWav (l := (⊤ : Filter Unit)) (tendsto_const_nhds (x := C.σ))
    (hj.tendsCAt.fst' (y := p)) hg.tendsCAt.fst'
    contDiffAt_snd ha.target.sliced hp).contDiffAt

end Change

/-! ## Connection under change of coordinates -/

private lemma Regular.isMetricAt_one {z : V 4} (hr : Regular g z) :
    Coord.IsMetricAt 1 g z :=
  ⟨hr.cd.of_le (by decide), hr.sliced_near.mono fun _ h => h.isSymm, hr.sliced.det_ne⟩

namespace Change

/-- Map on beam vectors. -/
def pushBeam (C : Change) (z v : V 4) : V 4 :=
  C.σ • C.w z ^ 2 • (C.jac z *ᵥ v)

lemma At.vel_pushBeam (ha : C.At g h z) (a : ℝ) (v : V 4) :
    (a * (C.σ * (C.w z ^ 2)⁻¹)) • C.pushBeam z v = C.jac z *ᵥ (a • v) := by
  have he : C.σ * (C.w z ^ 2)⁻¹ * C.σ = (C.w z ^ 2)⁻¹ := by
    rw [mul_right_comm, ← sq, ha.sign, one_mul]
  rw [pushBeam, mul_smul, smul_smul (C.σ * _), he,
    inv_smul_smul₀ (pow_ne_zero _ ha.pos.ne'), Matrix.mulVec_smul]

namespace At

variable [CurvatureAPI] [ConformalAPI]

lemma conn (ha : C.At g h z) (u v : V 4) (hperp : bil (g z) u v = 0) :
    C.w z • (C.jac z *ᵥ christApply g z u v -
      (christApply h (C.f z) (C.jac z *ᵥ u) (C.jac z *ᵥ v) +
        (fderiv ℝ C.jac z u) *ᵥ v)) =
    fderiv ℝ C.w z u • (C.jac z *ᵥ v) + fderiv ℝ C.w z v • (C.jac z *ᵥ u) := by
  have hg := ha.source.isMetricAt_one
  have hh := ha.target.isMetricAt_one
  have hp : Coord.IsMetricAt 1 (Coord.pullback C.f h) z :=
    ⟨(hh.contDiffAt.comp z (ha.cd.of_le (by decide))).pull (ha.cd.jacmat le_rfl),
      (ha.cd.continuousAt.tendsto.eventually hh.eventually_isSymm).mono fun _ hs => hs.pull _,
      pull_det_ne hh.det_ne ha.det_ne⟩
  have he := hg.conformal_christApply hp ha.cd_w ha.pos.ne'
    (ha.eventually'.mono fun _ a => a.pull_jac') u v
  rw [hperp, zero_smul, sub_zero] at he
  unfold jac
  rw [← hh.christApply_pullback ha.cd ha.det_ne, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_smul, he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

omit [CurvatureAPI] [ConformalAPI] in
private lemma cancel_conn {m k d b : V 4} {w r : ℝ}
    (he : w • (m - (k + d)) = r • b + r • b) :
    w ^ 2 • (d + -m) + (r * w + w * r) • b = -(w ^ 2 • k) := by
  have hp : (r * w + w * r) • b = w ^ 2 • (m - (k + d)) := by
    rw [sq, mul_smul w w, he, mul_comm r, add_smul, smul_add, mul_smul]
  rw [hp, ← smul_add, ← smul_neg]
  congr 1
  abel

lemma deriv_pushBeam {y W : ℝ → V 4} (ha : C.At g h (y t))
    (hv : bil (g (y t)) (W t) (W t) = 0) {a : ℝ}
    (hy : HasDerivWithinAt y (a • W t) I t)
    (hW : HasDerivWithinAt W (-christApply g (y t) (a • W t) (W t)) I t) :
    HasDerivWithinAt (fun r => C.pushBeam (y r) (W r))
      (-christApply h (C.f (y t)) (C.jac (y t) *ᵥ (a • W t)) (C.pushBeam (y t) (W t))) I t := by
  let u := a • W t
  let dw := fderiv ℝ C.w (y t)
  have he := ha.conn u (W t) (by unfold u; rw [bil_smul_left, hv, mul_zero])
  have hs : dw (W t) • (C.jac (y t) *ᵥ u) = dw u • (C.jac (y t) *ᵥ W t) := by
    unfold u
    rw [Matrix.mulVec_smul, map_smul, smul_comm, smul_eq_mul, mul_smul]
  rw [hs] at he
  rw [pushBeam, Coord.christApply_smul_right, Coord.christApply_smul_right,
    ← smul_neg, ← cancel_conn he, ← Matrix.mulVec_neg]
  have hj : ContDiffAt ℝ 1 C.jac (y t) := ha.cd.jacmat le_rfl
  have hdj := (hj.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hdw := (ha.cd_w.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hy
  unfold pushBeam
  simp_rw [sq]
  exact ((hdw.mul hdw).smul (hdj.matrix_mulVec hW)).const_smul C.σ

end At

/-! ## Frame algebra -/

/-- Time-oriented Jacobian. -/
def signed (C : Change) (z : V 4) : Mat 4 4 := C.σ • C.jac z

lemma back_signed (C : Change) (h : Met) (z : V 4) :
    C.back h z = WaveFrame.back (h (C.f z)) (C.signed z) := by
  funext q
  rw [back, WaveFrame.back, signed, Matrix.transpose_smul, Matrix.smul_mulVec]

namespace At

lemma conformal (ha : C.At g h z) :
    pull (h (C.f z)) (C.signed z) = (C.w z ^ 2)⁻¹ • g z := by
  rw [signed, pull_smul, ha.sign, one_smul, ha.pull_jac',
    inv_smul_smul₀ (pow_ne_zero _ ha.pos.ne')]

lemma waveFrame (ha : C.At g h z) : WaveFrame (g z) (h (C.f z)) (C.signed z) where
  source := ha.source.sliced
  target := ha.target.sliced
  conformal := ⟨_, inv_pos.mpr (pow_pos ha.pos _), ha.conformal⟩
  positive := by
    obtain ⟨v, hv, hp⟩ := ha.positive
    refine ⟨v, hv, ?_⟩
    rw [signed, Matrix.smul_mulVec]; exact hp

lemma oriented' (ha : C.At g h z) (hv : bil (g z) v v ≤ 0) (ht : 0 < v 0) :
    0 < C.σ * (C.jac z *ᵥ v) 0 := by
  have := ha.waveFrame.oriented hv ht
  rw [signed, Matrix.smul_mulVec] at this
  exact this

lemma signed_inv (ha : C.At g h z) :
    (C.signed z)⁻¹ = C.σ • (C.jac z)⁻¹ := by
  rw [signed, mat_inv_real_smul, inv_eq_of_mul_eq_one_right (by rw [← sq, ha.sign])]

lemma push_signed (ha : C.At g h z) :
    C.push g z = WaveFrame.push (g z) (C.signed z) := by
  funext p
  rw [push, WaveFrame.push, ha.signed_inv, Matrix.transpose_smul, Matrix.smul_mulVec]

lemma wav_push' (ha : C.At g h z) (p : V 3) :
    wav (h (C.f z)) (C.push g z p) = C.σ • ((C.jac z)⁻¹ᵀ *ᵥ wav (g z) p) := by
  rw [ha.push_signed, ha.waveFrame.wav_push, ha.signed_inv, Matrix.transpose_smul,
    Matrix.smul_mulVec]

lemma wav_back' (ha : C.At g h z) (q : V 3) :
    wav (g z) (C.back h z q) = C.σ • ((C.jac z)ᵀ *ᵥ wav (h (C.f z)) q) := by
  rw [back_signed, ha.waveFrame.wav_back, signed, Matrix.transpose_smul, Matrix.smul_mulVec]

lemma back_push' (ha : C.At g h z) (p : V 3) :
    C.back h z (C.push g z p) = p := by
  rw [back_signed, ha.push_signed, ha.waveFrame.back_push]

lemma push_back' (ha : C.At g h z) (q : V 3) :
    C.push g z (C.back h z q) = q := by
  rw [back_signed, ha.push_signed, ha.waveFrame.push_back]

lemma push_ne' (ha : C.At g h z) (hp : p ≠ 0) :
    C.push g z p ≠ 0 := by rw [ha.push_signed]; exact ha.waveFrame.push_ne hp

lemma back_ne' (ha : C.At g h z) (hp : p ≠ 0) :
    C.back h z p ≠ 0 := by rw [back_signed]; exact ha.waveFrame.back_ne hp

lemma tang_push' (ha : C.At g h z) (hp : p ≠ 0) :
    C.jac z *ᵥ tang (g z) p =
      (C.jac z *ᵥ tang (g z) p) 0 • tang (h (C.f z)) (C.push g z p) := by
  have hs : C.σ ≠ 0 := fun he => by simpa [he] using ha.sign
  apply smul_right_injective _ hs
  have ht := ha.waveFrame.tang_push hp
  rw [← ha.push_signed, signed, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_smul] at ht
  exact ht

lemma light_push (ha : C.At g h z) (p : V 3) :
    light (h (C.f z)) (C.push g z p) = C.pushBeam z (light (g z) p) := by
  rw [ha.push_signed, light, ha.waveFrame.raise_push ha.conformal, signed,
    Matrix.smul_mulVec, inv_inv, smul_comm, pushBeam, light,
    Matrix.mulVec_neg, smul_neg, smul_neg]

end At

lemma Dilation.back_eq {r : ℝ} (hd : C.Dilation z r) (h : Met) (q : V 3) :
    C.back h z q = r • q := by
  funext i
  rw [← dotProduct_single_one (C.back h z q), back, hd.sign, one_smul, ← dot_tx_zero,
    transpose_mulVec_dot, hd.jac, dot_tx_zero, sp_wav, dotProduct_smul, dotProduct_single_one]
  rfl

lemma At.push_dilation' (ha : C.At g h z) {r : ℝ} (hd : C.Dilation z r) (p : V 3) :
    C.push g z p = r⁻¹ • p := by
  have he := ha.back_push' p
  rw [hd.back_eq] at he
  exact (inv_smul_smul₀ hd.pos.ne' _).symm.trans (congrArg (_ • ·) he)

/-! ## Phase points -/

lemma tx_phase (C : Change) (g : Met) (s : ℝ) (e : Phase) :
    tx (C.time (tx s e.1)) (C.phase g s e).1 = C.f (tx s e.1) :=
  tx_sp _

namespace At

lemma dom (ha : C.At g h (tx s e.1)) (he : e.2 ≠ 0) :
    (C.time (tx s e.1), C.phase g s e) ∈ domain h :=
  ⟨(by simpa only [Prod.fst, Prod.snd, tx_phase] using ha.target), ha.push_ne' he⟩

lemma beam_phase (ha : C.At g h (tx s e.1)) :
    beam h (C.time (tx s e.1)) (C.phase g s e) = C.pushBeam (tx s e.1) (beam g s e) := by
  rw [beam, tx_phase]; exact ha.light_push e.2

lemma launchPhase_map (ha : C.At g h (tx s e.1)) (he : e.2 ≠ 0) :
    launchPhase h (C.f (tx s e.1)) (C.pushBeam (tx s e.1) (beam g s e)) =
      C.phase g s e := by
  have hb := launchPhase_beam (ha.dom he)
  rw [tx_phase, ha.beam_phase] at hb
  exact hb

lemma pushBeam_null_pos (ha : C.At g h z) (hv : bil (g z) v v = 0) (ht : 0 < v 0) :
    bil (h (C.f z)) (C.pushBeam z v) (C.pushBeam z v) = 0 ∧ 0 < C.pushBeam z v 0 := by
  have hs := ha.source.sliced
  rw [← light_mom hs hv ht, ← ha.light_push]
  have hp := ha.push_ne' (mom_ne hs hv ht)
  exact ⟨light_null ha.target.sliced hp, light_pos ha.target.sliced hp⟩

lemma phase_inverse (ha : C.At g h (tx s e.1)) {φ : V 4 → V 4}
    (hφ : ContDiffAt ℝ 2 φ (C.f (tx s e.1))) (hl : ∀ᶠ x in 𝓝 (tx s e.1), φ (C.f x) = x) :
    (C.inverse φ).phase h (C.time (tx s e.1)) (C.phase g s e) = e := by
  rw [phase, tx_phase, ha.push_inverse' hφ hl]
  simp [Change.inverse, phase, hl.self_of_nhds, ha.back_push']

end At

end Change

/-! ## Ray mapping -/

variable {U : Set (V 4)}

namespace Through

lemma deriv_time (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
    ∃ a, HasDerivAt (fun u => C.time (event g s e u)) a t ∧ 0 < C.σ * a := by
  have i := ha _ ht.finish
  have hd := (i.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    ht.lives.base_deriv
  rw [← Change.jac_mulVec] at hd
  exact ⟨_, hasDerivAt_pi.mp hd 0,
    i.oriented' (tang_null i.source.sliced ht.lives.finish.2).le zero_lt_one⟩

lemma strictMono_time' (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
    StrictMonoOn (fun u => C.σ * C.time (event g s e u)) (uIcc s t) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro u hu
    exact (((ht.sub hu).deriv_time ha).choose_spec.1.const_mul C.σ).continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨a, hd, hp⟩ := (ht.sub (interior_subset hu)).deriv_time ha
    rwa [(hd.const_mul C.σ).deriv]

end Through

variable [CurvatureAPI] [ConformalAPI]

lemma GeoPath.map {y W : ℝ → V 4} (hp : GeoPath g I y W)
    (ha : ∀ t ∈ I, C.At g h (y t)) :
    GeoPath h I (C.f ∘ y) (fun t => C.pushBeam (y t) (W t)) where
  regular t ht := (ha t ht).target
  null t ht := ((ha t ht).pushBeam_null_pos (hp.null t ht) (hp.pos t ht)).1
  pos t ht := ((ha t ht).pushBeam_null_pos (hp.null t ht) (hp.pos t ht)).2
  deriv t ht := by
    obtain ⟨a, hy, hw⟩ := hp.deriv t ht
    have i := ha t ht
    refine ⟨a * (C.σ * (C.w (y t) ^ 2)⁻¹), ?_⟩
    rw [i.vel_pushBeam]
    refine ⟨?_, i.deriv_pushBeam (hp.null t ht) hy hw⟩
    rw [Change.jac_mulVec]
    exact (i.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t hy

lemma Through.map_ray (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
    Through h (C.f '' U) (C.time (tx s e.1)) (C.phase g s e)
      (C.time (event g s e t)) ∧
    ray h (C.time (tx s e.1)) (C.phase g s e) (C.time (event g s e t)) =
      C.phase g t (ray g s e t) := by
  have hm (u) (hu : u ∈ uIcc s t) : event g s e u ∈ U := (ht.sub hu).finish
  have hp := ht.lives.path.map (fun u hu => ha _ (hm u hu))
  have hr := hp.endpoint isPreconnected_Icc left_mem_uIcc right_mem_uIcc
  simp only [Function.comp_apply, event, ray_self] at hr
  rw [(ha _ ht.start).launchPhase_map ht.lives.start.2,
    (ha _ ht.finish).launchPhase_map ht.lives.finish.2] at hr
  exact ⟨hr.1.mono (by rintro _ ⟨u, hu, rfl⟩; exact mem_image_of_mem C.f (hm u hu)), hr.2⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
