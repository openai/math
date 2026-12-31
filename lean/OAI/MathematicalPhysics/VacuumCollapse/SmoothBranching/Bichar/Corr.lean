module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Corrected rays

Flow in corrected coordinates, with cocycle property, generator,
derivatives, and contact law. Also C⁰ convergence and the Lite generator criterion.

For the basic fiberwise results on corrections
see `Lite`; for time shifts see `Shift`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter ContinuousLinearMap
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

variable {g : Met} {c : Corr} {s t u : ℝ} {e : Phase}

/-! ## Flow law -/

def cDomain (g : Met) (c : Corr) : Set (ℝ × Phase) :=
  {q | q ∈ domain g ∧ c.Regular 1 (tx q.1 q.2.1)}

lemma clives_refl (he : (s, e) ∈ cDomain g c) : CLives g c s e s :=
  through_refl ⟨he.1.1, he.2.fiber.undress_ne he.1.2⟩ he.2

lemma cRay_fst (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) :
    (cRay g c s e t).1 = (ray g s (c.undress s e) t).1 := rfl

lemma pcRay_fst (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) :
    (pcRay g c s e t).1 = (cRay g c s e t).1 := rfl

lemma cRay_self (h : c.Fiber (tx s e.1)) :
    cRay g c s e s = e := by rw [cRay, ray_self, h.dress_undress]

lemma pcRay_self (h : c.Fiber (tx s e.1)) :
    pcRay g c s e s = normed e := by rw [pcRay, cRay_self h]

lemma clives_dress :
    CLives g c s (c.dress s e) t ↔ Through g {z | c.Regular 1 z} s e t := by
  unfold CLives
  constructor
  · intro h
    have hc : c.Regular 1 (tx s e.1) := h.start
    rwa [hc.fiber.undress_dress] at h
  · intro h
    have hc : c.Regular 1 (tx s e.1) := h.start
    rwa [hc.fiber.undress_dress]

lemma cRay_dress (h : c.Fiber (tx s e.1)) :
    cRay g c s (c.dress s e) t = c.dress t (ray g s e t) := by
  rw [cRay, h.undress_dress]

namespace CLives

variable (h : CLives g c s e t)
include h

lemma through : Through g {z | c.Regular 1 z} s (c.undress s e) t := h

lemma lives : Lives g s (c.undress s e) t := h.through.lives

lemma start : (s, e) ∈ cDomain g c := by
  have hc : c.Regular 1 (tx s e.1) := h.through.start
  refine ⟨⟨h.lives.start.1, fun he => h.lives.start.2 ?_⟩, hc⟩
  rw [Corr.undress_snd, he, hc.fiber.bwd_zero]

lemma finish : (t, cRay g c s e t) ∈ cDomain g c := by
  have hf := h.lives.finish
  have hc : c.Regular 1 (tx t (ray g s (c.undress s e) t).1) := h.through.finish
  exact ⟨⟨hf.1, hc.fiber.dress_ne hf.2⟩, hc⟩

lemma start_ne : e.2 ≠ 0 := h.start.1.2

lemma ne : (cRay g c s e t).2 ≠ 0 := h.finish.1.2

lemma regular_start : c.Regular 1 (tx s e.1) := h.start.2

lemma regular_finish : c.Regular 1 (tx t (cRay g c s e t).1) := h.finish.2

lemma regular_end : c.Regular 1 (tx t (ray g s (c.undress s e) t).1) := h.regular_finish

lemma self_eq : cRay g c s e s = e := cRay_self h.regular_start.fiber

lemma sub (hu : u ∈ uIcc s t) : CLives g c s e u := h.through.sub hu

lemma undress : c.undress t (cRay g c s e t) = ray g s (c.undress s e) t :=
  h.regular_end.fiber.undress_dress

lemma rev : CLives g c t (cRay g c s e t) s :=
  clives_dress.mpr h.through.rev

lemma back : cRay g c t (cRay g c s e t) s = e := by
  rw [cRay, h.undress, h.lives.back, h.regular_start.fiber.dress_undress]

lemma trans (h' : CLives g c t (cRay g c s e t) u) : CLives g c s e u :=
  h.through.trans (clives_dress.mp h')

lemma iff : CLives g c t (cRay g c s e t) u ↔ CLives g c s e u :=
  ⟨h.trans, fun h' => h.rev.trans (by rwa [h.back])⟩

lemma comp (hu : CLives g c s e u) :
    cRay g c t (cRay g c s e t) u = cRay g c s e u := by
  rw [cRay, h.undress, h.lives.comp hu.lives, cRay]

lemma eventually :
    ∀ᶠ a in 𝓝 (s, e, t), CLives g c a.1 a.2.1 a.2.2 := by
  have hu : ContinuousAt (fun a => c.undress a.1 a.2.1) (s, e, t) :=
    (h.regular_start.cd_undress h.start_ne).continuousAt.comp
      (f := fun a : ℝ × Phase × ℝ => (a.1, a.2.1)) (x := (s, e, t))
      (continuousAt_fst.prodMk continuousAt_snd.fst)
  exact (continuousAt_fst.prodMk (hu.prodMk continuousAt_snd.snd)).eventually
    (h.through.eventually (c.isOpen_regular 1))

lemma eventually_end : ∀ᶠ u in 𝓝 t, CLives g c s e u :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    h.eventually

end CLives

/-! ## Projective flow -/

variable {r : ℝ}

lemma clives_rescale (hr : 0 < r) :
    CLives g c s (rescale r e) t ↔ CLives g c s e t := by
  by_cases hc : c.Fiber (tx s e.1)
  · rw [CLives, hc.undress_rescale hr.le, through_rescale hr]; rfl
  · exact ⟨fun h => (hc h.regular_start.fiber).elim, fun h => (hc h.regular_start.fiber).elim⟩

lemma clives_normed : CLives g c s (normed e) t ↔ CLives g c s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, clives_rescale hr]

namespace CLives

variable (h : CLives g c s e t)
include h

lemma rad_pc : rad (pcRay g c s e t).2 = 1 :=
  rad_normed h.ne

lemma c_rescale (hr : 0 < r) :
    cRay g c s (rescale r e) t = rescale r (cRay g c s e t) := by
  rw [cRay, h.regular_start.fiber.undress_rescale hr.le, ray_rescale hr,
    h.regular_end.fiber.dress_rescale hr.le, cRay]

lemma pc_rescale (hr : 0 < r) :
    pcRay g c s (rescale r e) t = pcRay g c s e t := by
  rw [pcRay, h.c_rescale hr, normed_rescale hr, pcRay]

lemma pc_normed :
    pcRay g c s (normed e) t = pcRay g c s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, h.pc_rescale hr]

lemma pc_self : pcRay g c s e s = normed e :=
  pcRay_self h.regular_start.fiber

lemma pc_iff : CLives g c t (pcRay g c s e t) u ↔ CLives g c s e u :=
  clives_normed.trans h.iff

lemma pc_rev : CLives g c t (pcRay g c s e t) s :=
  clives_normed.mpr h.rev

lemma pc_comp (hu : CLives g c s e u) :
    pcRay g c t (pcRay g c s e t) u = pcRay g c s e u := by
  change pcRay g c t (normed _) u = _
  rw [(h.iff.mpr hu).pc_normed, pcRay, h.comp hu, pcRay]

lemma pc_back : pcRay g c t (pcRay g c s e t) s = normed e := by
  rw [h.pc_comp (clives_refl h.start), h.pc_self]

lemma pc_eq :
    pcRay g c s e t = normed (c.dress t (pRay g s (c.undress s e) t)) :=
  h.regular_end.fiber.dress_normed.symm

lemma pc_undress :
    normed (c.undress t (pcRay g c s e t)) = pRay g s (c.undress s e) t := by
  calc
    _ = normed (c.undress t (cRay g c s e t)) := h.regular_finish.fiber.symm.dress_normed
    _ = _ := by rw [h.undress, pRay]

end CLives

/-! ## Regularity and generator -/

variable {k : ℕ∞ω}

lemma cField_dress (hc : c.Fiber (tx s e.1)) :
    cField g c (s, c.dress s e) =
      fderiv ℝ (fun a => c.dress a.1 a.2) (s, e) (1, field g (s, e)) := by
  simp only [cField, hc.undress_dress]

lemma Corr.Regular.deriv_dress (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0)
    {f : ℝ → Phase} (hs : f s = e)
    (hd : HasDerivAt f (field g (s, e)) s) :
    HasDerivAt (fun t => c.dress t (f t)) (cField g c (s, c.dress s e)) s := by
  subst e
  rw [cField_dress hc.fiber]
  exact (hc.cd_dress he).differentiableAt_one.hasFDerivAt.comp_hasDerivAt s
    (f := fun t => (t, f t)) ((hasDerivAt_id' s).prodMk hd)

namespace CLives

variable (h : CLives g c s e t)
include h

lemma cd (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hc : Along g s (c.undress s e) t (fun z => ContDiffAt ℝ (k + 1) g z))
    (hs : c.Regular k (tx s e.1)) (ht : c.Regular k (tx t (cRay g c s e t).1)) :
    ContDiffAt ℝ k (inputs (cRay g c)) (s, e, t) := by
  have hi : ContDiffAt ℝ k (fun y => (y.1, y.2.1)) (s, e, t) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hd := cdComp hi (hs.cd_undress h.start_ne)
  have hr := cdComp (contDiffAt_fst.prodMk (hd.prodMk contDiffAt_snd.snd))
    (h.lives.cd hk hk' hc)
  rw [cRay_fst] at ht
  exact cdComp (contDiffAt_snd.snd.prodMk hr) (ht.cd_dress h.lives.finish.2)

lemma cd1 : ContDiffAt ℝ 1 (inputs (cRay g c)) (s, e, t) :=
  h.cd le_rfl (by decide) (fun _ hu => (h.lives.sub hu).finish.1.cd)
    h.regular_start h.regular_finish

lemma pc_cd1 : ContDiffAt ℝ 1 (inputs (pcRay g c)) (s, e, t) :=
  cdComp h.cd1 (cd_normed h.ne)

lemma deriv : HasDerivAt (cRay g c s e) (cField g c (t, cRay g c s e t)) t := by
  exact h.regular_end.deriv_dress h.lives.finish.2 (f := ray g s _) rfl h.lives.deriv

lemma norm_deriv :
    HasDerivAt (pcRay g c s e) (pcField g c (t, cRay g c s e t)) t :=
  (diff_normed h.ne).hasFDerivAt.comp_hasDerivAt t h.deriv

lemma pc_deriv :
    HasDerivAt (pcRay g c s e) (pcField g c (t, pcRay g c s e t)) t := by
  have hl := h.pc_iff.mpr h
  have hd := hl.norm_deriv
  rw [hl.self_eq] at hd
  exact hd.congr_of_eventuallyEq (h.eventually_end.mono fun _ hu => (h.pc_comp hu).symm)

end CLives

lemma Corr.Regular.d_dress_undress (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0)
    (r : ℝ) (v : Phase) :
    fderiv ℝ (fun a => c.dress a.1 a.2) (s, c.undress s e)
      (r, fderiv ℝ (fun a => c.undress a.1 a.2) (s, e) (r, v)) = v := by
  have hu := (hc.cd_undress he).differentiableAt_one.hasFDerivAt
  have hc' : c.Regular 1 (tx s (c.undress s e).1) := hc
  have hd := (hc'.cd_dress (hc.fiber.undress_ne he)).differentiableAt_one.hasFDerivAt
  have hm := hd.comp (s, e) (hasFDerivAt_fst.prodMk hu)
  have hz : ContinuousAt (fun a => tx a.1 a.2.1) (s, e) :=
    continuousAt_fst.tx continuousAt_snd.fst
  have heq := hm.unique (hasFDerivAt_snd.congr_of_eventuallyEq
    ((hz.eventually hc.eventually).mono fun _ hc => hc.fiber.dress_undress))
  exact DFunLike.congr_fun heq (r, v)

lemma Corr.Regular.undress_cField (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) :
    fderiv ℝ (fun a => c.undress a.1 a.2) (s, e)
      (1, cField g c (s, e)) = field g (s, c.undress s e) := by
  have hc' : c.symm.Regular 1 (tx s (c.undress s e).1) := hc.symm
  have h := hc'.d_dress_undress (hc.fiber.undress_ne he) 1 (field g (s, c.undress s e))
  rw [show c.symm.undress s (c.undress s e) = e from hc.fiber.dress_undress] at h
  exact h

lemma isOpen_cDomain (g : Met) (c : Corr) : IsOpen (cDomain g c) := by
  have hz : Continuous (fun q : ℝ × Phase => tx q.1 q.2.1) :=
    continuous_fst.tx continuous_snd.fst
  exact (isOpen_domain g).inter ((c.isOpen_regular 1).preimage hz)

lemma cd_cField (hq : (s, e) ∈ domain g)
    (hg : ContDiffAt ℝ (k + 1) g (tx s e.1)) (hc : c.Regular (k + 1) (tx s e.1)) :
    ContDiffAt ℝ k (cField g c) (s, e) := by
  have hu := hc.cd_undress hq.2
  have he := hc.fiber.undress_ne hq.2
  have hc' : c.Regular (k + 1) (tx s (c.undress s e).1) := hc
  have hd := (hc'.cd_dress he).fderiv_right (m := k) le_rfl
  have hf := cd_field (e := c.undress s e) hg hq.1.sliced he
  exact cdComp (contDiffAt_fst.prodMk (hu.of_le le_self_add))
    (hd.clm_apply (contDiffAt_const.prodMk hf))

lemma cd1_cField (hq : (s, e) ∈ domain g) (hc : c.Regular 2 (tx s e.1)) :
    ContDiffAt ℝ 1 (cField g c) (s, e) :=
  cd_cField hq hq.1.cd hc

lemma continuous_cField (hq : (s, e) ∈ cDomain g c) : ContinuousAt (cField g c) (s, e) :=
  (cd_cField (k := 0) hq.1 (hq.1.1.cd.of_le (by decide)) hq.2).continuousAt

lemma pcField_unit (g : Met) : pcField g Corr.unit = pField g := by
  funext q
  rw [pcField, cField_unit, pField]

lemma cd_pcField (he : e.2 ≠ 0) (hc : ContDiffAt ℝ k (cField g c) (s, e)) :
    ContDiffAt ℝ k (pcField g c) (s, e) :=
  (cdComp contDiffAt_snd ((cd_normed he).fderiv_right (m := k) le_rfl)).clm_apply hc

lemma cField_rescale (he : (s, e) ∈ cDomain g c) (hr : 0 < r) :
    cField g c (s, rescale r e) = rescale r (cField g c (s, e)) := by
  have hl := clives_refl he
  have hs := ((clives_rescale hr).mpr hl)
  have hd := (rescaleL r).hasFDerivAt.comp_hasDerivAt s hl.deriv
  have heq := hs.deriv.unique (hd.congr_of_eventuallyEq
    (hl.eventually_end.mono fun _ hu => hu.c_rescale hr))
  rwa [hs.self_eq, hl.self_eq] at heq

lemma pcField_rescale (he : (s, e) ∈ cDomain g c) (hr : 0 < r) :
    pcField g c (s, rescale r e) = pcField g c (s, e) := by
  unfold pcField
  rw [cField_rescale he hr]
  exact fderiv_normed_rescale he.1.2 hr _

lemma pcField_normed (he : (s, e) ∈ cDomain g c) :
    pcField g c (s, normed e) = pcField g c (s, e) := by
  obtain ⟨_, hr, hh⟩ := exists_rescale e
  rw [hh, pcField_rescale he hr]

/-! ## Corrected velocity -/

def cVel (g : Met) (c : Corr) (q : ℝ × Phase) : V 3 :=
  vel (g (tx q.1 q.2.1)) (c.undress q.1 q.2).2

lemma Corr.Regular.d_dress_fst (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0)
    (w : ℝ × Phase) :
    (fderiv ℝ (fun a => c.dress a.1 a.2) (s, e) w).1 = w.2.1 := by
  have hd := (hc.cd_dress he).differentiableAt_one.hasFDerivAt
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, e))).fst
  exact DFunLike.congr_fun (hd.fst.unique hh) w

lemma cField_fst (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) :
    (cField g c (s, e)).1 = cVel g c (s, e) :=
  Corr.Regular.d_dress_fst (e := c.undress s e) hc (hc.fiber.undress_ne he)
    (1, field g (s, c.undress s e))

lemma pcField_fst (hc : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) :
    (pcField g c (s, e)).1 = cVel g c (s, e) := by
  rw [pcField, fderiv_normed he]
  exact cField_fst hc he

lemma cd_cVel (he : (s, e) ∈ domain g)
    (hg : ContDiffAt ℝ k g (tx s e.1)) (hc : c.Regular k (tx s e.1)) :
    ContDiffAt ℝ k (cVel g c) (s, e) := by
  have hz : ContDiffAt ℝ k (fun q => tx q.1 q.2.1) (s, e) :=
    contDiffAt_fst.tx contDiffAt_snd.fst
  have hv := cdComp ((cdComp hz hg).prodMk (hc.cd_undress he.2).snd)
    (cd_vel he.1.sliced (hc.fiber.undress_ne he.2))
  exact hv

lemma cd1_cVel (he : (s, e) ∈ cDomain g c) :
    ContDiffAt ℝ 1 (cVel g c) (s, e) :=
  cd_cVel he.1 (he.1.1.cd.of_le (by decide)) he.2

/-! ## Phase derivatives -/

def cMat (g : Met) (c : Corr) (q : ℝ × Phase) : Phase →L[ℝ] Phase :=
  fderiv ℝ (fun y => cField g c (q.1, y)) q.2

lemma cd_cMat {q : ℝ × Phase} (h : ContDiffAt ℝ (k + 1) (cField g c) q) :
    ContDiffAt ℝ k (cMat g c) q :=
  (h.tendsCAt (l := pure ()) |>.fderiv2 le_rfl).contDiffAt

lemma continuous_cMat {q : ℝ × Phase} (h : ContDiffAt ℝ 1 (cField g c) q) :
    ContinuousAt (cMat g c) q :=
  (cd_cMat (k := 0) h).continuousAt

namespace CLives

variable (h : CLives g c s e t)
include h

lemma eventually_phase : ∀ᶠ y in 𝓝 e, CLives g c s y t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    h.eventually

lemma eventually_end_phase : ∀ᶠ y in 𝓝 (t, e), CLives g c s y.2 y.1 :=
  ((continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).tendsto (t, e)).eventually
    h.eventually

lemma phaseD_radial :
    phaseD (cRay g c) s e t (radial e) = radial (cRay g c s e t) :=
  fderiv_radial (phaseD_deriv h.cd1).differentiableAt fun _ => h.c_rescale

lemma phaseD_rescale (hr : 0 < r) (v : Phase) :
    phaseD (cRay g c) s (rescale r e) t (rescale r v) = rescale r (phaseD (cRay g c) s e t v) :=
  square (rescaleL r).hasFDerivAt (phaseD_deriv ((clives_rescale hr).mpr h).cd1)
    (phaseD_deriv h.cd1) (rescaleL r).hasFDerivAt
    (h.eventually_phase.mono fun _ hx => hx.c_rescale hr) v

lemma comp_phaseD (hu : CLives g c s e u) :
    (phaseD (cRay g c) t (cRay g c s e t) u).comp (phaseD (cRay g c) s e t) =
      phaseD (cRay g c) s e u :=
  phaseD_comp h.cd1 (h.iff.mpr hu).cd1
    ((h.eventually_phase.and hu.eventually_phase).mono fun _ hx => hx.1.comp hx.2)

lemma phaseD_self : phaseD (cRay g c) s e s = .id ℝ Phase :=
  ((hasFDerivAt_id e).congr_of_eventuallyEq
    (h.eventually_phase.mono fun _ hx => hx.self_eq)).fderiv

lemma back_phaseD :
    (phaseD (cRay g c) t (cRay g c s e t) s).comp (phaseD (cRay g c) s e t) =
      .id ℝ Phase := by rw [h.comp_phaseD (clives_refl h.start), h.phaseD_self]

lemma phaseD_pc_self :
    phaseD (pcRay g c) s e s = fderiv ℝ normed e :=
  EventuallyEq.fderiv_eq (h.eventually_phase.mono fun _ hx => hx.pc_self)

lemma deriv_phaseD_cRay (hc : ContDiffAt ℝ 1 (cField g c) (t, cRay g c s e t)) :
    HasDerivAt (phaseD (cRay g c) s e)
      ((cMat g c (t, cRay g c s e t)).comp (phaseD (cRay g c) s e t)) t :=
  deriv_phaseD h.cd1 hc (h.eventually_end_phase.mono fun _ hy => hy.deriv)

lemma fderiv_cRay (ds : ℝ) (de : Phase) (dt : ℝ) :
    fderiv ℝ (inputs (cRay g c)) (s, e, t) (ds, de, dt) =
      phaseD (cRay g c) s e t (de - ds • cField g c (s, e)) +
        dt • cField g c (t, cRay g c s e t) := by
  have hl := clives_refl h.start
  exact fderiv_inputs h.cd1 h.self_eq (by simpa only [h.self_eq] using hl.deriv) h.deriv
    (hl.eventually_end.mono fun _ hr => hr.comp h) ds de dt

lemma pc_cd (hc : ContDiffAt ℝ k (inputs (cRay g c)) (s, e, t)) :
    ContDiffAt ℝ k (inputs (pcRay g c)) (s, e, t) := by
  have hd := cdComp hc (cd_normed h.ne)
  exact hd

lemma pc_phaseD_eq :
    phaseD (pcRay g c) s e t = (fderiv ℝ normed (cRay g c s e t)).comp (phaseD (cRay g c) s e t) :=
  ((diff_normed h.ne).hasFDerivAt.comp e (f := fun x => cRay g c s x t)
    (phaseD_deriv h.cd1)).fderiv

lemma pc_phaseD_fst (v : Phase) :
    (phaseD (pcRay g c) s e t v).1 = (phaseD (cRay g c) s e t v).1 := by
  rw [h.pc_phaseD_eq, comp_apply, fderiv_normed h.ne]

lemma pc_phaseD_dot (v : Phase) :
    (pcRay g c s e t).2 ⬝ᵥ (phaseD (pcRay g c) s e t v).2 = 0 := by
  rw [h.pc_phaseD_eq]
  exact fderiv_normed_dot h.ne _

lemma pc_phaseD_radial : phaseD (pcRay g c) s e t (radial e) = 0 := by
  rw [h.pc_phaseD_eq, comp_apply, h.phaseD_radial, fderiv_normed_radial h.ne]

lemma pc_phaseD_rescale (hr : 0 < r) (v : Phase) :
    phaseD (pcRay g c) s (rescale r e) t (rescale r v) = phaseD (pcRay g c) s e t v :=
  square (rescaleL r).hasFDerivAt (phaseD_deriv ((clives_rescale hr).mpr h).pc_cd1)
    (phaseD_deriv h.pc_cd1) (hasFDerivAt_id _)
    (h.eventually_phase.mono fun _ hx => hx.pc_rescale hr) v

lemma pc_comp_phaseD (hu : CLives g c s e u) :
    (phaseD (pcRay g c) t (pcRay g c s e t) u).comp (phaseD (pcRay g c) s e t) =
      phaseD (pcRay g c) s e u :=
  phaseD_comp h.pc_cd1 (h.pc_iff.mpr hu).pc_cd1
    ((h.eventually_phase.and hu.eventually_phase).mono fun _ hx => hx.1.pc_comp hx.2)

lemma pc_back_phaseD :
    (phaseD (pcRay g c) t (pcRay g c s e t) s).comp (phaseD (pcRay g c) s e t) =
      fderiv ℝ normed e := by rw [h.pc_comp_phaseD (clives_refl h.start), h.phaseD_pc_self]

lemma deriv_phaseD_pcRay (hc : ContDiffAt ℝ 1 (pcField g c) (t, pcRay g c s e t)) :
    HasDerivAt (phaseD (pcRay g c) s e)
      ((fderiv ℝ (fun y => pcField g c (t, y)) (pcRay g c s e t)).comp
        (phaseD (pcRay g c) s e t)) t :=
  deriv_phaseD h.pc_cd1 hc
    (h.eventually_end_phase.mono fun _ hy => hy.pc_deriv)

lemma fderiv_pcRay (ds : ℝ) (de : Phase) (dt : ℝ) :
    fderiv ℝ (inputs (pcRay g c)) (s, e, t) (ds, de, dt) =
      phaseD (pcRay g c) s e t (de - ds • cField g c (s, e)) +
        dt • pcField g c (t, pcRay g c s e t) := by
  have hl := clives_refl h.start
  refine fderiv_inputs h.pc_cd1 h.self_eq (by simpa only [h.self_eq] using hl.deriv)
    h.pc_deriv ?_ ds de dt
  exact hl.eventually_end.mono fun _ hr => congrArg normed (hr.comp h)

lemma pc_finish : (t, pcRay g c s e t) ∈ cDomain g c :=
  h.pc_rev.start

lemma pc_ne : (pcRay g c s e t).2 ≠ 0 :=
  h.pc_finish.1.2

lemma deriv_fst :
    HasDerivAt (fun u => (cRay g c s e u).1) (cVel g c (t, cRay g c s e t)) t := by
  rw [← cField_fst h.regular_finish h.ne]
  exact h.deriv.fst

lemma pc_deriv_fst :
    HasDerivAt (fun u => (pcRay g c s e u).1) (cVel g c (t, pcRay g c s e t)) t := by
  rw [← pcField_fst h.pc_finish.2 h.pc_ne]
  exact h.pc_deriv.fst

/-- For the foot block, the variational equation works even if
the whole generator is not C¹. -/
lemma deriv_phaseD_pc_fst :
    HasDerivAt (fun u => (fst ℝ _ _).comp (phaseD (pcRay g c) s e u))
      ((fderiv ℝ (fun y => cVel g c (t, y)) (pcRay g c s e t)).comp
        (phaseD (pcRay g c) s e t)) t :=
  deriv_phaseD_proj (fst ℝ _ _) h.pc_cd1 (cd1_cVel h.pc_finish)
    (h.eventually_end_phase.mono fun _ hy => hy.pc_deriv_fst)

lemma deriv_phaseD_fst :
    HasDerivAt (fun u => (fst ℝ _ _).comp (phaseD (cRay g c) s e u))
      ((fderiv ℝ (fun y => cVel g c (t, y)) (cRay g c s e t)).comp
        (phaseD (cRay g c) s e t)) t :=
  deriv_phaseD_proj (fst ℝ _ _) h.cd1 (cd1_cVel h.finish)
    (h.eventually_end_phase.mono fun _ hy => hy.deriv_fst)

end CLives

/-! ## Contact multiplier -/

def cMult (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  rad e.2 / rad (cRay g c s e t).2

lemma cMult_unit (g : Met) : cMult g Corr.unit = mult g := rfl

/-- Contact covector in corrected coordinates. -/
def Corr.tautForm (c : Corr) (s : ℝ) (e : Phase) : Phase →L[ℝ] ℝ :=
  tautB (c.undress s e)

lemma Corr.tautForm_apply (c : Corr) (s : ℝ) (e v : Phase) :
    c.tautForm s e v = taut (c.undress s e) v := rfl

lemma Corr.Regular.cd_tautForm (h : c.Regular k (tx s e.1)) (he : e.2 ≠ 0) :
    ContDiffAt ℝ k (fun q => c.tautForm q.1 q.2) (s, e) := by
  have hh := cdComp (h.cd_undress he) tautB.contDiff.contDiffAt
  exact hh

lemma Corr.Fiber.tautForm_rescale (h : c.Fiber (tx s e.1)) (hr : 0 ≤ r) :
    c.tautForm s (rescale r e) = r • c.tautForm s e := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [smul_apply, Corr.tautForm_apply, h.undress_rescale hr, taut, rescale_snd, smul_dotProduct]
  rfl

lemma Corr.Fiber.tautForm_normed (h : c.Fiber (tx s e.1)) :
    c.tautForm s (normed e) = (rad e.2)⁻¹ • c.tautForm s e :=
  h.tautForm_rescale (inv_nonneg.mpr (rad_nonneg _))

namespace CLives

variable (h : CLives g c s e t)
include h

lemma start_pos : 0 < rad e.2 := rad_pos_iff.mpr h.start_ne

lemma rad_pos : 0 < rad (cRay g c s e t).2 := rad_pos_iff.mpr h.ne

lemma cMult_pos : 0 < cMult g c s e t := div_pos h.start_pos h.rad_pos

lemma cMult_self : cMult g c s e s = 1 := by rw [cMult, h.self_eq, div_self h.start_pos.ne']

lemma cMult_rescale (hr : 0 < r) :
    cMult g c s (rescale r e) t = cMult g c s e t := by
  rw [cMult, h.c_rescale hr, rescale_snd, rescale_snd, rad_smul, rad_smul,
    abs_of_pos hr, mul_div_mul_left _ _ hr.ne', cMult]

lemma cMult_normed : cMult g c s (normed e) t = cMult g c s e t :=
  h.cMult_rescale (inv_pos.mpr h.start_pos)

lemma cMult_comp (hu : CLives g c s e u) :
    cMult g c s e t * cMult g c t (cRay g c s e t) u = cMult g c s e u := by
  unfold cMult
  rw [h.comp hu, div_mul_div_cancel₀ h.rad_pos.ne']

lemma cMult_pc_comp (hu : CLives g c s e u) :
    cMult g c s e t * cMult g c t (pcRay g c s e t) u = cMult g c s e u := by
  rw [pcRay, (h.iff.mpr hu).cMult_normed, h.cMult_comp hu]

lemma cMult_back : cMult g c t (pcRay g c s e t) s = (cMult g c s e t)⁻¹ := by
  apply mul_left_cancel₀ h.cMult_pos.ne'
  rw [h.cMult_pc_comp (clives_refl h.start), h.cMult_self, mul_inv_cancel₀ h.cMult_pos.ne']

lemma cMult_cd (hc : ContDiffAt ℝ k (inputs (cRay g c)) (s, e, t)) :
    ContDiffAt ℝ k (inputs (cMult g c)) (s, e, t) := by
  have hd := cdComp hc.snd (contDiffAt_rad h.ne)
  have hn := (contDiffAt_rad (k := k) h.start_ne).comp (s, e, t)
    (f := fun y => y.2.1.2) contDiffAt_snd.fst.snd
  exact hn.div hd h.rad_pos.ne'

lemma cMult_cd1 : ContDiffAt ℝ 1 (inputs (cMult g c)) (s, e, t) :=
  h.cMult_cd h.cd1

end CLives

namespace Corr

lemma Regular.cd_on_slice (h : c.Regular k (tx s e.1)) (he : e.2 ≠ 0) :
    ContDiffAt ℝ k (c.dress s) e :=
  (h.cd_dress he).comp e (f := fun y => (s, y))
    (contDiffAt_const.prodMk contDiffAt_id)

lemma Regular.d_slice (h : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) :
    HasFDerivAt (c.dress s) (fderiv ℝ (c.dress s) e) e :=
  (h.cd_on_slice he).differentiableAt_one.hasFDerivAt

lemma Regular.d_unslice (h : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) :
    HasFDerivAt (c.undress s) (fderiv ℝ (c.undress s) e) e :=
  h.symm.d_slice he

lemma Regular.d_slice_fst (h : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) (v : Phase) :
    (fderiv ℝ (c.dress s) e v).1 = v.1 :=
  DFunLike.congr_fun ((h.d_slice he).fst.unique hasFDerivAt_fst) v

lemma Regular.d_unslice_fst (h : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) (v : Phase) :
    (fderiv ℝ (c.undress s) e v).1 = v.1 :=
  h.symm.d_slice_fst he v

lemma Regular.d_slice_vert (h : c.Regular 1 (tx s e.1)) (he : e.2 ≠ 0) (v : V 3) :
    fderiv ℝ (c.dress s) e (0, v) = (0, fderiv ℝ (c.fwd (tx s e.1)) e.2 v) := by
  have hl := (h.d_slice he).comp (f := fun p => (e.1, p)) e.2
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hr := (hasFDerivAt_const e.1 e.2).prodMk (h.d_vert he).hasFDerivAt
  exact DFunLike.congr_fun (hl.unique hr) v

end Corr

namespace CLives

variable (h : CLives g c s e t)
include h

lemma d_undress (v : Phase) :
    fderiv ℝ (c.undress t) (cRay g c s e t) (phaseD (cRay g c) s e t v) =
      phaseD (ray g) s (c.undress s e) t (fderiv ℝ (c.undress s) e v) :=
  square (phaseD_deriv h.cd1) (h.regular_finish.d_unslice h.ne)
    (h.regular_start.d_unslice h.start_ne) (phaseD_deriv h.lives.cd1)
    (h.eventually_phase.mono fun _ hx => hx.undress) v

lemma taut_cRay (v : Phase) :
    c.tautForm t (cRay g c s e t) (phaseD (cRay g c) s e t v) = c.tautForm s e v := by
  simp only [Corr.tautForm_apply, h.undress, taut]
  rw [← h.regular_finish.d_unslice_fst h.ne, h.d_undress,
    ← h.regular_start.d_unslice_fst h.start_ne v]
  exact h.lives.taut_ray _

lemma taut_pcRay (v : Phase) :
    c.tautForm t (pcRay g c s e t) (phaseD (pcRay g c) s e t v) =
      cMult g c s e t * c.tautForm s (normed e) v := by
  rw [show pcRay g c s e t = normed (cRay g c s e t) from rfl,
    h.regular_finish.fiber.tautForm_normed, h.regular_start.fiber.tautForm_normed,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, cMult, div_eq_mul_inv,
    ← mul_assoc, mul_right_comm _ _ (rad e.2)⁻¹, mul_inv_cancel₀ h.start_pos.ne',
    one_mul, ← h.taut_cRay]
  simp only [Corr.tautForm_apply, taut, h.pc_phaseD_fst]

lemma taut_pcRay_unit (he : rad e.2 = 1) (v : Phase) :
    c.tautForm t (pcRay g c s e t) (phaseD (pcRay g c) s e t v) =
      cMult g c s e t * c.tautForm s e v := by rw [h.taut_pcRay, normed_eq he]

end CLives

namespace Through

variable (h : Through g {z | c.Regular 1 z} s e t)
include h

lemma d_dress (v : Phase) :
    phaseD (cRay g c) s (c.dress s e) t (fderiv ℝ (c.dress s) e v) =
      fderiv ℝ (c.dress t) (ray g s e t) (phaseD (ray g) s e t v) := by
  have hs : c.Regular 1 (tx s e.1) := h.start
  have ht : c.Regular 1 (tx t (ray g s e t).1) := h.finish
  have hz : ContinuousAt (fun y => tx s y.1) e :=
    continuousAt_const.tx continuousAt_fst
  exact square (hs.d_slice h.lives.start.2) (phaseD_deriv (clives_dress.mpr h).cd1)
    (phaseD_deriv h.lives.cd1) (ht.d_slice h.lives.finish.2)
    ((hz.eventually hs.eventually).mono fun _ hc => cRay_dress hc.fiber) v

lemma vert_fst (v : V 3) :
    (phaseD (ray g) s e t (0, v)).1 =
      (phaseD (pcRay g c) s (c.dress s e) t (0, fderiv ℝ (c.fwd (tx s e.1)) e.2 v)).1 := by
  have hs : c.Regular 1 (tx s e.1) := h.start
  have ht : c.Regular 1 (tx t (ray g s e t).1) := h.finish
  rw [(clives_dress.mpr h).pc_phaseD_fst, ← hs.d_slice_vert h.lives.start.2,
    h.d_dress, ht.d_slice_fst h.lives.finish.2]

end Through

/-! ## Lite from generator convergence -/

variable {ι : Type*} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr} {U : Set (V 4)}

/-- Corrected generator convergence (values). -/
def GeneratorLimit (l : Filter ι) (gi : ι → Met) (ci : ι → Corr)
    (g : Met) (U : Set (V 4)) : Prop :=
  ∀ q ∈ phaseOver U, Tendsto (fun y => cField (gi y.1) (ci y.1) y.2)
    (l ×ˢ 𝓝 q) (𝓝 (field g q))

lemma evaluate {A B α : Type*} {f : ι → A → B} {m : Filter A} {n : Filter B}
    (h : Tendsto (fun p => f p.1 p.2) (l ×ˢ m) n)
    {r : Filter α} {a : α → ι} {x : α → A} (ha : Tendsto a r l) (hx : Tendsto x r m) :
    Tendsto (fun i => f (a i) (x i)) r n :=
  h.comp (ha.prodMk hx)

lemma GeneratorLimit.eval (h : GeneratorLimit l gi ci g U)
    {q : ℝ × Phase} (hq : q ∈ phaseOver U) {qi : ι → ℝ × Phase} (hi : Tendsto qi l (𝓝 q)) :
    Tendsto (fun i => cField (gi i) (ci i) (qi i)) l (𝓝 (field g q)) :=
  evaluate (f := fun i => cField (gi i) (ci i)) (h q hq) tendsto_id hi

lemma GeneratorLimit.reindex (h : GeneratorLimit l gi ci g U)
    {α : Type*} {m : Filter α} {a : α → ι} (ha : Tendsto a m l) :
    GeneratorLimit m (fun i => gi (a i)) (fun i => ci (a i)) g U :=
  fun q hq => evaluate (f := fun i => cField (gi i) (ci i)) (h q hq)
    (ha.comp tendsto_fst) tendsto_snd

lemma BaseLimit.eventually_cDomain (hb : BaseLimit l gi g U) (hc : TendsCorr l ci c U)
    (q : ℝ × Phase) (hq : q ∈ phaseOver U) :
    ∀ᶠ y in l ×ˢ 𝓝 q, y.2 ∈ cDomain (gi y.1) (ci y.1) := by
  have hi := tendsto_snd (f := l) (g := 𝓝 q)
  have hz := tendsto_fst.prodMk (tendsto_tx₄ hi.fst_nhds hi.snd_nhds.fst_nhds)
  exact (hb.eventually_domain q hq).and (hz.eventually (hc.eventually_regular _ hq.1))

lemma lite_of_cField (hb : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U) : Lite l gi g U := by
  apply lite_of_generator hb (F := fun i q => (ci i).dress q.1 q.2)
    (D := fun i q => cField (gi i) (ci i) (q.1, (ci i).dress q.1 q.2))
  intro q hq
  have hi := tendsto_snd (f := l) (g := 𝓝 q)
  have hd := (hc.reindex tendsto_fst).tendsto_dress hq.1 hq.2 hi.fst_nhds hi.snd_nhds
  refine ⟨hd, (hf.reindex tendsto_fst).eval hq (hi.fst_nhds.prodMk_nhds hd), ?_⟩
  exact (hb.eventually_cDomain hc q hq).mono fun _ hy _ hs => hy.2.deriv_dress hy.1.2 hs

/-! ## C⁰ comparison -/

variable {si ti : ι → ℝ} {ei : ι → Phase}

lemma Through.phase_start (ht : Through g U s e t) : (s, e) ∈ phaseOver U :=
  ⟨ht.start, ht.lives.start.2⟩

lemma Through.phase_finish (ht : Through g U s e t) : (t, ray g s e t) ∈ phaseOver U :=
  ⟨ht.finish, ht.lives.finish.2⟩

lemma bundle (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => (i, si i, ei i, ti i)) l (l ×ˢ 𝓝 (s, e, t)) :=
  tendsto_id.prodMk (hs.prodMk_nhds (he.prodMk_nhds ht))

lemma tendsto_normed (he : Tendsto ei l (𝓝 e)) (hn : e.2 ≠ 0) :
    Tendsto (fun i => normed (ei i)) l (𝓝 (normed e)) :=
  (diff_normed hn).continuousAt.tendsto.comp he

lemma tendsto_rad_mom (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => rad (ei i).2) l (𝓝 (rad e.2)) :=
  (continuous_rad.tendsto _).comp he.snd_nhds

namespace Lite

variable (h : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
include h

section
variable (hl : Through g U s e t)
  (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t))
include hl hs he ht

lemma tends_through_sets {W : ι → Set (V 4)}
    (hw : Along g s e t fun z => ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ W y.1) :
    ∀ᶠ i in l, Through (gi i) (W i) (si i) (ei i) (ti i) :=
  (bundle hs he ht).eventually (h.eventually_through_sets hl hw)

lemma tends_through :
    ∀ᶠ i in l, Through (gi i) U (si i) (ei i) (ti i) :=
  (bundle hs he ht).eventually (h.eventually_through hl)

lemma tendsto_pRay :
    Tendsto (fun i => pRay (gi i) (si i) (ei i) (ti i)) l (𝓝 (pRay g s e t)) :=
  tendsto_normed (h.tendsto_ray hl hs he ht) hl.lives.finish.2

lemma tendsto_mult :
    Tendsto (fun i => mult (gi i) (si i) (ei i) (ti i)) l (𝓝 (mult g s e t)) :=
  (tendsto_rad_mom he).div (tendsto_rad_mom (h.tendsto_ray hl hs he ht)) hl.lives.rad_pos.ne'

include hc

lemma tends_dress :
    ∀ᶠ i in l, Through (gi i) {z | (ci i).Regular 1 z} (si i) (ei i) (ti i) :=
  h.tends_through_sets hl hs he ht fun _ hu => hc.eventually_regular _ (hl.mem _ hu)

lemma tends_clives :
    ∀ᶠ i in l, CLives (gi i) (ci i) (si i) (ei i) (ti i) :=
  h.tends_dress hc hl hs (hc.tendsto_undress hl.start hl.lives.start.2 hs he) ht

lemma tendsto_cRay :
    Tendsto (fun i => cRay (gi i) (ci i) (si i) (ei i) (ti i)) l (𝓝 (ray g s e t)) := by
  have hu := hc.tendsto_undress hl.start hl.lives.start.2 hs he
  exact hc.tendsto_dress hl.finish hl.lives.finish.2 ht (h.tendsto_ray hl hs hu ht)

lemma tendsto_pcRay :
    Tendsto (fun i => pcRay (gi i) (ci i) (si i) (ei i) (ti i)) l (𝓝 (pRay g s e t)) :=
  tendsto_normed (h.tendsto_cRay hc hl hs he ht) hl.lives.finish.2

lemma tendsto_cMult :
    Tendsto (fun i => cMult (gi i) (ci i) (si i) (ei i) (ti i)) l (𝓝 (mult g s e t)) :=
  (tendsto_rad_mom he).div (tendsto_rad_mom (h.tendsto_cRay hc hl hs he ht)) hl.lives.rad_pos.ne'

end

include hc

lemma eventually_clives (hl : Through g U s e t) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t),
      CLives (gi y.1) (ci y.1) y.2.1 y.2.2.1 y.2.2.2 := by
  have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  exact (h.reindex tendsto_fst).tends_clives (hc.reindex tendsto_fst) hl
    hi.fst_nhds hi.snd_nhds.fst_nhds hi.snd_nhds.snd_nhds

lemma c_full : TendsCOn 0 l (fun i => inputs (cRay (gi i) (ci i)))
    (inputs (ray g)) (throughSet g U) := by
  rintro ⟨s, e, t⟩ (hl : Through g U s e t)
  apply TendsCAt.zero
  · have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
    exact (h.reindex tendsto_fst).tendsto_cRay (hc.reindex tendsto_fst) hl
      hi.fst_nhds hi.snd_nhds.fst_nhds hi.snd_nhds.snd_nhds
  · exact (h.eventually_clives hc hl).mono fun _ hy => hy.cd1.continuousAt
  · exact hl.lives.eventually.mono fun _ hy => hy.cd1.continuousAt

lemma c_proj : TendsCOn 0 l (fun i => inputs (pcRay (gi i) (ci i)))
    (inputs (pRay g)) (throughSet g U) := by
  rintro ⟨s, e, t⟩ (hl : Through g U s e t)
  have hh := (h.c_full hc (s, e, t) hl).andThen (cd_normed hl.lives.finish.2).tendsCAt
  exact hh

end Lite

lemma tends_cMult_of_full (ht : TendsCOn k l (fun i => inputs (cRay (gi i) (ci i)))
    (inputs (ray g)) (throughSet g U)) :
    TendsCOn k l (fun i => inputs (cMult (gi i) (ci i)))
      (inputs (mult g)) (throughSet g U) := by
  rintro ⟨s, e, t⟩ (hl : Through g U s e t)
  have he := contDiffAt_rad (k := k) hl.lives.start.2
  have hf := contDiffAt_rad (k := k) hl.lives.finish.2
  have hd := (he.comp (e.2, (ray g s e t).2) (f := Prod.fst) contDiffAt_fst).div
    (hf.comp (e.2, (ray g s e t).2) (f := Prod.snd) contDiffAt_snd) hl.lives.rad_pos.ne'
  have hh := (tendsCAt_snd.fst.snd.prodMk (ht (s, e, t) hl).snd).andThen hd.tendsCAt
  exact hh

lemma Lite.c_mult (h : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U) :
    TendsCOn 0 l (fun i => inputs (cMult (gi i) (ci i)))
      (inputs (mult g)) (throughSet g U) :=
  tends_cMult_of_full (h.c_full hc)

lemma Plus.c_mult_one (h : Plus l gi ci g U) :
    TendsCOn 1 l (fun i => inputs (cMult (gi i) (ci i)))
      (inputs (mult g)) (throughSet g U) :=
  tends_cMult_of_full h.full

lemma TendsCorr.tendsto_tautForm (hc : TendsCorr l ci c U)
    (hq : (s, e) ∈ phaseOver U)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => (ci i).tautForm (si i) (ei i)) l (𝓝 (c.tautForm s e)) :=
  (tautB.continuous.tendsto _).comp (hc.tendsto_undress hq.1 hq.2 hs he)

def velVert (g : Met) (c : Corr) (q : ℝ × Phase) : V 3 →L[ℝ] V 3 :=
  fderiv ℝ (fun p => cVel g c (q.1, (q.2.1, p))) q.2.2

lemma velVert_unit (g : Met) (s : ℝ) (e : Phase) :
    velVert g Corr.unit (s, e) = fderiv ℝ (vel (g (tx s e.1))) e.2 := rfl

lemma velVert_apply (hq : (s, e) ∈ cDomain g c) (v : V 3) :
    velVert g c (s, e) v = fderiv ℝ (fun y => cVel g c (s, y)) e (0, v) := by
  have hd := cdComp (contDiffAt_const.prodMk (contDiffAt_id (x := e))) (cd1_cVel hq)
  exact (prod_right hd.differentiableAt_one v).symm

namespace BaseLimit

variable (h : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
  (hq : (s, e) ∈ phaseOver U) (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e))
include h hc hq hs he

lemma cVel_vertical :
    TendsCAt 1 l (fun i p => cVel (gi i) (ci i) (si i, ((ei i).1, p)))
      (vel (g (tx s e.1))) e.2 := by
  have hz := tendsto_tx₄ hs he.fst_nhds
  have hg := (h.metric _ hq.1).tendsto_apply hz
  have hv := ((tendsCAt_const hg).prodMk (hc.symm.vertical' hq.1 hz hq.2)).andThen
    (cd_vel (h.regular _ hq.1).sliced hq.2).tendsCAt
  exact hv

lemma tendsto_cVel :
    Tendsto (fun i => cVel (gi i) (ci i) (si i, ei i)) l (𝓝 (vel (g (tx s e.1)) e.2)) :=
  (h.cVel_vertical hc hq hs he).tendsto_apply he.snd_nhds

lemma tendsto_velVert :
    Tendsto (fun i => velVert (gi i) (ci i) (si i, ei i)) l
      (𝓝 (fderiv ℝ (vel (g (tx s e.1))) e.2)) :=
  ((h.cVel_vertical hc hq hs he).fderiv_right (m := 0) le_rfl).tendsto_apply he.snd_nhds

end BaseLimit

/-! ## Some consequences of C¹ convergence -/

lemma tendsto_phaseD {F : ℝ → Phase → ℝ → Phase} {Fi : ι → ℝ → Phase → ℝ → Phase}
    (h : TendsCAt 1 l (fun i => inputs (Fi i)) (inputs F) (s, e, t))
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => phaseD (Fi i) (si i) (ei i) (ti i)) l (𝓝 (phaseD F s e t)) :=
  (tends_phaseD (k := 0) h).tendsto_apply (hs.prodMk_nhds (he.prodMk_nhds ht))

lemma Weak.pc_phaseD (h : Weak l gi ci g U) (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => phaseD (pcRay (gi i) (ci i)) (si i) (ei i) (ti i)) l
      (𝓝 (phaseD (pRay g) s e t)) :=
  tendsto_phaseD (h.proj _ hl) hs he ht

lemma Plus.c_phaseD (h : Plus l gi ci g U) (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => phaseD (cRay (gi i) (ci i)) (si i) (ei i) (ti i)) l
      (𝓝 (phaseD (ray g) s e t)) :=
  tendsto_phaseD (h.full _ hl) hs he ht

def endRate (F : ℝ → Phase → ℝ → Phase) (q : ℝ × Phase) : Phase :=
  fderiv ℝ (inputs F) (q.1, q.2, q.1) (0, 0, 1)

lemma tendsto_endRate {F : ℝ → Phase → ℝ → Phase} {Fi : ι → ℝ → Phase → ℝ → Phase}
    {q : ℝ × Phase}
    (h : TendsCAt 1 l (fun i => inputs (Fi i)) (inputs F) (q.1, q.2, q.1)) :
    Tendsto (fun y => endRate (Fi y.1) y.2) (l ×ˢ 𝓝 q) (𝓝 (endRate F q)) := by
  have hi := tendsto_snd (f := l) (g := 𝓝 q)
  have hb := tendsto_fst.prodMk (hi.fst_nhds.prodMk_nhds (hi.snd_nhds.prodMk_nhds hi.fst_nhds))
  exact clm_ap ((h.tendsto_fderiv le_rfl).comp hb) (tendsto_const_nhds (x := (0, 0, 1)))

lemma endRate_cRay {q : ℝ × Phase} (hq : q ∈ cDomain g c) :
    endRate (cRay g c) q = cField g c q := by
  have h := clives_refl (s := q.1) (e := q.2) hq
  simp [endRate, h.fderiv_cRay, h.self_eq]

lemma endRate_pcRay {q : ℝ × Phase} (hq : q ∈ cDomain g c) :
    endRate (pcRay g c) q = pcField g c q := by
  have h := clives_refl (s := q.1) (e := q.2) hq
  simp [endRate, h.fderiv_pcRay, h.pc_self, pcField_normed h.start]

lemma BaseLimit.domain_unit (h : BaseLimit l gi g U) {q : ℝ × Phase} (hq : q ∈ phaseOver U) :
    q ∈ cDomain g Corr.unit :=
  ⟨h.subset_domain hq, Corr.regular_unit ..⟩

lemma BaseLimit.through_self (h : BaseLimit l gi g U) (hq : (s, e) ∈ phaseOver U) :
    Through g U s e s :=
  through_refl (h.subset_domain hq) hq.1

lemma Weak.pc_generator (h : Weak l gi ci g U) (q : ℝ × Phase) (hq : q ∈ phaseOver U) :
    Tendsto (fun y => pcField (gi y.1) (ci y.1) y.2) (l ×ˢ 𝓝 q) (𝓝 (pField g q)) := by
  have ht := tendsto_endRate (q := q) (h.proj _ (h.through_self hq))
  rw [← pcField_unit, ← endRate_pcRay (h.domain_unit hq)]
  exact ht.congr' ((h.eventually_cDomain h.corr q hq).mono fun _ => endRate_pcRay)

lemma Plus.generator (h : Plus l gi ci g U) : GeneratorLimit l gi ci g U := by
  intro q hq
  have ht := tendsto_endRate (q := q) (h.full _ (h.through_self hq))
  rw [← cField_unit, ← endRate_cRay (h.domain_unit hq)]
  exact ht.congr' ((h.eventually_cDomain h.corr q hq).mono fun _ => endRate_cRay)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
