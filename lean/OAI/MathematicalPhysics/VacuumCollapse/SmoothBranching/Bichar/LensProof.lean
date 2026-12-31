module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.ScopedNS

/-!
# Lens property: nonconjugacy

Using:

* the basic lens geometry in `Caustic`;
* the short-segment vertical secant estimate in `Weak`;
* the conformal change of charts in `Geometric`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open Function (Injective)
open Geometry (Lens)
open scoped Topology FastInstances FastInstances.Normed

variable {g : Met} {U : Set (V 4)} {s t : ℝ} {e : Phase} {x p q : V 3}
variable {ι : Type*} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
    {si ti : ι → ℝ} {ei ei' : ι → Phase} {xi pi qi : ι → V 3}

/-! ## Stability by secant comparison -/

private lemma eventual_ne {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X} {f g : ι → X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ i in l, f i ≠ g i :=
  (hf.prodMk_nhds hg).eventually
    ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)

lemma secVel_self (g : Met) (s : ℝ) (e : Phase) :
    secVel g s e s = vel (g (tx s e.1)) e.2 := ite_eq_left rfl

lemma secVel_rescale {r : ℝ} (hr : 0 < r) :
    secVel g s (rescale r e) t = secVel g s e t := by
  unfold secVel
  rw [ray_rescale hr, rescale_fst, rescale_fst, rescale_snd, vel_smul _ _ hr]

lemma secVel_eq (hst : s ≠ t)
    (he : (ray g s (x, p) t).1 = (ray g s (x, q) t).1) :
    secVel g s (x, p) t = secVel g s (x, q) t := by simp [secVel, hst, he]

lemma Lives.secVel_deriv (h : Lives g s e t) (hn : s ≠ t) (v : V 3) :
    fderiv ℝ (fun p => secVel g s (e.1, p) t) e.2 v =
      (t-s)⁻¹ • (phaseD (ray g) s e t (0, v)).1 := by
  have he : (fun p => secVel g s (e.1, p) t) =
      (t - s)⁻¹ • (fun p => (ray g s (e.1, p) t).1 - e.1) :=
    funext fun _ => ite_eq_right hn
  rw [he, ((h.footD_vert.sub_const _).const_smul _).fderiv]
  rfl

lemma Lives.lens_sec (h : Lives g s e t) :
    Lens g s e t ∨ s = t ↔
      ∀ v, e.2 ⬝ᵥ v = 0 → fderiv ℝ (fun p => secVel g s (e.1, p) t) e.2 v = 0 → v = 0 := by
  obtain rfl | hn := eq_or_ne s t
  · simp only [or_true, true_iff, secVel_self]
    intro v hv he
    by_contra hne
    have ht := vert_twist (u := v) h.start.1.sliced h.start.2 (by
      rintro c rfl; exact hne (smul_eq_zero_of_dot hv))
    simp [he] at ht
  · simp [h.secVel_deriv hn, hn, sub_ne_zero.mpr hn.symm]
    rfl

private lemma eventually_unique {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {fi : ι → E → F} {a : E} {b c : ι → E}
    (hf : TendsCAt 1 l fi f a) (hi : Injective (fderiv ℝ f a))
    (hb : Tendsto b l (𝓝 a)) (hc : Tendsto c l (𝓝 a)) :
    ∀ᶠ i in l, fi i (b i) = fi i (c i) → b i = c i := by
  obtain ⟨L, hL⟩ := (fderiv ℝ f a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let A := L.toContinuousLinearMap
  have hd := A.hasFDerivAt.comp a (hf.contDiffAt.differentiableAt_one.hasFDerivAt)
  have he : (fderiv ℝ (A ∘ f) a).IsInvertible := by
    rw [hd.fderiv]
    exact ⟨.refl .., DFunLike.ext _ _ fun x => DFunLike.congr_fun hL.symm x⟩
  obtain ⟨s, hs, hi⟩ := (hf.clm A).eventually_injOn le_rfl he
  filter_upwards [hi, hb.eventually_mem hs, hc.eventually_mem hs] with i hi hb hc
  exact fun he => hi hb hc (congrArg A he)

namespace Weak

variable (h : Weak l gi ci g U) (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t))
include h hl hs ht

lemma secant' (hx : Tendsto xi l (𝓝 e.1)) :
    TendsCAt 1 l (fun i p => secVel (gi i) (si i) (xi i, p) (ti i))
      (fun p => secVel g s (e.1, p) t) e.2 :=
  h.sec_vertical hl hs ht hx

lemma secVel_deriv_tendsto (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i =>
      fderiv ℝ (fun p => secVel (gi i) (si i) ((ei i).1, p) (ti i)) (ei i).2) l
      (𝓝 (fderiv ℝ (fun p => secVel g s (e.1, p) t) e.2)) :=
  ((h.secant' hl hs ht he.fst_nhds).tendsto_fderiv le_rfl).comp (tendsto_id.prodMk he.snd_nhds)

lemma lens' (he : Tendsto ei l (𝓝 e)) (hr : Lens g s e t ∨ s = t) :
    ∀ᶠ i in l, si i ≠ ti i → Lens (gi i) (si i) (ei i) (ti i) := by
  have hk := stable_side (hl.lives.lens_sec.mp hr) he.snd_nhds
    (h.secVel_deriv_tendsto hl hs ht he)
  filter_upwards [h.tends_through hl hs he ht, hk] with i hi hk
  exact fun hn => (hi.lives.lens_sec.mpr hk).resolve_right hn

/-- Local uniqueness in direction from secant velocity. -/
lemma sec_unique (hr : Lens g s e t ∨ s = t)
    (hx : Tendsto xi l (𝓝 e.1))
    (hp : Tendsto pi l (𝓝 e.2)) (hq : Tendsto qi l (𝓝 e.2)) :
    ∀ᶠ i in l,
      secVel (gi i) (si i) (xi i, pi i) (ti i) = secVel (gi i) (si i) (xi i, qi i) (ti i) →
      dir (pi i) = dir (qi i) := by
  have hf := h.secant' hl hs ht hx
  -- Supplement secant velocity with a linear coordinate for radial scale.
  let L := dotProductB e.2
  have hn : L e.2 ≠ 0 := fun he => hl.lives.start.2 (dotProduct_self_eq_zero.mp he)
  let r := fun i => L (pi i) / L (qi i)
  have tq := (L.continuous.tendsto _).comp hq
  have tr : Tendsto r l (𝓝 1) := (div_self hn) ▸ ((L.continuous.tendsto _).comp hp).div tq hn
  have tq' : Tendsto (fun i => r i • qi i) l (𝓝 e.2) := by simpa using tr.smul hq
  have hi := eventually_unique (hf.prodMk (tendsCAt_id.clm L)) (by
    rw [(hf.contDiffAt.differentiableAt_one.hasFDerivAt.prodMk L.hasFDerivAt).fderiv,
      injective_iff_map_eq_zero]
    exact fun v he => hl.lives.lens_sec.mp hr v (congrArg Prod.snd he)
      (congrArg Prod.fst he)) hp tq'
  filter_upwards [hi, tr.eventually (eventually_gt_nhds zero_lt_one),
    tq.eventually (eventually_ne_nhds hn)] with i hu hr hne
  intro he
  have hL : L (pi i) = L (r i • qi i) := by
    rw [map_smul, smul_eq_mul]
    exact (div_mul_cancel₀ _ hne).symm
  rw [hu (Prod.ext (he.trans (secVel_rescale hr).symm) hL), dir_smul hr]

lemma lens_unique' (hr : Lens g s e t)
    (he : Tendsto ei l (𝓝 e)) (he' : Tendsto ei' l (𝓝 e)) :
    ∀ᶠ i in l, (ei i).1 = (ei' i).1 →
      (ray (gi i) (si i) (ei i) (ti i)).1 = (ray (gi i) (si i) (ei' i) (ti i)).1 →
      normed (ei i) = normed (ei' i) := by
  filter_upwards [eventual_ne hs ht (hl.lives.lens_ne' hr),
    h.sec_unique hl hs ht (.inl hr) he.fst_nhds he.snd_nhds he'.snd_nhds] with i hn hu
  intro hx hy
  exact Prod.ext hx (hu (secVel_eq hn (hy.trans (by rw [hx]))))

end Weak

private def SecTest (g : Met) (s : ℝ) (x : V 3) (t : ℝ) (p q : V 3) : Prop :=
  Lives g s (x, p) t ∧
    (s ≠ t → Lens g s (x, p) t) ∧
    (secVel g s (x, p) t = secVel g s (x, q) t → dir p = dir q)

private lemma all_of_test
    (h : ∀ p q, rad p = 1 → rad q = 1 → SecTest g s x t p q)
    (hne : s ≠ t) : AllLens g s x t := by
  have hl {p} (hp : p ≠ 0) : Lives g s (x, p) t :=
    lives_normed.mp (h _ _ (rad_dir hp) (rad_dir hp)).1
  refine ⟨hl, fun {p} hp => ?_, fun {p q} hp hq he => ?_⟩
  · obtain ⟨_, hr, he⟩ := exists_rescale (x, p)
    rw [← (hl hp).lens_rescale' hr, ← he]
    exact (h _ _ (rad_dir hp) (rad_dir hp)).2.1 hne
  · have hv : secVel g s (normed (x, p)) t = secVel g s (normed (x, q)) t := by
      obtain ⟨_, hr, hr'⟩ := exists_rescale (x, p)
      obtain ⟨_, ha, ha'⟩ := exists_rescale (x, q)
      rw [hr', ha', secVel_rescale hr, secVel_rescale ha]
      exact secVel_eq hne he
    have hd := (h _ _ (rad_dir hp) (rad_dir hq)).2.2 hv
    rw [dir_eq (rad_dir hp), dir_eq (rad_dir hq)] at hd
    exact Prod.ext rfl hd

namespace Weak
open SmoothBranching.Extensions

variable (h : Weak l gi ci g U) (hu : tx s x ∈ U)
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 s))
    (hx : Tendsto xi l (𝓝 x))
include h hu hs ht hx

private lemma test
    (hp : Tendsto pi l (𝓝 p)) (hq : Tendsto qi l (𝓝 q))
    (rp : rad p = 1) (rq : rad q = 1) :
    ∀ᶠ i in l, SecTest (gi i) (si i) (xi i) (ti i) (pi i) (qi i) := by
  have hl : Through g U s (x,p) s :=
    h.through_self ⟨hu, rad_pos_iff.mp (by simp [rp])⟩
  have hl' : Through g U s (x,q) s :=
    h.through_self ⟨hu, rad_pos_iff.mp (by simp [rq])⟩
  refine ((h.tends_through hl hs (hx.prodMk_nhds hp) ht).mono fun _ hi => hi.lives).and
    ((h.lens' hl hs ht (hx.prodMk_nhds hp) (.inr rfl)).and ?_)
  obtain rfl | hn := eq_or_ne p q
  · exact h.sec_unique hl hs ht (.inr rfl) hx hp hq
  have he : secVel g s (x,p) s ≠ secVel g s (x,q) s := by
    rw [secVel_self, secVel_self, Ne,
      vel_eq_iff hl.lives.start.1.sliced hl.lives.start.2 hl'.lives.start.2]
    simpa [dir_eq rp, dir_eq rq]
  have hh := eventual_ne ((h.secant' hl hs ht hx).tendsto_apply hp)
    ((h.secant' hl' hs ht hx).tendsto_apply hq) he
  exact hh.mono fun _ hi he => (hi he).elim

lemma tends_allLens :
    ∀ᶠ i in l, si i ≠ ti i → AllLens (gi i) (si i) (xi i) (ti i) := by
  let K := {p : V 3 | rad p = 1}
  have hk : IsCompact K := isCompact_rad_eq 1
  have hh : ∀ᶠ i in l, ∀ y ∈ K ×ˢ K,
      SecTest (gi i) (si i) (xi i) (ti i) y.1 y.2 :=
    (hk.prod hk).eventually_all fun _ hy =>
      (h.reindex tendsto_fst).test hu (hs.comp tendsto_fst) (ht.comp tendsto_fst)
        (hx.comp tendsto_fst) tendsto_snd.fst_nhds tendsto_snd.snd_nhds hy.1 hy.2
  exact hh.mono fun _ hi => all_of_test (fun p q hp hq => hi (p,q) ⟨hp, hq⟩)

omit hs ht hx in
lemma allLens' :
    ∀ᶠ y in l ×ˢ 𝓝 (s, x, s),
      y.2.1 ≠ y.2.2.2 → AllLens (gi y.1) y.2.1 y.2.2.1 y.2.2.2 :=
  (h.reindex tendsto_fst).tends_allLens hu tendsto_snd.fst_nhds
    tendsto_snd.snd_nhds.snd_nhds tendsto_snd.snd_nhds.fst_nhds

end Weak

lemma Regular.allLens_short' (hx : Regular g (tx s x)) :
    ∀ᶠ y in 𝓝 (s, x, s), y.1 ≠ y.2.2 → AllLens g y.1 y.2.1 y.2.2 := by
  have ho : IsOpen {z | Regular g z} := isOpen_iff_mem_nhds.mpr fun _ => Regular.eventually
  exact (weak_self ho (fun _ => id)).tends_allLens hx tendsto_id.fst_nhds
    tendsto_id.snd_nhds.snd_nhds tendsto_id.snd_nhds.fst_nhds

/-! ## Change of charts

The sky exponential here takes momentum and terminal time as inputs,
and gives final spacetime event. The lens condition says its derivative has
kernel just radial. In a conformal change of charts this map transforms
naturally: on the output by the change of coordinates, and on the input
by converting initial momentum and reading off the new final time. The
derivative of this input transformation is injective: if a variation is
killed, then (i) final event variation, hence time variation, is zero;
(ii) momentum variation is zero since momentum conversion has smooth inverse.
Thus the derivative is an isomorphism. As it also preserves radial, we
have the equivalence.
-/

private def sky (g : Met) (s : ℝ) (x : V 3) (y : V 3 × ℝ) : V 4 :=
  event g s (x, y.1) y.2

namespace Lives

variable (h : Lives g s e t)
include h

private lemma skyD :
    HasFDerivAt (sky g s e.1) (fderiv ℝ (sky g s e.1) (e.2, t)) (e.2, t) := by
  have hx := cdComp
    (contDiffAt_const (c := s) |>.prodMk ((contDiffAt_const (c := e.1) |>.prodMk
      contDiffAt_fst).prodMk contDiffAt_snd) (x := (e.2, t))) h.cd1_event
  exact (hx.differentiableAt (by simp)).hasFDerivAt

private lemma dsky (v : V 3) (a : ℝ) :
    fderiv ℝ (sky g s e.1) (e.2, t) (v, a) =
      tx a ((phaseD (ray g) s e t (0, v)) + a • field g (t, ray g s e t)).1 := by
  have i := hasFDerivAt_id (𝕜 := ℝ) (e.2, t)
  have di := (hasFDerivAt_const s _).prodMk (((hasFDerivAt_const e.1 _).prodMk i.fst).prodMk i.snd)
  have dr := (h.cd1.differentiableAt_one.hasFDerivAt).comp _
    (f := fun y : V 3 × ℝ => (s, (e.1, y.1), y.2)) di
  have hd := (txCLE 3).hasFDerivAt.comp _ (i.snd.prodMk dr.fst)
  calc
    _ = tx a (fderiv ℝ (inputs (ray g)) (s, e, t) (0, (0, v), a)).1 :=
      DFunLike.congr_fun (h.skyD.unique hd) (v, a)
    _ = _ := by rw [h.fderiv_ray, zero_smul, sub_zero]

private lemma sky_ker (w : V 3 × ℝ) :
    fderiv ℝ (sky g s e.1) (e.2, t) w = 0 ↔
      w.2 = 0 ∧ footD g s e t (0, w.1) = 0 := by
  obtain ⟨v, a⟩ := w
  rw [h.dsky]
  constructor
  · intro he
    have : a = 0 := congrFun he 0
    subst a
    rw [zero_smul, add_zero] at he
    exact ⟨rfl, congrArg sp he⟩
  · rintro ⟨ha, hv⟩
    change a = 0 at ha
    subst a
    rw [zero_smul, add_zero, ← footD_apply, hv]
    simp

private lemma lens_sky :
    Lens g s e t ↔
      ∀ w, fderiv ℝ (sky g s e.1) (e.2, t) w = 0 → ∃ r : ℝ, w.1 = r • e.2 := by
  rw [h.lens_radial]
  exact ⟨fun hl w hw => hl _ ((h.sky_ker _).mp hw).2,
    fun hl v hv => hl (v,0) ((h.sky_ker _).mpr ⟨rfl, hv⟩)⟩

end Lives

open scoped Matrix.Norms.Elementwise

variable {g' : Met} {C : Change} {z : V 4}

lemma Change.At.push_fiber_derivative (ha : C.At g g' z) (hp : p ≠ 0) :
    let P := C.push g z
    let L := fderiv ℝ P p
    HasFDerivAt P L p ∧ Injective L ∧ L p = P p := by
  have hc := ha.cd_push' (n := 1) ha.cd (ha.source.cd.of_le (by decide)) hp
  have hd := (cdComp (x := p) (contDiffAt_const (c := z) |>.prodMk contDiffAt_id)
    hc).differentiableAt_one
  have hc' := ha.cd_back' (n := 1) ha.cd (ha.target.cd.of_le (by decide)) (ha.push_ne' hp)
  have hd' := (cdComp (x := C.push g z p)
    (contDiffAt_const (c := z) |>.prodMk contDiffAt_id) hc').differentiableAt_one
  change DifferentiableAt ℝ (C.push g z) p at hd
  change DifferentiableAt ℝ (C.back g' z) _ at hd'
  refine ⟨hd.hasFDerivAt, ?_, ?_⟩
  · have he := (hd'.hasFDerivAt.comp p hd.hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall ha.back_push'))
    exact Function.LeftInverse.injective (g := fderiv ℝ (C.back g' z) (C.push g z p))
      (fun v => DFunLike.congr_fun he v)
  · have h₁ (q : V 3) : HasDerivAt (fun r : ℝ => r • q) q 1 :=
      ((hasDerivAt_id' _).smul_const q).congr_deriv (one_smul ℝ _)
    have hd₁ : HasFDerivAt (C.push g z) (fderiv ℝ (C.push g z) p) ((1 : ℝ) • p) :=
      by rw [one_smul]; exact hd.hasFDerivAt
    have hd₂ := hd₁.comp_hasDerivAt 1 (h₁ p)
    exact hd₂.unique ((h₁ _).congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono fun _ hr => Change.push_smul' _ _ _ hr.le _))

variable [CurvatureAPI] [ConformalAPI]

private lemma map_sky_germ
    (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g g' z) :
    ∀ᶠ y in 𝓝 (e.2, t),
      C.f (sky g s e.1 y) =
      sky g' (C.time (tx s e.1)) (C.phase g s e).1
        (C.push g (tx s e.1) y.1, C.time (sky g s e.1 y)) := by
  have ho : IsOpen {z | C.At g g' z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => hz.eventually'
  have hi : Tendsto (fun y => (s, (e.1, y.1), y.2)) (𝓝 (e.2,t)) (𝓝 (s,e,t)) :=
    tendsto_const_nhds.prodMk_nhds
      ((tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd)
  filter_upwards [hi.eventually ((ht.mono ha).eventually ho)] with ⟨p,u⟩ hy
  have he := (hy.map_ray (fun _ => id)).2
  change C.f (event g s (e.1,p) u) =
    event g' (C.time (tx s e.1)) (C.phase g s (e.1,p)) (C.time (event g s (e.1,p) u))
  conv_rhs => rw [event, he]
  exact (C.tx_phase ..).symm

lemma Through.lens_map
    (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g g' z) :
    Lens g' (C.time (tx s e.1)) (C.phase g s e) (C.time (tx t (ray g s e t).1)) ↔
      Lens g s e t := by
  let p := (e.2, t)
  let P := C.push g (tx s e.1)
  let L := fderiv ℝ P e.2
  let e' := C.phase g s e
  let f := sky g s e.1
  let f' := sky g' (C.time (tx s e.1)) e'.1
  let T := C.time ∘ f
  let B := fun y => (P y.1, T y)
  let D := (L.comp (ContinuousLinearMap.fst ℝ (V 3) ℝ)).prod (fderiv ℝ T p)
  have end_ := ha _ ht.finish
  have hc : DifferentiableAt ℝ C.f (f p) := end_.cd.differentiableAt (by decide)
  have hf : HasFDerivAt f (fderiv ℝ f p) p := ht.lives.skyD
  have hl' := (ht.map_ray ha).1.lives
  have hf' : HasFDerivAt f' (fderiv ℝ f' (B p)) (B p) := hl'.skyD
  obtain ⟨hP, hi, hr⟩ : HasFDerivAt P L e.2 ∧ Injective L ∧ L e.2 = e'.2 :=
    (ha _ ht.start).push_fiber_derivative ht.lives.start.2
  have hT : DifferentiableAt ℝ T p :=
    (differentiableAt_pi.mp (hc.comp p hf.differentiableAt)) 0
  have hfst := (ContinuousLinearMap.fst ℝ (V 3) ℝ).hasFDerivAt (x := p)
  have hD : HasFDerivAt B D p :=
    (hP.comp (f := Prod.fst) p hfst).prodMk hT.hasFDerivAt
  have ker (v) : fderiv ℝ f' (B p) (D v) = 0 ↔ fderiv ℝ f p v = 0 := by
    rw [← square hf hc.hasFDerivAt hD hf' (map_sky_germ ht ha)]
    exact (map_eq_zero_iff _ end_.invertible.injective)
  have inj : Injective D := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have hz := (ker v).mp (by rw [hv, map_zero])
    exact Prod.ext (hi ((congrArg Prod.fst hv).trans (map_zero L).symm))
      (((ht.lives.sky_ker v).mp hz).1)
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  have rad (v) (r : ℝ) : (D v).1 = r • e'.2 ↔ v.1 = r • e.2 := by
    rw [← hr, ← map_smul]
    exact hi.eq_iff
  change Lens _ _ _ (C.time (event g s e t)) ↔ _
  rw [hl'.lens_sky, ht.lives.lens_sky]
  constructor
  · intro h v hv
    obtain ⟨r, he⟩ := h _ ((ker v).mpr hv)
    exact ⟨r, (rad v r).mp he⟩
  · intro h w hw
    obtain ⟨v, rfl⟩ := sur w
    obtain ⟨r, he⟩ := h _ ((ker v).mp hw)
    exact ⟨r, (rad v r).mpr he⟩

theorem provideLensAPI : LensAPI where
  lens_rev := Lives.lens_rev'
  lens_rescale h := h.lens_rescale'
  lens_fderiv_iff := Lives.lens_fderiv
  lens_radial_iff := Lives.lens_radial
  lens_surj_iff := Lives.lens_surj
  eventually_lens := Lives.eventually_lens'
  lens_ne := Lives.lens_ne'
  lens_punctured := Lives.lens_punctured'
  lens_map_iff := Through.lens_map
  vertical := fun hw _ _ _ ht _ _ hs ht' _ hx => hw.ray_vertical ht hs ht' hx
  secant := fun hw _ _ _ ht _ _ hs ht' _ hx => hw.secant' ht hs ht' hx
  lens := fun hw _ _ _ ht _ _ hs ht' _ he => hw.lens' ht hs ht' he
  lens_unique := fun hw _ _ _ ht hl _ _ _ _ hs ht' he he' => hw.lens_unique' ht hs ht' hl he he'
  allLens := fun hw _ _ hx => hw.allLens' hx
  allLens_short := Regular.allLens_short'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Bichar.provideLensAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
