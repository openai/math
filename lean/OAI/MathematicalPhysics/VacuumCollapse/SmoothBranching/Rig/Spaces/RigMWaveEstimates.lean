module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W.Transform

/-!
# Wave estimates: completion of WaveAPI

See also the manuscript's chapter Mf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace W
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open MeasureTheory _root_.Set Micro Cyl Gauge Ultra Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open _root_.Filter Topology
local notation "X" => V 4
local notation "I" => Fin 4
local notation "M" => Mat 4 4

open Metric
open scoped RealInnerProductSpace
local notation "μ(" K ")" => volume.restrict K

local notation "O" => AllJetAt subp

/-! ## The transformed equation

The receiving transform has three source estimates, for its norm, for
ellipticity, and crucially for its transport defect. Here we prove these
estimates, using the identities for applying either the phase-space transport
operator or the physical wave operator to a packet. After removing the fast phase,
a Taylor remainder and a transport cancellation give order zero for the
difference of these actions (the wave action being appropriately normalized),
not only pointwise but with symbol estimates in the frequency variable of
the packet. Thus our transform bounds continue to apply.
-/

section

open scoped ComplexConjugate

/-! ## Moving the wave operator -/

section

variable {a : Coeff} {u v : X → ℂ}

def entry (i j : I) : M →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

def divFlux (a : Coeff) (u : X → ℂ) (i j : I) : X → ℂ :=
  ((entry i j) ∘ a) • pd j u

lemma divFlux_cd (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 2 u) (i j) :
    ContDiff ℝ 1 (divFlux a u i j) :=
  ((entry i j).contDiff.comp ha).smul (hu.pd j (by decide))

lemma wave_divFlux (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 2 u) (x : X) :
    wave a u x = ∑ i, ∑ j, -pd i (divFlux a u i j) x := by
  simp only [wave_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have d := ha.differentiable one_ne_zero x
  rw [divFlux, pd_smul ((entry i j).differentiableAt.comp x d)
    ((hu.pd j (m := 1) (by decide)).differentiable one_ne_zero x)]
  unfold pd
  rw [fderiv_comp x (entry i j).differentiableAt d, (entry i j).fderiv]
  rfl

lemma edge_pd (e : Edge tray u) (i : I) : Edge tray (pd i u) := by
  intro x hx
  refine ((e x hx).eventually_nhds).mono fun y h => ?_
  rw [pd, (show u =ᶠ[𝓝 y] fun _ => 0 from h).fderiv_eq, fderiv_fun_const]
  rfl

lemma parts (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (e : Edge tray (u * v)) (i : I) :
    (∫ x in tray, -pd i u x * v x) = ∫ x in tray, u x * pd i v x := by
  have w : (∫ x in tray, pd i (u * v) x) = 0 :=
    edge_ibp tray_c (fun _ _ => (hu.mul hv).contDiffAt) e _
  simp only [pd_mul (hu.differentiable one_ne_zero _) (hv.differentiable one_ne_zero _)] at w
  rw [integral_add] at w
  · simp only [neg_mul, integral_neg]
    exact (neg_eq_of_add_eq_zero_right w)
  · exact ((hu.pd i (m := 0) (by decide)).continuous.mul
      hv.continuous).continuousOn.integrableOn_compact tray_c
  · exact (hu.continuous.mul
      (hv.pd i (m := 0) (by decide)).continuous).continuousOn.integrableOn_compact tray_c

lemma wave_form (ha : ContDiff ℝ 1 a)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (e : Edge tray u ∨ Edge tray v) :
    (∫ x in tray, wave a u x * v x) =
      ∑ i, ∑ j, ∫ x in tray, (a x i j • pd j u x) * pd i v x := by
  simp only [wave_divFlux ha hu, Finset.sum_mul]
  have t (i j) : Integrable (fun x => -pd i (divFlux a u i j) x * v x) μ(tray) :=
    (((divFlux_cd ha hu i j).pd i (m := 0) (by decide)).continuous.neg.mul
      hv.continuous).continuousOn.integrableOn_compact tray_c
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => t i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ => t i j)]
  refine Finset.sum_congr rfl fun j _ => parts (divFlux_cd ha hu i j) hv ?_ i
  intro x hx
  rcases e with e | e
  · exact (edge_pd e j x hx).mono fun y h => by simp [divFlux, h]
  · exact (e x hx).mono fun y h => by simp [h]

lemma wave_move (ha : ContDiff ℝ 1 a) (s : ∀ x, (a x).IsSymm)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (e : Edge tray u) :
    (∫ x in tray, wave a u x * v x) = ∫ x in tray, wave a v x * u x := by
  rw [wave_form ha hu (hv.of_le (by decide)) (.inl e),
      wave_form ha hv (hu.of_le (by decide)) (.inr e), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(s x).apply i j, smul_mul_assoc, smul_mul_assoc, mul_comm (pd i u x)]

lemma wave_pass {z : X → ℝ} (ha : ContDiff ℝ 1 a) (s : ∀ x, (a x).IsSymm)
    (hu : ContDiff ℝ 2 u) (hz : ContDiff ℝ 2 z) (e : Edge tray u) :
    (∫ x in tray, z x • wave a u x) = ∫ x in tray, wave a z x • u x := by
  have h := wave_move ha s hu (Complex.ofRealCLM.contDiff.comp hz) e
  rw [wave_clm hz] at h
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.real_smul,
    mul_comm] using h

end

/-! ## The conjugated wave and Hamilton transport -/

def vel (a : Coeff) (x η : X) : X := (2:ℝ) • (a x *ᵥ η)

def subprincipal (a : Coeff) (x η : X) : ℝ :=
  ∑ i, ∑ j, pd i a x i j * η j

lemma vel_sum {a : Coeff} {x : X} (s : (a x).IsSymm) (η : X) (f : X → ℂ) :
    fderiv ℝ f x (vel a x η) =
      (∑ i, ∑ j, (a x i j * η j) • pd i f x) +
      (∑ i, ∑ j, (a x i j * η i) • pd j f x) := by
  have e : (∑ i, ∑ j, (a x i j * η i) • pd j f x) =
      ∑ i, ∑ j, (a x i j * η j) • pd i f x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s.apply i j]
  rw [e, vel, two_smul, map_add, ← coords_X (a x *ᵥ η)]
  simp only [map_sum, map_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rfl

lemma conjugated (a : Coeff) (x : X) (s : (a x).IsSymm)
    {f e : X → ℂ} (hf : ContDiff ℝ 2 f) (de : Differentiable ℝ e)
    (η : X) (τ : ℂ)
    (he : ∀ x i, pd i e x = -(τ * ↑(η i)) * e x) :
    wave a (e*f) x = e x * (wave a f x +
      τ * (fderiv ℝ f x (vel a x η) + ↑(subprincipal a x η) * f x) -
      τ^2 * ↑(p a (x,η)) * f x) := by
  let t (i : I) : X → ℂ := fun _ => τ * ↑(η i)
  have d := hf.differentiable (by decide)
  have u (i) : pd i (e*f) = e * (pd i f - t i * f) := by
    funext y
    rw [pd_mul (de y) (d y), he]
    simp only [Pi.mul_apply, Pi.sub_apply, t]
    ring
  have v (i j) : pd i (pd j (e*f)) x =
      pd i e x * (pd j f x - t j x * f x) +
      e x * (pd i (pd j f) x - t j x * pd i f x) := by
    have b := (hf.pd j (m := 1) (by decide)).differentiable one_ne_zero x
    have g : DifferentiableAt ℝ (t j) x := differentiableAt_const _
    have c := g.mul (d x)
    rw [u, pd_mul (de x) (b.sub c), pd_sub b c, pd_mul g (d x)]
    simp only [t, pd_const, zero_mul, zero_add]
    rfl
  rw [vel_sum s, wave_def, wave_def]
  simp only [p, bil, Matrix.mulVec, dotProduct, subprincipal,
    Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [v,he,u]
  simp only [Complex.real_smul, Complex.ofReal_mul, Pi.mul_apply, Pi.sub_apply, t]
  ring

def carrier (k : ℝ) (x : X) (b : B) := cis (angle k x b)

def ik (k : ℝ) : ℂ := ↑k * Complex.I

lemma ik_norm (k : ℝ) : ‖ik k‖ = |k| := by simp [ik]

lemma ik_ne {k : ℝ} (hk : 0 < k) : ik k ≠ 0 :=
  norm_pos_iff.mp (by rw [ik_norm]; positivity)

lemma carrier_x (k : ℝ) (b : B) : Differentiable ℝ (fun x => carrier k x b) :=
  (((cis_cd (n := 1)).comp (angle_cd k)).comp
    (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero

lemma carrier_b (k : ℝ) (x : X) : Differentiable ℝ (carrier k x) :=
  (((cis_cd (n := 1)).comp (angle_cd k)).comp
    (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero

lemma carrier_pd (k : ℝ) (b : B) (x : X) (i : I) :
    pd i (fun z => carrier k z b) x = -(ik k * ↑(b.2 i)) * carrier k x b := by
  simp only [carrier, angle, dotProduct_comm _ b.2]
  have h : HasFDerivAt (fun z => -(k * (b.2 ⬝ᵥ (z - b.1)))) (-(k • dotL b.2)) x :=
    (((dotL b.2).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const b.1)).const_mul k).neg
  rw [pd, cis_diff h.differentiableAt, h.fderiv]
  have e : dotL b.2 (Pi.single i 1) = b.2 i := by
    change b.2 ⬝ᵥ _ = _; simp
  simp only [ik, neg_apply, smul_apply, e,
    smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

def slope (a : Coeff) (x : X) (b : B) :=
  fderiv ℝ (p a) b (x-b.1,0)

lemma pmove (a : Coeff) (x : X) (b : B) :
    (x-b.1) ⬝ᵥ (H a b).2 = -slope a x b := by
  have e : (x-b.1,(0:X)) = ∑ i, (x-b.1) i • ex i := by
    apply Prod.ext
    · simpa [Prod.fst_sum,ex] using (coords_X (x-b.1)).symm
    · simp [Prod.snd_sum,ex]
  rw [slope,e,map_sum]
  simp only [H,dotProduct,mul_neg,map_smul,smul_eq_mul,Finset.sum_neg_distrib]

lemma angle_d {a : Coeff} {b : B} (da : DifferentiableAt ℝ a b.1)
    (s : (a b.1).IsSymm) (k : ℝ) (x : X) :
    fderiv ℝ (angle k x) b (H a b) = k * (2 * p a b + slope a x b) := by
  have h := (((dotL.hasFDerivAt.comp b (hasFDerivAt_fst.const_sub x)).clm_apply
    hasFDerivAt_snd).const_mul k).neg
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  change -(k * ((x-b.1) ⬝ᵥ (H a b).2 + (-(H a b).1) ⬝ᵥ b.2)) = _
  rw [pmove, H_fst da s, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm _ b.2, p, bil]
  rarith

namespace Window

variable {r : ℝ} (w : Window r)

def mode (k : ℝ) (x : X) (b : B) :=
  fderiv ℝ (w.template k) (launch k x b)

def quickDir (a : Coeff) (k : ℝ) (b : B) : B :=
  (-(√k • (H a b).1), (H a b).2)

def defectDir (a : Coeff) (k : ℝ) (x : X) (b : B) : B :=
  quickDir a k b + (√k • vel a x b.2, 0)

def mismatch (a : Coeff) (x : X) (b : B) :=
  p a (x,b.2) - p a b - slope a x b

/-- Amplitude comparing phase transport to simple multiplication by the principal
symbol (times ik). -/
def quick (a : Coeff) (k : ℝ) (x : X) (b : B) :=
  w.mode k x b (quickDir a k b) +
    ik k * ↑(slope a x b) * w.amp k x b

/-- Amplitude comparing the phase transport and wave. -/
def defect (a : Coeff) (k : ℝ) (x : X) (b : B) :=
  w.mode k x b (defectDir a k x b) +
    (↑(subprincipal a x b.2) - ik k * ↑(mismatch a x b)) * w.amp k x b +
    (ik k)⁻¹ * wave a (fun y => w.amp k y b) x

lemma amp_b (k : ℝ) (x : X) : Differentiable ℝ (w.amp k x) :=
  ((w.amp_cd k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)

lemma amp_x (k : ℝ) (b : B) : ContDiff ℝ 2 (fun x => w.amp k x b) :=
  ((w.amp_cd k).comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)

lemma amp_H (k : ℝ) (a : Coeff) (x : X) (b : B) :
    fderiv ℝ (w.amp k x) b (H a b) = w.mode k x b (quickDir a k b) := by
  have h := (((w.template_cd k).differentiable (by decide) _).hasFDerivAt.comp b
    (((hasFDerivAt_fst.const_sub x).const_smul (√k)).prodMk hasFDerivAt_snd))
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  change w.mode k x b (√k • (-(H a b).1), _) = _
  rw [smul_neg]; rfl

lemma launch_grad (k : ℝ) (x : X) (b : B) {g : B → ℂ}
    (d : Differentiable ℝ g) (v : X) :
    fderiv ℝ (fun y => g (launch k y b)) x v =
      fderiv ℝ g (launch k x b) (√k • v, 0) :=
  DFunLike.congr_fun ((d _).hasFDerivAt.comp x
    ((((hasFDerivAt_id x).sub_const b.1).const_smul (√k)).prodMk
      (hasFDerivAt_const b.2 x))).fderiv v

lemma amp_grad (k : ℝ) (x : X) (b : B) (v : X) :
    fderiv ℝ (fun y => w.amp k y b) x v = w.mode k x b (√k • v, 0) :=
  launch_grad k x b ((w.template_cd k).differentiable (by decide)) v

lemma transport_symbol {a : Coeff} (k : ℝ) (x : X) (b : B)
    (da : DifferentiableAt ℝ a b.1) (s : (a b.1).IsSymm) :
    op a k (w.lens k x) b =
      ik k * ↑(p a b) * w.lens k x b + packet k (w.quick a k) x b := by
  have d : Differentiable ℝ (angle k x) :=
    ((angle_cd (n := 1) k).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have e : w.lens k x = carrier k x * w.amp k x := rfl
  rw [e, op, fderiv_mul (carrier_b k x b) (w.amp_b k x b)]
  simp only [carrier, Pi.mul_apply, add_apply, smul_apply]
  unfold carrier
  rw [w.amp_H, cis_diff (d b), angle_d da s]
  simp only [packet, quick, ik, smul_eq_mul]
  push_cast
  ring

lemma transport_wave {a : Coeff} {k : ℝ} (kp : 0 < k) (x : X) (b : B)
    (da : Differentiable ℝ a) (s : ∀ y, (a y).IsSymm) :
    op a k (w.lens k x) b =
      packet k (w.defect a k) x b - (ik k)⁻¹ * wave a (fun y => w.lens k y b) x := by
  rw [w.transport_symbol k x b (da _) (s _),
    show (fun y => w.lens k y b) =
      (fun y => carrier k y b) * (fun y => w.amp k y b) from rfl,
    conjugated a x (s _) (w.amp_x k b) (carrier_x k b) _ _ (carrier_pd k b),
    w.amp_grad]
  simp only [lens, packet, quick, defect, carrier, defectDir, mismatch, map_add,
    Complex.ofReal_sub]
  field_simp [ik_ne kp]
  ring

lemma wave_off {x : X} {f : X → ℂ} (z : f =ᶠ[𝓝 x] fun _ => 0) (a : Coeff) :
    wave a f x = 0 := by
  have e (j : I) : pd j f =ᶠ[𝓝 x] fun _ => 0 := z.eventually_nhds.mono fun _ h => by
    rw [pd, (show f =ᶠ[_] fun _ => 0 from h).fderiv_eq, fderiv_fun_const]; rfl
  have d (i j : I) : pd i (pd j f) x = 0 := by
    rw [pd, (e j).fderiv_eq, fderiv_fun_const]; rfl
  simp [wave_def,d,(e _).eq_of_nhds]

lemma err_off {a : Coeff} {k : ℝ} (kp : 0 < k)
    (da : Differentiable ℝ a) (s : ∀ y, (a y).IsSymm)
    {x : X} {b : B} (t : ¬ Active r k x b) :
    w.quick a k x b = 0 ∧ w.defect a k x b = 0 := by
  have tn : (x,b) ∈ {p : X × B | Active r k p.1 p.2}ᶜ :=
    mem_compl (by simpa only [mem_ofPred] using t)
  have e : ∀ᶠ p : X × B in 𝓝 (x,b), w.lens k p.1 p.2 = 0 :=
    (eventually_mem_set.mpr ((active_closed r k).isOpen_compl.mem_nhds tn)).mono
      fun _ h => by_contra fun z => h (w.loc k _ _ z)
  have l : w.lens k x =ᶠ[𝓝 b] fun _ => 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually e
  have o : op a k (w.lens k x) b = 0 := by
    simp [op, l.fderiv_eq, l.eq_of_nhds]
  have z : wave a (fun y => w.lens k y b) x = 0 :=
    wave_off ((continuousAt_id.prodMk continuousAt_const).eventually e) _
  have p := w.transport_symbol k x b (da _) (s _)
  have q := w.transport_wave kp x b da s
  constructor
  · simpa [packet, cis, o, l.eq_of_nhds] using p.symm
  · simpa [packet, cis, o, z] using q.symm

lemma pd_joint {L : Lens} (h : ContDiff ℝ ∞ (fun z : X × B => L z.1 z.2)) (i : I) :
    ContDiff ℝ ∞ (fun z : X × B => pd i (fun x => L x z.2) z.1) :=
  (ContDiff.fderiv (f := fun z x => L x z.2)
    (h.comp (contDiff_snd.prodMk contDiff_fst.snd))
    contDiff_fst (by simp)).clm_apply contDiff_const

lemma wave_joint {L : Lens} (h : ContDiff ℝ ∞ (fun z : X × B => L z.1 z.2))
    {a : Coeff} (ha : ContDiff ℝ 2 a) :
    Continuous (fun z : X × B => wave a (fun x => L x z.2) z.1) := by
  simp only [wave_def]
  refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Continuous.add
      (((entry i j).continuous.comp ((ha.pd i (m := 1) (by decide)).continuous.comp
        continuous_fst)).smul (pd_joint h j).continuous)
      (((entry i j).continuous.comp (ha.continuous.comp continuous_fst)).smul
        (pd_joint (L := fun x b => pd j (fun y => L y b) x) (pd_joint h j) i).continuous)).neg

lemma err_c (k : ℝ) {a : Coeff} (ha : ContDiff ℝ 2 a) :
    Continuous (fun z : X × B => w.quick a k z.1 z.2) ∧
    Continuous (fun z : X × B => w.defect a k z.1 z.2) := by
  have m : Continuous (fun z : X × B => w.mode k z.1 z.2) :=
    ((w.template_cd k).fderiv_right (m := 1) (by decide)).continuous.comp (launch_cd k).continuous
  have s : Continuous (fun z : X × B => slope a z.1 z.2) :=
    (((p_cd ha).fderiv_right (m := 1) (by decide)).continuous.comp continuous_snd).clm_apply
      (by fun_prop)
  have hh := (H_cd ha).continuous
  have q : Continuous (fun z : X × B => quickDir a k z.2) := by
    have u : Continuous (fun z : X × B => H a z.2) := hh.comp continuous_snd
    exact ((continuous_const (y := √k)).smul u.fst).neg.prodMk u.snd
  have v : Continuous (fun z : X × B => vel a z.1 z.2.2) :=
    (continuous_const (y := (2:ℝ))).smul ((ha.continuous.comp continuous_fst).matrix_mulVec continuous_snd.snd)
  have d : Continuous (fun z : X × B => defectDir a k z.1 z.2) :=
    q.add (((continuous_const (y := √k)).smul v).prodMk continuous_const)
  have pc := (p_cd ha).continuous
  have t : Continuous (fun z : X × B => mismatch a z.1 z.2) :=
    ((pc.comp (continuous_fst.prodMk continuous_snd.snd)).sub (pc.comp continuous_snd)).sub s
  have g : Continuous (fun z : X × B => subprincipal a z.1 z.2.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((entry i j).continuous.comp
        ((ha.pd i (m := 1) (by decide)).continuous.comp continuous_fst)).mul
        ((continuous_apply j).comp continuous_snd.snd)
  have c := (w.amp_cd k).continuous
  exact ⟨(m.clm_apply q).add ((continuous_const.mul (Complex.continuous_ofReal.comp s)).mul c),
    ((m.clm_apply d).add
      (((Complex.continuous_ofReal.comp g).sub (continuous_const.mul (Complex.continuous_ofReal.comp t))).mul c)).add
      (continuous_const.mul (wave_joint (w.amp_cd k) ha))⟩

def tmplD (k : ℝ) (g : B → ℂ) (i : I) (c : B) :=
  fderiv ℝ g c (√k • ei i,0)

lemma pd_launch (k : ℝ) (g : B → ℂ) (d : Differentiable ℝ g) (b : B) (i : I) :
    pd i (fun y => g (launch k y b)) = fun y => tmplD k g i (launch k y b) :=
  funext fun _ => launch_grad k _ _ d (ei i)

variable [Zoom]

lemma tmplD_o (k : Hy ℝ) {g : Hy (B → ℂ)} {P : Hy ℝ} {b : Hy B}
    (h : O P g b) (i : I) : O (√k * P) (tmplD k g i) b :=
  h.fderiv.clm_apply_const (by vgrow [])

variable {a : Hy Coeff} {k : Hy ℝ} {x y η : Hy X}

lemma coeff_fee (ha : Macro a) (x : Hy X) (i j : I) :
    a x i j ≲[subp] 1 ∧ pd i a x i j ≲[subp] 1 := by
  have c : ‖entry i j (a x)‖ ≲[subp] 1 := by vgrow [(ha.jet x).val]
  have d : ‖entry i j (fderiv ℝ a x (ei i))‖ ≲[subp] 1 := by vgrow [(ha.jet x).fderiv.val]
  change ‖a x i j‖ ≲[subp] 1 at c
  change ‖pd i a x i j‖ ≲[subp] 1 at d
  constructor <;> ugrow [c,d]

omit [Zoom] in
lemma tmpl_d2 (k : ℝ) (b : B) (i j : I) :
    pd i (pd j (fun y => w.amp k y b)) =
      fun x => tmplD k (tmplD k (w.template k) j) i (launch k x b) := by
  rw [show w.amp k = fun y b => w.template k (launch k y b) from rfl,
    pd_launch k _ ((w.template_cd k).differentiable (by decide))]
  apply pd_launch
  exact (((w.template_cd k).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
    one_ne_zero

lemma amp_wave_o (ha : Macro a) (hi : Ev (1 ≤ k))
    (l : O 1 (fun z => launch k x (y,z)) η) :
    O (k^4) (fun z => wave a (fun x => w.amp k x (y,z)) x) η := by
  simp only [wave_def, tmpl_d2]
  apply AllJetAt.neg
  apply AllJetAt.sum
  intro i _
  apply AllJetAt.sum
  intro j _
  have t := tmplD_o k (w.jets k (launch k x (y,η))) j
  apply AllJetAt.add
  · simp only [amp]
    have d : O (√k * k^3)
        (fun z => pd j (fun x => w.template k (launch k x (y,z))) x) η :=
      (l.comp_left t).congr (.of_forall (by
        intro; simp only [pd_launch k _ ((w.template_cd k).differentiable (by decide))]
        exact .refl _ _))
    exact (d.const_smul (coeff_fee ha x i j).2).mono (by ugrow [hi])
  · exact ((l.comp_left (tmplD_o k t i)).const_smul (coeff_fee ha x i j).1).mono (by ugrow [hi])

lemma cancel_o (ha : Macro a) (hi : Ev (1 ≤ k))
    (hx : O 1 (fun z => (x,z)) η)
    (hy : O 1 (fun z => (y,z)) η)
    (d : ‖(x-y,(0:X))‖ ≲[subp] (√k)⁻¹) :
    O 1 (fun z => defectDir a k x (y,z)) η ∧ O k⁻¹ (fun z => mismatch a x (y,z)) η := by
  have t : O (√k)⁻¹ (fun z => (x,z) - (y,z)) η := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact .const d
  have p := taylor_o hx hy t (fun _ e => p_o ha (seg_bd hx.val hy.val e))
  simp only [Prod.mk_sub_mk, sub_self] at p
  refine ⟨?_, p.mono (by ugrow [hi])⟩
  have v := t.comp_sub hx hy (fun _ e => H_o ha (seg_bd hx.val hy.val e))
  have s : O 1 (fun z => √k • (H a (x,z) - H a (y,z)).1) η :=
    (v.fst.const_smul (.refl _)).mono (by ugrow [hi])
  refine (s.prodMk (hy.comp_left (H_o ha hy.val)).snd).congr ?_
  filter_upwards [ha.cd 1, ha.symm] with i c t
  refine .of_forall fun z => ?_
  have e : (H a (x,z)).1 = vel a x z :=
    H_fst (c.differentiable one_ne_zero _) (t x)
  simp [defectDir, quickDir, e, sub_eq_neg_add]

lemma complex_o {P : Hy ℝ} {u : Hy (X → ℝ)} (h : O P u η) :
    O P (fun z => (↑(u z):ℂ)) η :=
  (h.clm_comp (L := Complex.ofRealCLM) (.refl _)).mono (by ugrow [])

lemma err_o (ha : Macro a) (hi : Ev (1 ≤ k))
    (hx : ‖x‖ ≲[subp] 1) (hy : ‖y‖ ≲[subp] 1)
    (ho : ‖offset k x y‖ ≲[subp] 1) (he : ‖η‖ ≲[subp] 1) :
    O (k^3 * √k) (fun z => w.quick a k x (y,z)) η ∧
    O (k^3 * 1) (fun z => w.defect a k x (y,z)) η := by
  have i := AllJetAt.id he
  have l : O 1 (fun z => launch k x (y,z)) η :=
    (AllJetAt.const ho).prodMk i
  have m := w.jets k (launch k x (y,η))
  have g := l.comp_left m.fderiv
  have f := l.comp_left m
  have v := (AllJetAt.const hy).prodMk i
  have d : ‖(x-y,(0:X))‖ ≲[subp] (√k)⁻¹ := by
    unfold offset at ho; vgrow [ho,hi]
  have ik0 : O k (fun _ => ik k) η :=
    .const (by simp only [ik_norm]; ugrow [])
  constructor
  · have h := v.comp_left (H_o ha v.val)
    have q : O (√k) (fun z => quickDir a k (y,z)) η :=
      ((h.fst.const_smul (.refl _)).neg.mono (by ugrow [])).prodMk
        (h.snd.mono (by ugrow [hi]))
    have s := complex_o ((v.comp_left (p_o ha v.val).fderiv).clm_apply_const d)
    exact (g.clm_apply q).add (((ik0.mul s).mul f).mono (by ugrow [hi]))
  · obtain ⟨vs,t⟩ := cancel_o ha hi ((AllJetAt.const hx).prodMk i) v d
    have s : O 1 (fun z => subprincipal a x z) η := by
      unfold subprincipal
      apply AllJetAt.sum; intro j _
      apply AllJetAt.sum; intro n _
      exact ((i.apply n).const_smul (coeff_fee ha x j n).2).mono (by ugrow [])
    have c := (complex_o s).sub ((ik0.mul (complex_o t)).mono (by ugrow [hi]))
    have iv : O k⁻¹ (fun _ => (ik k)⁻¹) η :=
      .const (by simp only [norm_inv,ik_norm]; ugrow [])
    exact ((g.clm_apply vs).add ((c.mul f).mono (by ugrow []))).add
      ((iv.mul (w.amp_wave_o ha hi l)).mono (by ugrow [hi]))

lemma symbols (ha : Macro a) (hi : Ev (1 ≤ k)) :
    Symbol r k (√k) (w.quick a k) ∧ Symbol r k 1 (w.defect a k) := by
  have p : Ev (0 < k) := hi.mono (fun h => zero_lt_one.trans_le h)
  have l : Ev (Localized r k (w.quick a k) ∧ Localized r k (w.defect a k)) := by
    filter_upwards [p,ha.cd 1, ha.symm] with i p c s
    exact ⟨fun _ _ e => by_contra fun h =>
      e (w.err_off p (c.differentiable one_ne_zero) s h).1,
      fun _ _ e => by_contra fun h => e (w.err_off p (c.differentiable one_ne_zero) s h).2⟩
  exact ⟨⟨p, (ha.cd 2).mono (fun c => (w.err_c _ c).1), l.mono And.left,
      fun _ _ _ x y o e => (w.err_o ha hi x y o e).1⟩,
    ⟨p,(ha.cd 2).mono (fun c => (w.err_c _ c).2), l.mono And.right,
      fun _ _ _ x y o e => (w.err_o ha hi x y o e).2⟩⟩

end Window

/-! ## Estimates of the transformed source -/

lemma op_scale (a : Coeff) (k : ℝ) {g : B → ℂ} {b}
    (c : DifferentiableAt ℝ g b) (d : ℝ) :
    op a k (fun y => d • g y) b = d • op a k g b := by
  have e : fderiv ℝ (fun y => d • g y) b = d • fderiv ℝ g b :=
    (c.hasFDerivAt.const_smul d).fderiv
  rw [op, e, op, smul_sub, smul_apply, mul_smul_comm]

namespace Window

variable {r : ℝ} (w : Window r)

section

variable {a : Coeff} {z : X → ℝ} {k : ℝ} {b : B}

lemma lift_op (a : Coeff) (k : ℝ) (hz : ContDiff ℝ 2 z) (b : B) :
    op a k (transf volume (w.lens k) z) b =
      ∫ x in tray, z x • op a k (w.lens k x) b := by
  refine (op_integral a k tray_c (f := fun x b => z x • w.lens k x b)
      (fun _ _ => (((hz.comp contDiff_fst).of_le (by decide)).smul
        ((w.lens_cd k).of_le (by decide))).contDiffAt)).2.trans
    (integral_congr_ae (.of_forall (fun x => op_scale a k ?_ _)))
  exact (((w.lens_cd k).comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) b

lemma lens_edge (hk : 100 ≤ k) (hb : b ∈ box r) :
    Edge tray (fun x => w.lens k x b) := by
  intro x hx
  have e : 7/2 < dist x 0 := by
    by_contra! h
    have t : x ∈ ball (0:X) 4 := h.trans_lt (by norm_num)
    exact hx.2 (interior_maximal ball_subset_closedBall isOpen_ball t)
  refine ((continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds e)).mono
    fun y h => by_contra fun t => ?_
  change 7/2 < dist y 0 at h
  rarith [active_room (w.loc k _ _ t) hk, dist_triangle y b.1 0,
    mem_closedBall.mp hb.1,h]

lemma packet_c (k : ℝ) {g : Lens}
    (c : Continuous (fun p : X × B => g p.1 p.2)) (b : B) :
    Continuous (fun x => packet k g x b) := by
  unfold packet
  apply Continuous.mul
  · apply (cis_cd (n := 1)).continuous.comp
    exact (angle_cd (n := 1) k).continuous.comp (continuous_id.prodMk continuous_const)
  · exact c.comp (continuous_id.prodMk (continuous_const (y := b)))

lemma lens_two (k : ℝ) (b : B) : ContDiff ℝ 2 (fun x => w.lens k x b) :=
  ((w.lens_cd k).comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)

lemma lift_quick (ha : ContDiff ℝ 2 a) (hs : ∀ x, (a x).IsSymm)
    (hz : ContDiff ℝ 2 z) (k : ℝ) (b : B) :
    op a k (transf volume (w.lens k) z) b =
      ik k * ↑(p a b) * transf volume (w.lens k) z b +
      transf volume (packet k (w.quick a k)) z b := by
  simp only [w.lift_op a k hz, w.transport_symbol _ _ _ (ha.differentiable (by decide) _) (hs _),
    smul_add, ← mul_smul_comm]
  rw [integral_add, integral_const_mul]
  · rfl
  · exact ((hz.continuous.smul (w.lens_two k b).continuous).continuousOn.integrableOn_compact
      tray_c).const_mul _
  · exact (hz.continuous.smul
      (packet_c k (w.err_c k ha).1 b)).continuousOn.integrableOn_compact tray_c

lemma lift_defect (ha : ContDiff ℝ 2 a) (hs : ∀ x, (a x).IsSymm)
    (hz : ContDiff ℝ 2 z) (hk : 100 ≤ k) (hb : b ∈ box r) :
    op a k (transf volume (w.lens k) z) b =
      transf volume (packet k (w.defect a k)) z b -
      (ik k)⁻¹ * transf volume (w.lens k) (wave a z) b := by
  simp only [w.lift_op a k hz, w.transport_wave (show 0 < k by rarith [hk]) _ _
    (ha.differentiable (by decide)) hs, smul_sub, ← mul_smul_comm]
  have c : ContDiff ℝ 1 a := ha.of_le (by decide)
  rw [integral_sub, integral_const_mul, wave_pass c hs (w.lens_two k b) hz (w.lens_edge hk hb)]
  · rfl
  · exact (hz.continuous.smul
      (packet_c k (w.err_c k ha).2 b)).continuousOn.integrableOn_compact tray_c
  · exact ((hz.continuous.smul
      (wave_cd' (n := 0) c (w.lens_two k b)).continuous).continuousOn.integrableOn_compact
      tray_c).const_mul _

end

variable [Zoom] {a : Hy Coeff} {k m P : Hy ℝ} {C : ℝ} {z : Hy (X → ℝ)}

lemma source (ha : Macro a) (hi : High k) (hz : AtomBd a C k m z P) :
    Source r a k m P (transf volume (w.lens k) z) := by
  have c := hz.band.mono Band.continuous
  have h : z ≲g[subp, L2 (dish volume)] P / √(k*m) :=
    expand (hz.band.mono Band.per) c hz.size tray_c
  have d : Ev (ContDiff ℝ 2 z) := hz.band.mono fun e => e.smooth.of_le (by decide)
  have t : Ev (Continuous (wave a z)) :=
    ((ha.cd 1).and d).mono fun e => (wave_cd' (n := 0) e.1 e.2).continuous
  have wt : wave a z ≲g[subp, L2 (dish volume)] P * √(k*m) :=
    expand ((ha.per.and hz.band).mono fun e => wave_per e.1 e.2.per) t hz.waveSize tray_c
  have reg : Regular volume := .of_forall (by infer_instance)
  have le : Ev ((volume : Measure X) ≤ volume) := .of_forall le_rfl
  obtain ⟨u,v⟩ := w.symbols ha (hi.ge 1)
  let T : Hy (B → ℂ) := transf volume (w.lens k) z
  have f : op a k T ≲g[subp, L2 μ(box r)] P * √(m/k) := by
    have g := (w.mass hi.pos reg le t wt).lscale
      (g := fun b => (ik k)⁻¹ * transf volume (w.lens k) (wave a z) b)
      (s := k⁻¹) (fun _ => by simp only [norm_mul,norm_inv,ik_norm]; ugrow [])
    refine (((v.l2 reg le c h).trans (by ugrow [hi.pos,hz.m1])).lsub
      (g.trans (by ugrow [hi.pos,hz.m1]))).lcongr ?_
    filter_upwards [ha.cd 2,ha.symm,d,hi.ge 100] with i a s d b
    exact (ae_restrict_mem (box_compact _).measurableSet).mono
      fun _ e => (w.lift_defect a s d b e).symm
  refine ⟨ha,hz.m1,hz.mle, d.mono (fun e =>
    transf_cd volume ((w.lens_cd _).of_le (by decide)) (e.of_le (by decide))),
    w.mass hi.pos reg le c h, f, ?_⟩
  have e : (fun b => ik k * ((p a b) • T b)) ≲g[subp, L2 μ(box r)] P := by
    refine ((f.trans (by ugrow [hz.mle,hz.m1])).lsub
      ((u.l2 reg le c h).trans (by ugrow [hi.pos,hz.m1]))).lcongr ?_
    filter_upwards [ha.cd 2,ha.symm,d] with i ca s d
    exact .of_forall fun b => by
      dsimp only [T]
      rw [w.lift_quick ca s d, add_sub_cancel_right, Complex.real_smul,mul_assoc]
  exact (e.lscale (s := k⁻¹) (fun _ => by
    simp only [T,norm_mul,ik_norm]
    ugrow [hi.pos])).trans (by ugrow [])

end Window

end

/-!
## Wave estimate: dispersion and endpoint bound

We estimate a short-time spacetime packet kernel by stationary phase.
The resulting TT* argument is given for any probe measure with a
clock marginal bound.
-/

section

open scoped ComplexConjugate

def error (a : Coeff) (t : ℝ) (w y η : X) : ℝ :=
  let b := (y,η)
  let f := F a t b
  (f - b - t • H a b).1 ⬝ᵥ η +
    ((f-b).1 + (y-w)) ⬝ᵥ (f-b).2

def action (a : Coeff) (t : ℝ) (x w y η : X) :=
  ((x-w) ⬝ᵥ η + t * p a (y,η)) + error a t w y η

section

variable {a : Coeff} {y : X} (ha : DifferentiableAt ℝ a y) (hs : (a y).IsSymm)

include ha hs in
lemma action_eq (t : ℝ) (x w η : X) :
    let f := F a t (y,η)
    action a t x w y η =
      (x-y) ⬝ᵥ η - t * p a (y,η) - (w-f.1) ⬝ᵥ f.2 := by
  have h := H_fst (b := (y,η)) ha hs
  simp only [action, error, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, h,
    add_dotProduct, sub_dotProduct, dotProduct_sub, smul_dotProduct, p, bil, smul_eq_mul]
  rw [dotProduct_comm (a y *ᵥ η)]
  rarith

include hs in
lemma action_diff {t : ℝ} {w η : X} (he : DifferentiableAt ℝ (error a t w y) η) (x : X) :
    fderiv ℝ (action a t x w y) η =
    dotL (x-w + (2*t) • (a y *ᵥ η)) + fderiv ℝ (error a t w y) η := by
  have i : DifferentiableAt ℝ (fun e => e) η := differentiableAt_id
  have q : DifferentiableAt ℝ (fun e => p a (y,e)) η :=
    (differentiableAt_const (a y)).bil i i
  refine ((((dotL (x-w)).hasFDerivAt.add (q.hasFDerivAt.const_mul t)).add
    he.hasFDerivAt).fderiv).trans ?_
  rw [map_add]
  congr 2
  ext v
  change t * fderiv ℝ (fun e => p a (y,e)) η v = ((2*t) • (a y *ᵥ η)) ⬝ᵥ v
  dsimp only [p]
  rw [fderiv_bil (differentiableAt_const (a y)) i i,
    bil_comm hs η, smul_dotProduct, dotProduct_comm (a y *ᵥ η)]
  simp [bil]; rarith

end

def lag (k t : ℝ) (w : X) := k⁻¹ + t + ‖w‖

structure Reception [Zoom] (g : Hy Coeff) (k t d : Hy ℝ) (x w y : Hy X) : Prop where
  bg : GoodTor g
  hi : High k
  short : Short t
  scale : Ev (d = lag k t (x-w))
  base : ‖y‖ ≲[subp] 1
  offset : ‖W.offset k x y‖ ≲[subp] 1
  near : ‖y-w‖ ≺[subp] 1

variable [Zoom] {g : Hy Coeff} {k t d : Hy ℝ} {x w y : Hy X}

namespace Reception
open scoped Ultra.JGrow

variable (h : Reception g k t d x w y)

include h

lemma scales : Ev (d = k⁻¹ + t + ‖x-w‖ ∧ 0 < d ∧ 1 ≤ k*d) := by
  filter_upwards [h.scale, h.hi.pos, h.short.nn] with i e p n
  refine ⟨e, by rw [e]; unfold lag; positivity, ?_⟩
  rw [← div_le_iff₀' p, e, lag, one_div]
  rarith [n,norm_nonneg (x-w)]

variable [Early] {η θ : Hy X}

lemma error_o (e : ‖η‖ ≲[subp] 1) :
    O (t * (t+‖y-w‖)) (error g⁻¹ t w y) η := by
  have i := AllJetAt.id e
  have j := (AllJetAt.const h.base).prodMk i
  have f := j.comp_left (F_diff h.bg.inv h.short.tiny j.val)
  have r := j.comp_left (F_taylor h.bg.inv h.short.tiny j.val)
  exact ((dot_o r.fst i).mono (by ugrow [h.short.nn])).add
    ((dot_o ((f.fst.mono (show t ≲[subp] t + ‖y-w‖ by ugrow [h.short.nn])).add
      (.const (by ugrow [h.short.nn]))) f.snd).mono (by ugrow []))

lemma gradient (e : ‖η‖ ≲[subp] 1) :
    Ev (fderiv ℝ (action g⁻¹ t x w y) η =
    dotL (x-w + (2*t) • (g⁻¹ y *ᵥ η)) + fderiv ℝ (error g⁻¹ t w y) η) := by
  filter_upwards [h.bg.inv.symm, (h.error_o e 1).cd] with i s r
  exact action_diff (s _) (r.differentiableAt (by simp)) _

omit h [Early] in
lemma mv (a : Hy M) (v : Hy X) : ‖a *ᵥ v‖ ≲[subp] ‖a‖ * ‖v‖ :=
  let c : O ‖a‖ (fun (_ : X) => a) v := .const (.refl _)
  (mv_o c (AllJetAt.const (.refl ‖v‖))).val

omit h [Early] in
lemma lower (v : Hy X) : ‖v‖ ≲[subp] ‖dotL v‖ := by
  ugrow [show Ev (‖v‖ ≤ ‖dotL v‖) from .of_forall (dot_lower _)]

lemma nonstat (e : ‖η‖ ≲[subp] 1) :
    ‖x-w‖ ≲[subp] t + ‖fderiv ℝ (action g⁻¹ t x w y) η‖ := by
  vgrow! [h.gradient e, lower (x-w + (2*t) • (g⁻¹ y *ᵥ η)),
    mv (g⁻¹ y) η, (h.bg.inv.jet y).val, e, (h.error_o e).fderiv.val,
    h.near, h.short.tiny, h.short.nn]

omit [Early] in
lemma refl (v : Hy X) : ‖v‖ ≲[subp] ‖g⁻¹ y *ᵥ v‖ := by
  have q : Ev (g y *ᵥ (g⁻¹ y *ᵥ v) = v) :=
    h.bg.sliced.mono fun s => mulVec_inv_mulVec₀ (s y).det_ne _
  vgrow [q, mv (g y) (g⁻¹ y *ᵥ v), (h.bg.jet y).val]

lemma curvy (e : ‖η‖ ≲[subp] 1) (f : ‖θ‖ ≲[subp] 1) :
    t * ‖η-θ‖ ≲[subp] ‖fderiv ℝ (action g⁻¹ t x w y) η‖ +
      ‖fderiv ℝ (action g⁻¹ t x w y) θ‖ := by
  let r : Hy _ := fderiv ℝ (error g⁻¹ t w y)
  let a : Hy _ := fderiv ℝ (action g⁻¹ t x w y)
  have q : Ev (dotL ((2*t) • (g⁻¹ y *ᵥ (η-θ))) = (a η - a θ) - (r η - r θ)) := by
    filter_upwards [h.gradient e, h.gradient f] with i l n
    simp only [a,r,l,n,Matrix.mulVec_sub,smul_sub,map_sub,map_add]
    abel
  have lips := seg_lip fun _ hu => (h.error_o (seg_bd e f hu)).fderiv
  vgrow [q,lips,h.refl (η-θ), lower ((2*t) • (g⁻¹ y *ᵥ (η-θ))), h.short.tiny,h.near]

lemma raw (e : ‖η‖ ≲[subp] 1) : O d (action g⁻¹ t x w y) η := by
  have i := AllJetAt.id e
  have j := (AllJetAt.const h.base).prodMk i
  have l := dot_o (AllJetAt.const (show ‖x-w‖ ≲[subp] d by
    ugrow [h.scales,h.short.nn,h.hi.pos])) i
  have q := j.comp_left (p_o h.bg.inv j.val)
  unfold action
  jgrow [l,q,h.error_o e,h.near,h.short.nn,h.short.tiny,h.scales,h.hi.pos]

lemma sep (e : ‖η‖ ≲[subp] 1) (f : ‖θ‖ ≲[subp] 1) :
    ‖η-θ‖ ≲[subp] (√(k*d))⁻¹ +
      ‖fderiv ℝ (fun u => d⁻¹ * action g⁻¹ t x w y u) η‖ +
      ‖fderiv ℝ (fun u => d⁻¹ * action g⁻¹ t x w y u) θ‖ := by
  have diff {z : Hy X} (hz : ‖z‖ ≲[subp] 1) :
      Ev (fderiv ℝ (fun u => d⁻¹ * action g⁻¹ t x w y u) z =
        d⁻¹ • fderiv ℝ (action g⁻¹ t x w y) z) :=
    (h.raw hz 1).cd.mono fun c =>
      ((c.differentiableAt (by simp)).hasFDerivAt.const_mul _).fderiv
  vgrow [e,f,diff e,diff f,h.curvy e f,h.nonstat e,h.scales,h.hi.pos,h.short.nn]

lemma shifted {u : Hy (X → X)} {r : ℝ} (L : Window r)
    (q : O 1 u η)
    (s : O (√(k*d))⁻¹ (fun z => u z - u η) η) :
    O (k^3) (fun z => L.amp k w (F g⁻¹ t (y,u z))) η := by
  have i := (AllJetAt.const h.base).prodMk q
  have f := i.comp_left (F_o h.bg.inv h.short.tiny i.val)
  unfold Window.amp
  refine AllJetAt.comp_centered (L.jets k _) ?_
  simp only [launch, Prod.mk_sub_mk]
  refine AllJetAt.prodMk ?_ (f.snd.sub (.const f.snd.val))
  have l := AllJetAt.comp_sub (A := (√(k*d))⁻¹) (by
      simp only [Prod.mk_sub_mk,sub_self]; exact AllJetAt.zero.prodMk s)
    i (.const i.val) (fun _ p => F_diff h.bg.inv h.short.tiny (seg_bd i.val i.val p))
  have n : ‖√k‖ ≲[subp] √k := by ugrow []
  refine ((((AllJetAt.const n).smul l.fst).neg).mono
    (by ugrow [h.short.tiny,h.short.nn,h.scales,h.hi.pos])).congr ?_
  exact .of_forall (.of_forall fun _ => by
    simp only [W.offset,Prod.fst_sub,← smul_sub,← smul_neg]
    congr 1
    abel)

lemma station {r : ℝ} (L : Window r) :
    Station (k*d) (√(k*d))⁻¹ (k^6)
      (fun η => d⁻¹ * action g⁻¹ t x w y η)
      (fun η => conj (L.amp k x (y,η)) * L.amp k w (F g⁻¹ t (y,η))) := by
  refine ⟨h.scales.mono fun e => e.2.2,.of_forall rfl,?_, fun _ _ => h.sep,?_⟩
  · intro η e
    jgrow [h.raw e,h.scales]
  intro η z e f
  have u : O 1 (fun v => η + (√(k*d))⁻¹ • v) z := by jgrow [e,f,h.scales]
  have n := ((AllJetAt.const h.offset).prodMk u).comp_left (L.jets k _)
  refine ((conj_o n).mul (h.shifted L u ?_)).mono (by ugrow [])
  simp only [add_sub_add_left_eq_sub, ← smul_sub]
  jgrow [f]

end Reception

def second (a : Coeff) (k t : ℝ) (N : Lens) : Lens :=
  fun x => adv a k (N x) t

omit [Zoom] in
lemma second_cross {r} (L : Window r)
    {a : Coeff} {y : X} (ha : DifferentiableAt ℝ a y) (hs : (a y).IsSymm)
    {d : ℝ} (hd : 0 < d) (k t : ℝ) (x w : X) :
    cross r (L.lens k x) (second a k t (L.lens k) w) y =
    ∫ η, symbol (k*d)
      (fun η => d⁻¹ * action a t x w y η)
      (fun η => conj (L.amp k x (y,η)) * L.amp k w (F a t (y,η))) η := by
  unfold cross
  rw [set_full]
  swap
  · intro η e
    exact ann_here _ (L.loc k x (y,η)
      (by simpa using left_ne_zero_of_mul e)).2
  refine integral_congr_ae (.of_forall fun η => ?_)
  have q : k*d*(d⁻¹ * action a t x w y η) =
      -angle k x (y,η) + (-k * t * p a (y,η)) + angle k w (F a t (y,η)) := by
    rw [mul_assoc, mul_inv_cancel_left₀ hd.ne', action_eq ha hs]
    unfold angle; rarith
  simp only [Window.lens, second, adv, packet, symbol, q, cis_add, map_mul]
  rw [cis_neg]; ac_rfl

variable [Early] {r : ℝ}

lemma reception (L : Window r) (b : GoodTor g) (hi : High k) (s : Short t)
    (hy : Ev (y ∈ room 3))
    (e : Ev (cross r (L.lens k x) (second g⁻¹ k t (L.lens k) w) y ≠ 0)) :
    Reception g k t (lag k t (x-w)) x w y := by
  have c := room_compact 3
  have h := compact_bd c hy
  have l : Ev (∃ η, Active r k x (y,η) ∧ Active r k w (F g⁻¹ t (y,η))) := by
    filter_upwards [e] with i e
    obtain ⟨η,a,d⟩ := cross_ne e
    exact ⟨_, L.loc _ _ _ a,L.loc _ _ _ (right_ne_zero_of_mul d)⟩
  obtain ⟨η,l⟩ := ev_exists.mp l
  refine ⟨b,hi,s,.of_forall rfl,h,compact_bd c (l.mono fun e => e.1.1),?_⟩
  have v : ‖η‖ ≲[subp] 1 := compact_bd (room_compact _) (l.mono fun e => ann_here _ e.1.2)
  have m := (move b.inv s.tiny (show ‖(y,η)‖ ≲[subp] 1 by vgrow [h,v])).shift
  have q := compact_bd c (l.mono fun e => e.2.1)
  unfold offset at q
  have f : ‖(F g⁻¹ t (y,η) - (y,η)).1‖ ≲[subp] t := by vgrow [m]
  simp only [Prod.fst_sub] at f
  have eq : Ev (y-w = -(((F g⁻¹ t (y,η)).1-y)+(w-(F g⁻¹ t (y,η)).1))) :=
    .of_forall (by intro; abel)
  vgrow [eq,q,f,hi.large,hi.pos,s.tiny]

lemma second_clear (L : Window r) (b : GoodTor g) (s : Short t) (k : Hy ℝ) :
    Ev (Clear r (second g⁻¹ k t (L.lens k))) := by
  have c : Ev (ContinuousOn (F g⁻¹ t) (box r)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun p =>
      (F_o b.inv s.tiny (compact_bd (box_compact _) p) 0).cd.mono fun h =>
        h.continuousAt.continuousWithinAt
  filter_upwards [c,b.inv.cd 1] with i c m
  have q : ContinuousOn (fun a => F g⁻¹ t a.2) (tray ×ˢ box r) :=
    c.comp continuousOn_snd fun _ h => h.2
  unfold Clear second adv
  refine ContinuousOn.mul ?_ ?_
  · exact ((cis_cd (n := 1)).continuous.comp (continuous_const.mul
    ((p_cd m).continuous.comp continuous_snd))).continuousOn
  · have q' : ContinuousOn (fun a => (a.1, F g⁻¹ t a.2)) (tray ×ˢ box r) :=
      continuousOn_fst.prodMk q
    have h := (L.lens_cd k).continuous.comp_continuousOn q'
    exact h

lemma disperses (L : Window r) (pos : 1 ≤ r)
    (b : GoodTor g) (hi : High k) (s : Short t) {x w : Hy X}
    (hx : Ev (x ∈ tray)) (hw : Ev (w ∈ tray)) :
    pair (box r) (L.lens k x) (second g⁻¹ k t (L.lens k) w) ≲[subp]
      k^4 / (k * lag k t (x-w))^2 := by
  refine (pair_near hi.pos x (hx.mono fun e => (L.clear k).row e)
    (((second_clear L b s k).and hw).mono (fun e => e.1.row e.2))
    (P := k^6 / (k * lag k t (x-w))^2) ?_).trans (by ugrow [hi.pos])
  intro y hy e
  have h := reception L b hi s hy e
  refine ⟨h.offset,?_⟩
  have n := (h.station L).estimate (r := r+2) (by rarith [pos]) (.of_forall fun {_ η} l =>
    ann_here _ (L.amp_loc k x (y,η) (by simpa using left_ne_zero_of_mul l)).2)
  refine .trans (.of_ev_eq ?_) n
  filter_upwards [b.inv.cd 1,b.inv.symm,h.scales] with i c q s
  rw [second_cross L (c.differentiable (by simp) y) (q y) s.2.1]

end

/-! ## TT* argument -/

section

variable [Zoom]

structure Clock (μ : Hy (Measure X)) : Prop extends Probe μ where
  marginal : Ev ((dish μ).map (fun y => y 0) ≤ volume)

variable {μ : Hy (Measure X)} {k t : Hy ℝ}

lemma Clock.pay (h : Clock μ) (hi : High k) (s : Short t) (x : Hy X) :
    (fun y => k^4 / (k * lag k t (y-x))^2) ≲g[subp,L1 (dish μ)] k^3 / (1+k*t) := by
  let r : Hy ℝ := k/(1+k*t)
  have n : Ev (r ≠ 0) := by
    filter_upwards [hi.pos,s.nn]; intro i p q; unfold r; positivity
  have f := (tail_l volume (d := 2) (by simp) n (x 0)).lmap
    (.of_forall (measurable_pi_apply _).aemeasurable) h.marginal
  simp only [Module.finrank_self, pow_one] at f
  refine (f.lscale (s := k^4 / (1+k*t)^2) ?_).trans (by unfold r; ugrow [hi.pos,s.nn])
  intro y
  have l : Ev (‖y 0 - x 0‖ ≤ ‖y-x‖) := .of_forall (norm_le_pi_norm (y-x) 0)
  unfold lag tail r
  ugrow [l,hi.pos,s.nn]

omit [Zoom] in
lemma transf_second (μ : Measure X) (a : Coeff) (k t : ℝ) (N : Lens) (z : X → ℝ) :
    adv a k (transf μ N z) t = transf μ (second a k t N) z := by
  ext b : 1
  unfold second adv transf
  rw [← integral_const_mul]
  simp only [mul_smul_comm]

variable {C : ℝ} {g : Hy Coeff} {z : Hy (X → ℝ)}

lemma Clock.decay [Early] (f : Frame C) (h : Clock μ)
    (b : GoodTor g) (hi : High k) (c : Ev (Continuous z)) (s : Short t) :
    pair (box f.r) (f.query μ k z) (adv g⁻¹ k (f.query μ k z) t) ≲[subp]
      k^3 / (1+k*t) * mass μ z ^ 2 := by
  simp only [Frame.query, transf_second]
  exact schur h.reg c (h.toProbe.l2 c) (.of_forall (f.send.clear k)) (second_clear f.send b s k)
    (fun w => k^4 / (k * lag k t w)^2) (.of_forall (by simp [lag]))
    (h.pay hi s) (fun _ _ => disperses f.send f.rp b hi s)

omit [Zoom] in
lemma fee_ge {k : ℝ} (p : 1 ≤ k) : 1 ≤ logFee k :=
  le_add_of_nonneg_right (Real.log_nonneg p)

omit [Zoom] in
lemma log_cost {k t : ℝ} (p : 2 ≤ k) (n : 0 ≤ t) (l : t ≤ 1/2) :
    L1 μ(Icc 0 t) (fun u => k / (1+k*u)) (logFee k) := by
  have q : 0 < k := by rarith [p]
  have a {u : ℝ} (m : 0 ≤ u) : 0 < 1+k*u := by positivity
  have c : ContinuousOn (fun u => k/(1+k*u)) (Icc 0 t) :=
    continuousOn_const.div (by fun_prop) fun _ m => (a m.1).ne'
  have d (u) (m : u ∈ uIcc 0 t) : HasDerivAt (fun u => Real.log (1+k*u)) (k/(1+k*u)) u := by
    rw [uIcc_of_le n] at m
    simpa using (((hasDerivAt_id' u).const_mul k).const_add 1).log (a m.1).ne'
  refine ⟨(zero_le_one.trans <| fee_ge (by rarith [p])), _, c.integrableOn_compact isCompact_Icc,
    (ae_restrict_mem measurableSet_Icc).mono (fun u m =>
      le_of_eq <| Real.norm_of_nonneg (div_nonneg q.le (a m.1).le)), ?_⟩
  change _ ≤ 1 + Real.log k
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le n,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable_of_Icc n)]
  simpa using (Real.log_le_log (a n) (show 1+k*t ≤ k by rarith [p, q*l])).trans
    (le_add_of_nonneg_left zero_le_one)

lemma correlate {r : ℝ} {a : Hy Coeff} {V G : Hy (B → ℂ)} {m P Z : Hy ℝ}
    (hi : High k) (v : Source r a k m P V) (g : Test r G)
    (decay : ∀ t : Hy ℝ, Short t →
      pair (box r) G (adv a k G t) ≲[subp] k^3 / (1+k*t) * Z^2) :
    pair (box r) V G ≲[subp] P * √k * logFee k * Z := by
  refine (v.correlate g (Q := k * logFee k * Z) ?_).trans (by ugrow [hi.pos])
  intro t s
  have f : (fun u => k/(1+k*u)) ≲g[subp,L1 μ(Icc 0 t)] logFee k := by
    apply GBound.of_ball
    filter_upwards [hi.ge 2,s.nn,show Ev (t ≤ 1/2) by ugrow [s.tiny]] with i p n l
    exact log_cost p n l
  have n : (fun u => pair (box r) G (adv a k G u)) ≲g[subp,L1 μ(Icc 0 t)]
      (k^2 * Z^2) * logFee k := by
    refine f.lscaleOn _ (.of_forall (ae_restrict_mem measurableSet_Icc)) ?_
    intro u l
    ugrow [decay u (s.cut l)]
  refine .trans (.of_ev_eq ?_) (n.lintegral_real.trans
    (by ugrow [(hi.ge 1).mono fee_ge]))
  filter_upwards [g.run v.mac s,g.cd] with i h c
  exact h.corr (fun _ _ => c.contDiffAt) _

variable {E : Type} [NormedAddCommGroup E] {u : Hy (X → E)} {m P : Hy ℝ}

lemma Clock.endpoint [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Early] [TorAPI]
    (h : Clock μ) (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P) :
    u ≲g[subp,L2 (dish μ)] P * √k * logFee k := by
  have ge := hu.k1.mono fee_ge
  by_cases low : k ≲[subp] 1
  · refine (GBound.lbound h.reg.finite (atom_sup b cp hu)).trans ?_
    simp only [OneTwo.root]
    ugrow [hu.k1,low,ge,h.area]
  have hi : High k := ⟨by ugrow [hu.k1],low⟩
  obtain ⟨f⟩ := frame_ex cp
  refine l_dual fun L => ?_
  have hz := hu.clm L
  have c := (atom_cloud b cp).cd hz
  exact f.recover hi b hz h.toProbe (by ugrow [hu.k1,ge])
    (correlate hi (f.recv.source b.inv hi hz) (h.toProbe.test hi f.send c)
      (fun t => h.decay f b hi (c.mono ContDiff.continuous)))

structure Track (f : X → E) (s : ℝ → X) : Prop where
  meas : Measurable s
  projects : ∀ q, s q 0 = q
  small : MapsTo s (Icc 0 1) (room 2)
  max : ∀ q, ‖sliceMax f q‖ ≤ 2 * ‖f (s q)‖

omit [Zoom] in
lemma tracking {f : X → E} (c : Continuous f) : ∃ s, Track f s := by
  have : Nonempty (Icc (0 : V 3) 1) := ⟨0,le_rfl,fun _ => zero_le_one⟩
  obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : V 3) 1)
  have h (q : ℝ) : ∃ n, ‖sliceMax f q‖ ≤ 2 * ‖f (tx q (x n))‖ := by
    rw [Real.norm_of_nonneg (sliceMax_nonneg c q)]
    rcases le_or_gt (sliceMax f q) 0 with l|l
    · exact ⟨0,l.trans (by positivity)⟩
    obtain ⟨y,hy,e⟩ := sliceMax_attains c q
    have o : IsOpen {z : Icc (0 : V 3) 1 | sliceMax f q < 2 * ‖f (tx q z)‖} :=
      isOpen_lt continuous_const
        (continuous_const.mul (c.comp (continuous_const.tx continuous_subtype_val)).norm)
    obtain ⟨n, hn⟩ := hx.exists_mem_open o ⟨⟨y,hy⟩, show _ < 2 * ‖f (tx q y)‖ by rarith [e,l]⟩
    exact ⟨_,le_of_lt hn⟩
  let y := fun q => x (Nat.find (h q))
  refine ⟨fun q => tx q (y q), ?_, fun _ => tx_zero .., ?_, fun q => Nat.find_spec (h q)⟩
  · exact Measurable.find (f := fun n q => tx q (x n : V 3))
      (fun _ => (continuous_id'.tx continuous_const).measurable)
      (fun n => isClosed_le (continuous_sliceMax c).norm
        (continuous_const.mul (c.comp (continuous_id'.tx continuous_const)).norm) |>.measurableSet) h
  · intro q hq
    have b {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) : ‖r‖ ≤ 2 := by
      rw [Real.norm_of_nonneg p]; rarith [l]
    rw [room, mem_closedBall_zero_iff, norm_tx]
    exact max_le (b hq.1 hq.2) ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
      b ((y q).property.1 i) ((y q).property.2 i))

attribute [local instance] qvol_prob

section

variable {f : X → E} {s : ℝ → X}

omit [Zoom] in
lemma Track.inside (h : Track f s) : ∀ᵐ x ∂qvol.map s, x ∈ room 2 :=
  (ae_map_iff h.meas.aemeasurable (room_compact 2).measurableSet).mpr
    ((ae_restrict_mem measurableSet_Icc).mono (fun _ p => h.small p))

omit [Zoom] in
lemma Track.dish_eq (h : Track f s) : dish (qvol.map s) = qvol.map s :=
  Measure.restrict_eq_self_of_ae_mem
    (h.inside.mono fun _ p => closedBall_subset_closedBall (by norm_num) p)

end

lemma track_clock {s : Hy (ℝ → X)} (h : Ev (Track u s)) : Clock (qvol.map s) where
  reg := .of_forall (by intro; infer_instance)
  area := by
    apply Budget.Bound.of_ev_eq
    filter_upwards [h] with i h
    rw [h.dish_eq]
    simp
  inside := h.mono fun h => by rw [h.dish_eq]; exact h.inside
  marginal := by
    filter_upwards [h] with i h
    rw [h.dish_eq, Measure.map_map (measurable_pi_apply _) h.meas]
    rw [show ((fun x => x 0) ∘ s) = id from funext h.projects, Measure.map_id]
    exact Measure.restrict_le_self

lemma endpoint [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Early] [TorAPI]
    (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P) :
    sliceMax u ≲g[subp,L2 qvol] P * √k * logFee k := by
  obtain ⟨s,h⟩ := ev_exists.mp (hu.band.mono fun e => tracking e.continuous)
  have v := ((track_clock h).endpoint b cp hu).lmap (ν := qvol) (h.mono fun t => t.meas.aemeasurable)
    (h.mono fun t => t.dish_eq.ge)
  refine (v.lscale (s := 1) ?_).trans (by ugrow [])
  intro q
  ugrow [h.mono fun t => t.max q]

end

/-! ## Shell estimates

Back-project through the packet transforms the mesoscopic
shell control obtained from the Hamilton occupation bound.
Refine the estimate to wavelength scale by the energy current.
-/

section

lemma query_support {C} (f : Frame C) {k l : ℝ} (hk : 0 < k) (h : 3 / √k ≤ l)
    (A : Set X) (z : X → ℝ) :
    Function.support (f.query μ(thickening l A) k z) ⊆ window A (2*l) f.r := by
  intro b e
  obtain ⟨x,j,p⟩ := transf_loc (f.send.loc k) e (ae_restrict_of_ae
    (ae_restrict_mem isOpen_thickening.measurableSet))
  obtain ⟨y,m,n⟩ := mem_thickening_iff.mp j
  exact ⟨mem_thickening_iff.mpr ⟨y,m,by rarith [dist_triangle_left b.1 y x, n, p.dist_le hk,h]⟩,p.2⟩

variable [Zoom]

lemma dish_probe {S : Hy (Set X)} (hs : Ev (MeasurableSet S)) (h : Ev (S ⊆ room 2)) :
    Probe μ(S) ∧ Ev (μ(S) ≤ dish μ(S)) := by
  have q : Ev (∀ᵐ x ∂μ(S), x ∈ room 2) :=
    (hs.and h).mono fun t => (ae_restrict_mem t.1).mono fun _ p => t.2 p
  refine ⟨⟨.of_forall (by intro; infer_instance),?_,q.mono (fun p => ae_restrict_of_ae p)⟩,
    q.mono fun p => (Measure.restrict_eq_self_of_ae_mem (p.mono (fun _ v =>
      closedBall_subset_closedBall (by norm_num) v))).ge⟩
  have l : Ev ((dish μ(S)).real univ ≤ volume.real tray) := .of_forall (by
    intro; rw [dish,measureReal_restrict_apply_univ]
    exact ENNReal.toReal_mono tray_c.measure_ne_top (Measure.restrict_le_self _))
  ugrow [l, show Ev (0 ≤ (dish μ(S)).real univ) from .of_forall measureReal_nonneg]

variable [Early] [TorAPI]
  {g : Hy Coeff} {C : ℝ} {d R k l m P : Hy ℝ} {A : Hy (Set X)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Hy (X → E)}

lemma mesoscopic (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P)
    (a : IsShell g d R A) (hi : High k) (p : Ev (0 < l)) (t : l ≺[poly] 1)
    (hole : k⁻¹ ≲[subp] l^5) :
    u ≲g[subp,L2 μ(thickening l A)] P * √((R+l)/k) := by
  obtain ⟨f⟩ := frame_ex cp
  obtain ⟨h,hμ⟩ := dish_probe (S := thickening l A) (.of_forall isOpen_thickening.measurableSet)
    (((thin_mem a.toThin).and (show Ev (l ≤ 1) by ugrow [t])).mono fun e => by
      simpa only [one_add_one_eq_two] using thicken_room e.1 e.2)
  have r := a.sizes.2.1
  have s : l ≺[subp] 1 := fun h => t (h.mono subp_poly)
  have w : Ev (3 / √k ≤ l) := by ugrow [hi.pos,p,s,hole]
  refine l_dual fun L => ?_
  have z := hu.clm L
  refine (f.recover hi b z h (by ugrow [hole,s,p,r,hi.pos]) ?_).lmeasure hμ
  have v := (f.recv.source b.inv hi z).windowed b a (l := 2*l) (by ugrow [p])
    (by ugrow [t]) (zero_lt_one.trans_le f.rp) (by ugrow [hole])
  have c := z.band.mono Band.continuous
  have n := f.send.mass hi.pos h.reg (.of_forall Measure.restrict_le_self) c (h.l2 c)
  refine (pair_inside ?_ v n).trans (by ugrow [hi.pos,p,r])
  exact (hi.pos.and w).mono fun e => query_support f e.1 e.2 _ _

lemma microscopic {t : Hy ℝ} (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P) (hi : High k)
    (T : Tube g d R l t A) (hole : k⁻¹ ≲[subp] l^5) :
    u ≲g[subp,L2 μ(thickening t A)] P * √((R+t)/k) := by
  have r := T.shell.sizes.2.1
  have p := T.thin.mono fun e => e.1
  by_cases n : l ≲[subp] R
  · refine ((mesoscopic T.good cp hu T.shell hi T.pos T.tiny hole).lmeasure ?_).trans
      (by ugrow [r,p,n,hi.pos,T.pos])
    exact T.thin.mono fun e => Measure.restrict_mono (thickening_mono e.2 _) le_rfl
  refine via_current T.good cp hu (hi.ge _) id ?_
  intro v hv
  have meso : grad v ≲g[subp,L2 μ(thickening (4*l) A)] P * √(l/k) := by
    refine lpi fun i =>
      (mesoscopic T.good cp (tor.pdAtom T.good.inv cp hv i) T.shell hi
        (by ugrow [T.pos]) (by ugrow [T.tiny]) (by ugrow [hole])).trans ?_
    ugrow [hi.pos,r,T.pos,n]
  exact GBound.lof_sq ((T.sharpen (cost_of_atom T.good cp hv)
    (meso.lsq.trans (by ugrow [hi.pos,T.pos]))).trans (by ugrow [hi.pos,p,r]))

lemma shell_high (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P)
    (a : IsShell g d R A) (hk : 1 ≺[poly] k) :
    u ≲g[subp,L2 μ(A)] P * √(R * min d k⁻¹) := by
  have hi : High k := ⟨by ugrow [hu.k1],fun h => hk (h.mono subp_poly)⟩
  let l : Hy ℝ := (√√√k)⁻¹
  have s : Ev (2*k⁻¹ ≤ l) := by unfold l; ugrow [hi.pos,hk]
  have T : Tube g d R l (2*k⁻¹) A := ⟨b,a,
    by unfold l; ugrow [hi.pos],
    by unfold l; ugrow [hi.pos,hk],
    (show Ev (0 < 2*k⁻¹) by ugrow [hi.pos]).and s⟩
  exact thin_high b cp hu a.toThin hk fun _ v =>
    microscopic cp v hi T (by unfold l; ugrow [hu.k1])

lemma shell (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P)
    (a : IsShell g d R A) :
    u ≲g[poly,L2 μ(A)] P * √(R * min d k⁻¹) := by
  by_cases low : k ≲[poly] 1
  · exact thin_low b cp hu (a.toThin.budget subp_poly) low
  exact (shell_high b cp hu a low).mono subp_poly

lemma estimates (b : GoodTor g) (cp : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P) :
    WaveEst E g k u P where
  slice := atom_slice b cp hu
  sup := atom_sup b cp hu
  str := endpoint b cp hu
  shell := shell b cp hu
  shell_high := shell_high b cp hu
  slab := slab b cp hu

end

end W
end

theorem makeWaveAPI [TorAPI] : WaveAPI where
  est b _ cp _ _ _ _ := W.estimates b cp
  thin_half cp _ _ _ k z h _ _ _ := W.thin_half cp k z h
  local_l2 cp _ b _ _ _ _ k z h _ := W.local_l2 cp b k z h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.makeWaveAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
