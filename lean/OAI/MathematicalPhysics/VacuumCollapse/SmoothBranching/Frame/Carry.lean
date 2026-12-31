module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Transport of low frame data

Slot trajectories carry ray, column and spin data by exact
bicharacteristic transport (up to rate factors), by the
instantaneous laws in Profile. This proves that aligned ⇒ red.

Conversely from red and prescribed normalizations we write the
desired ray, column and spin trajectory. It is periodic. At each
time, it gives a fiber of slots, fixing exactly modes through
degree two by Low. Local slot trajectories starting in the fiber
stay there by the same transport calculation; globally aligned
frames with these normalizations must lift this low trajectory.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ} {g : Met} {r : Rates} {I : Set ℝ} {s : ℝ → Slot a} {P t₀ : ℝ} {e : Phase}

structure Arc (g : Met) (r : Rates) (I : Set ℝ) (s : ℝ → Slot a) : Prop where
  two : 2 ≤ a
  conv : Convex ℝ I
  good (t : ℝ) (ht : t ∈ I) : Good g t (s t)
  deriv (t : ℝ) (ht : t ∈ I) : HasDerivAt s (field g r t (s t)) t

namespace Arc

variable (h : Arc g r I s)
include h

lemma law (t) (ht : t ∈ I) : SheetLaw (s t) (field g r t (s t)) g r t :=
  (h.good t ht).law (le_trans (by decide) h.two) rfl

variable {c : ℝ} (hc : 0 < c)

local notation "f" => fun t : ℝ => c * Real.exp (t * r.κ)

include hc

lemma carry (ht₀ : t₀ ∈ I) (he : (s t₀).ray = rescale (f t₀) e)
    (t : ℝ) (ht : t ∈ I) :
    Lives g t₀ e t ∧ (s t).ray = rescale (f t) (ray g t₀ e t) := by
  let γ := fun u => rescale (f u)⁻¹ (s u).ray
  have hp (u) : 0 < f u := mul_pos hc (Real.exp_pos _)
  have he' : γ t₀ = e := by
    unfold γ
    rw [he, ← rescale_mul, inv_mul_cancel₀ (hp _).ne', rescale_one]
  suffices hg : (rays g).Sol γ (uIcc t₀ t) by
    obtain ⟨hl, heq⟩ := follows hg he'
    rw [heq]
    unfold γ
    rw [← rescale_mul, mul_inv_cancel₀ (hp _).ne', rescale_one]
    exact ⟨hl, rfl⟩
  intro u hu
  have hI := h.conv.ordConnected.uIcc_subset ht₀ ht hu
  have ho := h.good u hI
  have hi := inv_pos.mpr (hp u)
  have hd := (h.law u hI).ray_deriv h.two ho (h.deriv u hI)
  refine ⟨⟨ho.reg, smul_ne_zero hi.ne' ho.ok.rayNe⟩, HasDerivAt.hasDerivWithinAt ?_⟩
  unfold γ
  rw [field_rescale hi]
  have hiD : HasDerivAt (fun u => (f u)⁻¹) (-(f u)⁻¹ * r.κ) u := by
    have hfd : HasDerivAt (f) (f u * r.κ) u := by
      simpa [mul_assoc] using (((hasDerivAt_id' u).mul_const r.κ).exp.const_mul c)
    have hh := hfd.inv (hp _).ne'
    rw [show -(f u * r.κ) / (f u)^2 = -(f u)⁻¹ * r.κ by field_simp [(hp u).ne']] at hh
    exact hh
  have hh := HasDerivAt.prodMk hd.fst (hiD.smul hd.snd)
  simp only [Prod.fst_add, Prod.snd_add, add_zero, smul_add, neg_mul, neg_smul, smul_smul,
    add_neg_cancel_right] at hh
  exact hh

lemma columns (hl : ∀ t, Lives g 0 e t)
    (he : ∀ t ∈ I, (s t).ray = rescale (f t) (ray g 0 e t))
    (ht₀ : t₀ ∈ I) (i : Fin 2) {v : Phase}
    (h₀ : Real.exp (t₀ * r.b i) • (s t₀).pCol i = phaseD (pRay g) 0 e t₀ v) :
    EqOn (fun t => Real.exp (t * r.b i) • (s t).pCol i)
      (fun t => phaseD (pRay g) 0 e t v) I := by
  let A t := fderiv ℝ (fun x => pField g (t, x)) (pRay g 0 e t)
  refine unique_homogeneous_ode (A := A) h.conv.isPreconnected ?_ ?_ ?_ ht₀ h₀
  · have hd : ContDiff ℝ 0 (pRay g 0 e) := contDiff_zero.mpr <|
      continuous_iff_continuousAt.mpr fun t => (hl t).p_deriv.continuousAt
    intro t _
    exact (ContDiffAt.fderiv («f» := fun t x => pField g (t, x))
      (cd1_pField (hl t).p_finish) hd.contDiffAt le_rfl).continuousAt.continuousWithinAt
  · intro t ht
    have hd := (h.law t ht).toAlignedProfile.pCol_deriv h.two (h.good t ht) (h.deriv t ht) i
    rw [he t ht, normed_rescale (mul_pos hc (Real.exp_pos _))] at hd
    have hh := ((hasDerivAt_id' t).mul_const (r.b i)).exp.smul hd
    rw [smul_sub, smul_smul, one_mul, sub_add_cancel] at hh
    rw [map_smul]
    exact hh.hasDerivWithinAt
  · intro t _
    have hh := (hl t).deriv_phaseD_pRay.clm_apply (hasDerivAt_const t v)
    rw [map_zero, add_zero] at hh
    exact hh.hasDerivWithinAt

lemma spin (hl : ∀ t, Lives g 0 e t) (hp : ∀ t, 0 < (ray g 0 e t).2 0)
    (he : ∀ t ∈ I, (s t).ray = rescale (f t) (ray g 0 e t))
    (ht₀ : t₀ ∈ I) {φ : ℝ}
    (h₀ : (s t₀).spin = φ + turn g e t₀ - t₀ * r.ω) :
    EqOn (fun t => (s t).spin) (fun t => φ + turn g e t - t * r.ω) I := by
  refine unique_linear_ode (A := fun _ => 0) (b := fun t => roll g e t - r.ω)
    h.conv.isPreconnected continuousOn_const ?_ ?_ ht₀ h₀
  · intro t ht
    have hd := lin_hasDerivAt Slot.lin_spin (h.deriv t ht)
    have hpt : (s t).pt t = point g e t := by
      change tx t (s t).ray.1 = _
      rw [he t ht]; rfl
    have hq : slopeOf (s t).ray.2 = (s t).slope := (h.good t ht).ok.slopeOf_normal _
    rw [field_spin, hpt, ← hq, he t ht, rescale_snd, slopeOf_smul _ (mul_pos hc (Real.exp_pos _)).ne'] at hd
    rw [zero_apply, zero_add]
    exact hd.hasDerivWithinAt
  · intro t _
    simpa using! (((turn_hasDeriv hl hp t).const_add φ).sub
      ((hasDerivAt_id' t).mul_const r.ω)).hasDerivWithinAt (s := I)

end Arc

namespace Aligned

variable (h : Aligned P g r s)
include h

lemma arc : Arc g r univ s :=
  ⟨le_trans (by decide) h.valid.large, convex_univ, fun t _ => h.good t, fun t _ => h.hasDerivAt t⟩

lemma zeroP : s P = s 0 := by simpa using h.periodic 0

local notation "c₀" => rad (Prod.snd (Slot.ray (s 0)))

lemma c₀_pos : 0 < c₀ := rad_pos_iff.mpr (h.good 0).ok.rayNe

lemma carry (t : ℝ) : Lives g 0 (seam s) t ∧
    (s t).ray = rescale (c₀ * Real.exp (t * r.κ)) (ray g 0 (seam s) t) :=
  h.arc.carry h.c₀_pos trivial (by simp [seam]) t trivial

lemma pt (t : ℝ) : (s t).pt t = point g (seam s) t := by
  change tx t (s t).ray.1 = _
  rw [(h.carry t).2]; rfl

lemma rayReg : RayReg P g (seam s) (a + 2 : ℕ) :=
  fun t _ => h.pt t ▸ (h.good t).cd

lemma lives (t : ℝ) : Lives g 0 (seam s) t := (h.carry t).1

lemma pRay_eq (t : ℝ) : normed (s t).ray = pRay g 0 (seam s) t := by
  rw [(h.carry t).2]
  exact normed_rescale (mul_pos h.c₀_pos (Real.exp_pos _)) _

lemma outward (t : ℝ) : 0 < (ray g 0 (seam s) t).2 0 := by
  have hp : 0 < (s t).ray.2 0 := (h.good t).ok.normal_pos _
  rw [(h.carry t).2, rescale_snd, Pi.smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (mul_pos h.c₀_pos (Real.exp_pos _)).le

lemma spin (t : ℝ) : (s t).spin = (s 0).spin + turn g (seam s) t - t * r.ω :=
  h.arc.spin h.c₀_pos h.lives h.outward (fun u _ => (h.carry u).2) (mem_univ 0)
    (by simp [turn_zero]) (mem_univ t)

lemma fixed : Fixed P g (seam s) :=
  ⟨h.lives _, by rw [← h.pRay_eq, h.zeroP]; rfl⟩

lemma columns (i : Fin 2) (t : ℝ) :
    Real.exp (t * r.b i) • (s t).pCol i =
      phaseD (pRay g) 0 (seam s) t ((s 0).pCol i) := by
  refine h.arc.columns h.c₀_pos h.lives (fun u _ => (h.carry u).2) (mem_univ 0) i ?_ (mem_univ t)
  simpa [phaseD] using (fderiv_normed_fix h.fixed.unit
    (v := (s 0).pCol i) (fderiv_normed_dot (h.good 0).ok.rayNe _)).symm

lemma slowCol : Slow P g (seam s) r (s 0).pCol := by
  refine ⟨fun i => by rw [← h.columns, h.zeroP], fun t _ => ?_⟩
  have hs : Positive (angular (s t).pCol) :=
    (h.good t).ok.angular_pCol ▸ (h.good t).ok.2
  exact hs.angular _ (fun _ => Real.exp_pos _) fun i => (h.columns i t).symm

lemma red : Red a P g (seam s) r where
  toFixed := h.fixed
  pos := h.pos
  periodic := h.periodic_g
  valid := h.valid
  mult := by
    have he := congrArg (fun y : Phase => rad y.2) (h.carry P).2
    rw [h.zeroP] at he
    dsimp only [rescale_snd] at he
    rw [rad_smul, abs_of_pos (mul_pos h.c₀_pos (Real.exp_pos _)), mul_assoc] at he
    rw [mult, h.fixed.unit, div_eq_iff (rad_pos_iff.mpr (h.lives P).finish.2).ne']
    apply mul_left_cancel₀ h.c₀_pos.ne'
    rwa [mul_one]
  outward t _ := h.outward t
  slow := ⟨_, h.slowCol⟩
  spin := by
    have he := h.spin P
    rw [h.zeroP] at he
    linarith

lemma pCol (i : Fin 2) (t : ℝ) :
    Real.exp (t * r.b i) • (s t).pCol i =
      (s 0).A i i • phaseD (pRay g) 0 (seam s) t (slow P g (seam s) r i) := by
  rw [h.columns, h.red.slow_multiple (h.slowCol.eigen i), map_smul,
    ← (h.good 0).ok.angular_pCol]
  rfl

end Aligned

def Same (n : ℕ) (x y : Slot a) : Prop := ∀ i, i.degree ≤ n → x i = y i

lemma Same.refl (n : ℕ) (x : Slot a) : Same n x x := fun _ _ => rfl

lemma Same.trans {n : ℕ} {x y z : Slot a} (h : Same n x y) (h' : Same n y z) :
    Same n x z := fun _ hi => (h _ hi).trans (h' _ hi)

lemma Same.symm {n : ℕ} {x y : Slot a} (h : Same n x y) : Same n y x :=
  fun _ hi => (h _ hi).symm

lemma Same.mono {n m : ℕ} {x y : Slot a} (h : Same n x y) (hm : m ≤ n) :
    Same m x y := fun _ hi => h _ (hi.trans hm)

structure Target (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (r d : Rates) : Prop where
  red : Red a P g e r
  reg : RayReg P g e (a + 2 : ℕ)
  norms : d.normsOK

namespace Target

variable {d : Rates} (T : Target a P g e r d)

def c (_ : Target a P g e r d) := (d.κ * e.2 0)⁻¹

def R (t : ℝ) := rescale (T.c * Real.exp (t * r.κ)) (ray g 0 e t)

def J (_ : Target a P g e r d) (t : ℝ) (i : Fin 2) :=
  (Real.exp (t * r.b i))⁻¹ •
    phaseD (pRay g) 0 e t (d.b i • slow P g e r i)

def angle (_ : Target a P g e r d) (t : ℝ) := d.ω + turn g e t - t * r.ω

def low (t : ℝ) : Slot a := LowData.slot (T.R t) (T.J t) (T.angle t)

include T

lemma head : 0 < e.2 0 := by simpa using T.red.outward_all 0

lemma c_pos : 0 < T.c := inv_pos.mpr (mul_pos (T.norms 0) T.head)

lemma low_periodic : Function.Periodic T.low P := by
  intro t
  unfold low
  congr 1
  · unfold R
    rw [T.red.echo, add_mul, Real.exp_add, neg_mul, Real.exp_neg, ← rescale_mul,
      ← mul_assoc, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
  · funext i
    simp only [J, map_smul, T.red.echo_eigen (T.red.slow_ok.eigen i), add_mul, Real.exp_add]
    rw [mul_inv, mul_smul, smul_comm (d.b i), inv_smul_smul₀ (Real.exp_ne_zero _)]
  · unfold angle
    rw [T.red.echo_turn]; ring

lemma data (t : ℝ) : LowData (T.R t) (T.J t) := by
  have hl := T.red.lives_all t
  have hv := T.red.slow_taut' T.red.slow_ok
  have he : (T.R t).2 = (T.c * Real.exp (t * r.κ)) •
      rad (ray g 0 e t).2 • (pRay g 0 e t).2 := by
    rw [pRay, normed_snd, rad_smul_dir]; rfl
  constructor
  · exact mul_pos (mul_pos T.c_pos (Real.exp_pos _)) (T.red.outward_all t)
  · apply (T.red.positive_all T.red.slow_ok t).angular
      (fun i => (Real.exp (t * r.b i))⁻¹ * d.b i)
      (fun i => mul_pos (inv_pos.mpr (Real.exp_pos _)) (T.norms i.succ))
    intro i; rw [J, map_smul, smul_smul]
  · intro i
    rw [taut, he, J, map_smul, smul_smul, smul_smul, Prod.smul_fst, smul_dotProduct,
      dotProduct_smul, ← taut, hl.taut_pRay, hv]; simp
  · intro i
    rw [he, J, smul_dotProduct, smul_dotProduct, Prod.smul_snd, dotProduct_smul, hl.p_phaseD_dot]
    simp
  · intro i j
    have hz := hl.dtaut_pRay (hv i) (hv j)
    rw [T.red.slow_isotropic' T.red.slow_ok, mul_zero, dtaut_eq] at hz
    simp [J, dtaut_eq, hz]

variable {t : ℝ} {x : Slot a}

lemma captures :
    Captures (T.R t) (T.J t) (T.angle t) x ↔ Same 2 x (T.low t) :=
  (T.data t).captures (le_trans (by decide) T.red.valid.large)

lemma good (hx : Same 2 x (T.low t)) : Good g t x := by
  have h := T.captures.mpr hx
  have hp : x.pt t = point g e t := congrArg (fun y : Phase => tx t y.1) h.ray
  exact ⟨h.ok, hp ▸ T.red.point_regular t, hp ▸ T.red.reg T.reg t⟩

lemma stays (h : Arc g r I s) (ht₀ : t₀ ∈ I) (h₀ : Same 2 (s t₀) (T.low t₀))
    (ht : t ∈ I) : Same 2 (s t) (T.low t) := by
  have h' := T.captures.mpr h₀
  have hl := T.red.lives_all
  have he : ∀ u ∈ I, (s u).ray = rescale (T.c * Real.exp (u * r.κ)) (ray g 0 e u) := by
    intro u hu
    rw [← (hl t₀).comp (hl u)]
    exact (h.carry T.c_pos ht₀ h'.ray u hu).2
  refine T.captures.mp ⟨(h.good t ht).ok, he t ht, ?_,
    h.spin T.c_pos hl T.red.outward_all he ht₀ h'.spin ht⟩
  funext i
  have hc := h.columns T.c_pos hl he ht₀ i (v := d.b i • slow P g e r i)
    (by rw [h'.col, J, smul_inv_smul₀ (Real.exp_ne_zero _)]) ht
  dsimp only at hc
  rw [J, ← hc, inv_smul_smul₀ (Real.exp_ne_zero _)]

lemma seam (hx : Same 2 x (T.low 0)) : normed x.ray = e ∧ x.norms = d := by
  have h := T.captures.mpr hx
  have he : x.ray = rescale T.c e := by simp [h.ray, R]
  refine ⟨by rw [he, normed_rescale T.c_pos, normed_eq T.red.toFixed.unit], ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hn : x.ray.2 0 = x.c⁻¹ := x.normal_v _
    rw [he, rescale_snd, Pi.smul_apply, smul_eq_mul, c, mul_inv, inv_mul_cancel_right₀ T.head.ne'] at hn
    exact inv_injective hn.symm
  · funext i
    change x.A i i = d.b i
    rw [← h.ok.angular_pCol, h.col]
    change (T.J 0 i).1 i.succ = _
    simp [J, T.red.slow_self T.red.slow_ok, T.red.slow_diag]
  · change x.spin = d.ω
    simp [h.spin, angle, turn_zero]

lemma forced (h : Aligned P g r s) (he : Frame.seam s = e) (hn : (s 0).norms = d) (t : ℝ) :
    Same 2 (s t) (T.low t) := by
  subst e d
  have hr : rad (s 0).ray.2 = T.c := by
    have hp := congrArg (fun y : Phase => y.2 0) (h.carry 0).2
    have hv : (s 0).ray.2 0 = (s 0).norms.κ⁻¹ := (s 0).normal_v _
    simp only [rescale_snd, hv, zero_mul, Real.exp_zero, mul_one, Pi.smul_apply, smul_eq_mul,
      ray_self] at hp
    rw [c, mul_inv, hp, mul_inv_cancel_right₀ T.head.ne']
  refine T.captures.mp ⟨(h.good t).ok, by rw [R, ← hr]; exact (h.carry t).2, ?_, h.spin t⟩
  funext i
  rw [J, map_smul, show (s 0).norms.b i = (s 0).A i i from rfl, ← h.pCol,
    inv_smul_smul₀ (Real.exp_ne_zero _)]

end Target

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
