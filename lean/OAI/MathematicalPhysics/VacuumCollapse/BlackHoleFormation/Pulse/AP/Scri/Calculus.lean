module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivatives on scri -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

variable {p : Sky} {k : ℕ∞ω}

section Generator
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Sky → F}

lemma dvS_congr (h : f =ᶠ[𝓝 p] g) : dvS f p = dvS g p :=
  (h.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).deriv_eq

private lemma dvS_path (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v => f (v,p.2)) (fderiv ℝ f p (1,0)) p.1 := by
  exact hf.hasFDerivAt.comp_hasDerivAt p.1 (f := fun v => (v,p.2))
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))

lemma dvS_eq (hf : DifferentiableAt ℝ f p) : dvS f p = fderiv ℝ f p (1,0) :=
  (dvS_path hf).deriv

lemma hd_dvS (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v => f (v,p.2)) (dvS f p) p.1 := by
  rw [dvS_eq hf]
  exact dvS_path hf

lemma cd_dvS (hf : ContDiffAt ℝ (k+1) f p) : ContDiffAt ℝ k (dvS f) p := by
  have h := ContDiffAt.fderiv (x₀ := p) (f := fun q v => f (v,q.2))
    (hf.comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst le_rfl
  exact h.clm_apply (contDiffAt_const (c := 1))

lemma dvS_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dvS (fun q => f q + g q) p = dvS f p + dvS g p :=
  ((hd_dvS hf).add (hd_dvS hg)).deriv

lemma dvS_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dvS (fun q => f q - g q) p = dvS f p - dvS g p :=
  ((hd_dvS hf).sub (hd_dvS hg)).deriv

lemma dvS_smul (a : ℝ) (f : Sky → F) (p : Sky) : dvS (a • f) p = a • dvS f p :=
  deriv_const_smul_field a (fun v => f (v,p.2))

lemma diff_angle (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun u => f (p.1,u)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

lemma dvS_neg (f : Sky → F) (p : Sky) : dvS (fun q => -f q) p = -dvS f p :=
  deriv.neg (f := fun v => f (v,p.2))

end Generator

lemma dvS_ofReal {f : Sky → ℝ} (hf : DifferentiableAt ℝ f p) :
    dvS (fun q => (f q : ℂ)) p = dvS f p :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hd_dvS hf)).deriv

variable {f g : Beam}

lemma dvS_const_mul (a : ℂ) (f : Beam) (p : Sky) : dvS (fun q => a * f q) p = a * dvS f p :=
  deriv_const_mul_field (v := fun v => f (v,p.2)) a

lemma dvS_conj (f : Beam) (p : Sky) : dvS (fun q => conj (f q)) p = conj (dvS f p) :=
  spin_fderiv_conj (fun v => f (v,p.2)) p.1 1

lemma dvS_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dvS (fun q => f q * g q) p = dvS f p * g p + f p * dvS g p :=
  ((hd_dvS hf).mul (hd_dvS hg)).deriv

/-! ### Angular derivatives -/

lemma dz_congr_angle (h : (fun u => f (p.1,u)) =ᶠ[𝓝 p.2] fun u => g (p.1,u)) :
    dz f p = dz g p :=
  eth_congr h

lemma dz_congr (h : f =ᶠ[𝓝 p] g) : dz f p = dz g p :=
  dz_congr_angle (h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma cd_dz (hf : ContDiffAt ℝ (k+1) f p) : ContDiffAt ℝ k (dz f) p := by
  have h := hf.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact contDiffAt_fun_eth (x := p) (g := fun (q : Sky) u => f (q.1,u)) (v := Prod.snd)
    (m' := k+1) h contDiffAt_snd le_rfl

lemma dvS_dz (hf : ContDiffAt ℝ 2 f p) :
    dvS (dz f) p = dz (dvS f) p :=
  fderiv_eth_param (x := p.1) (u := p.2) (g := fun v u => f (v,u)) hf 1

lemma dz_neg (f : Beam) (p : Sky) : dz (fun q => -f q) p = -dz f p :=
  eth_neg (fun u => f (p.1,u)) p.2

lemma dz_conj (f : Beam) (p : Sky) : dz (fun q => conj (f q)) p = conj (dzBar f p) :=
  eth_conj (fun u => f (p.1,u)) p.2

lemma dz_const_mul (a : ℂ) (f : Beam) (p : Sky) :
    dz (fun q => a * f q) p = a * dz f p :=
  eth_const_mul a (fun u => f (p.1,u)) p.2

lemma dz_smul (a : ℝ) (f : Beam) (p : Sky) : dz (a • f) p = a • dz f p :=
  dz_const_mul a f p

lemma dz_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dz (fun q => f q + g q) p = dz f p + dz g p :=
  eth_add (diff_angle hf) (diff_angle hg)

lemma dz_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dz (fun q => f q - g q) p = dz f p - dz g p :=
  eth_sub (diff_angle hf) (diff_angle hg)

lemma dz_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dz (fun q => f q * g q) p = dz f p * g p + f p * dz g p :=
  eth_mul (diff_angle hf) (diff_angle hg)

lemma dz_time (f : ℝ → ℂ) (p : Sky) : dz (fun q => f q.1) p = 0 :=
  eth_const (f p.1) p.2

lemma dzBar_congr_angle (h : (fun u => f (p.1,u)) =ᶠ[𝓝 p.2] fun u => g (p.1,u)) :
    dzBar f p = dzBar g p :=
  ethBar_congr h

lemma dzBar_congr (h : f =ᶠ[𝓝 p] g) : dzBar f p = dzBar g p :=
  dzBar_congr_angle (h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma cd_dzBar (hf : ContDiffAt ℝ (k+1) f p) : ContDiffAt ℝ k (dzBar f) p := by
  have h := hf.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact contDiffAt_fun_ethBar (x := p) (g := fun (q : Sky) u => f (q.1,u)) (v := Prod.snd)
    (m' := k+1) h contDiffAt_snd le_rfl

lemma dvS_dzBar (hf : ContDiffAt ℝ 2 f p) :
    dvS (dzBar f) p = dzBar (dvS f) p :=
  fderiv_ethBar_param (x := p.1) (u := p.2) (g := fun v u => f (v,u)) hf 1

lemma dzBar_neg (f : Beam) (p : Sky) : dzBar (fun q => -f q) p = -dzBar f p :=
  ethBar_neg (fun u => f (p.1,u)) p.2

lemma dzBar_conj (f : Beam) (p : Sky) : dzBar (fun q => conj (f q)) p = conj (dz f p) :=
  ethBar_conj (fun u => f (p.1,u)) p.2

lemma dzBar_const_mul (a : ℂ) (f : Beam) (p : Sky) :
    dzBar (fun q => a * f q) p = a * dzBar f p :=
  ethBar_const_mul a (fun u => f (p.1,u)) p.2

lemma dzBar_smul (a : ℝ) (f : Beam) (p : Sky) : dzBar (a • f) p = a • dzBar f p :=
  dzBar_const_mul a f p

lemma dzBar_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dzBar (fun q => f q + g q) p = dzBar f p + dzBar g p :=
  ethBar_add (diff_angle hf) (diff_angle hg)

lemma dzBar_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dzBar (fun q => f q - g q) p = dzBar f p - dzBar g p :=
  ethBar_sub (diff_angle hf) (diff_angle hg)

lemma dzBar_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dzBar (fun q => f q * g q) p = dzBar f p * g p + f p * dzBar g p :=
  ethBar_mul (diff_angle hf) (diff_angle hg)

lemma dzBar_time (f : ℝ → ℂ) (p : Sky) : dzBar (fun q => f q.1) p = 0 :=
  ethBar_const (f p.1) p.2

/-! ### Affine time derivative -/

variable {L L' : Tilt}

lemma tilt_congr (h : L p.1 = L' p.1) : tilt L p = tilt L' p := by
  rw [tilt, tilt, h]

lemma dot_congr (hL : L p.1 = L' p.1) (hf : f =ᶠ[𝓝 p] g) : dot L f p = dot L' g p := by
  rw [dot, dot, tilt_congr hL, dvS_congr hf]

lemma tilt_mul_dot (f : Beam) (h : tilt L p ≠ 0) : tilt L p * dot L f p = dvS f p :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)

lemma dot_add (L : Tilt) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dot L (fun q => f q + g q) p = dot L f p + dot L g p := by
  rw [dot, dvS_add hf hg, add_div]
  rfl

lemma dot_smul (L : Tilt) (a : ℝ) (f : Beam) (p : Sky) :
    dot L (a • f) p = a • dot L f p := by
  rw [dot, dot, dvS_smul, Complex.real_smul, Complex.real_smul, mul_div_assoc]

lemma dot_neg (L : Tilt) (f : Beam) (p : Sky) :
    dot L (fun q => -f q) p = -dot L f p := by
  rw [dot, dot, dvS_neg, neg_div]

lemma dz_tilt (L : Tilt) (hp : p.2 ≠ 0) :
    dz (fun q => tilt L q) p = conj (dyad p.2 (L p.1).2) := by
  rw [← eth_dot_n hp]
  simp only [dz, tilt, aim, Complex.ofReal_add, eth, fderiv_const_add]

lemma dzBar_tilt (L : Tilt) (hp : p.2 ≠ 0) :
    dzBar (fun q => tilt L q) p = dyad p.2 (L p.1).2 := by
  rw [← ethBar_dot_n hp]
  simp only [dzBar, tilt, aim, Complex.ofReal_add, ethBar, fderiv_const_add]

section Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma cd_ofReal {g : E → ℝ} (h : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => (g y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.comp_contDiffAt x h

lemma cd_conj {f : E → ℂ} (h : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => conj (f y)) x :=
  Complex.conjCLE.contDiff.comp_contDiffAt x h

lemma cd_div_real {f : E → ℂ} {g : E → ℝ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hne : g x ≠ 0) :
    ContDiffAt ℝ k (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul ((cd_ofReal hg).fun_inv (Complex.ofReal_ne_zero.mpr hne))
end Scalar

lemma cd_dot (hf : ContDiffAt ℝ (k+1) f p) (ht : ContDiffAt ℝ k (tilt L) p)
    (hne : tilt L p ≠ 0) : ContDiffAt ℝ k (dot L f) p :=
  cd_div_real (cd_dvS hf) ht hne

lemma cd_tiltray (hL : ContDiffAt ℝ k L p.1) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (fun q : Sky => dyad q.2 (L q.1).2) p := by
  have ha := contDiffAt_dyad (m := k) hp (L p.1).2
  exact ContDiffAt.comp (g := Function.uncurry dyad) (f := fun q : Sky => (q.2,(L q.1).2)) p ha
    (contDiffAt_snd.prodMk ((hL.comp p contDiffAt_fst).snd))

lemma cd_kick (e : ℝ) (hL : ContDiffAt ℝ k L p.1) (hp : p.2 ≠ 0) (hne : tilt L p ≠ 0) :
    ContDiffAt ℝ k (kick e L) p :=
  cd_div_real (contDiffAt_const.mul (cd_tiltray hL hp)) (contDiffAt_tilt hL hp) hne

lemma Live.cd_dot {I : Set ℝ} (h : Live L f I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (dot L f) p :=
  Scri.cd_dot (h.cd_S hv hu) (h.cd_tilt hv hu) (h.ne hv hu)

/-! ### Equivariance -/

variable {j m : ℤ}

lemma weight_const (a : ℂ) : Weight 0 (fun _ => a) := fun _ => spin_const a
lemma weight_tilt (L : Tilt) : Weight 0 (fun p => tilt L p) := fun v =>
  (spinZero_tilt L v).ofReal

lemma Weight.add (hf : Weight j f) (hg : Weight j g) : Weight j (fun p => f p + g p) :=
  fun v => (hf v).add (hg v)
lemma Weight.sub (hf : Weight j f) (hg : Weight j g) : Weight j (fun p => f p - g p) :=
  fun v => (hf v).sub (hg v)
lemma Weight.neg (hf : Weight j f) : Weight j (fun p => -f p) :=
  fun v => (hf v).neg
lemma Weight.mul (hf : Weight j f) (hg : Weight m g) : Weight (j+m) (fun p => f p * g p) :=
  fun v => (hf v).mul (hg v)
lemma Weight.const_mul (hf : Weight j f) (a : ℂ) : Weight j (fun p => a * f p) :=
  fun v => (hf v).const_mul a
lemma Weight.smul (hf : Weight j f) (a : ℝ) : Weight j (a • f) :=
  hf.const_mul a
lemma Weight.div (hf : Weight j f) (hg : Weight m g) : Weight (j-m) (fun p => f p / g p) :=
  fun v => (hf v).div (hg v)
lemma Weight.conj (hf : Weight j f) : Weight (-j) (fun p => conj (f p)) :=
  fun v => (hf v).conj

lemma Weight.dz (hf : Weight j f) : Weight (j-1) (dz f) := fun v => (hf v).eth
lemma Weight.dzBar (hf : Weight j f) : Weight (j+1) (dzBar f) := fun v => (hf v).ethBar

lemma Weight.eq (hf : Weight j f) (v : ℝ) {c : ℂ} {u : Q} (hc : c ≠ 0) (hu : u ≠ 0) :
    f (v,c • u) = rot c ^ j * f (v,u) :=
  hf v _ _ hc hu

lemma Weight.dvS (hf : Weight j f) : Weight j (dvS f) := by
  intro v c u hc hu
  have he : (fun v => f (v,c • u)) = fun v => rot c ^ j * f (v,u) := funext fun v => hf v c u hc hu
  dsimp only [Scri.dvS]
  rw [he, deriv_const_mul_field]

lemma Weight.dot (hf : Weight j f) (L : Tilt) : Weight j (dot L f) := by
  have h := hf.dvS.div (weight_tilt L)
  rw [sub_zero] at h
  exact h

lemma Weight.tail (hf : Weight j f) : Weight j (tail f) := by
  intro v c u hc hu
  dsimp only [Scri.tail]
  split
  · rw [hf.dvS.eq _ hc hu, mul_div_assoc]
  · rw [mul_zero]

lemma weight_tiltray (L : Tilt) : Weight 1 (fun p => dyad p.2 (L p.1).2) :=
  fun v => spin_dyad (L v).2

lemma weight_kick (e : ℝ) (L : Tilt) : Weight 1 (kick e L) :=
  ((weight_tiltray L).const_mul e).div (weight_tilt L)

variable {I : Set ℝ}

lemma Live.smul (hf : Live L f I) (a : ℝ) : Live L (a • f) I :=
  ⟨hf.cdL, hf.pos, fun hv u hu => contDiffAt_const.smul (hf.cdS hv u hu), hf.spin.smul a⟩

lemma Live.neg (hf : Live L f I) : Live L (-f) I :=
  ⟨hf.cdL, hf.pos, fun hv u hu => (hf.cdS hv u hu).neg, hf.spin.neg⟩

lemma Live.add (hf : Live L f I) (hg : Live L g I) : Live L (f + g) I :=
  ⟨hf.cdL, hf.pos, fun hv u hu => (hf.cdS hv u hu).add (hg.cdS hv u hu), hf.spin.add hg.spin⟩

lemma Live.sub (hf : Live L f I) (hg : Live L g I) : Live L (f - g) I :=
  ⟨hf.cdL, hf.pos, fun hv u hu => (hf.cdS hv u hu).sub (hg.cdS hv u hu), hf.spin.sub hg.spin⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
