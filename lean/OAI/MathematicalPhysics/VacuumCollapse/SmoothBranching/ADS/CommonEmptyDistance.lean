module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm

/-!
# Quantitative geometry of the cylinder

* Uniform comparison to jets of a function extended to ambient
  space by retraction.
* Connecting geodesics with elementary bounds.
* Lipschitz estimates from frame derivatives. Throughout, `dist`
  refers to the inherited (sup-norm) metric on spheres and cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

open scoped RealArith

universe u

/-! ### Ambient description of jet norms -/

namespace IsDFrame

variable {m n p q : ℕ} {M : Mfd m} {N : Mfd n}
  {fr : M → Mat m p} {co : M → Mat p m}
  {fr' : N → Mat n q} {co' : N → Mat q n}
  {k : ℕ} {s : Set M}

/-- Uniform also in the target type. -/
lemma exists_frNorm_comp_all (H : IsDFrame M fr co) (H' : IsDFrame N fr' co')
    {P : M → N} (hs : IsCompact s) (hP : ∀ x ∈ s, CdAt M N k P x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s,
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : N → E),
        CmAt N k f (P x) →
        frNorm M fr k (f ∘ P) x ≤ C * frNorm N fr' k f (P x) := by
  have hc : ContinuousOn (frCost M N fr co' k P) s :=
    fun x hx => (H.continuousAt_frCost H' (hP x hx)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx _ _ _ _ hf =>
    (H.frNorm_comp H' (hP x hx) hf).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨x, hx, rfl⟩).trans (le_max_right ..)) frNorm_nonneg)⟩

lemma exists_compare_retract (H : IsDFrame M fr co)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (e : A ≃L[ℝ] V n) {i : M → A} {r : A → M} (h : Function.LeftInverse r i)
    (hs : IsCompact s) (hi : ∀ x ∈ s, CmAt M k i x)
    (hr : ∀ x ∈ s, CdAt (flat n) M k (r ∘ e.symm) (e (i x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : M → E), CmAt M k f x →
        frNorm M fr k f x ≤ C * jnorm k (f ∘ r) (i x) ∧
        jnorm k (f ∘ r) (i x) ≤ C * frNorm M fr k f x := by
  let b : M → V n := e ∘ i
  let c : V n → M := r ∘ e.symm
  have cb (x) : c (b x) = x := by simpa only [c,b,Function.comp_apply,e.symm_apply_apply] using h x
  have hb (x) (hx : x ∈ s) : CdAt M (flat n) k b x :=
    ((hi x hx).postcomp e.contDiff.contDiffAt).cdAt _
  have him := hs.image_of_continuousOn (f := b) (fun x hx => (hb x hx).continuousAt.continuousWithinAt)
  obtain ⟨B,hB,h₁⟩ := exists_frNorm_comp_all.{u} H (isDFrame_flat _) hs hb
  obtain ⟨D,hD,h₂⟩ := exists_frNorm_comp_all.{u} (isDFrame_flat _) H him (P := c) (k := k)
    (by rintro _ ⟨x,hx,rfl⟩; exact hr x hx)
  let l := max 1 ‖e.toContinuousLinearMap‖ ^ k
  let a := max 1 ‖e.symm.toContinuousLinearMap‖ ^ k
  let N := max 1 (n : ℝ) ^ k
  have ha : 0 < a := by unfold a; positivity
  have hl : 0 < l := by unfold l; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨max (B*a) (l*N*D), by positivity, fun x hx E _ _ f hf => ?_⟩
  have hs' : b x ∈ b '' s := ⟨_,hx,rfl⟩
  have hf' : CmAt M k f (c (b x)) := by rwa [cb]
  let g := f ∘ c
  have hg : CmAt (flat n) k g (b x) := hf'.comp _ (hr x hx)
  have hg' := cmAt_flat_iff.mp hg
  have he : g ∘ e = f ∘ r := by ext; simp [g,c]
  have hmain : ContDiffAt ℝ k (f ∘ r) (i x) := he ▸ hg'.comp (f := e) (i x) e.contDiff.contDiffAt
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (jnorm_nonneg ..))
    have hbnd := h₁ x hx g hg
    rw [show g ∘ b = f by funext y; exact congrArg f (cb y)] at hbnd
    rw [mul_assoc]
    refine hbnd.trans (mul_le_mul_of_nonneg_left ((frNorm_flat_le_jnorm hg').trans ?_) hB.le)
    have hx' : e.symm.toContinuousLinearMap (b x) = i x := e.symm_apply_apply _
    rw [← hx'] at hmain ⊢
    have hcomp := jnorm_comp_clm (y := b x) e.symm.toContinuousLinearMap hmain
    exact hcomp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) frNorm_nonneg)
    have hbnd := h₂ _ hs' f hf'
    rw [cb] at hbnd
    rw [← he, mul_assoc, mul_assoc]
    exact (jnorm_comp_clm (f := g) (y := i x) e.toContinuousLinearMap hg').trans (mul_le_mul_of_nonneg_left
      ((jnorm_le_frNorm_flat hg').trans (mul_le_mul_of_nonneg_left hbnd hN.le)) hl.le)

end IsDFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma S3.exists_compare_ambient (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : S3 → E) (x : S3), CmAt S3 k f x →
        qNorm k f x ≤ C * jnorm k (f ∘ sph.toSph) x.1 ∧
        jnorm k (f ∘ sph.toSph) x.1 ≤ C * qNorm k f x := by
  obtain ⟨C,hC,h⟩ := S3.isDFrame.exists_compare_retract (k := k)
    (.refl ℝ (V 4)) sph.toSph_incl isCompact_univ (fun _ _ => sph.cm_incl.cmAt)
    (fun x _ => sph.cdAt_toSph (sph.incl_ne_zero x))
  exact ⟨C,hC,fun f x => h x trivial f⟩

namespace ESU

def retract (x : ℝ × V 4) : ESU := (x.1, sph.toSph x.2)

lemma retract_incl (x : ESU) : retract (incl x) = x :=
  Prod.ext rfl (sph.toSph_incl x.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma comp_retract_incl (f : ESU → E) : (f ∘ retract) ∘ incl = f :=
  funext fun x => congrArg f (retract_incl x)

variable {f : ESU → E} {k : ℕ∞ω} {p : ESU}

lemma cdAt_retract {x : ℝ × V 4} (hx : x.2 ≠ 0) :
    CdAt (line ×ᵐ flat 4) ESU k retract x :=
  (cd_fst (k := k) (N := flat 4) (reg_linear line) x).prodMk
    (CdAt.comp (M := line ×ᵐ flat 4) (N := flat 4) (P := S3) (f := Prod.snd)
      (g := sph.toSph) x (sph.cdAt_toSph (n := 3) hx)
      (cd_snd (M := line) (reg_linear (flat 4)) x))

lemma cmAt_iff_retract : CmAt ESU k f p ↔ ContDiffAt ℝ k (f ∘ retract) (incl p) := by
  constructor
  · intro h
    have h' : CmAt ESU k f (retract (incl p)) := by rwa [retract_incl]
    exact (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp
      (h'.comp (incl p) (cdAt_retract (sph.incl_ne_zero p.2)))
  · intro h
    exact comp_retract_incl f ▸ (cm_incl.cmAt.postcomp h)

/-- Derivative along a curve given its frame velocity. -/
lemma hasDerivAt_frameVelocity {c : ℝ → ESU} {v : V 4} {t : ℝ}
    (hf : CmAt ESU 1 f (c t))
    (hc : HasDerivAt (incl ∘ c) (v 0, S3.basisAt (c t).2 (space v)) t) :
    HasDerivAt (f ∘ c) (∑ i, v i • Ederiv i f (c t)) t := by
  rw [← mderiv_incl_fr] at hc
  have hd := (cmAt_iff_retract.mp hf).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := incl ∘ c) t hc
  rw [← Function.comp_assoc, ← mderiv_postcomp cm_incl.cmAt hd, comp_retract_incl,
    mderiv_mulVec_fr] at h
  exact h

lemma exists_compare_ambient (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ESU → E) (p : ESU), CmAt ESU k f p →
        eNorm k f p ≤ C * jnorm k (f ∘ retract) (incl p) ∧
        jnorm k (f ∘ retract) (incl p) ≤ C * eNorm k f p := by
  let s : Set ESU := {0} ×ˢ univ
  have hs : IsCompact s := isCompact_singleton.prod isCompact_univ
  let e : (ℝ × V 4) ≃L[ℝ] V 5 := linChart (line ×ᵐ flat 4)
  have hr (x : ESU) : CdAt (flat 5) ESU k (retract ∘ e.symm) (e (incl x)) :=
    CdAt.comp (M := flat 5) (N := line ×ᵐ flat 4) (P := ESU) (f := e.symm)
      (g := retract) (e (incl x))
      (cdAt_retract (by rw [e.symm_apply_apply]; exact sph.incl_ne_zero x.2))
      ((cdAt_iff_contDiffAt (flat 5) (line ×ᵐ flat 4)).mpr e.symm.contDiff.contDiffAt)
  obtain ⟨C,hC,h⟩ := isDFrame.exists_compare_retract e retract_incl hs
    (fun _ _ => cm_incl.cmAt) (fun x _ => hr x)
  refine ⟨C,hC,?_⟩
  rintro E _ _ f ⟨t,q⟩
  rw [show ((t,q) : ESU) = shift t (0,q) by simp [shift]]
  intro hf
  have ha : incl (shift t (0,q)) = incl (0,q) + (t,0) := Prod.ext rfl (add_zero _).symm
  have ht := h (0,q) ⟨rfl,trivial⟩ (f ∘ shift t) (hf.comp (0,q) (cd_shift t _))
  have hg : (f ∘ shift t) ∘ retract = fun x => (f ∘ retract) (x + (t,0)) := by
    simp only [Function.comp_def, retract, Prod.fst_add, Prod.snd_add, add_zero]
    rfl
  rw [hg] at ht
  rw [ha, ← eNorm_shift, ← jnorm_comp_add_right]
  exact ht

end ESU

/-! ### Paths in a cap -/

namespace S3

open scoped Real

/-- Great circle with constant frame velocity `v`. -/
def stepQ (p : S3) (v : V 3) (t : ℝ) : S3 := exp (t • v) * p

lemma stepQ_zero (p : S3) (v : V 3) : stepQ p v 0 = p := by
  rw [stepQ, zero_smul, exp_zero, one_mul]

lemma stepQ_add (p : S3) (v : V 3) (t s : ℝ) :
    stepQ p v (t+s) = stepQ (stepQ p v s) v t := by
  rw [stepQ, exp_add_smul, mul_assoc]; rfl

lemma dist_stepQ_base (p : S3) (v : V 3) (t : ℝ) :
    dist (stepQ p v t) p ≤ |t| * rad v := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (norm_le_rad _).trans ?_
  have e := chord_right (exp (t • v)) 1 p
  rw [one_mul, val_one] at e
  rw [stepQ, e, ← rad_smul]
  exact chord_exp_le _

lemma dist_stepQ_stepQ (p : S3) (v : V 3) (t s : ℝ) :
    dist (stepQ p v t) (stepQ p v s) ≤ |t-s| * rad v := by
  conv_lhs => lhs; rw [← sub_add_cancel t s, stepQ_add]
  exact dist_stepQ_base ..

lemma hasDerivAt_stepQ {p : S3} {v : V 3} {f : S3 → E} {t : ℝ}
    (hf : CmAt S3 1 f (stepQ p v t)) :
    HasDerivAt (f ∘ stepQ p v) (∑ i, v i • Qderiv i f (stepQ p v t)) t :=
  hasDerivAt_basis hf (hasDerivAt_exp_mul ..)

private lemma sin_combo {a x y r : ℝ} (ha : 0 ≤ a) (h₀ : a ≤ x)
    (h₁ : a ≤ Real.cos r * x + Real.sin r * y) (hr : r ∈ Icc 0 π)
    (hy : r = π → 0 ≤ y) {s : ℝ} (hs : s ∈ Icc 0 r) :
    a ≤ Real.cos s * x + Real.sin s * y := by
  rcases hr with ⟨hr,hr'⟩
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans hr')
  have hsr := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2)
    ((sub_le_self _ hs.1).trans hr')
  rcases hr'.eq_or_lt with rfl|hr'
  · rw [Real.cos_pi, Real.sin_pi] at h₁
    have xa : x = 0 := by linarith
    have aa : a = 0 := by linarith
    rw [xa,aa,mul_zero,zero_add]
    exact mul_nonneg hsn (hy rfl)
  rcases hr.eq_or_lt with hr|hr
  · have : s = 0 := le_antisymm (hs.2.trans_eq hr.symm) hs.1
    simpa [this]
  apply le_of_mul_le_mul_left _ (Real.sin_pos_of_pos_of_lt_pi hr hr')
  calc
    Real.sin r * a ≤ (Real.sin (r-s) + Real.sin s) * a := by
      refine mul_le_mul_of_nonneg_right ?_ ha
      conv_lhs => rw [← sub_add_cancel r s, Real.sin_add]
      exact add_le_add (mul_le_of_le_one_right hsr (Real.cos_le_one _))
        (mul_le_of_le_one_left hsn (Real.cos_le_one _))
    _ ≤ Real.sin (r-s) * x + Real.sin s * (Real.cos r * x + Real.sin r * y) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ hsr) (mul_le_mul_of_nonneg_left h₁ hsn)
    _ = _ := by rw [Real.sin_sub]; ring

private lemma exists_polar_side (p : S3) (w : V 3) :
    ∃ u : S2, polar (chi p) u = p ∧ (chi p = π → 0 ≤ u.1 ⬝ᵥ w) := by
  let u := sph.toSph (xyz p)
  have e : Real.sin (chi p) • u.1 = xyz p := by
    rw [sin_chi]
    exact sph.rad_smul_incl_toSph _
  by_cases h : chi p = π → 0 ≤ u.1 ⬝ᵥ w
  · exact ⟨u, ext_xyz_z ((xyz_polar ..).trans e) ((z_polar ..).trans (cos_chi p)), h⟩
  push Not at h
  refine ⟨-u, ext_xyz_z ((xyz_polar ..).trans ?_) ((z_polar ..).trans (cos_chi p)), fun _ => ?_⟩
  · exact Eq.trans (by rw [h.1, Real.sin_pi, zero_smul, zero_smul]) e
  · change 0 ≤ -u.1 ⬝ᵥ w
    rw [neg_dotProduct]
    exact neg_nonneg.mpr h.2.le

def cap (σ a : ℝ) : Set S3 := {p | a ≤ σ * z p}

variable {σ a : ℝ} {p q : S3}

lemma cap_trivial : p ∈ cap 0 0 :=
  show 0 ≤ (0:ℝ) * z p by rw [zero_mul]

lemma cap_north : p ∈ cap 1 0 ↔ 0 ≤ z p := by simp [cap]

lemma exists_stepQ (ha : 0 ≤ a) (hp : p ∈ cap σ a) (hq : q ∈ cap σ a) :
    ∃ v, stepQ p v 1 = q ∧ rad v = chi (q*p⁻¹) ∧
      MapsTo (stepQ p v) (Icc 0 1) (cap σ a) := by
  let r := chi (q*p⁻¹)
  have hr : r ∈ Icc 0 π := ⟨chi_nonneg _, chi_le_pi _⟩
  let w := -σ • xyz p
  obtain ⟨u,hu,hside⟩ := exists_polar_side (q*p⁻¹) w
  have hrq : polar r u * p = q := by rw [hu, inv_mul_cancel_right]
  have hz (s : ℝ) : σ * z (polar s u * p) =
      Real.cos s * (σ * z p) + Real.sin s * (u.1 ⬝ᵥ w) := by
    have e : z (polar s u * p) =
        z (polar s u) * z p - xyz (polar s u) ⬝ᵥ xyz p :=
      mulQ_re ..
    unfold w
    rw [e, z_polar, xyz_polar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨r • u.1, ?_, ?_, fun t ht => ?_⟩
  · rw [stepQ, one_smul, ← polar_exp, hrq]
  · rw [rad_smul, rad_eq_one.mpr u.2, abs_of_nonneg hr.1, mul_one]
  · change a ≤ σ * z _
    rw [stepQ, smul_smul, ← polar_exp, hz]
    exact sin_combo ha hp (by rw [← hz, hrq]; exact hq) hr hside
      ⟨mul_nonneg ht.1 hr.1, mul_le_of_le_one_left hr.1 ht.2⟩

lemma dist_le_chi_mul_inv (p q : S3) : dist p q ≤ chi (q*p⁻¹) := by
  obtain ⟨v,h,hr,_⟩ := exists_stepQ le_rfl (p := p) (q := q) cap_trivial cap_trivial
  have e := dist_stepQ_base p v 1
  rw [h,hr,abs_one,one_mul,dist_comm] at e
  exact e

lemma chi_mul_inv_le (p q : S3) : chi (q*p⁻¹) ≤ 4 * dist p q := by
  obtain ⟨v,h,hr,_⟩ := exists_stepQ le_rfl (p := p) (q := q) cap_trivial cap_trivial
  rw [stepQ, one_smul] at h
  have e := chord_right (exp v) 1 p
  rw [h, one_mul, val_one] at e
  have hc := chord_exp_ge v (by rw [hr]; exact chi_le_pi _)
  rw [hr, ← e] at hc
  have hb := rad_le (q.1 - p.1)
  norm_num at hb
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
  have hh : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hh] at hb
  rarith [hc,hb]

private lemma sum_abs (v : V 3) : ∑ i, |v i| ≤ 2 * rad v := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at e
  have h : ∑ i, (v i)^2 = rad v ^ 2 := by rw [rad_sq]; simp [dotProduct,sq]
  rw [h] at e
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (rad_nonneg v))
  rarith [e,sq_nonneg (rad v)]

end S3

private lemma along_step {m : ℕ} {X : Type*} (c : ℝ → X) (v : V m)
    {f : X → E} {K : ℝ} (g : Fin m → X → E)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (f ∘ c) (∑ i, v i • g i (c t)) t)
    (hK : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ‖g i (c t)‖ ≤ K) :
    dist (f (c 1)) (f (c 0)) ≤ (∑ i, |v i|) * K := by
  let B := (∑ i, |v i|) * K
  have hd' t ht := (hd t ht).differentiableAt
  have hb t (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv (f ∘ c) t‖ ≤ B := by
    rw [(hd _ ht).deriv]
    unfold B
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ (fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hK _ ht i) (abs_nonneg _))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd' hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rwa [sub_zero,norm_one,mul_one,← dist_eq_norm] at h

namespace S3

variable {σ a K : ℝ} {p q : S3} {f : S3 → E}

lemma dist_le_of_Qderiv_cap (ha : 0 ≤ a) (hp : p ∈ cap σ a) (hq : q ∈ cap σ a)
    (hf : ∀ x ∈ cap σ a, dist x p ≤ 4 * dist p q → CmAt S3 1 f x)
    (hK : ∀ x ∈ cap σ a, dist x p ≤ 4 * dist p q → ∀ i, ‖Qderiv i f x‖ ≤ K) :
    dist (f p) (f q) ≤ 8 * K * dist p q := by
  obtain ⟨v,h,hr,hs⟩ := exists_stepQ ha hp hq
  have hb := hr.trans_le (chi_mul_inv_le p q)
  have hd {t} (ht : t ∈ Icc (0:ℝ) 1) : dist (stepQ p v t) p ≤ 4 * dist p q :=
    (dist_stepQ_base ..).trans
      ((mul_le_of_le_one_left (rad_nonneg v) (by rw [abs_of_nonneg ht.1]; exact ht.2)).trans hb)
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK _ hp (by rw [dist_self]; positivity) 0)
  have ha := along_step (stepQ p v) v (f := f) (K := K) (fun i => Qderiv i f)
    (fun _ ht => hasDerivAt_stepQ (hf _ (hs ht) (hd ht)))
    (fun _ ht => hK _ (hs ht) (hd ht))
  rw [h, stepQ_zero, dist_comm] at ha
  have he := sum_abs v
  calc
    _ ≤ _ := ha
    _ ≤ 8 * dist p q * K := mul_le_mul_of_nonneg_right (by linarith) hk
    _ = _ := by ring

lemma dist_le_of_Qderiv_local
    (hf : ∀ x, dist x p ≤ 4 * dist p q → CmAt S3 1 f x)
    (hK : ∀ x, dist x p ≤ 4 * dist p q → ∀ i, ‖Qderiv i f x‖ ≤ K) :
    dist (f p) (f q) ≤ 8 * K * dist p q :=
  dist_le_of_Qderiv_cap le_rfl cap_trivial cap_trivial (fun x _ => hf x) (fun x _ => hK x)

lemma dist_le_of_Qderiv (hf : Cm S3 1 f) (hK : ∀ i x, ‖Qderiv i f x‖ ≤ K) (p q : S3) :
    dist (f p) (f q) ≤ 8 * K * dist p q :=
  dist_le_of_Qderiv_local (fun x _ => hf x) (fun x _ i => hK i x)

end S3

/-! ### Connecting paths on the cylinder -/

namespace ESU

def stepE (p : ESU) (v : V 4) (t : ℝ) : ESU :=
  (p.1 + t * v 0, S3.stepQ p.2 (space v) t)

lemma stepE_zero (p : ESU) (v : V 4) : stepE p v 0 = p := by
  rw [stepE,zero_mul,add_zero,S3.stepQ_zero]

lemma stepE_add (p : ESU) (v : V 4) (t s : ℝ) :
    stepE p v (t+s) = stepE (stepE p v s) v t :=
  Prod.ext (show p.1 + (t+s)*v 0 = p.1 + s*v 0 + t*v 0 by ring) (S3.stepQ_add ..)

lemma hasDerivAt_incl_stepE (p : ESU) (v : V 4) (t : ℝ) :
    HasDerivAt (incl ∘ stepE p v)
      (v 0, S3.basisAt (stepE p v t).2 (space v)) t := by
  have ha : HasDerivAt (fun t => p.1 + t * v 0) (v 0) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (v 0)).const_add p.1
  exact ha.prodMk (S3.hasDerivAt_exp_mul t (space v) p.2)

lemma hasDerivAt_stepE {p : ESU} {v : V 4} {f : ESU → E} {t : ℝ}
    (hf : CmAt ESU 1 f (stepE p v t)) :
    HasDerivAt (f ∘ stepE p v) (∑ i, v i • Ederiv i f (stepE p v t)) t :=
  hasDerivAt_frameVelocity hf (hasDerivAt_incl_stepE ..)

lemma dist_stepE {v : V 4} {R : ℝ} (p : ESU)
    (h : |v 0| ≤ R) (hr : rad (space v) ≤ R) (t s : ℝ) :
    dist (stepE p v t) (stepE p v s) ≤ |t-s| * R := by
  rw [Prod.dist_eq, Real.dist_eq]
  refine max_le ?_ ((S3.dist_stepQ_stepQ p.2 (space v) t s).trans
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))
  simp only [stepE, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

variable {σ a K : ℝ} {p q : ESU} {f : ESU → E}

/-- A geodesic step whose velocity is controlled by endpoint distance. -/
structure QuickStep (p q : ESU) (v : V 4) : Prop where
  finish : stepE p v 1 = q
  rad_le : rad (space v) ≤ 4 * dist p q

namespace QuickStep

variable {v : V 4}

lemma time (h : QuickStep p q v) : v 0 = q.1 - p.1 := by
  rw [← h.finish]
  simp only [stepE, one_mul, add_sub_cancel_left]

lemma time_le (h : QuickStep p q v) : |v 0| ≤ dist p q := by
  rw [h.time, ← Real.dist_eq, dist_comm, Prod.dist_eq]
  exact le_max_left ..

lemma fst_mem (h : QuickStep p q v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (stepE p v t).1 ∈ uIcc p.1 q.1 := by
  change p.1 + _ ∈ _
  rw [h.time]
  exact (convex_uIcc p.1 q.1).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht

lemma sum_abs_le (h : QuickStep p q v) : ∑ i, |v i| ≤ 9 * dist p q := by
  rw [Fin.sum_univ_succ]
  have hb : ∑ i : Fin 3, |v i.succ| ≤ 2 * rad (space v) := S3.sum_abs (space v)
  rarith [hb, h.time_le, h.rad_le]

lemma dist_pair (h : QuickStep p q v) (t s : ℝ) :
    dist (stepE p v t) (stepE p v s) ≤ |t-s| * (4 * dist p q) :=
  dist_stepE p (h.time_le.trans (le_mul_of_one_le_left dist_nonneg (by norm_num))) h.rad_le ..

lemma dist_le (h : QuickStep p q v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (stepE p v t) p ≤ 4 * dist p q := by
  have hb := h.dist_pair t 0
  rw [stepE_zero, sub_zero, abs_of_nonneg ht.1] at hb
  exact hb.trans (mul_le_of_le_one_left (by positivity) ht.2)

lemma mean (h : QuickStep p q v)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, CmAt ESU 1 f (stepE p v t))
    (hK : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ‖Ederiv i f (stepE p v t)‖ ≤ K) :
    dist (f p) (f q) ≤ 9 * K * dist p q := by
  have ha := along_step (stepE p v) v (fun i => Ederiv i f)
    (fun t ht => hasDerivAt_stepE (hf t ht)) hK
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl,zero_le_one⟩ 0)
  rw [h.finish, stepE_zero, dist_comm] at ha
  rw [mul_right_comm]
  exact ha.trans (mul_le_mul_of_nonneg_right h.sum_abs_le hk)

end QuickStep

lemma exists_quickStep_cap (ha : 0 ≤ a) (hp : p.2 ∈ S3.cap σ a) (hq : q.2 ∈ S3.cap σ a) :
    ∃ v, QuickStep p q v ∧ ∀ t ∈ Icc (0:ℝ) 1, (stepE p v t).2 ∈ S3.cap σ a := by
  obtain ⟨w,h,hr,hs⟩ := S3.exists_stepQ ha hp hq
  refine ⟨vecT (q.1-p.1) w, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rw [stepE, vecT_zero, space_vecT, one_mul, add_sub_cancel, h]
  · rw [space_vecT, hr, Prod.dist_eq]
    exact (S3.chi_mul_inv_le ..).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
  · simp only [stepE, space_vecT]
    exact hs ht

lemma exists_quickStep (p q : ESU) : ∃ v, QuickStep p q v :=
  let ⟨v,h,_⟩ := exists_quickStep_cap (p := p) (q := q) le_rfl S3.cap_trivial S3.cap_trivial
  ⟨v,h⟩

lemma exists_quickStep_half (hp : p ∈ half) (hq : q ∈ half) :
    ∃ v, QuickStep p q v ∧ MapsTo (stepE p v) (Icc 0 1) half := by
  obtain ⟨v,h,hv⟩ := exists_quickStep_cap (p := p) (q := q) le_rfl
    (S3.cap_north.mpr hp) (S3.cap_north.mpr hq)
  exact ⟨v,h, fun _ ht => S3.cap_north.mp (hv _ ht)⟩

/-- Local Lipschitz estimate from cylinder frame derivatives. -/
lemma dist_le_of_Ederiv_local
    (hf : ∀ x : ESU, x.1 ∈ uIcc p.1 q.1 → dist x p ≤ 4 * dist p q → CmAt ESU 1 f x)
    (hK : ∀ x : ESU, x.1 ∈ uIcc p.1 q.1 → dist x p ≤ 4 * dist p q → ∀ i, ‖Ederiv i f x‖ ≤ K) :
    dist (f p) (f q) ≤ 9 * K * dist p q :=
  let ⟨_,h⟩ := exists_quickStep p q
  h.mean (fun _ ht => hf _ (h.fst_mem ht) (h.dist_le ht))
    (fun _ ht => hK _ (h.fst_mem ht) (h.dist_le ht))

lemma dist_le_of_Ederiv (hf : Cm ESU 1 f) (hK : ∀ i x, ‖Ederiv i f x‖ ≤ K) (p q : ESU) :
    dist (f p) (f q) ≤ 9 * K * dist p q :=
  dist_le_of_Ederiv_local (fun x _ _ => hf x) (fun x _ _ i => hK i x)

lemma dist_le_of_Ederiv_half (hp : p ∈ half) (hq : q ∈ half)
    (hf : ∀ x ∈ half, x.1 ∈ uIcc p.1 q.1 → dist x p ≤ 4 * dist p q → CmAt ESU 1 f x)
    (hK : ∀ x ∈ half, x.1 ∈ uIcc p.1 q.1 → dist x p ≤ 4 * dist p q →
      ∀ i, ‖Ederiv i f x‖ ≤ K) :
    dist (f p) (f q) ≤ 9 * K * dist p q :=
  let ⟨_,h,g⟩ := exists_quickStep_half hp hq
  h.mean (fun _ ht => hf _ (g ht) (h.fst_mem ht) (h.dist_le ht))
    (fun _ ht => hK _ (g ht) (h.fst_mem ht) (h.dist_le ht))

end ESU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
