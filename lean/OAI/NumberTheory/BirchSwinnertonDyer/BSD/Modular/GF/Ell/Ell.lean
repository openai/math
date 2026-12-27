module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Theta
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Lattice, coefficients, marks

We use normalized coordinates
x = ℘/ρ², y = ℘'/2ρ³
(ρ = 2πi).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell

open UpperHalfPlane WeierstrassCurve Topology Filter
open scoped MatrixGroups

def A : Mer := -e4 / 48
def B : Mer := e6 / 864

def short (τ : ℍ) : WeierstrassCurve ℂ := ⟨0,0,0,A τ,B τ⟩


lemma wt_A : Weight 1 4 (fun _ ↦ A) := by
  simpa [A] using (wt_e4.neg.div (.rat 48))
lemma wt_B : Weight 1 6 (fun _ ↦ B) := by
  simpa [B] using (wt_e6.div (.rat 864))

lemma A_spec (τ) : A.Spec τ (-e4 τ / 48) :=
  (hol_e4 τ).spec.neg.div (.ofNat _) (by norm_num)
lemma B_spec (τ) : B.Spec τ (e6 τ / 864) :=
  (hol_e6 τ).spec.div (.ofNat _) (by norm_num)

lemma hol_A : A.Hol := fun τ ↦ (A_spec τ).reg
lemma hol_B : B.Hol := fun τ ↦ (B_spec τ).reg

@[simp] lemma a4 (τ) : (short τ).a₄ = A τ := rfl
@[simp] lemma a6 (τ) : (short τ).a₆ = B τ := rfl

instance (τ) : (short τ).IsShortNF := ⟨rfl,rfl,rfl⟩

lemma c4 (τ) : (short τ).c₄ = e4 τ := by
  rw [c₄_of_isShortNF,a4,(A_spec τ).eq]
  ring

lemma disc (τ) : (short τ).Δ = delta τ := by
  rw [Δ_of_isShortNF,a4,a6,(A_spec τ).eq,(B_spec τ).eq,delta_apply]
  ring

instance (τ) : (short τ).IsElliptic :=
  ⟨by rw [disc]; exact isUnit_iff_ne_zero.mpr (delta_nz τ)⟩

lemma j_eq (τ) : (short τ).j = F.j.mer τ := by
  rw [F.j_apply, ← c4,← disc]
  simp [j,div_eq_mul_inv,mul_comm]



def pair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have : s = 0 := by
      simpa [τ.im_pos.ne'] using congrArg Complex.im e
    subst s
    simpa using e

abbrev lattice (τ) := (pair τ).lattice

lemma mem_lattice {τ} {z} :
    z ∈ lattice τ ↔ ∃ m n : ℤ, m * (τ:ℂ) + n = z := by
  rw [PeriodPair.mem_lattice]
  simp [pair]

lemma zuniq {τ : ℍ} {a b c d : ℤ}
    (e : a * (τ:ℂ) + b = c * (τ:ℂ) + d) : a = c ∧ b = d := by
  have h := congrArg Complex.im e
  simp [τ.im_pos.ne'] at h
  subst c
  simpa using e


def x (τ : ℍ) (z : ℂ) := (pair τ).weierstrassP z / rho^2
def y (τ : ℍ) (z : ℂ) := (pair τ).derivWeierstrassP z / (2*rho^3)


variable {τ : ℍ} {z w : ℂ}

lemma x_eq (h : z - w ∈ lattice τ) : x τ z = x τ w := by
  unfold x
  simpa using congrArg (· / rho^2)
    ((pair τ).weierstrassP_add_coe w ⟨z-w,h⟩)
lemma y_eq (h : z - w ∈ lattice τ) : y τ z = y τ w := by
  unfold y
  simpa using congrArg (· / (2*rho^3))
    ((pair τ).derivWeierstrassP_add_coe w ⟨z-w,h⟩)

lemma x_zero (h : z ∈ lattice τ) : x τ z = 0 := by
  unfold x
  rw [show z = ↑(⟨z,h⟩:lattice τ) from rfl,PeriodPair.weierstrassP_coe,zero_div]
lemma y_zero (h : z ∈ lattice τ) : y τ z = 0 := by
  unfold y
  rw [show z = ↑(⟨z,h⟩:lattice τ) from rfl,PeriodPair.derivWeierstrassP_coe,zero_div]

lemma x_neg (τ z) : x τ (-z) = x τ z := by rw [x,x,PeriodPair.weierstrassP_neg]
lemma y_neg (τ z) : y τ (-z) = -y τ z := by rw [y,y,PeriodPair.derivWeierstrassP_neg,neg_div]

lemma analytic_x (h : z ∉ lattice τ) : AnalyticAt ℂ (x τ) z :=
  ((pair τ).analyticOnNhd_weierstrassP z h).div analyticAt_const (pow_ne_zero _ rho_ne)
lemma analytic_y (h : z ∉ lattice τ) : AnalyticAt ℂ (y τ) z :=
  ((pair τ).analyticOnNhd_derivWeierstrassP z h).div analyticAt_const
    (mul_ne_zero (by norm_num) (pow_ne_zero _ rho_ne))


lemma deriv_x (h : z ∉ lattice τ) : HasDerivAt (x τ) (rho * 2 * y τ z) z := by
  convert! (((pair τ).analyticOnNhd_weierstrassP z h).differentiableAt.hasDerivAt.div_const
    (rho^2)) using 1
  rw [PeriodPair.deriv_weierstrassP,y]
  field_simp [rho_ne]


open Auto

private lemma mob (γ : SL(2,ℤ)) (τ : ℍ) :
    den γ τ * (↑(γ • τ) : ℂ) = γ 0 0 * (τ:ℂ) + γ 0 1 := by
  have e := Mer.mobius (GQ.int γ) τ
  rw [GQ.real_int] at e
  simp at e
  change (↑(γ • τ) : ℂ) = _ at e
  rw [e,← den_apply,mul_div_cancel₀ _ (den_nz _ _)]

lemma lat_mul (γ : SL(2,ℤ)) (h : z ∈ lattice (γ • τ)) :
    den γ τ * z ∈ lattice τ := by
  obtain ⟨m,n,rfl⟩ := mem_lattice.mp h
  refine mem_lattice.mpr ⟨m*γ 0 0 + n*γ 1 0, m*γ 0 1 + n*γ 1 1, ?_⟩
  rw [mul_add,mul_left_comm (den γ τ),mob,den_apply]
  push_cast; ring


lemma den_mul (γ δ : SL(2,ℤ)) (τ : ℍ) :
    den (γ*δ) τ = den γ (δ • τ) * den δ τ := by
  rw [den_apply,den_apply γ,add_mul,mul_assoc,mul_comm (↑(δ • τ):ℂ),mob,den_apply]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma lat_div (γ : SL(2,ℤ)) :
    z / den γ τ ∈ lattice (γ • τ) ↔ z ∈ lattice τ := by
  constructor
  · intro h
    have k := lat_mul γ h
    rwa [mul_div_cancel₀ _ (den_nz _ _)] at k
  · intro h
    have e : (den γ τ)⁻¹ = den γ⁻¹ (γ • τ) :=
      inv_eq_of_mul_eq_one_left (by rw [← den_mul,inv_mul_cancel,den_apply]; simp)
    rw [div_eq_inv_mul,e]
    apply lat_mul
    rwa [inv_smul_smul]

private def equiv (γ : SL(2,ℤ)) (τ) : lattice τ ≃ lattice (γ • τ) where
  toFun z := ⟨z.val / den γ τ,(lat_div γ).mpr z.property⟩
  invFun z := ⟨_,lat_mul γ z.property⟩
  left_inv _ := Subtype.ext (mul_div_cancel₀ _ (den_nz _ _))
  right_inv _ := Subtype.ext (mul_div_cancel_left₀ _ (den_nz _ _))


lemma x_slash (γ : SL(2,ℤ)) (τ z) :
    x (γ • τ) (z / den γ τ) = den γ τ ^ 2 * x τ z := by
  rw [x,x,← mul_div_assoc]
  congr 1
  refine ((equiv γ τ).hasSum_iff.mpr ((pair _).hasSum_weierstrassP _)).unique
    ((((pair τ).hasSum_weierstrassP z).mul_left _).congr_fun ?_)
  intro l
  simp only [equiv,Equiv.coe_fn_mk,Function.comp_apply]
  rw [← sub_div,div_pow,div_pow,div_div_eq_mul_div,div_div_eq_mul_div]
  ring

lemma y_slash (γ : SL(2,ℤ)) (τ z) :
    y (γ • τ) (z / den γ τ) = den γ τ ^ 3 * y τ z := by
  rw [y,y,← mul_div_assoc]
  congr 1
  refine ((equiv γ τ).hasSum_iff.mpr ((pair _).hasSum_derivWeierstrassP _)).unique
    ((((pair τ).hasSum_derivWeierstrassP z).mul_left _).congr_fun ?_)
  intro l
  simp only [equiv,Equiv.coe_fn_mk,Function.comp_apply]
  rw [← sub_div,div_pow,div_div_eq_mul_div]
  ring


/-- Lattice homothety means modular equivalence. -/
lemma of_homothety {τ' : ℍ} {s : ℂ} (hs : s ≠ 0)
    (h : ∀ z, s * z ∈ lattice τ ↔ z ∈ lattice τ') :
    ∃ γ : SL(2,ℤ), τ' = γ • τ ∧ s = den γ τ := by
  obtain ⟨a,b,e⟩ := mem_lattice.mp ((h _).mpr (pair τ').ω₁_mem_lattice)
  obtain ⟨c,d,f⟩ := mem_lattice.mp ((h _).mpr (pair τ').ω₂_mem_lattice)
  change _ = s * (τ':ℂ) at e
  change _ = s * 1 at f; rw [mul_one] at f
  have span (u v : ℤ) : ∃ m n, m*a+n*c=u ∧ m*b+n*d=v := by
    obtain ⟨m,n,k⟩ := mem_lattice.mp ((h ((u * (τ:ℂ) + v)/s)).mp
      (by rw [mul_div_cancel₀ _ hs]; exact mem_lattice.mpr ⟨u,v,rfl⟩))
    refine ⟨m,n,zuniq (τ := τ) ?_⟩
    push_cast
    linear_combination (m : ℂ)*e + (n : ℂ)*f + (eq_div_iff hs).mp k
  obtain ⟨i,j,g,r⟩ := span 1 0
  obtain ⟨k,l,t,u⟩ := span 0 1
  have dvd : (a*d-b*c) ∣ 1 := ⟨i*l-j*k,by
    linear_combination -(k*b+l*d) * g - u + (i*b+j*d) * t⟩


  have pos : 0 < a*d-b*c := by
    have ee : ((a*d-b*c : ℤ):ℝ) * τ.im = Complex.normSq s * τ'.im := by
      have q : (a*(τ:ℂ)+b) * star (c*(τ:ℂ)+d) = (Complex.normSq s:ℂ) * τ' := by
        rw [e,f,← Complex.mul_conj]
        simp; ring
      have k := congrArg Complex.im q
      simp at k
      push_cast
      linear_combination k
    have := mul_pos (Complex.normSq_pos.mpr hs) τ'.im_pos
    rw [← ee] at this
    exact_mod_cast pos_of_mul_pos_left this τ.im_pos.le
  have det := le_antisymm (Int.le_of_dvd (by decide) dvd) (by omega)
  let γ : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two]⟩
  have denγ : den γ τ = s := f
  refine ⟨γ,UpperHalfPlane.ext (mul_left_cancel₀ hs ?_),denγ.symm⟩
  exact e.symm.trans ((mob γ τ).symm.trans (by rw [denγ]))


lemma near_real_int (x : ℝ) : ∀ᶠ y in 𝓝 x, ∀ m : ℤ, (m:ℝ) = y → y = x := by
  let S := ((↑) : ℤ → ℝ) '' {m | (m:ℝ) ≠ x}
  have c : IsClosed S := Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have mem : x ∈ Sᶜ := by rintro ⟨_,h,e⟩; exact h e
  filter_upwards [c.isOpen_compl.mem_nhds mem] with y hy m hm
  subst y
  by_contra h
  exact hy ⟨m,h,rfl⟩

lemma near_lattice (τ : ℍ) (z : ℂ) :
    ∀ᶠ p : ℍ × ℂ in 𝓝 (τ,z), ∀ m n : ℤ,
      m * (p.1:ℂ) + n = p.2 → m * (τ:ℂ) + n = z := by
  let s : ℍ × ℂ → ℝ := fun p ↦ p.2.im / p.1.im
  let t : ℍ × ℂ → ℝ := fun p ↦ p.2.re - s p * p.1.re
  have cs : Continuous s := (Complex.continuous_im.comp continuous_snd).div
    (continuous_im.comp continuous_fst) (fun p ↦ p.1.im_pos.ne')
  have ct : Continuous t := (Complex.continuous_re.comp continuous_snd).sub
    (cs.mul (continuous_re.comp continuous_fst))
  filter_upwards [(cs.tendsto (τ,z)).eventually (near_real_int _),
    (ct.tendsto (τ,z)).eventually (near_real_int _)]
  rintro ⟨v,w⟩ a b m n h


  change _ = w at h
  have sm : (m:ℝ) = s (v,w) := by simp [s,← h,v.im_pos.ne']
  have tn : (n:ℝ) = t (v,w) := by
    unfold t; rw [← sm]; simp [← h]
  apply Complex.ext <;> simp [sm.trans (a _ sm),tn.trans (b _ tn),t,s,τ.im_pos.ne']

lemma near_not_mem (h : z ∉ lattice τ) : ∀ᶠ p : ℍ × ℂ in 𝓝 (τ,z), p.2 ∉ lattice p.1 := by
  filter_upwards [near_lattice τ z] with p hp e
  obtain ⟨m,n,k⟩ := mem_lattice.mp e
  exact h (mem_lattice.mpr ⟨m,n,hp m n k⟩)

lemma near_zero (τ : ℍ) : ∀ᶠ p : ℍ × ℂ in 𝓝 (τ,0), p.2 ∈ lattice p.1 → p.2 = 0 := by
  filter_upwards [near_lattice τ 0] with p hp e
  obtain ⟨m,n,k⟩ := mem_lattice.mp e
  obtain ⟨hm,hn⟩ := zuniq (c := 0) (d := 0) ((hp m n k).trans (by simp))
  simpa [hm,hn] using k.symm

lemma near_chart (τ : ℍ) :
    ∀ᶠ u : ℍ × ℍ × ℂ in 𝓝 (τ,τ,1), ∀ γ : SL(2,ℤ),
      γ • u.1 = u.2.1 → den γ u.1 = u.2.2 → γ = 1 := by
  let a : ℍ × ℍ × ℂ := (τ,τ,1)
  have t : Tendsto (fun u ↦ (u.1,u.2.2)) (𝓝 a) (𝓝 (τ,1)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto a
  have s : Tendsto (fun u ↦ (u.1,u.2.2 * (u.2.1:ℂ))) (𝓝 a) (𝓝 (τ,(τ:ℂ))) := by
    simpa [a] using (continuous_fst.prodMk (continuous_snd.snd.mul
      (continuous_coe.comp continuous_snd.fst))).tendsto a
  filter_upwards [t.eventually (near_lattice ..),s.eventually (near_lattice ..)]
    with u hu ku γ hu' e
  rw [den_apply] at e
  obtain ⟨h10,h11⟩ := zuniq (c := 0) (d := 1) ((hu _ _ e).trans (by simp))
  obtain ⟨h00,h01⟩ := zuniq (c := 1) (d := 0) ((ku (γ 0 0) (γ 0 1) (by
    rw [← e,← hu',← den_apply,mob])).trans (by simp))
  ext i j
  fin_cases i <;> fin_cases j <;> assumption


variable {N : ℕ} [NeZero N] {t : Mark N}

/-- A representative of the marked point in ℂ. -/
def loc (t : Mark N) (τ : ℍ) : ℂ := ((t 0).val * (τ:ℂ) + (t 1).val)/N

lemma analytic_loc (t : Mark N) (τ : ℍ) :
    AnalyticAt ℂ (loc t ∘ ofComplex) (τ:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  exact ((analyticAt_const.mul (analyticAt_id.congr
    (eventuallyEq_coe_comp_ofComplex τ.im_pos).symm)).add analyticAt_const).div
      analyticAt_const hn

lemma frac_mem {a b : ℤ} :
    ((a*(τ:ℂ) + b)/N) ∈ lattice τ ↔ (a : ZMod N) = 0 ∧ (b : ZMod N) = 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mem_lattice,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m,n,e⟩
    have h : a = (N:ℤ)*m ∧ b = (N:ℤ)*n := zuniq (τ := τ) (by
      push_cast; linear_combination - (eq_div_iff hn).mp e)
    exact ⟨⟨m,h.1⟩,⟨n,h.2⟩⟩
  · rintro ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩
    exact ⟨m,n,(eq_div_iff hn).mpr (by push_cast; ring)⟩


lemma loc_mem : loc t τ ∈ lattice τ ↔ t = 0 := by
  have h := frac_mem (a := (t 0).val) (b := (t 1).val) (τ := τ) (N := N)
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [loc,h]
  constructor
  · rintro ⟨e,f⟩; ext i; fin_cases i <;> assumption
  · rintro rfl; exact ⟨rfl,rfl⟩

lemma loc_rep {a b : ℤ} (ha : (a : ZMod N) = t 0) (hb : (b : ZMod N) = t 1) (τ) :
    (a * (τ:ℂ) + b)/N - loc t τ ∈ lattice τ := by
  convert (frac_mem (a := a - (t 0).val) (b := b - (t 1).val)
    (τ := τ) (N := N)).mpr (by simp [ha,hb]) using 1
  rw [loc]; push_cast; ring

lemma loc_add (t u : Mark N) (τ) :
    loc t τ + loc u τ - loc (t+u) τ ∈ lattice τ := by
  convert loc_rep (t := t+u) (a := (t 0).val + ((u 0).val:ℤ)) (b := (t 1).val + ((u 1).val:ℤ))
    (by simp) (by simp) τ using 1
  unfold loc; push_cast; ring


lemma loc_slash (t : Mark N) (γ : SL(2,ℤ)) (τ) :
    loc t (γ • τ) - loc (t.act (red N γ)) τ / den γ τ ∈ lattice (γ • τ) := by
  rw [← mul_div_cancel_right₀ (loc t (γ • τ)) (den_nz γ τ),← sub_div,lat_div]
  convert loc_rep (t := t.act (red N γ))
    (a := (t 0).val * γ 0 0 + (t 1).val * γ 1 0)
    (b := (t 0).val * γ 0 1 + (t 1).val * γ 1 1)
    (by simp [Mark.act_apply]) (by simp [Mark.act_apply]) τ using 1
  rw [loc,div_mul_eq_mul_div,add_mul,mul_assoc,mul_comm _ (den γ τ),mob,den_apply]
  push_cast; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
