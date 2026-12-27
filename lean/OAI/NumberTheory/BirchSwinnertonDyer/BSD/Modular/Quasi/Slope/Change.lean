module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Wheel

/-!
Rotation and dilation of Laurent series, and compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Slope

open HahnSeries


section

/-! Upper triangular rational substitutions. -/

open Matrix
variable (d : ℕ) [NeZero d] (b : ℚ)

private def ug : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero
  !![d,b;0,1] (by simp [det_fin_two,NeZero.ne d])

private def g : GL (Fin 2) ℝ := GeneralLinearGroup.map (Rat.castHom _) (ug d b)

private theorem coe_g : (g d b).val = !![(d:ℝ),b;0,1] := by
  ext i j
  change (((!![(d:ℚ),b;0,1] i j : ℚ) : ℝ)) = _
  fin_cases i <;> fin_cases j <;> simp

private theorem det_pos : 0 < (g d b).det.val := by
  change 0 < (g d b).val.det
  rw [coe_g]
  simp [det_fin_two,NeZero.pos d]

private theorem denom_g (z : ℂ) : denom (g d b) z = 1 := by
  simp [denom,coe_g]

private theorem smul_g (τ : ℍ) : ((g d b • τ : ℍ) : ℂ) = d * τ + b := by
  rw [coe_smul_of_det_pos (det_pos d b),denom_g]
  simp [num,coe_g]

private def tr (f : ℍ → ℂ) (τ : ℍ) := f (g d b • τ)

private theorem tr_control {f} (h : Controlled f) : Controlled (tr d b f) := by
  convert h.slash 1 (g d b)
  funext τ
  rw [ModularForm.slash_apply,denom_g,σ,_root_.ite_eq_left (det_pos d b)]
  simp [tr]


private theorem level :
    ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ Gamma N, ∀ τ : ℍ, ∃ δ : SL(2,ℤ),
      g d b • (γ • τ) = δ • (g d b • τ) ∧
      J δ (g d b • τ) = J γ τ ∧
      (δ 1 0 : ℂ) = (d:ℂ)⁻¹ * γ 1 0 := by
  obtain ⟨N,hN,t⟩ := (Gamma_is_cong_sub 1).conjGL (ug d b)
  refine ⟨N,Nat.pos_of_ne_zero hN, fun γ h τ => ?_⟩
  obtain ⟨δ,-,e⟩ := mem_conjGL.mp (t h)
  have j : (δ : GL (Fin 2) ℝ) * g d b = g d b * (γ : GL (Fin 2) ℝ) :=
    (eq_mul_inv_iff_mul_eq).mp e
  have w (i) := congrArg (fun x : GL (Fin 2) ℝ => (x 1 i : ℂ)) j
  simp only [Units.val_mul,mul_apply,Fin.sum_univ_two,coe_g] at w
  have w₀ := w 0
  have w₁ := w 1
  simp at w₀ w₁
  refine ⟨δ,?_,?_,?_⟩
  · exact (mul_smul _ (γ : GL (Fin 2) ℝ) τ).symm.trans
      (by rw [← j,mul_smul]; rfl)
  · rw [J,J,smul_g]
    linear_combination (τ:ℂ)*w₀ + w₁
  · rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast NeZero.ne d),mul_comm]
    exact w₀


private theorem compat {S : LS →ₐ[ℂ] LS}
    (t : ∀ {v f}, Expansion v f → ∃ w, Expansion w (tr d b f) ∧ inc w = S (inc v)) :
    Compatible S (d:ℂ)⁻¹ := by
  obtain ⟨N,hN,l⟩ := level d b
  have xy {v f} (e : Expansion v f) (h : IsForm ⊤ 12 f) : Classic 12 (S (inc v)) := by
    refine ⟨N,hN,_,⟨tr_control _ _ e.control, fun γ hγ => ?_⟩,t e⟩
    funext τ
    obtain ⟨δ,t₁,t₂,-⟩ := l γ hγ τ
    rw [ModularForm.SL_slash_apply,ModularGroup.denom_apply, ← J,_root_.zpow_neg,
      ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ (J_ne γ τ)),tr,t₁,
      transform h (Subgroup.mem_top δ), t₂]
    rfl
  refine ⟨?_,xy expX formX,xy expY formY⟩
  obtain ⟨w,e,j⟩ := t expA
  refine ⟨N,hN,_,⟨e.control.sub (controlA.smul _), fun γ hγ => ?_⟩,_,
    e.sub (expA.smul (d:ℂ)⁻¹),by rw [map_sub,map_smul,j]⟩
  funext τ
  obtain ⟨δ,t₁,t₂,t₃⟩ := l γ hγ τ
  rw [ModularForm.SL_slash_apply,ModularGroup.denom_apply, ← J,_root_.zpow_neg,
    ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ (J_ne γ τ)),zpow_natCast]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,tr,t₁,transformA,t₂,t₃]
  ring

end


theorem ls_ext {x y : LS}
    (h : ∀ n : ℕ, x.coeff n = y.coeff n)
    (h' : ∀ n, n < 0 → x.coeff n = y.coeff n) : x = y := by
  ext n
  rcases lt_or_ge n 0 with l|l
  · exact h' n l
  · lift n to ℕ using l
    exact h n

section
variable (d : ℕ) [NeZero d]

private theorem strict : StrictMono (AddMonoidHom.mulLeft (d:ℤ)) :=
  fun _ _ h => mul_lt_mul_of_pos_left h (by exact_mod_cast NeZero.pos d)

@[no_expose] def stretch : LS →ₐ[ℂ] LS :=
  embDomainAlgHom _ (strict d).injective (fun _ _ => (strict d).le_iff_le)

theorem stretch_hit (x) (m : ℤ) : (stretch d x).coeff (d*m) = x.coeff m :=
  embDomain_coeff (f:=OrderEmbedding.ofStrictMono _ (strict d)) (x:=x)

theorem stretch_coeff (x) (m : ℤ) :
    (stretch d x).coeff m = if (d:ℤ) ∣ m then x.coeff (m/d) else 0 := by
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    rw [stretch_hit,Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne d)]
  · rename_i h
    refine _root_.HahnSeries.embDomain_of_notMem_range (f:=OrderEmbedding.ofStrictMono _ (strict d)) (x:=x) ?_
    rintro ⟨k,rfl⟩
    exact h ⟨k,rfl⟩

theorem stretch_nat (x) (n : ℕ) :
    (stretch d x).coeff n = if d ∣ n then x.coeff (n/d : ℕ) else 0 := by
  simp only [stretch_coeff,Int.natCast_dvd_natCast,Int.natCast_ediv]


theorem stretch_neg {x} (h : ∀ n, n < 0 → x.coeff n = 0) {m} (hm : m < 0) :
    (stretch d x).coeff m = 0 := by
  rw [stretch_coeff,h _ (Int.ediv_neg_of_neg_of_pos hm
    (by exact_mod_cast NeZero.pos d)),ite_self]

theorem compatible_stretch : Compatible (stretch d) (d:ℂ)⁻¹ := by
  refine compat d 0 ?_
  intro v f e
  refine ⟨PowerSeries.mk (fun n => if d ∣ n then PowerSeries.coeff (n/d) v else 0),
    ⟨?_,tr_control _ _ e.control⟩,ls_ext ?_ ?_⟩
  · simp only [PowerSeries.coeff_mk]
    exact e.series.stretch (NeZero.pos d) (by simp [smul_g])
  · intro n
    rw [inc_coeff,PowerSeries.coeff_mk,stretch_nat,inc_coeff]
  · intro n h
    rw [inc_neg _ h,stretch_neg d (fun _ => inc_neg _) h]

theorem stretch_mul (b : ℕ) [NeZero b] (x) :
    stretch (d*b) x = stretch d (stretch b x) := by
  ext n
  by_cases h : (d:ℤ) ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [stretch_hit,stretch_coeff,stretch_coeff,Nat.cast_mul]
    have hd : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
    simp only [mul_dvd_mul_iff_left hd.ne']
    rw [mul_comm (d:ℤ) k,mul_comm (d:ℤ) b,Int.mul_ediv_mul_of_pos_left _ _ hd]
  · rw [stretch_coeff,stretch_coeff,_root_.ite_eq_right h,_root_.ite_eq_right]
    push_cast
    exact fun t => h (dvd_of_mul_right_dvd t)

end


variable {d : ℕ} [NeZero d] (u : ZMod d)

private def R (x : LS) : LS :=
  ⟨fun n => x.coeff n * ZMod.stdAddChar (u * (n:ZMod d)),
    x.isPWO_support'.mono (fun _ h => left_ne_zero_of_mul h)⟩

private theorem R_cf (x) (n) :
    (R u x).coeff n = x.coeff n * ZMod.stdAddChar (u * (n:ZMod d)) := rfl

private theorem R_supp (x) : (R u x).support = x.support := by
  have nz (v : ZMod d) : ZMod.stdAddChar v ≠ 0 := by
    have : ZMod.stdAddChar (v + -v) = 1 := by simp
    rw [AddChar.map_add_eq_mul] at this
    exact left_ne_zero_of_mul (this ▸ one_ne_zero)
  ext
  simp [mem_support,R_cf,nz]

private theorem R_one : R u 1 = 1 := by
  ext n
  by_cases h : n = 0 <;> simp [R_cf,coeff_one,h]

@[no_expose] def rotate : LS →ₐ[ℂ] LS where
  toFun := R u
  map_zero' := by ext; simp [R_cf]
  map_one' := R_one u
  map_add' x y := by ext; simp [R_cf,add_mul]
  map_mul' x y := by
    ext n
    rw [R_cf,coeff_mul,coeff_mul,Finset.sum_mul]
    apply Finset.sum_congr
    · ext
      simp only [Finset.mem_antidiagonal,R_supp]
    · intro i h
      rw [R_cf,R_cf, ← (Finset.mem_antidiagonal.mp h).2.2,Int.cast_add,mul_add,
        AddChar.map_add_eq_mul,mul_mul_mul_comm]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    nth_rw 2 [← R_one u]
    ext
    simp only [R_cf,coeff_smul,smul_eq_mul,mul_assoc]


theorem rotate_coeff (x) (n) :
    (rotate u x).coeff n = x.coeff n * ZMod.stdAddChar (u * (n:ZMod d)) := by rfl

open Function.Periodic (qParam)

theorem compatible_rotate : Compatible (rotate u) 1 := by
  rw [← inv_one (G:=ℂ), ← Nat.cast_one]
  refine compat 1 (u.val / d) ?_
  intro v f e
  refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff n v * qParam 1 (1*u.val/d)^n),
    ⟨?_,tr_control _ _ e.control⟩,ls_ext ?_ ?_⟩
  · simp only [PowerSeries.coeff_mk]
    convert e.series.shift (1*u.val/d) using 1
    · funext τ
      rw [tr]
      congr 1
      ext
      rw [smul_g,coe_vadd]
      push_cast
      ring
    · push_cast; rfl
  · intro n
    have h := qParam_val one_ne_zero u
    rw [Complex.ofReal_one] at h
    rw [inc_coeff,PowerSeries.coeff_mk,rotate_coeff,inc_coeff,
      h, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm _ u,
      Int.cast_natCast]
  · intro n hn
    rw [inc_neg _ hn,rotate_coeff,inc_neg _ hn,zero_mul]


variable (d)

/-- Projection onto terms of exponent divisible by d. -/
def project (x : LS) : LS := (d:ℂ)⁻¹ • ∑ u : ZMod d, rotate u x

theorem project_coeff (x) (n) :
    (project d x).coeff n = if (d:ℤ) ∣ n then x.coeff n else 0 := by
  simp only [project,coeff_smul,coeff_sum,rotate_coeff,smul_eq_mul]
  rw [← Finset.mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  split
  · rw [mul_comm _ (d:ℂ),inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne d)]
  · simp

theorem project_nat (x) (n : ℕ) :
    (project d x).coeff n = if d ∣ n then x.coeff n else 0 := by
  simp only [project_coeff, Int.natCast_dvd_natCast]

theorem Wheel.project {x} (l : Tie x) (r : Regular LA LX LY x) (z : Wheel) :
    z.W (project d x) = project d (z.W x) ∧ z.L (project d x) = project d (z.L x) := by
  have t (u : ZMod d) := (compatible_rotate u).transfer l r z
  simp only [Slope.project,z.W.map_smul,z.L.map_smul,map_sum,(t _).1,(t _).2,
    one_smul,and_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
