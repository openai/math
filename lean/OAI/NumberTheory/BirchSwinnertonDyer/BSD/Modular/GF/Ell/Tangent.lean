module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal

/-!
# Normalization by a marked point

For Tate normal form.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
open UpperHalfPlane Auto WeierstrassCurve

variable {r : ℕ} [NeZero r]

@[expose] public section

def tangent (t : Mark r) : Mer := (3*X t ^ 2 + A) / (2*Y t)

lemma wt_tangent (t : Mark r) :
    Weight r 1 (fun g ↦ tangent (t.act g)) := by
  have u : Weight r 0 (fun _ ↦ 2) := by simpa using Weight.rat (N := r) 2
  have v : Weight r 0 (fun _ ↦ 3) := by simpa using Weight.rat (N := r) 3
  exact ((v.mul ((wt_X t).pow 2)).add (wt_A.lift_const r)).div (u.mul (wt_Y t))

variable {t : Mark r} (h : 4 ≤ addOrderOf t)

include h in lemma tangent_spec (τ) : (tangent t).Spec τ
    ((3*X t τ ^ 2 + A τ) / (2*Y t τ)) :=
  (((Mer.Spec.ofNat _).mul ((hol_X t τ).spec.pow _)).add (hol_A τ).spec).div
    ((Mer.Spec.ofNat _).mul (hol_Y t τ).spec)
    (mul_ne_zero (by norm_num) (Y_nz (by omega) τ))

include h in lemma hol_tangent : (tangent t).Hol := fun τ ↦ (tangent_spec h τ).reg


lemma add_mark {i j : Mark r} (hi : i ≠ 0) (hj : j ≠ 0)
    (k : i+j ≠ 0) (τ : ℍ) :
    let s := (short τ).toAffine.slope (X i τ) (X j τ) (Y i τ) (Y j τ)
    X (i+j) τ = s^2 - X i τ - X j τ ∧
    Y (i+j) τ = s * (X i τ - X (i+j) τ) - Y i τ := by
  have e := (mark τ r).map_add i j
  rw [mark_eq k,mark_eq hi,mark_eq hj] at e
  by_cases p : X i τ = X j τ ∧ Y i τ = (short τ).toAffine.negY (X j τ) (Y j τ)
  · rw [Affine.Point.add_of_Y_eq p.1 p.2] at e; cases e
  rw [Affine.Point.add_some p,Affine.Point.some.injEq] at e
  rw [e.1,e.2]
  simp [Affine.addX,Affine.addY,Affine.negAddY,Affine.negY]
  ring

include h

lemma double_mark (τ : ℍ) :
    X (t+t) τ = tangent t τ ^ 2 - X t τ - X t τ ∧
    Y (t+t) τ = tangent t τ * (X t τ - X (t+t) τ) - Y t τ := by
  have tn : t ≠ 0 := by rintro rfl; simp at h
  have ne : Y t τ ≠ (short τ).toAffine.negY (X t τ) (Y t τ) := by
    simp [Affine.negY]; exact fun e ↦ Y_nz (t := t) (by omega) τ (by linear_combination e/2)
  have eq : (short τ).toAffine.slope (X t τ) (X t τ) (Y t τ) (Y t τ) = tangent t τ := by
    rw [Affine.slope_of_Y_ne rfl ne,(tangent_spec h τ).eq]
    simp [Affine.negY,two_mul]

  rw [← eq]
  exact add_mark tn tn (double_ne (by omega)) τ

lemma gauge_mul (τ : ℍ) :
    gauge t τ * (X t τ - X (t+t) τ) = 2*Y t τ := by
  rw [(gauge_spec h τ).eq,div_mul_cancel₀ _ (X_double h τ)]

lemma four (hf : (4:ℕ) • t = 0) (τ : ℍ) : 2 * tangent t τ = gauge t τ := by
  have z := (Y_zero (t+t) τ).mpr (by simpa only [show (4:ℕ) = 2*2 from rfl,mul_smul,two_smul] using hf)
  apply mul_right_cancel₀ (X_double h τ)
  linear_combination -2 * ((double_mark h τ).2 - z) - gauge_mul h τ


lemma five (hf : (5:ℕ) • t = 0) (τ : ℍ) :
    gauge t τ ^ 2 - 2 * tangent t τ * gauge t τ = X (t+t) τ - X t τ := by
  have tn : t ≠ 0 := by rintro rfl; simp at h
  have un : t+t ≠ 0 := double_ne (by omega)
  have e : t+(t+t) = -(t+t) := by
    rw [← add_eq_zero_iff_eq_neg]
    convert hf using 1
    abel
  have k : t+(t+t) ≠ 0 := by rw [e]; exact neg_ne_zero.mpr un
  have p := (add_mark tn un k τ).1
  rw [(X_fiber k un τ).mpr (.inr e),Affine.slope_of_X_ne (sub_ne_zero.mp (X_double h τ))] at p
  have sec : (Y t τ - Y (t+t) τ)/(X t τ - X (t+t) τ) = gauge t τ - tangent t τ := by
    rw [div_eq_iff (X_double h τ)]
    linear_combination -(double_mark h τ).2 - gauge_mul h τ
  rw [sec] at p
  linear_combination - p + (double_mark h τ).1

end


variable {N : ℕ} [NeZero N]

private def rawX (t : Mark r) (i : Mark N) : Mer :=
  (X i - X t) / gauge t ^ 2

private def rawY (t : Mark r) (i : Mark N) : Mer :=
  (Y i - Y t - tangent t * (X i - X t)) / gauge t ^ 3

private def Mixed (u : Mark r → Mark N → Mer) :=
  ∀ (t : Mark r) (i : Mark N), Weight (r*N) 0
    (fun g ↦ u (t.act (GL2.map (ZMod.castHom (dvd_mul_right ..) _) g))
      (i.act (GL2.map (ZMod.castHom (dvd_mul_left ..) _) g)))

private lemma wx : Mixed (rawX (r := r) (N := N)) := fun t i ↦
  (((wt_X i).lift _).sub ((wt_X t).lift _)).div (((wt_gauge t).lift _).pow 2)

private lemma wy : Mixed (rawY (r := r) (N := N)) := fun t i ↦
  ((((wt_Y i).lift _).sub ((wt_Y t).lift _)).sub (((wt_tangent t).lift _).mul
    (((wt_X i).lift _).sub ((wt_X t).lift _)))).div (((wt_gauge t).lift _).pow 3)


variable (t : Mark r) (i : Mark N)

section
variable {u : Mark r → Mark N → Mer}

private def packet (h : Mixed u) (t : Mark r) (i : Mark N) : F := (h t i).toF 1

private lemma mer_packet (h : Mixed u) : (packet h t i).mer = u t i := by
  simp [packet]

private lemma slash (h : Mixed u) (γ) :
    F.slash (GQ.int γ) (packet h t i) =
      packet h (t.act (red r γ)) (i.act (red N γ)) := by
  apply F.ext
  rw [mer_packet,packet,Weight.slash_toF,Weight.mer_toF,one_mul,cast_red,cast_red]

private lemma gal (h : Mixed u) (σ) :
    F.gal σ (packet h t i) =
      packet h (t.act (dmat r σ)) (i.act (dmat N σ)) := by
  apply F.ext
  rw [mer_packet,packet,Weight.gal_toF,Weight.mer_toF,one_mul,cast_dmat,cast_dmat]

end

public section

def cardX := packet wx t i
def cardY := packet wy t i
@[expose] def cardT := cardX t (t+t)


lemma cardX_slash (γ) :
    F.slash (GQ.int γ) (cardX t i) = cardX (t.act (red r γ)) (i.act (red N γ)) :=
  slash t i wx γ

lemma cardY_slash (γ) :
    F.slash (GQ.int γ) (cardY t i) = cardY (t.act (red r γ)) (i.act (red N γ)) :=
  slash t i wy γ

lemma cardT_slash (γ) :
    F.slash (GQ.int γ) (cardT t) = cardT (t.act (red r γ)) := by
  rw [cardT,cardT,cardX_slash,Mark.act_add]

lemma cardX_gal (σ) :
    F.gal σ (cardX t i) = cardX (t.act (dmat r σ)) (i.act (dmat N σ)) :=
  gal t i wx σ

lemma cardY_gal (σ) :
    F.gal σ (cardY t i) = cardY (t.act (dmat r σ)) (i.act (dmat N σ)) :=
  gal t i wy σ

lemma cardT_gal (σ) :
    F.gal σ (cardT t) = cardT (t.act (dmat r σ)) := by
  rw [cardT,cardT,cardX_gal,Mark.act_add]

variable {t} (h : 4 ≤ addOrderOf t)
include h

lemma cardX_spec (τ) :
    (cardX t i).mer.Spec τ ((X i τ - X t τ)/gauge t τ ^ 2) := by
  rw [cardX,mer_packet]
  exact ((hol_X i τ).spec.sub (hol_X t τ).spec).div ((hol_gauge h τ).spec.pow _)
    (pow_ne_zero _ (gauge_nz h τ))

lemma cardY_spec (τ) :
    (cardY t i).mer.Spec τ ((Y i τ - Y t τ - tangent t τ * (X i τ - X t τ))/gauge t τ ^ 3) := by
  rw [cardY,mer_packet]
  exact (((hol_Y i τ).spec.sub (hol_Y t τ).spec).sub ((hol_tangent h τ).spec.mul
    ((hol_X i τ).spec.sub (hol_X t τ).spec))).div ((hol_gauge h τ).spec.pow _)
    (pow_ne_zero _ (gauge_nz h τ))


lemma cardX_hol : (cardX t i).Hol := fun τ ↦ (cardX_spec i h τ).reg
lemma cardY_hol : (cardY t i).Hol := fun τ ↦ (cardY_spec i h τ).reg
lemma cardT_hol : (cardT t).Hol := cardX_hol _ h

lemma readX (τ) : X i τ = gauge t τ ^ 2 * (cardX t i).mer τ + X t τ := by
  rw [(cardX_spec i h τ).eq,mul_div_cancel₀ _ (pow_ne_zero _ (gauge_nz h τ)),sub_add_cancel]

lemma readY (τ) : Y i τ = gauge t τ ^ 3 * (cardY t i).mer τ +
    gauge t τ ^ 2 * tangent t τ * (cardX t i).mer τ + Y t τ := by
  rw [(cardY_spec i h τ).eq,mul_div_cancel₀ _ (pow_ne_zero _ (gauge_nz h τ))]
  linear_combination tangent t τ * readX i h τ

@[expose] def change (h : 4 ≤ addOrderOf t) (τ : ℍ) : VariableChange ℂ :=
  ⟨Units.mk0 (gauge t τ) (gauge_nz h τ), X t τ, tangent t τ, Y t τ⟩


lemma normalized (τ) :
    change h τ • short τ = ⟨2 * tangent t τ / gauge t τ,
      -(cardT t).mer τ, -(cardT t).mer τ, 0, 0⟩ := by
  have nz := gauge_nz h τ
  ext
  · simp [variableChange_a₁,change,div_eq_inv_mul]
  · simp [variableChange_a₂,change,cardT,(cardX_spec _ h τ).eq,(double_mark h τ).1]
    ring
  · simp [variableChange_a₃,change,cardT,(cardX_spec _ h τ).eq]
    field_simp
    linear_combination -(gauge_mul h τ)
  · simp [variableChange_a₄,change,nz]
    rw [(tangent_spec h τ).eq]
    have yn := Y_nz (t := t) (by omega) τ
    field_simp; ring
  · simp [variableChange_a₆,change,nz]
    have t0 : t ≠ 0 := by rintro rfl; simp at h
    rw [X_apply,Y_apply]
    linear_combination -(cubic (τ := τ) (mt loc_mem.mp t0))


lemma norm_four (hf : (4:ℕ) • t = 0) (τ) :
    2 * tangent t τ / gauge t τ = 1 := by
  rw [four h hf,div_self (gauge_nz h τ)]

lemma norm_five (hf : (5:ℕ) • t = 0) (τ) :
    2 * tangent t τ / gauge t τ = 1 - (cardT t).mer τ := by
  rw [cardT,(cardX_spec _ h τ).eq]
  have nz := gauge_nz h τ
  field_simp
  linear_combination -(five h hf τ)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
