module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Uniform

/-!
# Marked coordinates as weight packets
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
open UpperHalfPlane Filter Topology Auto WeierstrassCurve
open scoped LaurentSeries MatrixGroups

variable {N : ℕ} [NeZero N] {t u : Mark N}


def X (t : Mark N) : Mer := Mer.ofHol (fun τ ↦ x τ (loc t τ)) fun τ ↦ by
  rcases eq_or_ne t 0 with rfl|hne
  · exact analyticAt_const.congr (.of_forall fun _ ↦ (x_zero (loc_mem.mpr rfl)).symm)
  · have h := analytic_loc t τ
    have k := joint_x (τ := τ) (z := loc t τ) (mt loc_mem.mp hne)
    exact (k.comp_of_eq (analyticAt_id.prod h) (by simp) : _)

lemma hol_X (t : Mark N) : (X t).Hol := Mer.hol_ofHol _ _
lemma X_apply (t : Mark N) (τ) : X t τ = x τ (loc t τ) := by rfl

def Y (t : Mark N) : Mer := Mer.ofHol (fun τ ↦ y τ (loc t τ)) fun τ ↦ by
  rcases eq_or_ne t 0 with rfl|hne
  · exact analyticAt_const.congr (.of_forall fun _ ↦ (y_zero (loc_mem.mpr rfl)).symm)
  · have h := analytic_loc t τ
    have k := joint_y (τ := τ) (z := loc t τ) (mt loc_mem.mp hne)
    exact (k.comp_of_eq (analyticAt_id.prod h) (by simp) : _)

lemma hol_Y (t : Mark N) : (Y t).Hol := Mer.hol_ofHol _ _
lemma Y_apply (t : Mark N) (τ) : Y t τ = y τ (loc t τ) := by rfl


lemma nonsingular_mark (ht : t ≠ 0) (τ) :
    (short τ).toAffine.Nonsingular (X t τ) (Y t τ) :=
  nonsingular (mt loc_mem.mp ht)

lemma mark_eq (ht : t ≠ 0) (τ) :
    mark τ N t = .some (X t τ) (Y t τ) (nonsingular_mark ht τ) :=
  point_eq (mt loc_mem.mp ht)

lemma X_fiber (ht : t ≠ 0) (hu : u ≠ 0) (τ) :
    X t τ = X u τ ↔ t = u ∨ t = -u := by
  rw [Affine.Point.X_eq_iff (h₁ := nonsingular_mark ht τ) (h₂ := nonsingular_mark hu τ),
    ← mark_eq ht,← mark_eq hu,← map_neg,(mark_injective _ _).eq_iff,(mark_injective _ _).eq_iff]

lemma Y_zero (t : Mark N) (τ) : Y t τ = 0 ↔ t+t = 0 := by
  rw [Y_apply,y_zero_iff,← point_zero,map_add,← mark_loc,← map_add,mark_zero]


lemma X_q (t : Mark N) :
    ∃ s, (X t).HasQ N s ∧ 0 ≤ s.orderTop ∧
      ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * s.coeff i) := by
  obtain ⟨_,h,-,i⟩ := series_x N
  exact ⟨_,⟨NeZero.pos _,h t⟩,i t⟩

lemma X_slash (t : Mark N) (γ : SL(2,ℤ)) (τ) :
    X t (γ • τ) = den γ τ ^ 2 * X (t.act (red N γ)) τ := by
  rw [X_apply,X_apply,x_eq (loc_slash t γ τ),x_slash]

lemma wt_X (t : Mark N) : Weight N 2 (fun g ↦ X (t.act g)) := by
  refine Weight.of_apply (fun _ ↦ hol_X _) ?_ ?_
  · intros; rw [X_slash,Mark.act_mul,zpow_ofNat]
  · obtain ⟨_,h,e,-⟩ := series_x N
    intro g σ
    exact ⟨_,⟨NeZero.pos _,h _⟩,by rw [e,Mark.act_mul]; exact ⟨NeZero.pos _,h _⟩⟩

lemma Y_q (t : Mark N) :
    ∃ s, (Y t).HasQ N s ∧ 0 ≤ s.orderTop ∧
      ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * s.coeff i) := by
  obtain ⟨_,h,-,i⟩ := series_y N
  exact ⟨_,⟨NeZero.pos _,h t⟩,i t⟩

lemma Y_slash (t : Mark N) (γ : SL(2,ℤ)) (τ) :
    Y t (γ • τ) = den γ τ ^ 3 * Y (t.act (red N γ)) τ := by
  rw [Y_apply,Y_apply,y_eq (loc_slash t γ τ),y_slash]

lemma wt_Y (t : Mark N) : Weight N 3 (fun g ↦ Y (t.act g)) := by
  refine Weight.of_apply (fun _ ↦ hol_Y _) ?_ ?_
  · intros; rw [Y_slash,Mark.act_mul,zpow_ofNat]
  · obtain ⟨_,h,e,-⟩ := series_y N
    intro g σ
    exact ⟨_,⟨NeZero.pos _,h _⟩,by rw [e,Mark.act_mul]; exact ⟨NeZero.pos _,h _⟩⟩


/-- A useful nonvanishing weight one form indexed by marks of order
at least 4. (Factor of 2 for compatibility with Tate normal form.) -/
@[expose] def gauge (t : Mark N) : Mer := 2 * Y t / (X t - X (t+t))

lemma wt_gauge (t : Mark N) : Weight N 1 (fun g ↦ gauge (t.act g)) := by
  have w : Weight N 0 (fun _ ↦ 2) := by simpa using Weight.rat (N := N) 2
  exact ((w.mul (wt_Y t)).div ((wt_X t).sub (wt_X (t+t)))).congr'
    (fun _ ↦ by rw [gauge,Mark.act_add])

omit [NeZero N] in
lemma order_act (t : Mark N) (g) : addOrderOf (t.act g) = addOrderOf t :=
  (Mark.acting g).addOrderOf_eq t

@[expose] def unitRow (N : ℕ) (i : Fin 2) : Mark N := (1 : GL2 (ZMod N)) i

omit [NeZero N] in
lemma act_unitRow (g : GL2 (ZMod N)) (i) : (unitRow N i).act g = g i := by
  rw [unitRow,Mark.row_act,one_mul]

lemma order_unitRow (i) : addOrderOf (unitRow N i) = N := by
  refine (addOrderOf_eq_iff (NeZero.pos _)).mpr ⟨?_,?_⟩
  · funext; simp [nsmul_eq_mul]
  · intro m hm hp h
    have k : (m : ZMod N) = 0 := by simpa [unitRow,nsmul_eq_mul] using congrFun h i
    exact hm.not_ge (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp k))

lemma order_row (g : GL2 (ZMod N)) (i) : addOrderOf (g i) = N := by
  rw [← act_unitRow,order_act,order_unitRow]


omit [NeZero N] in
lemma double_ne (h : 3 ≤ addOrderOf t) : t+t ≠ 0 := fun e ↦ by
  have k := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero
    (by simpa [two_smul] : 2 • t = 0))
  omega

lemma Y_nz (h : 3 ≤ addOrderOf t) (τ) : Y t τ ≠ 0 :=
  mt (Y_zero t τ).mp (double_ne h)

lemma X_double (h : 4 ≤ addOrderOf t) (τ) : X t τ - X (t+t) τ ≠ 0 := by
  have ht : t ≠ 0 := by rintro e; simp [e] at h
  rw [sub_ne_zero,Ne,X_fiber ht (double_ne (by omega))]
  rintro (e|e)
  · exact ht (by simpa using e.symm)
  · have k := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero
      (show 3 • t = 0 by rw [show (3:ℕ) = 1+2 from rfl,add_smul,one_smul,two_smul,
        add_eq_zero_iff_eq_neg]; exact e))
    omega

lemma gauge_spec (h : 4 ≤ addOrderOf t) (τ) :
    (gauge t).Spec τ (2 * Y t τ / (X t τ - X (t+t) τ)) :=
  ((Mer.Spec.ofNat _).mul (hol_Y t τ).spec).div
    ((hol_X t τ).spec.sub (hol_X _ τ).spec) (X_double h τ)

lemma gauge_nz (h : 4 ≤ addOrderOf t) (τ) : gauge t τ ≠ 0 := by
  rw [(gauge_spec h τ).eq]
  exact div_ne_zero (mul_ne_zero (by norm_num) (Y_nz (by omega) τ)) (X_double h τ)

lemma hol_gauge (h : 4 ≤ addOrderOf t) : (gauge t).Hol := fun τ ↦ (gauge_spec h τ).reg


lemma gauge_slash (h : 4 ≤ addOrderOf t) (γ : SL(2,ℤ)) (τ) :
    gauge t (γ • τ) = den γ τ * gauge (t.act (red N γ)) τ := by
  simpa using (wt_gauge t).slash_apply (fun g ↦ hol_gauge (by rwa [order_act])) 1 γ τ

lemma wt_gaugeRow (i) :
    Weight N 1 (fun g ↦ gauge (g i)) :=
  (wt_gauge (unitRow N i)).congr' (fun _ ↦ by rw [act_unitRow])

lemma cubic_mark (ht : t ≠ 0) :
    Y t ^ 2 = X t ^ 3 + A * X t + B := by
  ext τ
  have xs := (hol_X t τ).spec
  rw [(hol_Y t τ).pow_apply,(((xs.pow 3).add ((hol_A τ).spec.mul xs)).add
    (hol_B τ).spec).eq]
  exact cubic (mt loc_mem.mp ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
