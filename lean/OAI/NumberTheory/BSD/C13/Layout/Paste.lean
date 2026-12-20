module

public import OAI.NumberTheory.BSD.C13.Layout

/-!
# Layout coefficients

Writing diagonal and centered widths in layout coordinates as
`Split.diag` and `Split.center`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C13

section Vertical
variable (X : Case) {d : ℕ}

def yEquiv (d : ℕ) : (yScope X d) ≃ Fin d :=
  (Equiv.ofBijective
    (fun i : Fin d => (⟨y X i, y_mem X i⟩ : yScope X d))
    (by
      refine ⟨fun _ _ h => y_injective X (congrArg Subtype.val h), ?_⟩
      rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
      exact ⟨i, rfl⟩)).symm

@[simp] theorem y_yEquiv (j : yScope X d) : y X (yEquiv X d j) = j :=
  congrArg Subtype.val ((yEquiv X d).symm_apply_apply j)

@[simp] theorem yEquiv_y (i : Fin d) :
    yEquiv X d ⟨y X i, y_mem X i⟩ = i := (yEquiv X d).apply_symm_apply i

@[simp] theorem yEquiv_symm (i : Fin d) :
    ((yEquiv X d).symm i : Axis) = y X i := rfl

@[to_additive] theorem prod_yScope {M : Type*} [CommMonoid M] (f : Axis → M) :
    ∏ j ∈ yScope X d, f j = ∏ i : Fin d, f (y X i) :=
  Finset.prod_image (y_injective X).injOn

def vPaste {β : Type*} [Zero β] (f : Fin d → β) : Axis → β :=
  Function.extend (y X) f 0

@[simp] theorem vPaste_y {β : Type*} [Zero β] (f : Fin d → β) (i : Fin d) :
    vPaste X f (y X i) = f i := (y_injective X).extend_apply _ _ _

theorem vPositive_iff (a : Fin d → ℚ) :
    (vSplit X d).Positive (vPaste X a) ↔ ∀ i, 0 < a i := by
  simp [Split.Positive, vSplit_m, mem_yScope]

theorem vVol_eq (a : Fin d → ℚ) :
    (vSplit X d).vol (vPaste X a) = ∏ i, (a i : ℝ) := by
  simp [Split.vol, vSplit_m, prod_yScope]

def vShift (t : Fin d → ℚ) : Axis → MarkRow :=
  vPaste X (fun i => t i • (lam X).row)

@[simp] theorem vShift_y (t : Fin d → ℚ) (i : Fin d) :
    vShift X t (y X i) = t i • (lam X).row := by simp [vShift]

theorem vWidth_eq (a t : Fin d → ℚ) :
    vWidth X a t = (vSplit X d).center (vPaste X a) (vShift X t) := by
  simp [vWidth, Split.center, vSplit_m, sum_yScope]

theorem vWidth_zero_eq (a : Fin d → ℚ) :
    vWidth X a 0 = (vSplit X d).diag (vPaste X a) := by
  simp [vWidth, Split.diag, vSplit_m, sum_yScope]

theorem v_diag (a : Axis → ℚ) :
    (vSplit X d).diag a = vWidth X (d := d) (a ∘ y X) 0 := by
  simp [vWidth, Split.diag, vSplit_m, sum_yScope]

end Vertical

namespace Layout
variable {X : Case} {d : ℕ} (L : Layout X d)

def zEquiv : L.zScope ≃ Fin d :=
  (Equiv.ofBijective
    (fun i : Fin d => (⟨L.z i, L.z_mem i⟩ : L.zScope))
    (by
      refine ⟨fun _ _ h => L.z_injective (congrArg Subtype.val h), ?_⟩
      rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := L.mem_zScope.mp hj
      exact ⟨i, rfl⟩)).symm

@[simp] theorem z_zEquiv (j : L.zScope) : L.z (L.zEquiv j) = j :=
  congrArg Subtype.val (L.zEquiv.symm_apply_apply j)

@[simp] theorem zEquiv_z (i : Fin d) :
    L.zEquiv ⟨L.z i, L.z_mem i⟩ = i := L.zEquiv.apply_symm_apply i

@[simp] theorem zEquiv_symm (i : Fin d) :
    (L.zEquiv.symm i : Axis) = L.z i := rfl

@[to_additive] theorem prod_zScope {M : Type*} [CommMonoid M] (f : Axis → M) :
    ∏ j ∈ L.zScope, f j = ∏ i, f (L.z i) := by
  rw [L.zScope_eq, Finset.prod_image L.z_injective.injOn]

def hPaste {β : Type*} [Zero β] (f : Fin d → β) : Axis → β :=
  Function.extend L.z f 0

@[simp] theorem hPaste_z {β : Type*} [Zero β] (f : Fin d → β) (i : Fin d) :
    L.hPaste f (L.z i) = f i := L.z_injective.extend_apply _ _ _

theorem hPositive_iff (c : Fin d → ℚ) :
    L.hSplit.Positive (L.hPaste c) ↔ ∀ i, 0 < c i := by
  simp [Split.Positive, hSplit_m, L.mem_zScope]

theorem hVol_eq (c : Fin d → ℚ) :
    L.hSplit.vol (L.hPaste c) = ∏ i, (c i : ℝ) := by
  simp [Split.vol, hSplit_m, prod_zScope]

def hShift (t : Fin d → ℚ) : Axis → MarkRow :=
  L.hPaste (fun i => t i • (L.mu i).row)

@[simp] theorem hShift_z (t : Fin d → ℚ) (i : Fin d) :
    L.hShift t (L.z i) = t i • (L.mu i).row := by simp [hShift]

theorem hWidth_center (c t : Fin d → ℚ) :
    L.hWidth c t = L.hSplit.center (L.hPaste c) (L.hShift t) := by
  simp [L.hWidth_eq, Split.center, hSplit_m, sum_zScope]

theorem hWidth_zero_eq (c : Fin d → ℚ) :
    L.hWidth c 0 = L.hSplit.diag (L.hPaste c) := by
  simp [L.hWidth_eq, Split.diag, hSplit_m, sum_zScope]

theorem h_diag (c : Axis → ℚ) :
    L.hSplit.diag c = L.hWidth (c ∘ L.z) 0 := by
  simp [L.hWidth_eq, Split.diag, hSplit_m, sum_zScope]

theorem stage_diag (a : Axis → ℚ) :
    L.stageSplit.diag a = (vSplit X d).diag a := rfl

theorem total_diag (b : Axis → ℚ) :
    L.totalSplit.diag b = (vSplit X d).diag b + L.hSplit.diag b :=
  Finset.sum_union L.parts_markers.disj

theorem coef_y (a c : Fin d → ℚ) (i : Fin d) :
    L.pairs.coef a c (y X i) = a i := L.pairs.coef_y a c i

theorem coef_z (a c : Fin d → ℚ) (i : Fin d) :
    L.pairs.coef a c (L.z i) = c i := L.pairs.coef_z a c i

theorem shift_y (t : Fin d → ℚ) (i : Fin d) :
    L.pairs.shift t (y X i) = t i • (lam X).row := L.pairs.shift_y t i

theorem shift_z (t : Fin d → ℚ) (i : Fin d) :
    L.pairs.shift t (L.z i) = t i • (L.mu i).row := L.pairs.shift_z t i

theorem center_eq (a c t : Fin d → ℚ) :
    L.pairs.center a c t = vWidth X a t + L.hWidth c t := by
  unfold Pairs.center Split.center
  rw [totalSplit_m, markers, Finset.sum_union L.parts_markers.disj]
  simp_rw [sum_yScope, sum_zScope, coef_y, coef_z, shift_y, shift_z]
  rw [vWidth, L.hWidth_eq]
end Layout

end OAI.NumberTheory.BSD.C13
