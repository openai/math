module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-!
# Positive definite forms

Pullback and invertibility criteria, openness and quantitative domination.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open Filter Topology

variable {ι κ : Type}

namespace HMat

variable {A B : HMat ι} {M : QMat ι κ}

theorem isFullCol_of_posDef_pull (h : (A.pull M).PosDef) : M.IsFullCol := by
  intro x hx
  by_contra hn
  have := h hn
  rw [pull_quad, hx, quad_zero] at this
  exact (lt_irrefl _ this)

theorem PosDef.pull (h : A.PosDef) (hm : M.IsFullCol) : (A.pull M).PosDef := by
  intro x hx
  rw [pull_quad]
  exact h (mt (hm x) hx)

theorem PosDef.pull_iff (h : A.PosDef) :
    (A.pull M).PosDef ↔ M.IsFullCol :=
  ⟨isFullCol_of_posDef_pull, h.pull⟩

theorem PosDef.push (h : A.PosDef) {N : QMat κ ι} (hn : N.IsFullRow) :
    (A.push N).PosDef := by
  rw [← pull_adj]; exact h.pull hn.adj

theorem PosDef.select (h : A.PosDef) [Finite κ] {f : κ → ι}
    (hf : Function.Injective f) : (A.select f).PosDef := by
  apply h.push
  intro x hx
  rw [← QMat.mul_one x, ← QMat.select_mul_adj hf, ← QMat.mul_assoc, hx, QMat.zero_mul]

theorem posDef_sq_iff : M.sq.PosDef ↔ M.IsFullCol := by
  constructor
  · intro h x hx
    by_contra hn
    have := h hn
    simp [hx] at this
  · intro h x hx
    rw [QMat.sq_quad]
    exact pow_pos (norm_pos_iff.mpr (mt (h x) hx)) _

theorem posDef_cov_iff : M.cov.PosDef ↔ M.IsFullRow := by
  rw [← QMat.sq_adj, posDef_sq_iff, QMat.isFullCol_adj]

theorem posDef_iff_nonneg_and_isFullCol :
    A.PosDef ↔ 0 ≤ A ∧ A.mat.IsFullCol := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun x hx => ?_⟩
    by_contra hn
    exact (h hn).ne' ((quad_eq_zero h.nonneg).mpr hx)
  · rintro ⟨ha, hc⟩ x hx
    exact (quad_nonneg ha x).lt_of_ne fun e =>
      hx (hc x ((quad_eq_zero ha).mp e.symm))

theorem PosDef.convex_combo (ha : A.PosDef) (hb : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) :
    (s • A + t • B).PosDef := by
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [zero_smul, zero_add]
    exact hb.smul (by simpa using hst)
  exact (ha.smul h).of_le (le_add_of_nonneg_right (smul_nonneg ht hb.nonneg))

theorem convex_posDef : Convex ℝ {A : HMat ι | A.PosDef} :=
  fun _ ha _ hb _ _ hs ht h => PosDef.convex_combo ha hb hs ht (h.symm ▸ zero_lt_one)

section Finite

variable [Finite ι]

theorem posDef_iff_nonneg_and_isUnit :
    A.PosDef ↔ 0 ≤ A ∧ IsUnit A.mat := by
  rw [posDef_iff_nonneg_and_isFullCol, QMat.isUnit_iff_isFullCol]

theorem posDef_iff_nonneg_and_det_pos :
    A.PosDef ↔ 0 ≤ A ∧ 0 < A.det := by
  rw [posDef_iff_nonneg_and_isUnit, det_pos]

theorem pull_inv (h : IsUnit A.mat) : A.pull A⁻¹.mat = A⁻¹ := by
  apply ext
  rw [mat_pull, adj_mat, mat_inv, QMat.inv_mul h, QMat.one_mul]

theorem PosDef.inv (h : A.PosDef) : A⁻¹.PosDef := by
  rw [← pull_inv h.isUnit]
  exact h.pull (QMat.isUnit_iff_isFullCol.mp (QMat.isUnit_inv h.isUnit))

open scoped RealInnerProductSpace

theorem PosDef.inner_sq_le (h : A.PosDef) (x y : QCol ι) :
    ⟪x, y⟫ ^ 2 ≤ A.quad x * A⁻¹.quad y := by
  rw [← pull_inv h.isUnit, pull_quad]
  simpa only [← QMat.mul_assoc, h.mul_inv, QMat.one_mul] using
    inner_mul_sq_le h.nonneg x (A⁻¹.mat * y)

/-- Young inequality in dual positive forms. -/
theorem PosDef.two_inner_le (h : A.PosDef) (x y : QCol ι) :
    2 * ⟪x, y⟫ ≤ A.quad x + A⁻¹.quad y := by
  have hx := quad_nonneg h.nonneg x
  have hy := quad_nonneg h.inv.nonneg y
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  linarith only [h.inner_sq_le x y, sq_nonneg (A.quad x - A⁻¹.quad y)]

theorem PosDef.inv_le_iff (h : A.PosDef) :
    A⁻¹ ≤ B ↔ ∀ x y, 2 * ⟪x, y⟫ ≤ A.quad x + B.quad y := by
  constructor
  · exact fun hb x y => (h.two_inner_le x y).trans
      (add_le_add (le_refl _) (hb y))
  intro hb y
  have e := hb (A⁻¹.mat * y) y
  rw [← pull_quad, pull_inv h.isUnit, real_inner_comm, ← quad_eq_inner] at e
  linarith only [e]

theorem PosDef.inv_anti (ha : A.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  rw [(ha.of_le hab).inv_le_iff]
  exact fun x y => (ha.two_inner_le x y).trans
    (add_le_add (hab x) (le_refl _))

theorem PosDef.inv_norm_lower (h : A.PosDef) :
    (‖A⁻¹‖ + 1)⁻¹ • (1 : HMat ι) ≤ A := by
  intro x
  rw [smul_quad, one_quad, inv_mul_le_iff₀ (by positivity)]
  by_cases hx : x = 0
  · simp [hx]
  have hy : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = ⟪x, x⟫ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
    _ ≤ A.quad x * A⁻¹.quad x := h.inner_sq_le _ _
    _ ≤ A.quad x * ((‖A⁻¹‖ + 1) * ‖x‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (quad_nonneg h.nonneg _)
      rw [add_mul, one_mul]
      exact ((le_abs_self _).trans (abs_quad_le ..)).trans (le_add_of_nonneg_right hy.le)
    _ = _ := by ring

theorem PosDef.exists_pos_lower (h : A.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ε • (1 : HMat ι) ≤ A :=
  ⟨_, inv_pos.mpr (by positivity), h.inv_norm_lower⟩

theorem PosDef.exists_rat_pos_lower (h : A.PosDef) :
    ∃ ε : ℚ, 0 < ε ∧ ε • (1 : HMat ι) ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, le_trans ?_ hle⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_le_smul_of_nonneg_right hqr.le zero_le_one

theorem isOpen_posDef : IsOpen {A : HMat ι | A.PosDef} := by
  apply Metric.isOpen_iff.mpr
  intro A h
  obtain ⟨r, hr, hle⟩ := PosDef.exists_pos_lower h
  refine ⟨r, hr, fun B hB => ?_⟩
  have h' : 0 < r - ‖A-B‖ := by
    rw [sub_pos, ← dist_eq_norm, dist_comm]; exact hB
  refine (posDef_one.smul h').of_le ?_
  rw [sub_smul, sub_le_iff_le_add]
  exact hle.trans (le_add_norm A B)

theorem PosDef.eventually (h : A.PosDef) : ∀ᶠ B in 𝓝 A, B.PosDef :=
  isOpen_posDef.mem_nhds h

theorem PosDef.exists_le_smul (h : A.PosDef) (B : HMat ι) :
    ∃ t : ℝ, 0 < t ∧ B ≤ t • A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower
  let t := (‖B‖ + 1) / r
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, (le_norm_smul_one B).trans ?_⟩
  refine le_trans ?_ (smul_le_smul_of_nonneg_left hle ht.le)
  rw [smul_smul, show t * r = ‖B‖ + 1 from div_mul_cancel₀ _ hr.ne']
  exact smul_le_smul_of_nonneg_right (by simp) zero_le_one

theorem posDef_add_smul_one (h : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : HMat ι)).PosDef :=
  (posDef_one.smul ht).of_le (le_add_of_nonneg_left h)

theorem closure_posDef :
    closure {A : HMat ι | A.PosDef} = Set.Ici 0 := by
  refine le_antisymm (closure_minimal (fun _ h => PosDef.nonneg h) isClosed_Ici) ?_
  intro A hA
  have t : Tendsto (fun t : ℝ => A + t • (1 : HMat ι)) (𝓝[>] 0) (𝓝 A) := by
    have c : Continuous (fun t : ℝ => A + t • (1 : HMat ι)) := by fun_prop
    simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact mem_closure_of_tendsto t
    (eventually_nhdsWithin_of_forall fun _ ht => posDef_add_smul_one hA ht)

theorem interior_nonneg :
    interior (Set.Ici (0 : HMat ι)) = {A | A.PosDef} := by
  refine le_antisymm ?_ (interior_maximal (fun _ h => PosDef.nonneg h) isOpen_posDef)
  intro A h
  have c : Continuous (fun t : ℝ => A - t • (1 : HMat ι)) := by fun_prop
  have t : Tendsto (fun t : ℝ => A - t • (1 : HMat ι)) (𝓝[>] 0) (𝓝 A) := by
    simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨r, hr, hle⟩ :=
    ((eventually_mem_nhdsWithin).and (t.eventually (mem_interior_iff_mem_nhds.mp h))).exists
  exact (posDef_one.smul hr).of_le (sub_nonneg.mp hle)

/-! #### Continuity of inversion -/

theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.continuousAt_inv {M : QMat ι ι} (h : IsUnit M) :
    ContinuousAt Inv.inv M :=
  NormedRing.inverse_continuousAt h.unit

theorem continuousAt_inv (h : IsUnit A.mat) : ContinuousAt Inv.inv A :=
  tendsto_iff_mat.mpr ((QMat.continuousAt_inv h).tendsto.comp continuous_mat.continuousAt)

theorem PosDef.continuousAt_inv (h : A.PosDef) : ContinuousAt Inv.inv A :=
  HMat.continuousAt_inv h.isUnit

end Finite

section PosDefOn

variable {s : Finset ι}

theorem isOpen_posDefOn (s : Finset ι) :
    IsOpen {A : HMat ι | A.PosDefOn s} := by
  simp_rw [← posDef_restr_iff]
  exact isOpen_posDef.preimage (continuous_restr s)

theorem PosDefOn.eventually (h : A.PosDefOn s) :
    ∀ᶠ B in 𝓝 A, B.PosDefOn s :=
  (isOpen_posDefOn s).mem_nhds h

theorem PosDefOn.exists_pos_lower (h : A.PosDefOn s) (ha : A.On s) :
    ∃ ε : ℝ, 0 < ε ∧ ε • diagId s ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.restr.exists_pos_lower
  refine ⟨r, hr, ((on_diagId _).smul r).restr_le_restr_iff ha |>.mp ?_⟩
  rw [smul_restr, restr_diagId]
  exact hle

theorem posDefOn_iff_exists_pos_lower (ha : A.On s) :
    A.PosDefOn s ↔ ∃ ε : ℝ, 0 < ε ∧ ε • diagId s ≤ A :=
  ⟨fun h => h.exists_pos_lower ha, fun ⟨_, hr, hle⟩ =>
    ((posDefOn_diagId _).smul hr).of_le hle⟩

theorem PosDefOn.exists_rat_pos_lower (h : A.PosDefOn s) (ha : A.On s) :
    ∃ ε : ℚ, 0 < ε ∧ ε • diagId s ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower ha
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, le_trans ?_ hle⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_le_smul_of_nonneg_right hqr.le (diagId_nonneg _)

theorem posDefOn_iff_exists_rat_pos_lower (ha : A.On s) :
    A.PosDefOn s ↔ ∃ ε : ℚ, 0 < ε ∧ ε • diagId s ≤ A :=
  ⟨fun h => h.exists_rat_pos_lower ha, fun ⟨_, hr, hle⟩ =>
    ((posDefOn_diagId _).rat_smul hr).of_le hle⟩

theorem PosDefOn.exists_sub_rat_smul (h : A.PosDefOn s) (B : HMat ι) :
    ∃ ε : ℚ, 0 < ε ∧ (A - ε • B).PosDefOn s := by
  have c : Continuous (fun t : ℝ => A - t • B) := by fun_prop
  have t : Tendsto (fun t : ℝ => A - t • B) (𝓝 0) (𝓝 A) := by
    simpa using (c.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp (t.eventually h.eventually)
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hs (by rwa [Real.dist_eq, sub_zero, abs_of_pos hq])

theorem PosDefOn.exists_le_rat_smul (h : A.PosDefOn s) (ha : A.On s) (hb : B.On s) :
    ∃ t : ℚ, 0 < t ∧ B ≤ t • A := by
  obtain ⟨r, hr, hle⟩ := h.restr.exists_le_smul (B.restr s)
  obtain ⟨q, hq⟩ := exists_rat_gt r
  refine ⟨q, by exact_mod_cast hr.trans hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← hb.restr_le_restr_iff (ha.smul _), smul_restr]
  exact hle.trans (smul_le_smul_of_nonneg_right hq.le h.restr.nonneg)

theorem posDefOn_add_smul_diagId (h : 0 ≤ A) (s : Finset ι) {t : ℝ} (ht : 0 < t) :
    (A + t • diagId s).PosDefOn s :=
  ((posDefOn_diagId _).smul ht).of_le (le_add_of_nonneg_left h)

end PosDefOn

end HMat
end OAI.NumberTheory.BSD.RADCOM
