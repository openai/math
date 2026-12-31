module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Full

/-! Free domination and operations on triangular arrays, at trivial tariff. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri

variable {F R D C C' C'' T : Type} [Field F]

section Rewrite

section
omit [Field F]
variable (X : Tri F R D C) (Y : Tri F R D C')

theorem shift_cat (t : ℝ) : (X.cat Y).shift t = (X.shift t).cat (Y.shift t) :=
  Tri.ext rfl (funext fun i ↦ by cases i <;> rfl)

theorem shift_zero : X.shift 0 = X :=
  Tri.ext rfl (funext fun _ ↦ add_zero _)

theorem shift_shift (s t : ℝ) : (X.shift s).shift t = X.shift (s+t) :=
  Tri.ext rfl (funext fun _ ↦ add_assoc ..)

variable (e : R ≃ T)

theorem move_cat : (X.cat Y).move e = (X.move e).cat (Y.move e) :=
  Tri.ext (Matrix.ext fun _ j ↦ by cases j <;> rfl) rfl

theorem move_shift (t : ℝ) : (X.shift t).move e = (X.move e).shift t := rfl

theorem move_move {U : Type} (f : T ≃ U) :
    (X.move e).move f = X.move (e.trans f) := rfl

theorem move_refl : X.move (.refl _) = X := rfl

end


section
variable [CharZero F] [Fintype R] [Finite T]
variable (X : Tri F R D C) (Y : Tri F R D C') (g : MatIso R T)

theorem gate_cat : (X.cat Y).gate g = (X.gate g).cat (Y.gate g) :=
  Tri.ext (Matrix.ext fun _ j ↦ by cases j <;> rfl) rfl

theorem gate_shift (t : ℝ) : (X.shift t).gate g = (X.gate g).shift t := rfl

theorem gate_ofEquiv (e : R ≃ T) : X.gate (.ofEquiv e) = X.move e := by
  classical
  refine Tri.ext (Matrix.ext fun i j ↦ ?_) rfl
  simp [gate, row, move, reindex, MatIso.mat_ofEquiv_apply',
    apply_ite ((↑) : ℚ → F)]

end

end Rewrite

variable {X : Tri F R D C} {Y : Tri F R D C'} {Z : Tri F R D C''}

theorem Sound.move [Fintype D] [Fintype C]
    (h : X.Sound) (e : R ≃ T) : (X.move e).Sound :=
  h.reindex e _ _

theorem Full.move [Fintype C]
    (h : X.Full) (e : R ≃ T) : (X.move e).Full :=
  h.reindex e _ _


section
variable [CharZero F] [Fintype R] [Fintype D] [Fintype C] [Finite T]

omit [Fintype D] [Fintype C] in
private theorem inverse (g : MatIso R T) [DecidableEq T] :
    g.mat.map (Rat.castHom F) * g.invMat.map (Rat.castHom F) = 1 := by
  rw [← Matrix.map_mul, g.mat_inverse, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Sound.gate [Nonempty T] (h : X.Sound) (g : MatIso R T) : (X.gate g).Sound := by
  classical
  exact h.row (inverse g)

theorem Full.gate (h : X.Full) (g : MatIso R T) : (X.gate g).Full := by
  classical
  exact h.row (inverse g)
end

namespace Free

theorem trans [Fintype C'] [Fintype C''] (h : X.Free Y) (k : Y.Free Z) : X.Free Z := by
  obtain ⟨M,hm,hm'⟩ := h
  obtain ⟨N,hn,hn'⟩ := k
  refine ⟨N*M, by rw [hm,hn,Matrix.mul_assoc], fun i j h ↦ ?_⟩
  rw [Matrix.mul_apply] at h
  obtain ⟨b,-,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mul_ne_zero_iff] at h
  exact (hm' _ _ h.2).trans (hn' _ _ h.1)


theorem pick [Fintype C'] (f : C → C') (h : ∀ i j, X.mat i j = Y.mat i (f j))
    (h' : ∀ j, X.score j ≤ Y.score (f j)) : X.Free Y := by
  classical
  refine ⟨Matrix.of (fun i j ↦ if i = f j then 1 else 0),
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply,h],
    fun i j hij ↦ ?_⟩
  simp at hij
  exact hij.symm ▸ h' j

theorem same [Fintype C] {U : Tri F R D C} (h : X.mat = U.mat)
    (k : ∀ j, X.score j ≤ U.score j) : X.Free U :=
  pick id (fun _ _ ↦ by rw [h]; rfl) k

theorem refl [Fintype C] (X : Tri F R D C) : X.Free X :=
  same rfl fun _ ↦ le_rfl

theorem full [Fintype C] [Fintype C'] (h : X.Free Y) (k : X.Full) : Y.Full := by
  obtain ⟨M,hm,_⟩ := h
  exact k.col hm

theorem left [Fintype C] [Fintype C'] (X : Tri F R D C) (Y : Tri F R D C') : X.Free (X.cat Y) :=
  pick Sum.inl (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

theorem right [Fintype C] [Fintype C'] (X : Tri F R D C) (Y : Tri F R D C') : Y.Free (X.cat Y) :=
  pick Sum.inr (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)


theorem cat [Fintype C''] (h : X.Free Z) (k : Y.Free Z) : (X.cat Y).Free Z := by
  obtain ⟨M,hm,hm'⟩ := h
  obtain ⟨N,hn,hn'⟩ := k
  refine ⟨Matrix.fromCols M N, ?_, fun i j ↦ ?_⟩
  · rw [Matrix.mul_fromCols, Blk.cat_mat, hm, hn]
  · cases j
    · exact hm' i _
    · exact hn' i _

theorem mono_cat {C''' : Type} [Fintype C''] [Fintype C'''] {W : Tri F R D C'''}
    (h : X.Free Z) (k : Y.Free W) : (X.cat Y).Free (Z.cat W) :=
  cat (h.trans (left ..)) (k.trans (right ..))

theorem mono_shift [Fintype C'] (h : X.Free Y) {s t : ℝ} (hst : s ≤ t) :
    (X.shift s).Free (Y.shift t) := by
  obtain ⟨M,hm,hm'⟩ := h
  exact ⟨M,hm,fun i j hij ↦ add_le_add (hm' i j hij) hst⟩

theorem shift [Fintype C'] (h : X.Free Y) (s : ℝ) : (X.shift s).Free (Y.shift s) :=
  h.mono_shift le_rfl

theorem down [Fintype C'] (h : X.Free Y) {s : ℝ} (hs : s ≤ 0) : (X.shift s).Free Y :=
  Y.shift_zero ▸ h.mono_shift hs

theorem up [Fintype C'] (h : X.Free Y) {s : ℝ} (hs : 0 ≤ s) : X.Free (Y.shift s) :=
  X.shift_zero ▸ h.mono_shift hs


theorem base [Fintype R] [Fintype D] (h : ∀ j, X.score j ≤ 0) : X.Free (.base F R D) := by
  classical
  refine ⟨X.mat, Matrix.ext fun i j ↦ ?_, fun _ j _ ↦ h j⟩
  simp [Matrix.mul_apply, Tri.base]

theorem move [Fintype C'] (h : X.Free Y) (e : R ≃ T) : (X.move e).Free (Y.move e) := by
  obtain ⟨M,hm,hm'⟩ := h
  exact ⟨M, Matrix.ext fun i j ↦ Matrix.ext_iff.mpr hm (e.symm i.1, i.2) j, hm'⟩

theorem gate [Fintype C'] [Fintype R] [Fintype D] [Finite T] [CharZero F]
    (h : X.Free Y) (g : MatIso R T) : (X.gate g).Free (Y.gate g) := by
  obtain ⟨M,hm,hm'⟩ := h
  refine ⟨M, ?_, hm'⟩
  rw [Tri.gate, Tri.gate, Blk.row_mat, hm, Blk.row_mat, Matrix.mul_assoc]


theorem pow [Fintype C'] (h : X.Free Y) (I : Type) [Fintype I] [DecidableEq I] :
    (X.pow I).Free (Y.pow I) := by
  obtain ⟨M,hm,hm'⟩ := h
  refine ⟨Matrix.of (fun i j ↦ ∏ a, M (i a) (j a)), Matrix.ext fun i j ↦ ?_,
    fun i j hij ↦ ?_⟩
  · simp only [Tri.pow, Matrix.mul_apply, Matrix.of_apply, hm]
    rw [Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib]
  · rw [Matrix.of_apply, Finset.prod_ne_zero_iff] at hij
    exact Finset.sum_le_sum fun a ha ↦ hm' _ _ (hij a ha)


theorem col [Fintype C'] (X : Tri F R D C) (c : C ≃ C') :
    X.Free (X.reindex (.refl _) (.refl _) c) :=
  pick c (fun _ _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex])

theorem of_col [Fintype C] (X : Tri F R D C) (c : C ≃ C') :
    (X.reindex (.refl _) (.refl _) c).Free X :=
  pick c.symm (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

theorem orbit [Fintype C] (X : Tri F R D C)
    {I : Type} [Fintype I] (σ : I → Equiv.Perm R) (i : I) :
    (X.move (σ i)).Free (X.orbit σ) :=
  pick (Prod.mk i) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

theorem of_orbit [Fintype C'] {I : Type} {σ : I → Equiv.Perm R}
    (h : ∀ i, (X.move (σ i)).Free Y) : (X.orbit σ).Free Y := by
  choose M hm hm' using h
  refine ⟨Matrix.of (fun i j ↦ M j.1 i j.2), Matrix.ext fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact Matrix.ext_iff.mpr (hm j.1) i j.2
  · exact hm' j.1 i j.2

end Free

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri
