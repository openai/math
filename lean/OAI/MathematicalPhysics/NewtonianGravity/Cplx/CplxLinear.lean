module

import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

public import OAI.MathematicalPhysics.NewtonianGravity.Cplx
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Complexification of operators

Linear and multilinear extensions to the complexification of a real normed space.
For a real operator, `map` sends it to the complexified operator; this preserves the
norm thanks to our choice of complexification norm. `clmEquiv` also extends this
construction linearly to the complexified *space* of operators (this time we allow
a norm cost of 2). `mapMulti` works for multilinear maps with a norm cost of $2^n$;
`mapBilin` is a curried version in the bilinear case, with sharper cost.

All these extensions are characterized by their action on the real slice. See `lift`
and `liftMulti` for the underlying universal property (maps into any complex normed
space).

For performance in usage, if not working fine already, try specifying spaces explicitly,
e.g. `(clmEquiv (E := E) (F := F)).symm`.
-/

public section
noncomputable section

open Filter Set Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Cplx

variable {E F G X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem ofReal_inj {E : Type*} [AddCommGroup E] {x y : E} : ofReal x = ofReal y ↔ x = y :=
  ⟨fun h => congrArg re h, congrArg ofReal⟩

theorem dist_ofReal (x y : E) : dist (ofReal x) (ofReal y) = dist x y :=
  ofRealLI.dist_map x y

theorem dist_re_le (z w : Cplx E) : dist z.re w.re ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_re_le (z - w)

theorem ofReal_mem_ball {x y : E} {r : ℝ} :
    ofReal x ∈ ball (ofReal y) r ↔ x ∈ ball y r := by
  rw [mem_ball, mem_ball, dist_ofReal]

@[fun_prop]
theorem continuous_ofReal : Continuous (ofReal : E → _) := ofRealL.continuous

theorem prodEquiv_ofReal (x : E × F) :
    prodEquiv (ofReal x) = (ofReal x.1, ofReal x.2) := rfl

theorem prodEquiv_symm_ofReal (x : E) (y : F) :
    prodEquiv.symm (ofReal x, ofReal y) = ofReal (x, y) := rfl

theorem realEquiv_ofReal (x : ℝ) : realEquiv (ofReal x) = (x : ℂ) := rfl

theorem realEquiv_symm_ofReal (x : ℝ) : realEquiv.symm x = ofReal x := rfl

section pi

variable [Fintype ι] (V : ι → Type*)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- Complexification commutes with finite products. -/
@[expose] def piEquiv : Cplx ((i : ι) → V i) ≃ₗᵢ[ℂ] ((i : ι) → Cplx (V i)) where
  toFun z i := ⟨z.re i, z.im i⟩
  invFun z := ⟨fun i => (z i).re, fun i => (z i).im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    let u : ∀ i, Cplx (V i) := fun i => ⟨z.re i, z.im i⟩
    change ‖u‖ = ‖z‖
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
      ((norm_le_iff z _).mpr ?_)
    · intro i
      refine (norm_le_iff (u i) _).mpr fun a => ?_
      exact (norm_le_pi_norm (a • z).re i).trans ((norm_le_iff z _).mp le_rfl a)
    · intro a
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg a))]
      exact fun i => (norm_le_iff (u i) _).mp (norm_le_pi_norm u i) a

@[simp]
theorem piEquiv_ofReal (x : ∀ i, V i) :
    piEquiv V (ofReal x) = fun i => ofReal (x i) := rfl

@[simp]
theorem piEquiv_symm_ofReal (x : ∀ i, V i) :
    (piEquiv V).symm (fun i => ofReal (x i)) = ofReal x := rfl

end pi

private theorem norm_conj_le (z : Cplx E) :
    ‖(⟨z.re, -z.im⟩ : Cplx E)‖ ≤ ‖z‖ := by
  rw [norm_le_iff]
  intro a
  simpa [smul_neg, neg_smul] using
    (norm_le_iff z _).mp le_rfl (starRingEnd ℂ a)

/-- Complex conjugation. -/
protected def conj : Cplx E ≃ₗᵢ[ℝ] Cplx E where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by simp
  right_inv z := by simp
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp
  norm_map' z := (norm_conj_le z).antisymm <| by simpa using norm_conj_le ⟨z.re, -z.im⟩

@[simp] theorem re_conj (z : Cplx E) : (Cplx.conj z).re = z.re := by rfl

@[simp] theorem im_conj (z : Cplx E) : (Cplx.conj z).im = -z.im := by rfl

@[simp] theorem conj_ofReal (x : E) : Cplx.conj (ofReal x) = ofReal x := by ext <;> simp

@[simp] theorem conj_conj (z : Cplx E) : Cplx.conj (Cplx.conj z) = z := by ext <;> simp

@[simp] theorem conj_smul (a : ℂ) (z : Cplx E) :
    Cplx.conj (a • z) = starRingEnd ℂ a • Cplx.conj z := by
  ext <;> simp [add_comm]

/-! ## Operators -/

theorem clm_ext {A B : Cplx E →L[ℂ] X}
    (h : ∀ x : E, A (ofReal x) = B (ofReal x)) : A = B := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  rw [← mk_eq, map_add, map_add, map_smul, map_smul, h, h]

/-- Abstract existence of an extension operator. -/
private theorem extend_equiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (R : Y → X) (C : ℝ)
    (ha : ∀ y z, R (y + z) = R y + R z) (hs : ∀ (c : ℂ) y, R (c • y) = c • R y)
    (hi : Function.Injective R)
    (hn : ∀ y, ‖R y‖ ≤ ‖y‖)
    (hex : ∀ x, ∃ y, R y = x ∧ ‖y‖ ≤ C * ‖x‖) :
    ∃ e : X ≃L[ℂ] Y, (∀ y, e.symm y = R y) ∧
      (∀ x, ‖e x‖ ≤ C * ‖x‖) ∧ (∀ y, ‖e.symm y‖ ≤ ‖y‖) := by
  choose T hR hT using hex
  let f : Y →ₗ[ℂ] X := ⟨⟨R, ha⟩, hs⟩
  let g : X →ₗ[ℂ] Y := {
    toFun := T
    map_add' := fun x w => hi (by rw [ha, hR, hR, hR])
    map_smul' := fun c x => hi (by rw [hs, hR, hR]; rfl) }
  exact ⟨ContinuousLinearEquiv.equivOfInverse
    (g.mkContinuous C hT) (f.mkContinuous 1 (fun y => (hn y).trans (one_mul _).ge))
    hR (fun y => hi (hR (R y))), fun _ => rfl, hT, hn⟩

private theorem exists_lift :
    ∃ e : (E →L[ℝ] X) ≃L[ℂ] (Cplx E →L[ℂ] X),
      (∀ B, e.symm B = (B.restrictScalars ℝ).comp ofRealL) ∧
      (∀ A, ‖e A‖ ≤ 2 * ‖A‖) ∧ (∀ B, ‖e.symm B‖ ≤ ‖B‖) := by
  refine extend_equiv _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => clm_ext (DFunLike.congr_fun h)) ?_ ?_
  · intro B
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (B.le_opNorm (ofReal x)).trans ?_
    rw [norm_ofReal]
  intro A
  let g := A.comp reL + Complex.I • (A.comp imL)
  have hI (z : Cplx E) : g (Complex.I • z) = Complex.I • g z := by
    change A _ + Complex.I • A _ = Complex.I • (A z.re + Complex.I • A z.im)
    simp [smul_add, ← mul_smul, add_comm]
  let B : Cplx E →L[ℂ] X := {
    toFun := g
    map_add' := map_add g
    map_smul' := fun a z => by
      change g (a • z) = a • g z
      rw [← Complex.re_add_im a, add_smul, add_smul, mul_smul, mul_smul,
        Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, map_add,
        map_smul, map_smul, hI]
    cont := g.continuous }
  refine ⟨B, ContinuousLinearMap.ext fun x => ?_, ?_⟩
  · change A x + Complex.I • A 0 = A x
    rw [map_zero, smul_zero, add_zero]
  refine B.opNorm_le_bound (mul_nonneg zero_le_two (norm_nonneg _)) fun z =>
    (norm_add_le (A z.re) (Complex.I • A z.im)).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, mul_assoc, two_mul]
  exact add_le_add (A.le_of_opNorm_le_of_le le_rfl (norm_re_le z))
    (A.le_of_opNorm_le_of_le le_rfl (norm_im_le z))

/-- The universal property of complexification. -/
def lift : (E →L[ℝ] X) ≃L[ℂ] (Cplx E →L[ℂ] X) :=
  exists_lift.choose

@[simp] theorem lift_symm_apply (A : Cplx E →L[ℂ] X) (x : E) :
    lift.symm A x = A (ofReal x) :=
  DFunLike.congr_fun ((exists_lift (E := E) (X := X)).choose_spec.1 A) x

@[simp] theorem lift_ofReal (A : E →L[ℝ] X) (x : E) :
    lift A (ofReal x) = A x := by
  rw [← lift_symm_apply, lift.symm_apply_apply]

theorem lift_apply (A : E →L[ℝ] X) (z : Cplx E) :
    lift A z = A z.re + Complex.I • A z.im := by
  conv_lhs => rw [show z = ofReal z.re + Complex.I • ofReal z.im from (mk_eq ..).symm]
  rw [map_add, map_smul, lift_ofReal, lift_ofReal]

theorem norm_lift_le (A : E →L[ℝ] X) : ‖lift A‖ ≤ 2 * ‖A‖ :=
  (exists_lift (E := E) (X := X)).choose_spec.2.1 A

theorem norm_lift_symm_le (A : Cplx E →L[ℂ] X) : ‖lift.symm A‖ ≤ ‖A‖ :=
  (exists_lift (E := E) (X := X)).choose_spec.2.2 A

/-- Interchange complexification and continuous linear functions of a real argument.
Isometric by the definition of the complexification norm. -/
private def swap : Cplx (E →L[ℝ] F) ≃ₗᵢ[ℂ] (E →L[ℝ] Cplx F) where
  toFun A := {
    toFun := fun x => ⟨A.re x, A.im x⟩
    map_add' := fun _ _ => Cplx.ext (map_add ..) (map_add ..)
    map_smul' := fun r x => by ext <;> simp
    cont := (equivProd (E := F)).toHomeomorph.isInducing.continuous_iff.mpr
      (A.re.continuous.prodMk A.im.continuous) }
  invFun B := ⟨reL.comp B, imL.comp B⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    -- Avoid naming the map.
    suffices ∀ B : E →L[ℝ] Cplx F, (∀ (a : ℂ) x, (a • B x).re = (a • A).re x) →
        ‖B‖ = ‖A‖ from this _ (fun _ _ => rfl)
    intro B h
    apply le_antisymm
    · refine B.opNorm_le_bound (norm_nonneg _) fun x => (norm_le_iff _ _).mpr fun a => ?_
      rw [h, mul_right_comm]
      exact (a • A).re.le_of_opNorm_le ((norm_le_iff _ _).mp le_rfl a) x
    · refine (norm_le_iff _ _).mpr fun a =>
        (a • A).re.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
      rw [← h, mul_right_comm]
      exact (norm_le_iff _ _).mp (B.le_opNorm x) a

/-- Complexification commutes with continuous linear maps. -/
def clmEquiv : Cplx (E →L[ℝ] F) ≃L[ℂ] (Cplx E →L[ℂ] Cplx F) :=
  swap.toContinuousLinearEquiv.trans lift

local notation "swap₁" => swap (E := E) (F := F)
local notation "clmEquiv₁" => clmEquiv (E := E) (F := F)

/-- Pair of component formulas. -/
private theorem clm_pair (A : Cplx (E →L[ℝ] F)) (z : Cplx E) :
    clmEquiv₁ A z = ⟨A.re z.re - A.im z.im, A.re z.im + A.im z.re⟩ := by
  refine (lift_apply (swap₁ A) z).trans ?_
  change mk (A.re _) (A.im _) + Complex.I • mk (A.re _) (A.im _) = _
  ext <;> simp [sub_eq_add_neg, add_comm]

private theorem symm_pair (A : Cplx E →L[ℂ] Cplx F) (x : E) :
    mk (((clmEquiv₁).symm A).re x) (((clmEquiv₁).symm A).im x) = A (ofReal x) :=
  lift_symm_apply A x

@[simp] theorem re_clmEquiv (A : Cplx (E →L[ℝ] F)) (z : Cplx E) :
    (clmEquiv₁ A z).re = A.re z.re - A.im z.im :=
  congrArg re (clm_pair A z)

@[simp] theorem im_clmEquiv (A : Cplx (E →L[ℝ] F)) (z : Cplx E) :
    (clmEquiv₁ A z).im = A.re z.im + A.im z.re :=
  congrArg im (clm_pair A z)

@[simp] theorem re_clmEquiv_symm (A : Cplx E →L[ℂ] Cplx F) (x : E) :
    ((clmEquiv₁).symm A).re x = (A (ofReal x)).re :=
  congrArg re (symm_pair A x)

@[simp] theorem im_clmEquiv_symm (A : Cplx E →L[ℂ] Cplx F) (x : E) :
    ((clmEquiv₁).symm A).im x = (A (ofReal x)).im :=
  congrArg im (symm_pair A x)

theorem norm_clmEquiv_le (A : Cplx (E →L[ℝ] F)) :
    ‖clmEquiv₁ A‖ ≤ 2 * ‖A‖ :=
  (norm_lift_le (swap₁ A)).trans (by rw [LinearIsometryEquiv.norm_map])

theorem norm_clmEquiv_symm_le (A : Cplx E →L[ℂ] Cplx F) :
    ‖(clmEquiv₁).symm A‖ ≤ ‖A‖ :=
  ((swap₁).symm.norm_map _).le.trans (norm_lift_symm_le A)

private theorem map_pair (A : E →L[ℝ] F) (z : Cplx E) :
    clmEquiv₁ (ofReal A) z = ⟨A z.re, A z.im⟩ := by
  refine (clm_pair _ _).trans ?_
  change mk (_ - (0 : F)) (_ + (0 : F)) = _
  rw [sub_zero, add_zero]
  rfl

/-- Functorial action on real operators. -/
protected def map : (E →L[ℝ] F) →ₗᵢ[ℝ] (Cplx E →L[ℂ] Cplx F) where
  toFun A := clmEquiv₁ (ofReal A)
  map_add' _ _ := by rw [ofReal_add, map_add]
  map_smul' r A := by
    rw [ofReal_smul]
    exact (clmEquiv₁).map_smul_of_tower r _
  norm_map' A := by
    let B := clmEquiv₁ (ofReal A)
    refine le_antisymm (B.opNorm_le_bound (norm_nonneg A) ?_) ?_
    · intro z
      refine (norm_le_iff _ _).mpr fun a => ?_
      rw [← map_smul, map_pair, mul_assoc]
      exact A.le_of_opNorm_le_of_le le_rfl ((norm_le_iff z _).mp le_rfl a)
    · have h := norm_clmEquiv_symm_le (clmEquiv₁ (ofReal A))
      rw [ContinuousLinearEquiv.symm_apply_apply, norm_ofReal] at h
      exact h

protected theorem norm_map (A : E →L[ℝ] F) : ‖Cplx.map A‖ = ‖A‖ :=
  (Cplx.map (E := E) (F := F)).norm_map A

@[simp] theorem re_map (A : E →L[ℝ] F) (z : Cplx E) :
    (Cplx.map A z).re = A z.re :=
  congrArg re (map_pair A z)

@[simp] theorem im_map (A : E →L[ℝ] F) (z : Cplx E) :
    (Cplx.map A z).im = A z.im :=
  congrArg im (map_pair A z)

@[simp] theorem map_ofReal (A : E →L[ℝ] F) (x : E) :
    Cplx.map A (ofReal x) = ofReal (A x) := by ext <;> simp

@[simp] theorem clmEquiv_ofReal (A : E →L[ℝ] F) :
    clmEquiv (ofReal A) = Cplx.map A := by rfl

@[simp] theorem clmEquiv_symm_map (A : E →L[ℝ] F) :
    clmEquiv.symm (Cplx.map A) = ofReal A :=
  (clmEquiv₁).symm_apply_apply (ofReal A)

/-- Complexify a bilinear operator. -/
def mapBilin (B : E →L[ℝ] F →L[ℝ] G) : Cplx E →L[ℂ] Cplx F →L[ℂ] Cplx G :=
  (clmEquiv (E := F) (F := G)).toContinuousLinearMap.comp (Cplx.map B)

private theorem bil_pair (B : E →L[ℝ] F →L[ℝ] G) (z : Cplx E) (w : Cplx F) :
    mapBilin B z w = ⟨B z.re w.re - B z.im w.im, B z.re w.im + B z.im w.re⟩ := by
  refine (clm_pair (Cplx.map (E := E) (F := F →L[ℝ] G) B z) w).trans ?_
  rw [re_map, im_map]

@[simp] theorem re_mapBilin (B : E →L[ℝ] F →L[ℝ] G) (z : Cplx E) (w : Cplx F) :
    (mapBilin B z w).re = B z.re w.re - B z.im w.im :=
  congrArg re (bil_pair B z w)

@[simp] theorem im_mapBilin (B : E →L[ℝ] F →L[ℝ] G) (z : Cplx E) (w : Cplx F) :
    (mapBilin B z w).im = B z.re w.im + B z.im w.re :=
  congrArg im (bil_pair B z w)

@[simp] theorem mapBilin_ofReal (B : E →L[ℝ] F →L[ℝ] G) (x : E) (y : F) :
    mapBilin B (ofReal x) (ofReal y) = ofReal (B x y) := by
  rw [bil_pair]
  simp [ofReal]

theorem norm_mapBilin_le (B : E →L[ℝ] F →L[ℝ] G) :
    ‖mapBilin B‖ ≤ 2 * ‖B‖ := by
  refine (mapBilin B).opNorm_le_bound (mul_nonneg zero_le_two (norm_nonneg B)) fun z =>
    (norm_clmEquiv_le (Cplx.map (E := E) (F := F →L[ℝ] G) B z)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Cplx.map (E := E) (F := F →L[ℝ] G) B).le_of_opNorm_le (Cplx.norm_map B).le z) zero_le_two

/-! ## Multilinear maps -/

variable {n : ℕ}

theorem multi_ext {A B : Cplx E [×n]→L[ℂ] X}
    (h : ∀ x, A (ofReal ∘ x) = B (ofReal ∘ x)) : A = B := by
  refine ContinuousMultilinearMap.ext fun z => ?_
  let u := fun i => ofReal (z i).re
  let v := fun i => Complex.I • ofReal (z i).im
  have he : z = u + v := funext fun i => (mk_eq (z i).re (z i).im).symm
  rw [he, A.map_add_univ, B.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let c := fun i => if i ∈ s then (1 : ℂ) else Complex.I
  let x := fun i => if i ∈ s then (z i).re else (z i).im
  have : s.piecewise u v = fun i => c i • (ofReal ∘ x) i := by
    funext i
    by_cases hi : i ∈ s
    · simp [hi, c, x, u]
    · simp [hi, c, x, v]
  rw [this, A.map_smul_univ, B.map_smul_univ, h]

private def res (B : Cplx E [×n]→L[ℂ] X) : E [×n]→L[ℝ] X :=
  (B.restrictScalars ℝ).compContinuousLinearMap (fun _ => ofRealL)

private theorem exists_liftMulti :
    ∃ e : (E [×n]→L[ℝ] X) ≃L[ℂ] (Cplx E [×n]→L[ℂ] X), (∀ B, e.symm B = res B) ∧
      (∀ A, ‖e A‖ ≤ 2 ^ n * ‖A‖) ∧ (∀ B, ‖e.symm B‖ ≤ ‖B‖) := by
  induction n using Nat.strong_induction_on with | h n ih =>
    refine extend_equiv res _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ h => multi_ext (DFunLike.congr_fun h)) ?_ ?_
    · intro B
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x =>
        (B.le_opNorm (ofReal ∘ x)).trans ?_
      simp only [Function.comp_apply, norm_ofReal, le_refl]
    cases n with
    | zero =>
      intro A
      let i := continuousMultilinearCurryFin0 ℝ E X
      let j := continuousMultilinearCurryFin0 ℂ (Cplx E) X
      refine ⟨j.symm (i A), ContinuousMultilinearMap.ext (fun x => ?_), ?_⟩
      · change i A = A x
        exact congrArg A (Subsingleton.elim _ _)
      · rw [pow_zero, one_mul, j.symm.norm_map, i.norm_map]
    | succ n =>
      intro A
      obtain ⟨e, he, hn, -⟩ := ih n (Nat.lt_succ_self n)
      let f : E →L[ℝ] (Cplx E [×n]→L[ℂ] X) :=
        (e.toContinuousLinearMap.restrictScalars ℝ).comp A.curryLeft
      refine ⟨ContinuousLinearMap.uncurryLeft
        (lift (E := E) (X := Cplx E [×n]→L[ℂ] X) f),
        ContinuousMultilinearMap.ext (fun x => ?_), ?_⟩
      · change lift f (ofReal (x 0)) (ofReal ∘ Fin.tail x) = _
        rw [lift_ofReal]
        change res (e _) (Fin.tail x) = _
        rw [← he, e.symm_apply_apply]
        exact congrArg A (Fin.cons_self_tail _)
      · rw [ContinuousLinearMap.uncurryLeft_norm, pow_succ', mul_assoc]
        refine (norm_lift_le f).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        have hp : (0:ℝ) ≤ 2 ^ n := pow_nonneg zero_le_two _
        refine f.opNorm_le_bound (mul_nonneg hp (norm_nonneg _)) fun x =>
          (hn (A.curryLeft x)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (A.curryLeft.le_of_opNorm_le A.curryLeft_norm.le x) hp

/-- Multilinear universal property. -/
def liftMulti : (E [×n]→L[ℝ] X) ≃L[ℂ] (Cplx E [×n]→L[ℂ] X) :=
  exists_liftMulti.choose

@[simp] theorem liftMulti_symm_apply (A : Cplx E [×n]→L[ℂ] X) (x : Fin n → E) :
    liftMulti.symm A x = A (ofReal ∘ x) :=
  DFunLike.congr_fun ((exists_liftMulti (n := n) (E := E) (X := X)).choose_spec.1 A) x

theorem norm_liftMulti_le (A : E [×n]→L[ℝ] X) :
    ‖liftMulti A‖ ≤ 2 ^ n * ‖A‖ :=
  (exists_liftMulti (n := n) (E := E) (X := X)).choose_spec.2.1 A

theorem norm_liftMulti_symm_le (A : Cplx E [×n]→L[ℂ] X) :
    ‖liftMulti.symm A‖ ≤ ‖A‖ :=
  (exists_liftMulti (n := n) (E := E) (X := X)).choose_spec.2.2 A

@[simp] theorem liftMulti_ofReal (A : E [×n]→L[ℝ] X) (x : Fin n → E) :
    liftMulti A (ofReal ∘ x) = A x := by
  rw [← liftMulti_symm_apply, liftMulti.symm_apply_apply]

/-- Complexify a multilinear map. -/
def mapMulti (A : E [×n]→L[ℝ] F) : Cplx E [×n]→L[ℂ] Cplx F :=
  liftMulti (E := E) (X := Cplx F) (n := n) (ofRealL.compContinuousMultilinearMap A)

@[simp] theorem mapMulti_ofReal (A : E [×n]→L[ℝ] F) (x : Fin n → E) :
    mapMulti A (ofReal ∘ x) = ofReal (A x) :=
  liftMulti_ofReal (ofRealL.compContinuousMultilinearMap A) x

theorem norm_mapMulti_le (A : E [×n]→L[ℝ] F) :
    ‖mapMulti A‖ ≤ 2 ^ n * ‖A‖ := by
  refine (norm_liftMulti_le (ofRealL.compContinuousMultilinearMap A)).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _))
  exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A) fun x =>
    (norm_ofReal (A x)).le.trans (A.le_opNorm x)

end OAI.MathematicalPhysics.NewtonianGravity.Cplx
