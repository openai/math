module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreen
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Screen geometry and chirp synthesis

Including:

* screen-label change of variables `Label.Ok.det_proj_screen`;
* synthesis at star gates: `mismatch_chirps` and `chirps_bd`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[ext]
lemma Chirp.ext {x y : Chirp} (hc : x.c = y.c) (hb : x.b = y.b) (ha : x.a = y.a) : x = y := by
  cases x; cases y; congr

variable {K : Scale}

namespace Chirp

lemma norm_eq (Q : Chirp) : ‖Q‖ = max |Q.c| (max ‖Q.b‖ ‖Q.a‖) := rfl

theorem bd_iff (d : ℝ) (Q : ℋ Chirp) :
    K.Bd d Q ↔ K.Bd d Q.c ∧ K.Bd d Q.b ∧ K.Bd d Q.a := by
  change K.Bd d (Q.c, Q.b, Q.a) ↔ _
  exact ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd⟩, fun ⟨h, g, e⟩ => h.prodMk (g.prodMk e)⟩

@[simp] theorem zero_eval (x : X 3) : (0 : Chirp).eval x = 0 := by
  change 0 + 0 ⬝ᵥ x + (0 : Mat 3).bil x x = _
  simp

end Chirp

namespace Quad4

lemma norm_eq (Q : Quad4) : ‖Q‖ = max |Q.c| (max ‖Q.b‖ ‖Q.a‖) := rfl

theorem bd_iff (d : ℝ) (Q : ℋ Quad4) :
    K.Bd d Q ↔ K.Bd d Q.c ∧ K.Bd d Q.b ∧ K.Bd d Q.a := by
  change K.Bd d (Q.c, Q.b, Q.a) ↔ _
  exact ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd⟩, fun ⟨h, g, e⟩ => h.prodMk (g.prodMk e)⟩

@[simp] theorem zero_eval (x : X 4) : (0 : Quad4).eval x = 0 := by
  change 0 + 0 ⬝ᵥ x + (0 : Mat 4).bil x x = _
  simp

end Quad4

/-! ## Screen geometry -/

-- rank-one update

private lemma rank_one {m n : ℕ} (a : ℝ) (x : X m) (y z : X n) :
    Mat.mv (fun i j => a * (x i * y j)) z = (a * (y ⬝ᵥ z)) • x := by
  funext i
  change (∑ j, a * (x i * y j) * z j) = (a * ∑ j, y j * z j) * x i
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

@[simp] theorem Quad4.screen_eval (τ : X 4) (k c : ℝ) (b : X 4) (x : X 4) :
    (Quad4.screen τ k c b).eval x =
      c + dotProduct b x + Real.pi * k * dotProduct τ x ^ 2 := by
  simp only [Quad4.screen, Quad4.eval, Mat.bil_eq_dot, rank_one, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x τ]
  ring

namespace Label

section
variable {L : Label} {τ : X 4}

theorem screen_mv (L : Label) (τ : X 4) (y : X 3) :
    (L.screen τ).mv y =
      L.rayAt y (-dotProduct τ (L.lift.mv y) / dotProduct τ L.ray) := by
  have h : L.screen τ = L.lift -
      (fun i j => (τ ⬝ᵥ L.ray)⁻¹ * (L.ray i * L.lift.tp.mv τ j)) := by
    funext i j; simp only [screen, Pi.sub_apply]; ring
  rw [h, Mat.sub_mv, rank_one, dotProduct_comm _ y, Mat.dot_tp_mv, rayAt]
  rw [neg_div, neg_smul, sub_eq_add_neg]
  congr 3; ring

theorem dot_screen (ht : dotProduct τ L.ray ≠ 0) (y : X 3) :
    dotProduct τ ((L.screen τ).mv y) = 0 := by
  rw [screen_mv, rayAt, dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ht]
  exact add_neg_cancel _

theorem Ok.proj_screen (h : L.Ok) (τ : X 4) (y : X 3) :
    L.proj.mv ((L.screen τ).mv y) = y := by rw [screen_mv, h.proj_rayAt]

theorem Ok.screen_proj (h : L.Ok) (ht : dotProduct τ L.ray ≠ 0) (z : X 4) :
    (L.screen τ).mv (L.proj.mv z) =
      z - (dotProduct τ z / dotProduct τ L.ray) • L.ray := by
  have e := h.rayAt_proj z
  rw [rayAt] at e
  rw [screen_mv, rayAt, eq_sub_of_add_eq e, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    neg_sub, sub_div, mul_div_cancel_right₀ _ ht, sub_smul]
  abel

theorem Ok.screen_proj_zero (h : L.Ok) (ht : dotProduct τ L.ray ≠ 0)
    {z : X 4} (hz : dotProduct τ z = 0) :
    (L.screen τ).mv (L.proj.mv z) = z := by rw [h.screen_proj ht, hz]; simp

@[simp] theorem screen_dt (L : Label) :
    L.screen (Pi.single 0 1) = L.lift := by
  apply Mat.ext_mv; intro y
  rw [screen_mv, rayAt]
  simp

theorem Ok.inv_proj_screen (h : L.Ok) {M : Label} (hM : M.Ok)
    (ht : dotProduct τ L.ray ≠ 0) (ht' : dotProduct τ M.ray ≠ 0) :
    (M.proj.mm (L.screen τ)).inv = L.proj.mm (M.screen τ) := by
  apply Mat.inv_eq_right_inv
  apply Mat.ext_mv; intro x
  rw [Mat.mm_mv, Mat.mm_mv, Mat.mm_mv, h.screen_proj_zero ht (dot_screen ht' x),
    hM.proj_screen, Mat.one_mv]

@[simp] theorem norm_screenCoeff (L : Label) (τ : X 4) :
    ‖L.screenCoeff τ‖ = |dotProduct τ L.ray|⁻¹ := by
  simp [screenCoeff, Complex.norm_exp]

/-! For the Jacobian, first show that the determinant of `(τ; proj)`
is `τ ⬝ᵥ ray`: feed `ray` into column zero and use that the
determinant of the spatial block is `freq`. Then change basis on the
right to `(L.ray | L.screen τ)`; this has determinant one (use the
first formula with `L.proj`). -/

private def stack (L : Label) (τ : X 4) : Mat 4 := Fin.cons τ L.proj

private lemma col_det (A : Mat 4) (h : ∀ i : Fin 3, A i.succ 0 = 0) :
    A.det = A 0 0 * Mat.det (fun i j : Fin 3 => A i.succ j.succ) := by
  rw [Mat.det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Mat.toMatrix, Matrix.of_apply, h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rfl

/-- Augmenting projection with the cut functional. Compute the determinant
after feeding the ray into column zero. -/
private lemma Ok.stack_det (h : L.Ok) (τ : X 4) :
    (stack L τ).det = τ ⬝ᵥ L.ray := by
  let A := stack L τ
  let B : Mat 4 := A.toMatrix.updateCol 0 (A.mv L.ray)
  have hB : B.det = L.freq * A.det := by
    have e : A.mv L.ray = fun k => ∑ i, L.ray i • A.toMatrix k i :=
      funext fun k => dotProduct_comm _ _
    unfold B
    rw [e]
    exact Matrix.det_updateCol_sum _ _ _
  have c (i) : B i 0 = A.mv L.ray i := by unfold B; rw [Matrix.updateCol_apply, ite_eq_left rfl]
  have hh : B 0 0 = τ ⬝ᵥ L.ray := c 0
  have hc (i : Fin 3) : B i.succ 0 = 0 := by
    rw [c]; change A i.succ ⬝ᵥ _ = _
    unfold A stack
    rw [Fin.cons_succ]
    exact congrFun h.proj_ray i
  rw [col_det B hc, hh] at hB
  have minor : Mat.det (fun i j : Fin 3 => B i.succ j.succ) = L.freq := by
    have e : Mat.toMatrix (fun i j : Fin 3 => B i.succ j.succ) =
        L.rows.toMatrix.updateRow 2 (L.freq • L.rows.toMatrix 2) := by
      ext i j; rw [Matrix.updateRow_apply]; change B i.succ j.succ = _
      unfold B; rw [Matrix.updateCol_apply, ite_eq_right (Fin.succ_ne_zero _)]
      change A i.succ j.succ = _; unfold A stack; rw [Fin.cons_succ]
      fin_cases i <;> rfl
    rw [Mat.det, e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      show L.rows.toMatrix.det = 1 from h.2.2, mul_one]
  rw [minor, mul_comm _ L.freq] at hB
  exact mul_left_cancel₀ h.freq_ne hB.symm

private lemma row_det (A : Mat 4) (h : ∀ i : Fin 3, A 0 i.succ = 0) :
    A.det = A 0 0 * Mat.det (fun i j : Fin 3 => A i.succ j.succ) := by
  rw [← A.det_tp, col_det _ h, ← Mat.det_tp (d := 3)]
  rfl

/-- Jacobian of screen label correspondence. The frequency is already built in, since
the last label coordinate is phase itself. -/
theorem Ok.det_proj_screen (h : L.Ok) {M : Label} (hM : M.Ok)
    (ht : dotProduct τ L.ray ≠ 0) :
    (M.proj.mm (L.screen τ)).det = dotProduct τ M.ray / dotProduct τ L.ray := by
  let S : Mat 4 := Mat.tp (Fin.cons L.ray (L.screen τ).tp)
  have calc_det {P : Label} (hP : P.Ok) :
      (τ ⬝ᵥ L.ray) * (P.proj.mm (L.screen τ)).det = (τ ⬝ᵥ P.ray) * S.det := by
    rw [← hP.stack_det τ, ← Mat.det_mm]
    rw [row_det]
    · have : (fun i j : Fin 3 => ((P.stack τ).mm S) i.succ j.succ) = P.proj.mm (L.screen τ) := by
        funext i j
        change P.stack τ i.succ ⬝ᵥ S.tp j.succ = _
        unfold stack S; rw [Fin.cons_succ, Mat.tp_tp, Fin.cons_succ]; rfl
      rw [this]; rfl
    · intro i
      change τ ⬝ᵥ S.tp i.succ = _
      unfold S; rw [Mat.tp_tp, Fin.cons_succ]
      have e : (L.screen τ).tp i = (L.screen τ).mv (Pi.single i 1) := by
        funext j
        change _ = L.screen τ j ⬝ᵥ _
        rw [dotProduct_single, mul_one]
        rfl
      rw [e, dot_screen ht]
  have e : (L.proj.mm (L.screen τ)) = Mat.one 3 :=
    Mat.ext_mv fun x => by rw [Mat.mm_mv, h.proj_screen, Mat.one_mv]
  have hs := calc_det h
  rw [e, Mat.det_one] at hs
  rw [eq_div_iff ht, mul_comm, calc_det hM, mul_left_cancel₀ ht hs.symm, mul_one]

end

variable {L : ℋ Label} {τ : ℋ (X 4)}

theorem Reg.screen_bd (h : Label.Reg K L) (hb : K.Bd 0 τ)
    (ht : K.Lo 0 (dotProduct τ L.ray)) :
    K.Bd 0 (L.screen τ) :=
  Scale.Bd.pi fun i => Scale.Bd.pi fun j =>
    ((h.lift.coord i).coord j).sub
      ((((h.ray.1.coord i).mul ((h.lift.tp.mv₀ hb).coord j)).div ht).mono (by simp))

theorem screenCoeff_mag (h : K.Mag 0 (dotProduct τ L.ray)) :
    K.Mag 0 (L.screenCoeff τ) := by
  have h1 : K.Mag 0 ‖L.screenCoeff τ‖ := by
    simp only [norm_screenCoeff]
    simpa using h.norm.inv
  exact h1.of_norm

end Label

variable {n : ℕ}

/-! ## Synthesis
Three nonhub legs A B C suffice. A term proportional to
`(cov C ⬝ᵥ z)²` supplies the desired mixed A,B coefficient.
The rest separates into terms constant along A and B respectively.
-/
namespace ChirpSolve

section
variable {A B C : Label}

private lemma sub_eval (P Q : Quad4) (z : X 4) :
    (P - Q).eval z = P.eval z - Q.eval z := by
  change P.c - Q.c + (P.b - Q.b) ⬝ᵥ z + (P.a - Q.a).bil z z = _
  rw [sub_dotProduct, Mat.sub_bil]
  unfold Quad4.eval
  ring

private def Along (A : Label) (Q : Quad4) : Prop :=
  ∀ z (t : ℝ), Q.eval (z + t • A.ray) = Q.eval z

private lemma Along.descend {Q} (h : Along A Q) (ha : A.Ok) (z : X 4) :
    (onLabel A Q).eval (A.proj.mv z) = Q.eval z := by
  simp only [onLabel, Chirp.eval, Mat.pull_bil]
  rw [dotProduct_comm, Mat.dot_tp_mv]
  change Q.eval _ = _
  rw [← h _ (z 0 / A.freq)]
  rw [← Label.rayAt, ha.rayAt_proj]

private lemma drop_eval (Q : Quad4) (z) :
    (drop A B Q).eval z = Q.eval ((dropMat A B).mv z) := by
  simp only [drop, Quad4.eval, Mat.pull_bil]
  rw [dotProduct_comm, Mat.dot_tp_mv]

private lemma dropMat_mv (z) :
    (dropMat A B).mv z = z - ((B.cov ⬝ᵥ z)/(B.cov ⬝ᵥ A.ray)) • A.ray := by
  have h : dropMat A B = Mat.one 4 -
      (fun i j => (B.cov ⬝ᵥ A.ray)⁻¹ * (A.ray i * B.cov j)) := by
    funext i j; simp only [dropMat, Pi.sub_apply]; ring
  rw [h, Mat.sub_mv, Mat.one_mv, rank_one, div_eq_inv_mul]

private lemma drop_along (h : B.cov ⬝ᵥ A.ray ≠ 0) (Q : Quad4) :
    Along A (drop A B Q) := by
  intro z t
  rw [drop_eval, drop_eval, Mat.mv_add, Mat.mv_smul, dropMat_mv (z := A.ray), div_self h]
  simp

private lemma rest_along (hb : B.Ok) (Q : Quad4)
    (h : Q.a.bil A.ray B.ray + Q.a.bil B.ray A.ray = 0) :
    Along B (Q - drop A B Q) := by
  intro z t
  rw [sub_eval, sub_eval, drop_eval, drop_eval, Mat.mv_add, Mat.mv_smul,
    dropMat_mv (z := B.ray), hb.orth, zero_div, zero_smul, sub_zero, dropMat_mv]
  generalize (_ / _ : ℝ) = s
  simp only [Quad4.eval, dotProduct_add, Mat.bil_add_left, Mat.bil_add_right,
    Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
  linear_combination t * s * h

private lemma third_bil (Q : Quad4) (x y) :
    (third A B C Q).a.bil x y =
      ((Q.a.bil A.ray B.ray + Q.a.bil B.ray A.ray) /
        (2 * (C.cov ⬝ᵥ A.ray) * (C.cov ⬝ᵥ B.ray))) * (C.cov ⬝ᵥ y) * (C.cov ⬝ᵥ x) := by
  simp only [third, mul_assoc, Mat.bil_eq_dot, rank_one, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x C.cov]

private lemma third_along (hc : C.Ok) (Q : Quad4) :
    Along C (third A B C Q) := by
  intro z t
  rw [Quad4.eval, Quad4.eval, third_bil, third_bil]
  simp [third, dotProduct_add, dotProduct_smul, hc.orth]

private lemma mixed_zero (ha : C.cov ⬝ᵥ A.ray ≠ 0) (hb : C.cov ⬝ᵥ B.ray ≠ 0)
    (Q : Quad4) :
    let R := Q - third A B C Q
    R.a.bil A.ray B.ray + R.a.bil B.ray A.ray = 0 := by
  change (Q.a - (third A B C Q).a).bil _ _ + (Q.a - (third A B C Q).a).bil _ _ = _
  rw [Mat.sub_bil, Mat.sub_bil, third_bil, third_bil]
  field_simp
  ring

end

open Far

private lemma signs (i : RayId n) (Q : Chirp) (x) :
    sgn i • (((sgn i : ℝ) • Q).eval x) = Q.eval x := by
  have neg : (-Q).eval x = -Q.eval x := by
    change -Q.c + (-Q.b) ⬝ᵥ x + (-Q.a).bil x x = _
    simp only [Chirp.eval, neg_dotProduct, Mat.neg_bil, neg_add]
  rcases sgn_cases i with h | h <;> simp [h, neg]

private lemma roles_spec (hub : RayId n) (hn : n = 3 ∨ n = 4) :
    let a := (roles hub).1
    let b := (roles hub).2.1
    let c := (roles hub).2.2
    hub ≠ a ∧ hub ≠ b ∧ hub ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  suffices [hub, (roles hub).1, (roles hub).2.1, (roles hub).2.2].Nodup by
    simpa [and_assoc] using this
  suffices ∃ t : RayId n × RayId n × RayId n, [hub, t.1, t.2.1, t.2.2].Nodup by
    exact Classical.epsilon_spec this
  let a : RayId n := some ⟨0, by omega⟩
  let b : RayId n := some ⟨1, by omega⟩
  let c : RayId n := some ⟨2, by omega⟩
  let e := Equiv.swap none hub
  refine ⟨(e a, e b, e c), ?_⟩
  have : [none, a, b, c].Nodup := by simp [a, b, c]
  simpa [e] using this.map e.injective

private lemma put_eval {P : Collision n} (h : P.Ok) {a b c : RayId n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Q : Quad4) (z) :
    ∑ i, sgn i • (put (P.atLeg a) (P.atLeg b) (P.atLeg c) a b c Q i).eval
        ((P.atLeg i).proj.mv z) = Q.eval z := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  swap
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [put, hi]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  have sep {i j} (hij : i ≠ j) : (P.atLeg i).cov ⬝ᵥ (P.atLeg j).ray ≠ 0 := by
    simpa only [Mat.bil_eq_dot, Label.mv_cov] using
      (h.atLeg i).bil_cov_ne (h.atLeg j) (h.dir_ne hij)
  simp only [put, signs, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
  rw [(drop_along (sep hab.symm) _).descend (h.atLeg a),
    (rest_along (h.atLeg b) _ (mixed_zero (sep hac.symm) (sep hbc.symm) _)).descend (h.atLeg b),
    (third_along (h.atLeg c) _).descend (h.atLeg c), sub_eval, sub_eval]
  abel

section
variable {A B C : ℋ Label} {Q : ℋ Quad4} {d : ℝ}

private lemma third_bd (ha : Label.Reg K A) (hb : Label.Reg K B) (hc : Label.Reg K C)
    (hca : K.Lo 0 (C.cov ⬝ᵥ A.ray)) (hcb : K.Lo 0 (C.cov ⬝ᵥ B.ray)) (hq : K.Bd d Q) :
    K.Bd d (third A B C Q) := by
  have h := ((Quad4.bd_iff ..).mp hq).2.2
  have mixed := (h.bil ha.ray.1 hb.ray.1).add (h.bil hb.ray.1 ha.ray.1)
  have den := ((K.const_mag (by norm_num : (2 : ℝ) ≠ 0)).2.mul hca).mul hcb
  rw [Quad4.bd_iff]
  exact ⟨.zero, .zero, .pi fun i => .pi fun j =>
    (((mixed.div den).mul (hc.cov.1.coord i)).mul (hc.cov.1.coord j)).mono (by simp)⟩

private lemma drop_bd (ha : Label.Reg K A) (hb : Label.Reg K B)
    (hba : K.Lo 0 (B.cov ⬝ᵥ A.ray)) (hq : K.Bd d Q) :
    K.Bd d (drop A B Q) := by
  have m : K.Bd 0 (dropMat A B) := .pi fun i => .pi fun j =>
    (K.const_bd (Mat.one 4 i j)).sub
      ((((ha.ray.1.coord i).mul (hb.cov.1.coord j)).div hba).mono (by simp))
  rw [Quad4.bd_iff] at hq ⊢
  exact ⟨hq.1, m.tp.mv₀ hq.2.1, (hq.2.2.pull m).mono (by simp)⟩

private lemma onLabel_bd (ha : Label.Reg K A) (hq : K.Bd d Q) :
    K.Bd d (onLabel A Q) := by
  rw [Quad4.bd_iff] at hq
  rw [Chirp.bd_iff]
  exact ⟨hq.1, ha.lift.tp.mv₀ hq.2.1, (hq.2.2.pull ha.lift).mono (by simp)⟩

private lemma put_bd {P : ℋ (Collision n)} (h : Collision.Reg K P) {a b c : RayId n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : K.Bd d Q) :
    K.Bd d (put (P.atLeg a) (P.atLeg b) (P.atLeg c) a b c Q) := by
  have sep {i j} (hij : i ≠ j) : K.Lo 0 ((P.atLeg i).cov ⬝ᵥ (P.atLeg j).ray) := by
    simpa only [Mat.bil_eq_dot, Label.mv_cov] using
      (h.atLeg i).bil_cov (h.atLeg j) (h.sep _ _ hij)
  have hz := third_bd (h.atLeg _) (h.atLeg _) (h.atLeg _) (sep hac.symm) (sep hbc.symm) hq
  have hx := drop_bd (h.atLeg _) (h.atLeg _) (sep hab.symm) (hq.sub hz)
  refine .pi fun i => ?_
  dsimp only [put]
  apply Scale.Bd.mono _ (zero_add d).le
  apply (K.const_bd _).smul
  have either (p : Prop) [Decidable p] {x y : ℋ Chirp}
      (hx : K.Bd d x) (hy : K.Bd d y) : K.Bd d (if p then x else y) := by
    by_cases hp : p <;> simp only [hp, ↓reduceIte] <;> assumption
  exact either _ (onLabel_bd (h.atLeg _) hx)
    (either _ (onLabel_bd (h.atLeg _) ((hq.sub hz).sub hx))
      (either _ (onLabel_bd (h.atLeg _) hz) .zero))

end
end ChirpSolve

namespace Collision

open Far ChirpSolve

theorem Ok.chirps_hub {P : Collision n} (h : P.Ok) (hub) (Q) :
    P.chirps hub Q hub = 0 := by
  obtain ⟨ha, hb, hc, _⟩ := roles_spec hub h.arity
  simp [chirps, put, ha, hb, hc]

theorem Ok.chirps_eval {P : Collision n} (h : P.Ok) (hub) (Q) (z) :
    ∑ i, sgn i • (P.chirps hub Q i).eval ((P.atLeg i).proj.mv z) = Q.eval z := by
  obtain ⟨-, -, -, hab, hac, hbc⟩ := roles_spec hub h.arity
  exact put_eval h hab hac hbc Q z

theorem Reg.chirps_bd {P : ℋ (Collision n)} (h : Collision.Reg K P)
    (hub : ℋ (RayId n)) {Q : ℋ Quad4} {b : ℝ} (hQ : K.Bd b Q) :
    K.Bd b (P.chirps hub Q) := by
  suffices K.Bd b (fun hub => P.chirps hub Q) from this.coord hub
  refine .pi fun hub => ?_
  have hn := Ev.const_iff.mp (h.ok.mono fun h => h.arity)
  obtain ⟨-, -, -, hab, hac, hbc⟩ := roles_spec hub hn
  exact put_bd h hab hac hbc hQ

end Collision

namespace Far.StarGate

private theorem cases_chirp (s : StarGate n) (L : Addr → Label) (Q : Addr → Quad4) (a : Addr) :
    (∃ j k, j ∈ s.keys ∧ s.port j k = a ∧
      s.chirps L Q a = (s.collision L j).chirps (s.share.getD none) (Q j) k) ∨
    (s.chirps L Q a = 0 ∧ ∀ j ∈ s.keys, ∀ k, s.port j k ≠ a) := by
  unfold chirps
  dsimp only
  split
  · rename_i p; exact .inl ⟨_, _, p.1, p.2, rfl⟩
  · rename_i h
    right; refine ⟨rfl, fun j hj k e => h ?_⟩
    exact Classical.epsilon_spec
      (show ∃ ik : Addr × RayId n, ik.1 ∈ s.keys ∧ s.port ik.1 ik.2 = a from ⟨(j, k), hj, e⟩)

/-- One chirp per port; each row realizes the target quadratic mismatch. -/
theorem mismatch_chirps (s : StarGate n) (L : Addr → Label) (Q : Addr → Quad4)
    {i} (hi : i ∈ s.keys) (hL : ∀ j ∈ s.keys, (s.collision L j).Ok) :
    (s.row i).mismatch L (s.chirps L Q) = (Q i).eval := by
  have port (k) : s.chirps L Q (s.port i k) =
      (s.collision L i).chirps (s.share.getD none) (Q i) k := by
    rcases cases_chirp s L Q (s.port i k) with ⟨j, l, hj, e, c⟩ | h
    · obtain ⟨rfl, p⟩ := s.port_eq.mp e
      rw [c]
      rcases p with rfl | p
      · rfl
      · rw [p, Option.getD_some, (hL _ hj).chirps_hub, (hL _ hi).chirps_hub]
    · exact (h.2 i hi k rfl).elim
  funext z
  rw [← (hL i hi).chirps_eval (s.share.getD none)]
  simp_rw [← port]
  rw [Fintype.sum_option, add_comm]
  unfold Row.mismatch
  rw [show @sgn n none = -1 by rfl, neg_smul, one_smul]
  rfl

/-- Bounds preserved: if the quadratic mismatch coefficients have exponent
`b`, so do all the chirp coefficients. -/
theorem chirps_bd (s : ℋ (StarGate n)) (L : ℋ (Addr → Label))
    (Q : ℋ (Addr → Quad4)) {b : ℝ}
    (hL : ∀ i : ℋ Addr, Ev (i ∈ s.keys) → Collision.Reg K (s.collision L i))
    (hQ : ∀ i : ℋ Addr, Ev (i ∈ s.keys) → K.Bd b (Q i))
    (a : ℋ Addr) : K.Bd b (s.chirps L Q a) := by
  rcases Ev.or_iff.mp (Ev.all (cases_chirp s L Q a)) with h | h
  · obtain ⟨i, h⟩ := Ev.exists_iff.mp h
    obtain ⟨k, h⟩ := Ev.exists_iff.mp h
    have hi := (Ev.and_iff.mp h).1
    exact (((hL i hi).chirps_bd (s.share.getD none) (hQ i hi)).coord k).congr
      (h.mono fun e => e.2.2.symm)
  · exact Scale.Bd.zero.congr (h.mono fun e => e.1.symm)

end Far.StarGate

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
