module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Pull

/-!
# Coordinate sections in the tower
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space

private abbrev w (i n : ℕ) : HMat ℕ := n • HMat.diagId {i}

private lemma valid_w (i n) : Valid 1 (w i n) :=
  ⟨Nat.one_pos, ((HMat.Standard.diagId _).nsmul _).nsmul _⟩

variable (T : Tower) [T.CoreBridge] (i : ℕ)

private lemma line_w (n : ℕ) :
    T.levelLine 1 (w i n) = (n • (T.curve i).theta KB).pull (T.E.axis KB color i) := by
  rw [w, T.levelLine_nsmul (((HMat.Standard.diagId _).nsmul _)), levelLine, one_pow,
    one_smul, Curve.width_diagId_singleton, Line.pull_nsmul]
  rfl

private def val (n : ℕ) : ((T.curve i).X KB).Fn →ₗ[KB] T.A :=
  T.ofLevel 1 (w i n) ∘ₗ (T.E.axis KB color i).comap.toLinearMap

private lemma on_axis {s} {n : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects) :
    (T.E.axis KB color i).comap s ∈ (T.levelLine 1 (w i n)).sects := by
  rw [line_w]
  exact Line.comap_mem _ _ hs

private lemma val_mul {s t} {n m : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects)
    (ht : t ∈ (m • (T.curve i).theta KB).sects) :
    val T i (n + m) (s*t) = val T i n s * val T i m t := by
  change T.ofLevel _ _ ((T.E.axis KB color i).comap (s*t)) = _
  rw [map_mul, w, add_smul]
  exact T.ofLevel_mul Nat.one_pos (valid_w i n).2 (valid_w i m).2
    (on_axis T i hs) (on_axis T i ht)

private lemma val_pow {s} {n : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects) (k : ℕ) :
    val T i (k*n) (s^k) = val T i n s ^ k := by
  change T.ofLevel _ _ ((T.E.axis KB color i).comap (s^k)) = _
  rw [map_pow, w, mul_smul]
  exact T.ofLevel_pow Nat.one_pos (valid_w i n).2 (on_axis T i hs) k

omit [T.CoreBridge] in
private lemma z_mem : (T.curve i).sz KB ∈ ((1:ℕ) • (T.curve i).theta KB).sects := by
  rw [one_smul]
  exact (T.curve i).sz_mem KB

variable [Seeds T]

private lemma vx : T.sx i = val T i 2 ((T.curve i).sx KB) := Seeds.sx i
private lemma vy : T.sy i = val T i 3 ((T.curve i).sy KB) := Seeds.sy i
private lemma vz : T.sz i = val T i 1 ((T.curve i).sz KB) := by
  rw [Seeds.sz, val, w, one_smul]
  rfl

public lemma equation : T.sy i ^ 2 =
    T.sx i ^ 3 + (T.curve i).a * T.sx i * T.sz i ^ 4 + (T.curve i).b * T.sz i ^ 6 := by
  have hz : (T.curve i).sz KB ^ 4 ∈ ((4*1:ℕ) • (T.curve i).theta KB).sects := by
    rw [mul_smul]
    exact Line.pow_mem (z_mem T i) _
  have hx := (T.curve i).sx_mem KB
  rw [mul_assoc, vx, vy, vz,
    ← val_pow T i ((T.curve i).sy_mem KB), ← val_pow T i hx, ← val_pow T i (z_mem T i),
    ← val_pow T i (z_mem T i), ← val_mul T i hx hz,
    ← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, ← map_zsmul]
  norm_num only [Nat.reduceMul, Nat.reduceAdd]
  rw [← map_add, ← map_add]
  apply congrArg (val T i 6)
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
  refine Fn.ext _ _ fun P => ?_
  exact P.eqn

public lemma sx_bpf : T.Bpf (T.sx i) (T.sz i) := by
  rw [vx, vz]
  apply (T.ofLevel_bpf Nat.one_pos (valid_w i 2).2 (valid_w i 1).2
    (on_axis T i ((T.curve i).sx_mem KB)) (on_axis T i (z_mem T i))).mpr
  intro R P
  exact (T.E.axis KB color i P).x_or_z

public lemma sy_bpf : T.Bpf (T.sy i) (T.sz i) := by
  rw [vy, vz]
  apply (T.ofLevel_bpf Nat.one_pos (valid_w i 3).2 (valid_w i 1).2
    (on_axis T i ((T.curve i).sy_mem KB)) (on_axis T i (z_mem T i))).mpr
  intro R x
  let P := T.E.axis KB color i x
  change IsUnit P.y ∨ IsUnit P.z
  refine or_iff_not_imp_right.mpr fun h => ?_
  rw [(P.near h).2]
  exact (P.near h).1

public lemma sx_one : T.sx i ∈ T.level 1 ((2:ℕ) • HMat.diagId {i}) ∧
    T.levelSection 1 ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
      (T.E.axis KB color i).comap ((T.curve i).sx KB) :=
  realize (valid_w i 2) (on_axis T i ((T.curve i).sx_mem KB)) (Seeds.sx i).symm

public lemma sy_one : T.sy i ∈ T.level 1 ((3:ℕ) • HMat.diagId {i}) ∧
    T.levelSection 1 ((3:ℕ) • HMat.diagId {i}) (T.sy i) =
      (T.E.axis KB color i).comap ((T.curve i).sy KB) :=
  realize (valid_w i 3) (on_axis T i ((T.curve i).sy_mem KB)) (Seeds.sy i).symm

public lemma sz_one : T.sz i ∈ T.level 1 (HMat.diagId {i}) ∧
    T.levelSection 1 (HMat.diagId {i}) (T.sz i) =
      (T.E.axis KB color i).comap ((T.curve i).sz KB) := by
  have h := realize (T := T) (valid_w i 1) (on_axis T i (z_mem T i)) (vz T i).symm
  simpa only [w, one_smul] using h

variable {T i} {j : ℕ} {P : QMat ℕ ℕ} [T.Levels]

private lemma pull_val (s : ∀ c : Color, ((c.curve T.E).X KB).Fn)
    (n : ℕ) (hs : s (color i) ∈ (n • (T.curve i).theta KB).sects)
    (hP : P.Allowed) (he : QMat.unitRow i * P = QMat.unitRow j) :
    T.pull P (val T i n (s (color i))) = val T j n (s (color j)) := by
  have hp (k) : P i k = if k = j then 1 else 0 := by
    rw [← QMat.unitRow_mul_apply _ _ (), he, QMat.unitRow_apply]
  have hc : color i = color j := hP.color (by rw [hp, ite_eq_left rfl]; exact one_ne_zero)
  let B := QMat.diagId {i} * P
  have hBi (k) : B i k = if k = j then 1 else 0 := by
    unfold B
    rw [QMat.diagId_mul_apply, ite_eq_left (Finset.mem_singleton_self _), hp]
  have hB : B.Integral True color color := by
    have hBa : B.Allowed := (QMat.Graded.diagId _).mul hP
    refine ⟨hBa.color, ?_⟩
    intro k l
    dsimp only [B]
    simp only [QMat.diagId_mul_apply, Finset.mem_singleton]
    split
    · subst k
      rw [hp]
      split
      · exact one_mem _
      · exact zero_mem _
    · exact zero_mem _
  have he' := T.E.lin_axis_proj kbI color color (j := j)
    ((hBi j).trans (ite_eq_left rfl)) (fun k h => (hBi k).trans (ite_eq_right h))
  have hlevel : val T i n (s (color i)) ∈ T.level 1 (w i n) :=
    T.ofLevel_mem Nat.one_pos (valid_w i n).2 _
  have hon : (w i n).On {i} := by
    rw [w, ← Nat.cast_smul_eq_nsmul ℝ]
    exact (HMat.on_diagId _).smul _
  rw [← pull_diag hon (T.level_le _ _ hlevel), Seeds.pull_pull hP (.diagId _)]
  unfold val
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [ofLevel, ofLevel, T.pull_ofSection Nat.one_pos Nat.one_pos
    (T.levelLine_strict (valid_w i n).2) hB rfl (on_axis T i hs), line_w, line_w,
    ← Line.pull_comp, ← comp_comap, he']
  unfold Tower.curve
  rw [hc, Curve.axisAt_self]

public lemma pull_coords (hP : P.Allowed) (he : QMat.unitRow i * P = QMat.unitRow j) :
    T.pull P (T.sx i) = T.sx j ∧ T.pull P (T.sy i) = T.sy j ∧ T.pull P (T.sz i) = T.sz j := by
  simp only [vx,vy,vz]
  exact ⟨pull_val (fun c => (c.curve T.E).sx KB) _ ((T.curve i).sx_mem KB) hP he,
    pull_val (fun c => (c.curve T.E).sy KB) _ ((T.curve i).sy_mem KB) hP he,
    pull_val (fun c => (c.curve T.E).sz KB) _ (z_mem T i) hP he⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
