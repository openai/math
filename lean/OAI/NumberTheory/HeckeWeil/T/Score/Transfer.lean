module
public import OAI.NumberTheory.HeckeWeil.T.Score.Direct
public import OAI.NumberTheory.HeckeWeil.T.Norm.Toll

/-!
# Sector transfer of operator cost bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K X Y : Type} [Field K] [Finite X] [Finite Y]

/-- Operator between sectors. -/
def maskMat (B : Set X) (D : Set Y) (A : Matrix Y X K) : Matrix Y X K :=
  Matrix.of fun y x => if x ∈ B ∧ y ∈ D then A y x else 0

omit [Finite Y] in
lemma mv_maskMat (B : Set X) (D : Set Y) (A : Matrix Y X K) (T) :
    mv (maskMat B D A) T = D.indicator (mv A (B.indicator T)) := by
  let := Fintype.ofFinite X
  ext y
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy, mv_apply, mv_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B <;> simp [maskMat, hx, hy]
  · simp [hy, mv_apply, maskMat]

lemma IsLocal.mask {S : Type} {L : Layout S X} {M : Layout S Y} {A : Matrix Y X K}
    (h : IsLocal L M A) {B D} (hB : Box L.view B) (hD : Box M.view D) :
    IsLocal L M (maskMat B D A) := by
  have hd : Box (M.prod L).view {p | p.2 ∈ B ∧ p.1 ∈ D} :=
    (hB.pull (W := (M.prod L).view) (f := Prod.snd) fun _ _ _ r => r.2).inter
      (hD.pull (f := Prod.fst) fun _ _ _ r => r.1)
  unfold IsLocal
  convert! h.raw.mul (box_pure hd) using 1
  ext; simp [maskMat, Set.indicator]

lemma Tariff.fee_mask (C : Tariff K) {s : X → ℝ} {t : Y → ℝ} {B D} {a b : ℝ}
    (hs : ∀ x ∈ B, s x = a) (ht : ∀ y ∈ D, t y = b) (A : Matrix Y X K) :
    C.feeOp (maskMat B D A) ≤ ↑(a - b) + C.toll s t A := by
  refine (C.feeOp_le ..).mpr fun T => ?_
  rw [mv_maskMat]
  have h := ((C.marks_project t D _).trans (C.marks_mv s t A (B.indicator T)))
  rw [C.marks_level (mono_indicator.mpr fun y hy _ => ht y hy),
    C.marks_level (mono_indicator.mpr fun x hx _ => hs x hx)] at h
  replace h := add_le_add_left h (↑(-b) : WithBot ℝ)
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero,
    add_right_comm, add_assoc _ (↑a : WithBot ℝ), ← WithBot.coe_add, add_assoc] at h
  exact h.trans (add_le_add (C.mass_project ..) le_rfl)

namespace Price

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Tariff K}
variable (P : Price E C)

/-- Every box-to-box action charged at a fixed amount plus operator cost. -/
def pass (V : View E X) (W : View E Y) (A : Matrix Y X K) (j : WithBot ℝ) : Prop :=
  ∀ {B D}, Box V B → Box W D → ∀ T,
    P.book.vval W (mv (maskMat B D A) T) ≤
      P.book.vval V T + j + C.feeOp (maskMat B D A)

lemma pass_local {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) :
    P.pass L.view M.view A 0 := by
  intro B D hB hD T
  rw [P.rules.vval_view, P.rules.vval_view, add_zero]
  exact P.rules.val_mv (h.mask hB hD) _

lemma sc_pass {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : V.Score s) (ht : W.Score t) {A : Matrix Y X K} {j}
    (h : ∀ n, 0 < n → P.pass (V.pow n) (W.pow n) (tpiMat (fun _ => A)) (n • j))
    (T : X → K) :
    P.score W t (mv A T) ≤ P.score V s T + j + C.toll s t A := by
  obtain ⟨u, hu, hv⟩ := finite_cover W.fin
  have g := P.fold hu
  apply le_of_thin
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V g.nonneg (half_pos he),
    marginal_light W g.nonneg (half_pos he)] with n hn l k
  let F := tpiMat (fun _ : Fin n => A)
  have toll : C.toll (tsumScore s n) (tsumScore t n) F = n • C.toll s t A := by
    simpa using! C.toll_pi (fun _ : Fin n => s) (fun _ => t) (fun _ => A)
  rw [show (n : ℝ) * ε = n * (ε / 2) + n * (ε / 2) by ring, WithBot.coe_add, ← add_assoc,
    nsmul_add, nsmul_add, ← toll]
  refine (P.cut_soft g hv hn ht _).trans (k.bound g.nonneg fun m => ?_)
  have eq : tpow (mv A T) n = mv F (tpow T n) := (mv_pi _ _).symm
  rw [Marginal.cut, eq, ← sum_cut V T, mv_sum, ind_sum]
  refine (add_le_add (g.vbound ((W.supp_pow n).trans hv) _) le_rfl).trans ?_
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine l.bound g.nonneg fun q => ?_
  have pass := h n hn q.box m.box (q.cut T)
  have ee : q.cell.indicator (q.cut T) = q.cut T := by
    ext x; by_cases e : x ∈ q.cell <;> simp [Marginal.cut, e]
  rw [mv_maskMat, ee] at pass
  have fee := C.fee_mask (fun x hx => Marginal.on (m := q) hs hx)
    (fun y hy => Marginal.on (m := m) ht hy) F
  refine (add_le_add (pass.trans (add_le_add le_rfl fee)) le_rfl).trans ?_
  rw [add_assoc, add_right_comm (↑(q.mark s - m.mark t) : WithBot ℝ),
    ← WithBot.coe_add, sub_add_cancel, ← add_assoc, add_right_comm _ (n • j)]
  exact add_le_add (add_le_add (P.cut_le hn hs q T) le_rfl) le_rfl

lemma sc_mv {L : Layout E X} {M : Layout E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : L.view.Score s) (ht : M.view.Score t) {A : Matrix Y X K}
    (h : IsLocal L M A) (T) :
    P.score M.view t (mv A T) ≤ P.score L.view s T + C.toll s t A := by
  rw [← add_zero (P.score L.view s T)]
  refine P.sc_pass hs ht (fun n _ => ?_) T
  rw [smul_zero]
  exact P.pass_local (IsLocal.pi (fun _ => h))

end Price

end OAI.NumberTheory.HeckeWeil.T
