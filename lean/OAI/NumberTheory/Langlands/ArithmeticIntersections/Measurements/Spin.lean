module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Fork
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Single-leaf movement

A two-leaf conjugacy, and the single-leaf lower bound.

Writing X, Y for the two factors, W = X+Y; gate R adds first to
second; Z is the gate image of Y. R fixes W. We have ⟨Z, X⟩ ≤ 0 by
replication: with two leaves, pairing of transformed leaf sum against
center is ≥ 2⟨Z, X⟩ by superadditivity, also precisely ⟨Z, X⟩ by shear
between leaves conjugating to a single gate. Thus Z+X has squared
norm ≤ 2r, where r is the variance. Pairing with W gives ≥ 2r,
so Z+X = W. Now let P be Z with the two factors swapped.
⟨P, X⟩ = ⟨Z, Y⟩. And ⟨P, Z⟩ = ⟨Z, Y⟩: equivalently
⟨DY, Y⟩ = ⟨RY, Y⟩ for D = R swap R the opposite shear, by
Walsh conjugacy as in the manuscript.
Thus twice ⟨Z, Y⟩ is at most ⟨P, W⟩ = r, as desired.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Relabel
open scoped Ac

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K] {F : Frame c K} (h : F.Valid)
  {x : Assignment F} {v : ℝ} (hx : x.Gaussian v)

local notation "B" => c.bit
local notation "G" => Control.add c
local notation "R" => Control.relabel G
local notation "E" => Control.relabel (Control.both G G)
local notation "S" => ten (refl B) R

private theorem shear : (E).trans S = (S).trans ((G).first B) := by
  apply Relabel.ext
  rintro i ⟨x, y, z⟩
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change Walsh.xor (Walsh.xor x y) (Walsh.xor x z) = Walsh.xor y z
  funext a
  cases hx : x a <;> cases hy : y a <;> cases hz : z a <;> simp [Walsh.xor, hx, hy, hz]

local notation "f" => x.flag B
local notation "X" => F.pack B B f 0
local notation "Y" => F.pack B B 0 f
local notation "W" => F.pack B B f f
local notation "Z" => act h R Y

include hx

private theorem invariant : (R).act h W = W := by
  rw [← hx.tensor]
  exact hx.toCharge.iso (h.moveIso (R).matches' (R).run)

private theorem shear_flag :
    (S).act h ((E).act h (F.pack B _ 0 W)) =
      (assoc B B B).act h (F.pack _ B Z f) := by
  rw [← trans_act, shear, trans_act, ten_pack, invariant h hx, act_zero,
    Control.first_pack]

public theorem Assignment.Gaussian.double_motion :
    motion h.toLaw ((G).both G) W = x.cost h.toLaw := by
  unfold Assignment.cost motion
  rw [← Frame.zero_pack, ← Frame.zero_pack]
  change dist _ ((E).act h (F.pack B _ 0 W)) ^ 2 = dist Y Z ^ 2
  rw [← dist_act h S, shear_flag h hx, ten_pack, act_zero, invariant h hx,
    ← assoc_pack h, dist_act, h.dist_pack_left, Clock.mass_bit,
    Real.sqrt_one, one_mul]

private theorem beta : (Z).pair X ≤ 0 := by
  let ctr := F.pack B ((B).tensor B) f 0
  have L : h.wingL B X = ctr := by rw [h.wingL_pack, F.pack_zero_zero]
  have T : h.wingR B X = ctr := by rw [h.wingR_pack, F.pack_zero_zero]
  suffices (Z).pair X + (Z).pair X ≤ (Z).pair X by linarith only [this]
  calc
    _ = (h.wingL B Z).pair ctr + (h.wingR B Z).pair ctr := by
      rw [← L, h.pair_wingL, L, ← T, h.pair_wingR, Clock.mass_bit, one_mul]
    _ ≤ ((E).act h (F.pack B _ 0 W)).pair ctr := by
      rw [Control.both_pack]
      exact Score.pair_add_le (Score2.l2 _) (Score2.l2 _) ctr.l2
    _ = _ := by
      rw [← pair_act h S, shear_flag h hx]
      unfold ctr
      rw [ten_pack, refl_act, act_zero, ← F.pack_zero_zero B B, ← assoc_pack h,
        pair_act, h.pair_pack]
      simp [hx.mean_flag]

local notation "r" => Real.log 2 * v

include h

private theorem energyY : (Y).pair Y = r := by
  simp [h.pair_pack, hx.pair_diag]

private theorem pairWX : (X).pair W = r := by
  simp [h.pair_pack, hx.pair_diag, hx.mean_flag]

private theorem split : Z + X = W := by
  have hZ : (Z).pair W = r := by
    rw [← invariant h hx, pair_act]
    simp [h.pair_pack, hx.pair_diag, hx.mean_flag]
  have hZW : r + r ≤ (Z + X).pair W := by
    calc
      _ = (Z).pair W + (X).pair W := by rw [hZ, pairWX h hx]
      _ ≤ _ := Score.pair_add_le (Score2.l2 _) (Score2.l2 _) (Score2.l2 _)
  have hW : (W).pair W = r + r := by simp [h.pair_pack, hx.pair_diag, hx.mean_flag]
  have hX : (X).pair X = r := by simp [h.pair_pack, hx.pair_diag]
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [Score2.dist_sq_pair, hW, Score2.toScore_add,
    Score.add_pair_self (Score2.l2 _) (Score2.l2 _), pair_act, energyY h hx, hX]
  rw [Score2.toScore_add] at hZW
  linarith only [hZW, beta h hx]

local notation "σ" => swap B B
local notation "D" => Relabel.trans (Relabel.trans R σ) R

omit h hx in
private theorem twice : (R).trans R = refl _ := by
  refine Relabel.ext fun i ⟨x, y⟩ => Prod.ext rfl ?_
  exact (Walsh.shift x).left_inv y

omit h hx in
private theorem D_eq : D = ((σ).trans R).trans σ := by
  refine Relabel.ext fun i ⟨x, y⟩ => Prod.ext (Walsh.xor_comm x y) ?_
  change Walsh.xor (Walsh.xor x y) x = y
  erw [Walsh.xor_comm]
  exact (Walsh.shift x).left_inv y

omit h hx

private noncomputable def mat : (B).Mat B := fun _ => Walsh.matrix _

private noncomputable def inv : (B).Mat B := fun _ => Walsh.inverse _

private theorem mat_left (i) : ((mat (c := c)).seq inv) i = (B).idMat i := by
  classical
  let ft := Fintype.ofFinite ((B).idx i)
  rw [Frame.seq_apply, PureWire.idMat, moveMatrix_id]
  exact @Walsh.inverse_matrix _ _ ft (fun _ _ => Classical.propDecidable _)

private theorem mat_right (i) : ((inv (c := c)).seq mat) i = (B).idMat i := by
  classical
  let ft := Fintype.ofFinite ((B).idx i)
  rw [Frame.seq_apply, PureWire.idMat, moveMatrix_id]
  exact @Walsh.matrix_inverse _ _ ft (fun _ _ => Classical.propDecidable _)

private noncomputable def wal : F.Iso B B :=
  h.toLaw.ofMatrices (.refl _) mat inv (.of_forall mat_left) (.of_forall mat_right)

private noncomputable def both : F.Iso ((B).tensor B) ((B).tensor B) :=
  h.toLaw.tensor (wal h) (wal h)

include h

include hx in
private theorem both_Y : carry (both h).toIsoA Y = Y := by
  unfold both
  rw [h.pack_nat, carry_zero, hx.toCharge.iso]

omit [LengthComplete K] [TensorMeasured K] in
private theorem both_hom :
    (both h).hom = F.map _ _ (mat.tensor mat) := by
  change (F.mul _ _).inv ≫ₐ F.map _ _ mat ⊗ₐ F.map _ _ mat ≫ₐ (F.mul _ _).hom = _
  rw [h.mul_nat (.refl _) (.refl _), IsoA.inv_hom_seq]

omit h in
private theorem move_mul {α : Type} [Fintype α] (g : α → α)
    (hg : Function.Involutive g) (m : Matrix α α ℚ) (x y : α) :
    (moveMatrix g * m) x y = m (g x) y := by
  classical
  simp [Matrix.mul_apply, moveMatrix_apply,
    show ∀ z, x = g z ↔ g x = z from fun z => by rw [← hg.injective.eq_iff, hg z]]

omit [LengthComplete K] [TensorMeasured K] in
private theorem interchange :
    ((R).iso h.toLaw).trans (both h).toIsoA =
      (both h).toIsoA.trans ((D).iso h.toLaw) := by
  rw [D_eq]
  apply IsoA.ext
  let d := ((σ).trans R).trans σ
  change F.map _ _ (fun i => moveMatrix ((R).run i)) ≫ₐ (both h).hom =
    (both h).hom ≫ₐ F.map _ _ (fun i => moveMatrix (d.run i))
  rw [both_hom, ← h.map_seq (.refl _) (.refl _), ← h.map_seq (.refl _) (.refl _)]
  refine h.map_congr (.of_forall fun i => ?_)
  have hd : Function.Involutive (d.run i) :=
    fun ⟨x, y⟩ => Prod.ext ((Walsh.shift y).left_inv x) rfl
  let := Fintype.ofFinite (((B).tensor B).idx i)
  rw [Frame.seq_apply, Frame.seq_apply]
  refine Matrix.ext ?_
  rintro ⟨a, b⟩ ⟨x, y⟩
  erw [mul_moveMatrix, move_mul _ hd]
  change Walsh.chi a x * Walsh.chi b (Walsh.xor x y) =
    Walsh.chi (Walsh.xor b a) x * Walsh.chi b y
  erw [Walsh.chi_xor, Walsh.xor_chi]
  ring

include hx

local notation "P" => act h σ Z

omit hx in
private theorem px : (P).pair X = (Z).pair Y := by
  rw [← swap_pack h 0 f, pair_act]

private theorem pw : (P).pair W = r := by
  conv_lhs => arg 2; rw [← swap_pack h _ _]
  rw [pair_act, ← invariant h hx, pair_act]
  simp [h.pair_pack, hx.pair_diag, hx.mean_flag]

private theorem pz : (P).pair Z = (Z).pair Y := by
  have hw : carry (both h).toIsoA Z = act h D Y := by
    rw [act, ← carry_trans, interchange h, carry_trans, both_Y h hx]
    rfl
  conv_rhs => rw [← pair_carry (both h).toIsoA, hw, both_Y h hx]
  rw [← pair_act h R, ← trans_act h R R, twice, refl_act]
  rw [trans_act, trans_act]

public theorem Assignment.Gaussian.spin :
    Real.log 2 * v ≤ x.cost h.toLaw := by
  have le : (P).pair Z + (P).pair X ≤ (P).pair W := by
    rw [Score.pair_comm _ (Z).toScore, Score.pair_comm _ (X).toScore,
      Score.pair_comm _ (W).toScore, ← split h hx]
    exact Score.pair_add_le (Score2.l2 _) (Score2.l2 _) (Score2.l2 _)
  rw [pw h hx, pz h hx, px h] at le
  unfold cost motion
  rw [← Frame.zero_pack]
  change _ ≤ dist Y Z ^ 2
  rw [dist_comm, Score2.dist_sq_pair, pair_act, energyY h hx]
  linarith only [le]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K] {F : Frame c K} (h : F.Valid)

/-- To recover a family of Gaussian assignments, it suffices to prove
additivity of star motion. -/
theorem recovered_of_motion {m : ℕ} {x : Fin m → Assignment F}
    (hx : ∀ i, (x i).Gaussian 1)
    (hm : MotionLaw h.toLaw (fun i => (x i).flag c.bit)) :
    Recovered h.toLaw x where
  gaussian := hx
  bound i := by simpa only [mul_one] using (hx i).spin h
  motionLaw := hm
  injective := by
    suffices ∀ i j, i < j → (x i).flag c.bit ≠ (x j).flag c.bit from by
      intro i j e
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (this _ _ lt e).elim
      · exact eq
      · exact (this _ _ gt e.symm).elim
    intro i j lt e
    have d := hm.two_one lt
    rw [e, (hx j).double_motion h] at d
    change (x j).cost _ = (x j).cost _ + (x j).cost _ at d
    linarith [(hx j).spin h, Real.log_pos (by norm_num : (1:ℝ)<2)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
