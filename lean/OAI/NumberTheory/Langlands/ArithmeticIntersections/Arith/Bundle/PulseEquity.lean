module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseOrder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Paying order inside a modification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

variable {A : R.Bundle}

section Local

variable {v : R.Place} (s : Specialization v) (a b : ℝ)

private def credit (q : v.Lat A) (X : A.Cut) :=
  rk (s.strip a b A X ⊓ q) - (A.rank - rk X) * a

private lemma count_cells {L : Type*} [Lattice L] [Ranked L]
    (x y k q : L) (hk : k ≤ x ⊓ y) :
    rk (x ⊓ q) - rk (k ⊓ q) ≤ gap (x ⊓ q) y + (rk (x ⊓ y) - rk k) := by
  have hx : k ≤ x := hk.trans inf_le_left
  have h := gap_triangle (x ⊓ q) (x ⊓ y) k
  rw [gap, gap, gap, show (x ⊓ q) ⊓ k = k ⊓ q by rw [inf_comm, ← inf_assoc, inf_eq_left.mpr hx],
    ← inf_assoc, inf_eq_left.mpr (inf_le_left (a := x) (b := q)),
    inf_eq_right.mpr hk] at h
  exact h

private lemma credit_diff [s.Good] (q : v.Lat A) (X Y : A.Cut) :
    credit s a b q X - credit s a b q (X ⊓ Y) ≤
      a * gap X Y + gap (s.strip a b A X ⊓ q) (s.strip a b A Y) + s.excess a b A X Y := by
  let f := s.strip a b A
  have mono := s.monotone_strip a b A
  have h : rk (f X ⊓ f Y) - rk (f (X ⊓ Y)) = s.excess a b A X Y := by
    unfold f
    rw [s.rank_strip, Specialization.strip, Specialization.strip, ← v.grow_inf,
      v.rank_grow, add_sub_add_left_eq_sub]
    rfl
  have g := count_cells (f X) (f Y) (f (X ⊓ Y)) q
    (le_inf (mono inf_le_left) (mono inf_le_right))
  rw [h] at g
  unfold f at g
  rw [credit, credit, gap]
  linarith only [g]

end Local

variable {ι : Type*} [Fintype ι] {v : ι → R.Place}
  (hv : Pairwise fun i j => (v i).Coprime (v j))
  (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good] {a b : ℝ}
  (hab : a ≤ b)

section Payment

variable (q : ∀ i, (v i).Lat A)
  (lo : ∀ i, (v i).scalarLat A a ≤ q i)
  (hi : ∀ i, q i ≤ (v i).scalarLat A b)
  {X Y : A.Cut}

include hv hab lo hi

private lemma credit_sum (hx : A.Rational X) :
    (A.patch v q Finset.univ).d X = ↑(A.rd X + ∑ i, (v i).weight * credit (s i) a b (q i) X) := by
  rw [EReal.coe_add, hx.coe_rd, ← d_form]
  refine d_patch A q (hv.set_pairwise _) X _ fun i _ => ?_
  rw [d_form]
  exact (s i).d_lat hab A X (q i) (lo i) (hi i)

omit hab lo hi in
private lemma diff_sum [Excess R] (a b : ℝ) (hx : A.Rational X) (hy : A.Rational Y) :
    let c := fun Z => (A.rd Z + ∑ i, (v i).weight * credit (s i) a b (q i) Z)
    c X - c (X ⊓ Y) ≤ A.rd (X ⊔ Y) - A.rd Y + (∑ i, (v i).weight) * (a * gap X Y) +
      ∑ i, (v i).weight * gap ((s i).strip a b A X ⊓ q i) ((s i).strip a b A Y) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (credit_diff (s i) a b (q i) X Y) (v i).weight_pos.le
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul] at h
  have g := sum_weight_mul_excess_le hv s Finset.univ (fun _ => a) (fun _ => b) hx hy
  dsimp only [rd]
  linarith only [g, h]

end Payment

open Place

include hv hab

lemma pay_tensor [Compatible R] [Excess R] [DeviationAPI]
    (B : R.Bundle) (q : ∀ i, (v i).Lat B)
    (lo : ∀ i, (v i).scalarLat B a ≤ q i)
    (hi : ∀ i, q i ≤ (v i).scalarLat B b)
    {X X' : A.Cut} (hx : A.Rational X) (hx' : A.Rational X') (h : X ≤ X')
    {Y : (A.tensor B).Cut} (hy : (A.tensor B).Rational Y)
    (hle : X.tensor ⊤ ≤ Y) (t : ℝ) :
    let T := A.tensor B
    let F : T.Cut := X'.tensor ⊤
    (t - (∑ i, (v i).weight) * a) * gap F Y - (T.rd (F ⊔ Y) - T.rd Y) ≤
      A.put X X' t * rk (⊤ : B.Cut) + (rk X' - rk X) * (B.patch v q Finset.univ).rep.put ⊥ ⊤ 0 +
      ∑ i, (v i).weight *
        gap ((s i).strip a b T F ⊓ (0 : (v i).Lat A).tensor (q i)) ((s i).strip a b T Y) := by
  intro T F
  let Q (i) := (0 : (v i).Lat A).tensor (q i)
  let C := (B.patch v q Finset.univ).rep
  let T' := A.tensor C
  let c (Z) := T.rd Z + ∑ i, (v i).weight * credit (s i) a b (Q i) Z
  have dC (Z : T.Cut) (hz : T.Rational Z) : T'.d Z = ↑(c Z) := by
    have sq (i η) : (0 : (v i).Lat A).tensor ((v i).scalarLat B η) =
        (v i).scalarLat T η := by
      have e : (v i).scalarLat A 0 = 0 := Lat.form_injective (Form.shift_zero ..)
      rw [← e, Lat.scalar_tensor, zero_add]
    have hd := credit_sum hv s hab Q
      (fun i => (sq i a).symm.trans_le (Lat.tensor_mono le_rfl (lo i)))
      (fun i => (Lat.tensor_mono le_rfl (hi i)).trans_eq (sq i b)) hz
    have hp : T.patch v Q Finset.univ = T'.form := by
      change (A.tensor B).patch v (fun i => (0 : (v i).Lat A).tensor (q i)) _ =
        (A.tensor (B.patch v q Finset.univ).rep).form
      rw [A.patch_tensor (hv.set_pairwise _) B (fun _ => 0) q,
        patch_zero A (hv.set_pairwise _), ← tensor_form, Form.form_rep]
    rw [hp, d_form] at hd
    exact hd
  let K := F ⊓ Y
  have hf : T.Rational F := hx'.tensor B.rational_top
  have hd := dC K (hf.inf hy)
  have hk : T'.Rational K := d_ne_bot.mp (by rw [hd]; simp)
  have pay := le_put (hx.tensor C.rational_top) (hx'.tensor C.rational_top) hk
    (le_inf (Sb.tensor_mono h le_rfl) hle) inf_le_left t
  have high := put_tensor hx hx' h C.rational_top t 0
  rw [add_zero] at high
  have k : c K - c F + t * gap F Y ≤ A.put X X' t * rk (⊤ : B.Cut) +
      (rk X' - rk X) * (B.patch v q Finset.univ).rep.put ⊥ ⊤ 0 := by
    have m : T'.rd F = c F := by rw [rd, dC F hf, EReal.toReal_coe]
    have n : T'.rd K = c K := by rw [rd, hd, EReal.toReal_coe]
    rw [← m, ← n]
    exact pay.trans high
  have u := diff_sum hv s Q a b hf hy
  change c F - c K ≤ _ at u
  linarith only [u, k]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

/-!
## The equity descent inequality
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

variable {A B : R.Bundle} {X Y : A.Cut}

lemma flutter_eq_cc (A : R.Bundle) (X Y : A.Cut) (t : ℝ) :
    A.flutter X Y t = A.cc X Y t + (A.strike t Y - A.strike t X) / 2 := by
  rw [flutter, put, strike, strike]; ring

lemma flutter_eq_put (A : R.Bundle) (X Y : A.Cut) (t : ℝ) :
    A.flutter X Y t = A.put X Y t - (A.strike t Y - A.strike t X) / 2 := by
  rw [flutter, put, strike, strike]; ring

lemma rk_cut_top (A : R.Bundle) : rk (⊤ : A.Cut) = A.rank := Sb.rk_top _

lemma equity_bot (A B : R.Bundle) (U : (A.tensor B).Cut) (β : ℝ) :
    A.equity B β U ⊥ = (A.tensor B).strike β U := by
  simp [equity, strike, rd_bot, Sb.rk_bot]

lemma equity_top (ha : A.deg = 0) (hb : B.deg = 0) (hr : B.rank = 1)
    (U : (A.tensor B).Cut) (β : ℝ) :
    A.equity B β U ⊤ = β * A.rank / 2 := by
  have hd := A.rational_top.rd_tensor B.rational_top
  rw [equity, sup_eq_right.mpr (by rw [Sb.top_tensor_top]; exact le_top),
    strike, strike, hd, Sb.rk_tensor, rk_cut_top, rk_cut_top, rd_top, rd_top, ha, hb, hr]
  ring

section
variable [Coherent R]

omit [Coherent R] in
lemma Neutral.rd_le_zero (ha : A.Neutral) (X : A.Cut) : A.rd X ≤ 0 :=
  EReal.toReal_nonpos (ha.nonpos _)

lemma Neutral.put_zero (ha : A.Neutral) : A.put ⊥ ⊤ 0 = 0 := by
  refine le_antisymm (put_le A.rational_bot A.rational_top bot_le fun X _ _ _ => ?_)
    (put_nonneg A.rational_bot A.rational_top bot_le 0)
  simpa [rd_top, ha.deg] using ha.rd_le_zero X

omit [Coherent R] in
lemma strike_gap (A : R.Bundle) (X Y : A.Cut) (t : ℝ) :
    A.strike t (X ⊔ Y) - A.strike t Y = t * gap X Y - (A.rd (X ⊔ Y) - A.rd Y) := by
  have e : gap X Y = rk (X ⊔ Y) - rk Y := by
    rw [gap]
    linarith only [rk_sup_add_rk_inf X Y]
  rw [strike, strike, e]; ring

lemma strike_gap_le_put (hx : A.Rational X) (hy : A.Rational Y)
    {P : A.Cut} (hp : A.Rational P) (h : P ≤ X ⊓ Y) (t : ℝ) :
    A.strike t (X ⊔ Y) - A.strike t Y ≤ A.put P X t := by
  rw [strike_gap, gap]
  linarith only [le_put hp hx (hx.inf hy) h inf_le_left t, hx.rd_super hy]

end

variable {U : (A.tensor B).Cut} {β : ℝ}

private lemma turnover (h : X ≤ Y) :
    (A.tensor B).strike β (Y.tensor ⊤ ⊔ (U ⊔ X.tensor ⊤)) -
      (A.tensor B).strike β (U ⊔ X.tensor ⊤) =
      A.equity B β U Y - A.equity B β U X + (A.strike β Y - A.strike β X) / 2 := by
  rw [sup_comm, sup_assoc, sup_eq_right.mpr (Sb.tensor_mono h le_rfl), equity, equity]
  ring

variable [Compatible R] [DeviationAPI]

lemma equity_skip (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y)
    (hb : B.Neutral) (hr : B.rank = 1) (hu : (A.tensor B).Rational U) (β : ℝ) :
    A.equity B β U Y ≤ A.equity B β U X + A.flutter X Y β := by
  have g := strike_gap_le_put (hy.tensor B.rational_top) (hu.sup (hx.tensor B.rational_top))
    (hx.tensor B.rational_top) (le_inf (Sb.tensor_mono h le_rfl) le_sup_right) β
  rw [turnover h] at g
  have k := put_tensor hx hy h B.rational_top β 0
  rw [rk_cut_top, hr, mul_one, hb.put_zero, mul_zero, add_zero, add_zero] at k
  rw [flutter_eq_put]
  linarith only [g,k]

variable [Excess R] {ι : Type*} [Fintype ι] {v : ι → R.Place}

lemma equity_step (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) (hr : B.rank = 1)
    (hu : (A.tensor B).Rational U) (hv : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good] {a b t : ℝ} (hab : a ≤ b)
    (q : ∀ i, (v i).Lat B)
    (lo : ∀ i, (v i).scalarLat B a ≤ q i)
    (hi : ∀ i, q i ≤ (v i).scalarLat B b)
    (ht : t - (∑ i, (v i).weight) * a = β)
    {reward : ℝ} (cost : (B.patch v q Finset.univ).rep.put ⊥ ⊤ 0 ≤ (β - t)/2 - reward)
    {fee : ι → ℝ}
    (test : ∀ i,
      let z := (s i).strip a b (A.tensor B)
      gap (z (Y.tensor ⊤) ⊓ (0 : (v i).Lat A).tensor (q i)) (z (U ⊔ X.tensor ⊤)) ≤ fee i) :
    (rk Y - rk X) * reward ≤ A.equity B β U X - A.equity B β U Y +
      A.flutter X Y t + ∑ i, (v i).weight * fee i := by
  have g := pay_tensor hv s hab B q lo hi hx hy h (hu.sup (hx.tensor B.rational_top))
    le_sup_right t
  dsimp only at g
  rw [ht, ← strike_gap (A.tensor B), turnover h, rk_cut_top, hr, mul_one] at g
  have k := g.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr (rk_mono h))))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (test i) (v i).weight_pos.le))
  rw [flutter_eq_put]
  simp only [strike] at k ⊢
  linarith only [k]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
