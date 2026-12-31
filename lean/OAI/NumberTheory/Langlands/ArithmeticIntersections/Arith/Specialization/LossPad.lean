module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossMove
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Padding addition loss by a spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac
variable {R : Arith} {v : R.Place} {len : R.C → ℝ}

private lemma len_rgt (hl : v.Focus len) (a b : ℝ) (A B : R.Bundle)
    (Y : Sb (v.reduce a b B.obj)) :
    len (v.rgt a b A B Y).obj = A.rank * len Y.obj := by
  let e := tAssoc A.obj B.obj (v.window a b)
  have h := ((R.exact_left A.obj).map_monic Y.incl_monic).seq e.inv_monic
  rw [hl.eq_of_iso ((v.rgt a b A B Y).incl_monic.iso h (by
    rw [Mor.range_seq, Sb.range_incl]
    rfl))]
  change len (A.obj ⊗ₒ Y.obj) = _
  cases hl with
  | total => rw [v.len_tensor, A.rank_eq_rk]
  | eval ω =>
    exact ω.len_tensor A ((v.isLocal_reduce ..).of_monic Y.incl_monic)

private lemma map_fsup {X Y : Type*} [SemilatticeSup X] [SemilatticeSup Y]
    [OrderBot X] [OrderBot Y] (f : X → Y) (h : f ⊥ = ⊥)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {ι : Type*} (t : Finset ι) (x : ι → X) :
    f (t.sup x) = t.sup fun i => f (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact h
  | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,hs,ih]

variable (s : Specialization v) [s.Good] {ι : Type*} [Fintype ι]

lemma deficitAt_lcyl (hl : v.Focus len) (w) (A B : R.Bundle) (x : ι → B.Cut) :
    s.deficitAt len w (A.tensor B) (fun i => .tensor ⊤ (x i)) =
      A.rank * s.deficitAt len w B x := by
  simp only [deficitAt, added, s.sp_rgt]
  rw [← map_fsup _ (v.rgt_bot ..) (v.rgt_sup _ _ _ _) _ (fun i => s.sp 0 w B (x i)), len_rgt hl]
  rw [← map_fsup (Sb.tensor ⊤) (Sb.tensor_bot ..) (Sb.tensor_sup _) _ x]
  let X := Finset.univ.sup x
  have h := (⊤ : A.Cut).len_sb_tensor X
  rw [Length.sb_top] at h
  change R.rank ((⊤ : A.Cut).tensor X).obj = A.rank * R.rank X.obj at h
  rw [h]
  ring

lemma deficitAt_cyl (hl : v.Focus len) (w) (A B : R.Bundle) (x : ι → A.Cut) :
    s.deficitAt len w (A.tensor B) (fun i => .tensor (x i) ⊤) =
      s.deficitAt len w A x * B.rank := by
  rw [← s.deficitAt_push hl
    (monicHere_iso v (A.tensor B) (B.tensor A) (tBraid A.obj B.obj))]
  simp only [Bundle.map_tBraid_hom,Sb.braid_push_tensor]
  rw [s.deficitAt_lcyl hl, mul_comm]

lemma lossAt_lcyl (hl : v.Focus len) (A B : R.Bundle) (x : ι → B.Cut) :
    s.lossAt len (A.tensor B) (fun i => .tensor ⊤ (x i)) =
      A.rank * s.lossAt len B x := by
  rw [lossAt, lossAt, Real.mul_iSup_of_nonneg (show 0 ≤ A.rank from R.rank_nonneg _)]
  exact iSup_congr fun _ => s.deficitAt_lcyl hl ..

lemma lossAt_cyl (hl : v.Focus len) (A B : R.Bundle) (x : ι → A.Cut) :
    s.lossAt len (A.tensor B) (fun i => .tensor (x i) ⊤) =
      s.lossAt len A x * B.rank := by
  rw [lossAt, lossAt, Real.iSup_mul_of_nonneg (show 0 ≤ B.rank from R.rank_nonneg _)]
  exact iSup_congr fun _ => s.deficitAt_cyl hl ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
