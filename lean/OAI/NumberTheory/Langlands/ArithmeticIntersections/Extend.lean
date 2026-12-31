module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.RealizationGenerate
import OAI.NumberTheory.Langlands.VoyageKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.UniqueLoc
import OAI.NumberTheory.Langlands.LMS.TestMul
import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# Extending one local system
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

private def post {C : Ac} [Tensor C] [Rows C] {X Y Z : LMS C}
    (f : X.Solar Y) (g : Y.Embedding Z) : X.Solar Z where
  toFun x := g (f x)
  dist_le _ _ := (g.dist_map ..).trans_le (f.dist_le ..)
  dist_zero _ := (g.dist_zero ..).trans (f.dist_zero ..)
  map_shift _ _ := by rw [f.map_shift, g.map_shift]
  map_act _ _ := by rw [f.map_act, g.map_act]
  map_sum _ _ _ := by rw [f.map_sum, g.map_sum]
  map_mul _ _ := by rw [f.map_mul, g.map_mul]

private def freeQuote {C : Ac} [Tensor C] [Rows C] (X : LMS C) : X.Quotes where
  cap x c := X.Split x ∧ c = 0
  split h := ⟨h, rfl⟩
  mul h k := ⟨h.1.mul k.1, by rw [h.2, k.2, add_zero]⟩

public theorem extendOne [HaveCanSpec] [JTheory.{0}] [VoyageOverAPI] : QExtendAPI where
  extend _ {R} _ _ _ hr {v T} e := by
    let X := R.generic.pull R.bs.inclR
    let f := v.canSun.pull R.bs.inclR
    let g : X.Solar T := post f e
    have hJ {A} (x y : X A) : g.J x (g y) = v.canSun.J x (v.canSun y) := by
      change g.J x (g y) = f.J x (f y)
      unfold Solar.J
      congr 1; funext t
      rw [show dist (g _) (g y) = dist (f (dilate t x)) (f y) from e.dist_map _ _]
    have b : (freeQuote X).Budget (fun _ : Unit => v.weight) (fun _ => g)
        R.hnSection Finset.univ := by
      refine ⟨.inr ⟨Finset.univ_nonempty, Finset.mem_univ⟩, ?_⟩
      rintro A x y c ⟨hx, rfl⟩ hy s hs
      rw [Finset.eq_univ_of_forall (fun i => hs (Finset.mem_univ i))]
      have bd := split_bill (fun _ : Unit => v) (fun _ _ h => (h rfl).elim)
        (fun _ => v.canSpec) x y hy
      rw [split_cost hx, EReal.coe_le_coe_iff] at bd
      simp_rw [hJ]
      exact (show ∀ a b c : ℝ, c - b ≤ -a → a - b + c ≤ 0 by intros; linarith) _ _ _ bd
    let c : Conductor (fun _ : Unit => T) (fun _ => v.weight) :=
      ⟨X, inferInstance, inferInstance, _, _, R.hnSection_bounded, _,
        fun U _ {_} => R.bs_generic_forced U, b⟩
    let o : Origin c R := {
      r := .id R.Bs
      v := fun _ => v
      weight := fun _ => rfl
      gen := X.idPull
      loc := fun _ => e.trans T.idPull
      sun := by intros; rfl
      k := by intros; rfl
    }
    let := Rows.Regular.mixable R.Bs
    obtain ⟨S, _, ht, m, hm, p, ⟨j⟩⟩ := VoyageOverAPI.over hr o
    let q := (T.idPull.transPull (p.loc ())).trans
      ((m.place v).system.pullBridge _ _ j (RowFun.grade_unique_bdl ..))
    exact ⟨S, inferInstance, ht, m, hm, q, m.eq_loc (e.trans q) rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
