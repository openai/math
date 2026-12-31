module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.SeedBudget
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-! Centering from the budget. -/

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith LMS

namespace RaysProblem

open Geometry.Langlands
open Requests
variable [CompletionTheory.{0}] [HaveCanSpec]
  {R S : Arith} [Full R] [BsClosed R]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place}

omit [CompletionTheory] [HaveCanSpec] in
private theorem signed_zero {p a b : ℝ} (h : ∀ n : ℤ, -(a + n * p) ≤ b) : p = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hn | hp
  · obtain ⟨n,hn'⟩ := exists_int_gt ((-b-a)/p)
    rw [div_lt_iff_of_neg hn] at hn'
    linarith [h n]
  · obtain ⟨n,hn'⟩ := exists_int_lt ((-b-a)/p)
    rw [lt_div_iff₀ hp] at hn'
    linarith [h n]

public theorem Budget.centered [Fintype I] [Nonempty I] [JTheory.{0}] {P : RaysProblem L v}
    (hp : P.Budget) {s X c} (hx : P.cap s X c) (i) : (P.M i).Centered (X i) := by
  let A : Row R.Bs := 1
  let H := R.hnFlag A
  let g : (L.cell A s).Iso (L.cell A s) := .refl _
  let d := (P.sam i).d
  rw [d.centered_iff]
  let x j := target P.e (A := A) 0 X j
  let y := test P.e i g H
  have a (j) : rk (x j) = 0 := by
    unfold x target; rw [rk_mul, (P.e j).map_zero, rk_zero, P.mean hx, zero_add]
  have est (r : ℝ) : ∀ᵐ ω ∂(P.sam i).μ,
      -(pairing (d.rep (x i) ω) (d.rep y ω) + r * rk (d.rep (X i) ω)) ≤
      c - pairing 0 H := by
    let t := r / Fintype.card I
    have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have ht : Fintype.card I * t = r := mul_div_cancel₀ _ hc.ne'
    have e j : (P.sun j).J (target P.e (A := A) 0 X j)
        (P.sun j (test P.e j g (shift 0 t))) = 0 := by
      unfold test
      rw [(P.e j).map_shift, (P.e j).map_zero, shift_mul, mul_zero_zero, act_shift, act_zero,
        (P.sun j).map_shift, (P.sun j).map_zero, (P.sun j).laws.J_shift_right,
        (P.sun j).laws.J_zero_right, a, mul_zero, add_zero]
    have hv : test P.e i g (coneAdd H (dilate (Fintype.card I) (shift 0 t))) = shift y r := by
      rw [dilate_shift _ hc.le, ht, dilate_zero, coneAdd_shift_r, coneAdd_zero]
      unfold test
      rw [(P.e i).map_shift, shift_mul, act_shift]
      rfl
    have rx : d.Rel (x i) (fun ω => ((P.sam i).fiber ω).mul 0 (d.rep (X i) ω)) := by
      unfold x target; rw [(P.e i).map_zero]
      exact (d.rel_zero _).mul (d.rel_rep _)
    filter_upwards [hp 0 (shift 0 t) (.zero _) (rk_zero _ _) ((Split.zero _).shift _) hx g i,
      (d.rel_rep y).shift r, rx] with ω b h k
    simp_rw [e] at b
    rw [Finset.sum_const_zero, zero_sub, hv, h, pairing_shift_right, rk_zero, sub_zero] at b
    have rk' := congrArg rk k
    rw [rk_mul, rk_zero, zero_add] at rk'
    rw [← rk']
    exact b
  filter_upwards [ae_all_iff.mpr (fun n : ℤ => est n)] with ω h
  exact signed_zero h
