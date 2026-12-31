module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Geometry
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
import OAI.NumberTheory.Langlands.Tensor.Move
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.QuantCurve

/-!
# Quantitative curvature and exchange

CAT and two-bit swap recover all distances.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter
open scoped Topology

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Tensor.Price X ℚ} {S : Set E} {site : E → ℝ → X}

open Real

namespace Wedge

variable (w : Wedge p S site) {ι : Type}
include w

variable [Finite ι]

/-- The curvature lower bound on asymptotic scaled excess:
an upper bound k ≥ 0 on scaled excess forces v ≤ 2k. -/
public theorem charge (i : ι) {v k : ℝ} {g : Gate ι}
    (hk : 0 ≤ k) (x : ι → E) (hx : ∀ j, x j ∈ S) :
    let f := fun t j => site (x j) t
    Curve p g f v →
    (∀ h : ℝ, 0 < h → h * (cost p g (f 0) (f h) - h * (Nat.card ι * log 2)) ≤ k) →
    v ≤ 2*k := by
  intro f hc high
  by_contra! hv
  obtain ⟨D,hD⟩ := (Set.finite_range fun j => ‖x i - x j‖).bddAbove
  obtain ⟨h,e,hp⟩ := ((excess_eventually hk hv (2*(Nat.card ι * D))).and
    (eventually_gt_atTop 0)).exists
  have vert : d p site (x i) (x i) 0 h = h := by
    rw [w.vertical _ (hx i), zero_sub, abs_neg, abs_of_pos hp]
  have upper t j : d p site (x i) (x j) t t ≤ D := by
    refine (w.upper _ (hx i) _ (hx j) t t).trans ?_
    simpa using hD (Set.mem_range_self j)
  obtain ⟨lo,up⟩ := width_bounds w.law f i vert upper
  exact (high h hp).not_gt (e _ _ lo up (hc h hp lo))

open Tensor (Format)

private theorem swap_cost (x y : Bool → X) :
    cost p swap x y =
      (p.gap .trivial (x true) (y false) + p.gap .trivial (x false) (y true)) * log 2 := by
  classical
  let s (b : Bool) : Finset X := {x b, y (!b)}
  have ne b : (s b).Nonempty := Finset.insert_nonempty ..
  let A (b : Bool) : Format X Bool := .diag (s b) (ne b)
  let e : (Bool → Bool) ≃ Bool × Bool :=
    ⟨fun f => (f true, f false), fun t b => bif b then t.1 else t.2,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have h : p.eval (format swap x y) (fun _ => 1) =
      p.eval ((A true).prod (A false)) (fun _ => 1) := by
    refine p.eval_equiv e ?_ (fun _ => rfl)
    intro z a b
    simp [e, A, s, format, or_imp]
    tauto
  have prod := w.law.prod (A true) (A false) (fun _ => 1) (fun _ => 1)
  rw [w.law.diag_bit, w.law.diag_bit, show (Tensor.Tariff.trivial (K := ℚ)).side = 0 from rfl,
    add_zero, add_zero, ← WithBot.coe_add, ← add_mul] at prod
  simp only [one_mul] at prod
  rw [cost, h, prod]
  rfl

variable [Tensor.CurvatureAPI] {x y : E}

private theorem vertical_const (hx : x ∈ S) (hy : y ∈ S) (u t : ℝ) :
    d p site x y t u ^ 2 - (t-u)^2 = d p site x y 0 u ^ 2 - (0-u)^2 := by
  let f s := d p site x y s u ^ 2 - (s-u)^2
  have bd : BddAbove (Set.range f) := by
    refine ⟨‖x-y‖^2, ?_⟩
    rintro _ ⟨s,rfl⟩
    rw [show f s = _ from rfl, sub_le_iff_le_add]
    exact (le_sqrt (w.law.gap_nonneg ..) (by positivity)).mp (w.upper _ hx _ hy _ _)
  have eq s : f s = ⨆ r, f r := by
    have h : (⨆ r, f r) ≤ (f s + ⨆ r, f r) / 2 := by
      refine ciSup_le fun r => ?_
      set v := 2*r-s
      apply le_trans (b := (f s + f v)/2) _ (by gcongr; exact le_ciSup bd v)
      have one : d p site x x s r = (1/2) * d p site x x s v := by
        rw [w.vertical _ hx, w.vertical _ hx, show s-v = 2*(s-r) by dsimp [v]; ring, abs_mul]
        norm_num; ring
      have two : d p site x x r v = (1/2) * d p site x x s v := by
        rw [← one, w.vertical _ hx, w.vertical _ hx]; congr 1; dsimp [v]; ring
      have vp := w.vertical x hx s v
      unfold d at vp one two
      have hs := w.law.gap_sq rfl (by norm_num) (by norm_num) (by norm_num) one two (site y u)
      rw [vp, sq_abs] at hs
      dsimp only [f, d, v] at *
      linarith
    linarith [le_ciSup bd s]
  exact (eq t).trans (eq 0).symm

omit w [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Tensor.CurvatureAPI] in
private theorem sym (x y : E) (t u : ℝ) :
    d p site x y t u = d p site y x u t := p.gap_comm ..

private theorem invariant (hx : x ∈ S) (hy : y ∈ S) (t u : ℝ) :
    d p site x y t u ^ 2 = d p site x y 0 0 ^ 2 + (t-u)^2 := by
  rw [← sub_eq_iff_eq_add, w.vertical_const hx hy, sym, sub_sq_comm, w.vertical_const hy hx,
    sym, sub_self, zero_pow two_ne_zero, sub_zero]

public theorem recover_exchange (hx : x ∈ S) (hy : y ∈ S) (t u : ℝ) :
    d p site x y t u = √(‖x-y‖^2 + (t-u)^2) := by
  refine le_antisymm (w.upper x hx y hy _ _)
    (sqrt_le_iff.mpr ⟨w.law.gap_nonneg .., ?_⟩)
  rw [w.invariant hx hy, add_le_add_iff_right]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * log 2)]
  conv_rhs => rw [mul_assoc, mul_comm (log 2)]
  let f (b : Bool) := bif b then x else y
  have hf : ∀ b, f b ∈ S := by rintro (_|_); exact hy; exact hx
  refine w.charge true (by positivity) f hf (w.exchange f hf) ?_
  intro h _
  rw [w.swap_cost, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    ← mul_assoc h 2, ← sub_mul, ← mul_assoc, mul_le_mul_iff_left₀ hl]
  change h * (d p site x y 0 h + d p site y x 0 h - h * 2) ≤ _
  rw [sym y x]
  linarith [w.invariant hx hy h 0, w.invariant hx hy 0 h,
    sq_nonneg (d p site x y 0 h - h), sq_nonneg (d p site x y h 0 - h)]

end Wedge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
