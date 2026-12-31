module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Draw
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Shot.Half
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Draws once exposed: normalized overlap readings and means
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Topology

variable {B : Base}

def shoot (k : ℕ) (q : PPoint B.P) : Shot B := ⟨q.1, q.2, dur k q.1, dur_pos ..⟩

abbrev Scene.shot (z : Scene B) := shoot z.1.k z.2

theorem shoot_half (k) (q : PPoint B.P) :
    (shoot k q).half = shoot (k + 1) q := by
  simp only [Shot.half, shoot, Shot.mk.injEq, heq_eq_eq, true_and, dur, aperture, pow_succ]
  ring

private theorem measurable_r (k : ℕ) {X}
    (u : ∀ p, (redPP B p (dur k p)).pred X) :
    Measurable (fun q : PPoint B.P => (shoot k q).r (u q.1)) := by
  refine measurable_sigma.mpr fun p => ?_
  change Measurable (fun e : (B.prime p).Eval => e.len (Sb.obj (u p)) / dur k p)
  exact ((Place.Eval.continuous_len ..).div_const _).measurable

variable [B.R.NeutralTensor] {X : B.R.N}

namespace MixedTerm

variable {U : UFrame ℕ} {N : Negative B U}

theorem measurable (x : MixedTerm N X) (i : FrameNo) : Measurable (x.readout i) :=
  measurable_r i.k (fun p => x.red i.n p (dur i.k p))

theorem readout_mem (x : MixedTerm N X) (i : FrameNo) (q) :
    x.readout i q ∈ Set.Icc 0 (B.R.wires.mass X) := by
  let s := shoot i.k q
  exact ⟨s.mono.nonneg _, s.le_mass _⟩

end MixedTerm

namespace Exposure

variable (x y : B.R.wires.pred X)

def pair (k : ℕ) (q : PPoint B.P) := (shoot k q).pair x y

theorem pair_mem (k q) : pair x y k q ∈ Set.Icc 0 (B.R.wires.mass X) :=
  ⟨(shoot k q).mono.nonneg _, (shoot k q).le_mass _⟩

theorem norm_pair_le (k q) : ‖pair x y k q‖ ≤ B.R.wires.mass X := by
  have b := pair_mem x y k q
  rw [Real.norm_of_nonneg b.1]
  exact b.2

theorem measurable_pair (k) : Measurable (pair x y k) :=
  measurable_r k (fun p => reduce B p _ x ⊓ reduce B p _ y)

theorem integrable_pair (k) (μ : Measure (PPoint B.P)) [IsFiniteMeasure μ] :
    Integrable (pair x y k) μ :=
  Integrable.of_bound (measurable_pair x y k).aestronglyMeasurable _
    (.of_forall (norm_pair_le x y k))

section
variable [(p : Nat.Primes) → (B.prime p).canSpec.Good]

theorem dyadic_z (k q) :
    pair x y (k+1) q - pair x y k q =
      (shoot k q).z ((shoot k q).sp x ⊓ (shoot k q).sp y) := by
  rw [pair, ← shoot_half]
  exact ((shoot k q).z_sp_inf x y).symm

theorem pair_mono (q) : Monotone (fun k => pair x y k q) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [← sub_nonneg, dyadic_z]
  exact Shot.z_nonneg ..

end

def total (k : ℕ) (p : Nat.Primes) :=
  (B.prime p).len ((B.prime p).canSpec.sp (-dur k p) 0 (B.R.ofN X) x ⊓
    (B.prime p).canSpec.sp (-dur k p) 0 (B.R.ofN X) y).obj

theorem integral_pair (k) (p) :
    (∫ e, pair x y k ⟨p, e⟩ ∂pLaw B.P p) = total x y k p / dur k p := by
  let u := reduce B p (dur k p) x ⊓ reduce B p (dur k p) y
  change (∫ e : (B.prime p).Eval, e.len (Sb.obj u) / dur k p ∂(B.prime p).law) = _
  rw [integral_div]
  congr 1
  exact (B.prime p).integral_len ((B.prime p).isLocal_red_obj (A := B.R.nIncl X) u)

theorem integral_draw_pair (I : Band) (k n) (h : 0 < I.mass n) :
    (∫ q, pair x y k q ∂I.draw n B) * (I.mass n * aperture k) =
      ∑ p ∈ I.win n, total x y k p := by
  rw [I.integral_draw n B (measurable_pair ..) _ (norm_pair_le x y k),
    ← mul_assoc, mul_right_comm (I.mass n)⁻¹, inv_mul_cancel₀ h.ne', one_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_pair, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (dur_pos k p).ne', dur]
  ring

theorem overlap_eq [B.Regular] (I : Band) (k n) (h : 0 < I.mass n) :
    overlap B I k n x y =
      (∫ q, pair x y k q ∂I.draw n B) * (I.mass n / I.length) := by
  rw [overlap, div_eq_iff (mul_pos (aperture_pos _) I.length_pos).ne', mul_assoc,
    mul_comm (aperture k), ← mul_assoc (_ / _), div_mul_cancel₀ _ I.length_pos.ne',
    integral_draw_pair _ _ _ _ _ h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rk_sb, total, Place.len, B.weight_prime, div_one]

end Exposure

end OAI.ArithmeticGeometry.Langlands.Viaduct
