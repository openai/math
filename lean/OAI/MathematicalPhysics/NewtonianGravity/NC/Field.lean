module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CLM
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Scalar fields

Arithmetic for real and complex scalars, including compatibility of
real coordinates with complex scalar multiplication.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

/-- Compatibility of coordinates on an `RCLike` scalar type:
real and imaginary parts and reconstruction are NC.
Used to share the real/complex arithmetic API. -/
class NCRCLike (K : Type) [RCLike K] [Coord K] : Prop where
  one : NCConst (1 : K)
  i : NCConst (RCLike.I : K)
  re : NCConst (RCLike.reCLM : K →L[ℝ] ℝ)
  im : NCConst (RCLike.imCLM : K →L[ℝ] ℝ)

private theorem rr_one : RunsR m C (fun _ => (1 : ℝ)) := by
  simpa only [Rat.cast_one] using RunsR.real_ratCast (m := m) (C := C) 1

private theorem complex_iff {x : α → ℂ} :
    RunsR m C x ↔ RunsR m C (fun a => ((x a).re, (x a).im)) :=
  runsR_ofEquiv Complex.equivRealProdCLM

instance : NCRCLike ℝ where
  one := by intro _ _; exact rr_one
  i := by intro _ _; exact RunsR.zero
  re := by intro _ _; exact RunsR.clm fun _ h => h
  im := by intro _ _; exact RunsR.clm fun _ _ => RunsR.zero

instance : NCRCLike ℂ where
  one := by intro _ _; exact complex_iff.mpr (rr_one.pair .zero)
  i := by intro _ _; exact complex_iff.mpr (RunsR.zero.pair rr_one)
  re := by intro _ _; exact RunsR.clm fun _ h => (complex_iff.mp h).fst
  im := by intro _ _; exact RunsR.clm fun _ h => (complex_iff.mp h).snd

variable {K : Type} [RCLike K] [Coord K] [NCRCLike K]

namespace RunsR

variable {x y : α → K}

@[nc] theorem one : RunsR m C (fun _ => (1 : K)) :=
  NCRCLike.one.runsR

@[nc] theorem rclike_I : RunsR m C (fun _ => (RCLike.I : K)) :=
  NCRCLike.i.runsR

@[nc] theorem rclike_re (hx : RunsR m C x) :
    RunsR m C (fun a => RCLike.re (x a)) :=
  NCRCLike.re.runsR.clm_apply hx

@[nc] theorem rclike_im (hx : RunsR m C x) :
    RunsR m C (fun a => RCLike.im (x a)) :=
  NCRCLike.im.runsR.clm_apply hx

@[nc] theorem rclike_ofReal {r : α → ℝ} (hr : RunsR m C r) :
    RunsR m C (fun a => (RCLike.ofReal (r a) : K)) := by
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using hr.smul (one (K := K))

theorem of_re_im (hr : RunsR m C (fun a => RCLike.re (x a)))
    (hi : RunsR m C (fun a => RCLike.im (x a))) :
    RunsR m C x := by
  simpa only [RCLike.real_smul_eq_coe_mul, RCLike.re_add_im]
    using hr.rclike_ofReal.add (hi.smul (rclike_I (K := K)))

@[nc] theorem mul (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => x a * y a) := by
  apply of_re_im
  · simp only [RCLike.mul_re]
    exact (hx.rclike_re.real_mul hy.rclike_re).sub (hx.rclike_im.real_mul hy.rclike_im)
  · simp only [RCLike.mul_im]
    exact (hx.rclike_re.real_mul hy.rclike_im).add (hx.rclike_im.real_mul hy.rclike_re)

@[nc] theorem conj (hx : RunsR m C x) :
    RunsR m C (fun a => starRingEnd K (x a)) := by
  apply of_re_im
  · simpa only [RCLike.conj_re] using hx.rclike_re
  · simpa only [RCLike.conj_im] using hx.rclike_im.neg

@[nc] theorem star (hx : RunsR m C x) :
    RunsR m C (fun a => star (x a)) :=
  hx.conj

@[nc] theorem rclike_normSq (hx : RunsR m C x) :
    RunsR m C (fun a => RCLike.normSq (x a)) := by
  simp only [RCLike.normSq_apply]
  exact (hx.rclike_re.real_mul hx.rclike_re).add (hx.rclike_im.real_mul hx.rclike_im)

@[nc] theorem inv (hx : RunsR m C x) (hg : Guarded C (fun a => ‖x a‖)) :
    RunsR m C (fun a => (x a)⁻¹) := by
  have hg' : Guarded C (fun a => |RCLike.normSq (x a)|) := by
    simpa only [RCLike.normSq_eq_def', abs_mul, abs_norm, sq] using hg.mul hg
  simp only [RCLike.inv_def (K := K), ← RCLike.normSq_eq_def']
  exact hx.conj.mul (hx.rclike_normSq.real_inv hg').rclike_ofReal

@[nc] theorem div (hx : RunsR m C x) (hy : RunsR m C y)
    (hg : Guarded C (fun a => ‖y a‖)) :
    RunsR m C (fun a => x a / y a) :=
  (hx.mul (hy.inv hg)).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc 1100] theorem inv_const {t : K} (h : RunsR m C (fun _ => t)) :
    RunsR m C (fun _ => t⁻¹) := by
  by_cases ht : t = 0
  · rw [ht, inv_zero]
    exact zero
  exact h.inv (.const (norm_pos_iff.mpr ht))

@[nc 1100] theorem div_const (hx : RunsR m C x)
    {t : K} (ht : RunsR m C (fun _ => t)) :
    RunsR m C (fun a => x a / t) :=
  (hx.mul ht.inv_const).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc 1100] theorem pow (hx : RunsR m C x) (n : ℕ) :
    RunsR m C (fun a => x a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (m := m) (C := C) (K := K))
  | succ _ ih =>
    exact (ih.mul hx).congr (Eventually.of_forall fun _ => (pow_succ ..).symm)

@[nc] theorem algebraMap {r : α → ℝ} (hr : RunsR m C r) :
    RunsR m C (fun a => algebraMap ℝ K (r a)) :=
  hr.rclike_ofReal

@[nc] theorem natCast {n : α → ℕ} (hn : Runs m C n) :
    RunsR m C (fun a => (n a : K)) := by
  simpa only [RCLike.ofReal_natCast] using
    (real_natCast hn).rclike_ofReal (K := K)

@[nc] theorem intCast {n : α → ℤ} (hn : Runs m C n) :
    RunsR m C (fun a => (n a : K)) := by
  simpa only [RCLike.ofReal_intCast] using
    (real_intCast hn).rclike_ofReal (K := K)

@[nc] theorem ratCast (q : ℚ) :
    RunsR m C (fun _ => (q : K)) := by
  simpa only [RCLike.ofReal_ratCast] using
    (real_ratCast (C := C) (m := m) q).rclike_ofReal (K := K)

@[nc] theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    RunsR m C (fun _ => (OfNat.ofNat n : K)) :=
  natCast (.const n)

@[nc] theorem ofScientific (n : ℕ) (b : Bool) (e : ℕ) :
    RunsR m C (fun _ => (OfScientific.ofScientific n b e : K)) := by
  rw [← Rat.cast_ofScientific]
  exact ratCast _

variable {z : α → ℂ}

@[nc] theorem I : RunsR m C (fun _ => Complex.I) :=
  rclike_I (K := ℂ)

@[nc] theorem ofReal {r : α → ℝ} (hr : RunsR m C r) :
    RunsR m C (fun a => (r a : ℂ)) :=
  hr.rclike_ofReal (K := ℂ)

@[nc] theorem re (hz : RunsR m C z) : RunsR m C (fun a => (z a).re) :=
  hz.rclike_re

@[nc] theorem im (hz : RunsR m C z) : RunsR m C (fun a => (z a).im) :=
  hz.rclike_im

@[nc] theorem complex_mk {r s : α → ℝ} (hr : RunsR m C r) (hs : RunsR m C s) :
    RunsR m C (fun a => Complex.mk (r a) (s a)) :=
  of_re_im hr hs

@[nc] theorem normSq (hz : RunsR m C z) :
    RunsR m C (fun a => Complex.normSq (z a)) :=
  hz.rclike_normSq

end RunsR

/-! ### Complex vector spaces -/

/-- A complex vector space with NC scalar action (on top of the real coordinates). -/
class NCComplex (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Coord X] [NormedSpace ℂ X] : Prop where
  smul : NCOn (fun p : ℂ × X => p.1 • p.2) Set.univ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]

variable [NormedSpace ℂ X]

@[nc] theorem RunsR.csmul [NCComplex X] {c : α → ℂ} {x : α → X}
    (hc : RunsR m C c) (hx : RunsR m C x) :
    RunsR m C (fun a => c a • x a) := by
  have h : NCConst (ContinuousLinearMap.lsmul ℝ (E := X) ℂ) := by
    intro _ _
    exact RunsR.clm fun _ he => RunsR.clm fun _ hy =>
      NCComplex.smul (he.pair hy) (Eventually.of_forall fun _ => Set.mem_univ _)
  exact (h.runsR.clm_apply hc).clm_apply hx

instance : NCComplex ℂ :=
  ⟨by intro _ _ _ h _; exact h.fst.mul h.snd⟩

instance [NCComplex X] : NCComplex (Y →L[ℝ] X) := by
  constructor
  intro _ _ _ h _
  exact RunsR.clm fun _ hy => h.fst.csmul (h.snd.clm_apply hy)

instance {ι : Type} [Fintype ι] [NCComplex X] : NCComplex (ι → X) := by
  constructor
  intro _ _ _ h _
  exact RunsR.pi fun i => h.fst.csmul (h.snd.apply i)

instance {p : ENNReal} [Fact (1 ≤ p)] {ι : Type} [Fintype ι] [NCComplex X] :
    NCComplex (PiLp p fun _ : ι => X) := by
  constructor
  intro _ _ _ h _
  exact (h.fst.csmul h.snd.ofLp_pi).toLp_pi

variable [NormedSpace ℂ Y]

instance [NCComplex X] [NCComplex Y] : NCComplex (X × Y) := by
  constructor
  intro _ _ _ h _
  exact (h.fst.csmul h.snd.fst).pair (h.fst.csmul h.snd.snd)

instance {p : ENNReal} [Fact (1 ≤ p)] [NCComplex X] [NCComplex Y] :
    NCComplex (WithLp p (X × Y)) := by
  constructor
  intro _ _ _ h _
  exact (h.fst.csmul h.snd.ofLp_prod).toLp_prod

end OAI.MathematicalPhysics.NewtonianGravity.NC
