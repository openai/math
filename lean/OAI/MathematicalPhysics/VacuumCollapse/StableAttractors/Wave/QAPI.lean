module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

/-!
# Quasilinear wave jets and linearization calculus

See `QSym.lean` for definitions. All jet derivatives in finite dimensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

variable {ι P R : Type}

@[simp]
theorem Slot.lower_make (l : Option (Fin 4) → ι → R) (h : Fin 3 → Fin 4 → ι → R) :
    Slot.lower (Slot.make l h) = l := rfl

@[simp]
theorem Slot.hess_make (l : Option (Fin 4) → ι → R) (h : Fin 3 → Fin 4 → ι → R) :
    Slot.hess (Slot.make l h) = h := rfl

@[simp]
theorem Slot.make_eta (u : Slot ι → R) :
    Slot.make (Slot.lower u) (Slot.hess u) = u := by
  ext ⟨k | ij, i⟩ <;> rfl

theorem WP.rhs_add (p : WP) (u v : Slot ι → ℝ) :
    p.rhs (u + v) = p.rhs u + p.rhs v := by
  have H : ∀ i j, Slot.hess (u + v) i j = Slot.hess u i j + Slot.hess v i j := fun _ _ => rfl
  simp only [rhs, H, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem WP.rhs_smul (p : WP) (u : Slot ι → ℝ) (c : ℝ) :
    p.rhs (c • u) = c • p.rhs u := by
  have H : ∀ i j, Slot.hess (c • u) i j = c • Slot.hess u i j := fun _ _ => rfl
  simp only [rhs, H, smul_add, Finset.smul_sum, smul_comm c]

variable [Fintype ι]

theorem Slot.lower_slots (u v : X 4 → ι → ℝ) (x : X 4) :
    Slot.lower (slots u v x) = jet u v x := rfl

theorem WP.rhs_slots (p : WP) (u v : X 4 → ι → ℝ) (x : X 4) :
    p.rhs (slots u v x) = p.vel u v x := by
  simp only [rhs, slots, Slot.hess_make, vel, Fin.cases_zero, Fin.cases_succ]

theorem Coeff.rhs_slots (A : Coeff ι) (u v : X 4 → ι → ℝ) (x : X 4) :
    A.rhs (slots u v x) = A.vel u v x := by rw [rhs, WP.rhs_slots]; rfl

theorem QSym.rhs_slots (Q : QEq ι) (u v : X 4 → ι → ℝ) (x : X 4) :
    Q.rhs x (slots u v x) = Q.vel u v x := by rw [rhs, WP.rhs_slots]; rfl

theorem QSym.coeff_rebase (Q : QSym ι P) (f : R → P) (r : R) :
    (Q.rebase f).coeff r = Q.coeff (f r) := rfl

namespace QSym
open Extensions

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Ambient smoothness for a quasilinear formula. -/
structure Reg (Q : QSym ι P) (k : ℕ∞) (p : P) (y : ι → ℝ) : Prop where
  wp : CAt k Q.wp (p, y)
  low (j) : j none = y → CAt k Q.low (p, j)

variable {Q : QSym ι P} {k l : ℕ∞} {p : P} {y : ι → ℝ} {u : Slot ι → ℝ}

theorem Reg.of_le (h : Q.Reg k p y) (hl : l ≤ k) : Q.Reg l p y :=
  ⟨h.wp.lower hl, fun j e => (h.low j e).lower hl⟩

theorem Reg.rebase {f : R → P} {r : R} (h : Q.Reg k (f r) y) (hf : CAt k f r) :
    (Q.rebase f).Reg k r y := by
  refine ⟨?_, fun j e => ?_⟩
  · have m := CAt.thenPost (x := (r, y)) contDiffAt_fst hf
    exact CAt.thenPost (m.prodMk contDiffAt_snd) h.wp
  · have m := CAt.thenPost (x := (r, j)) contDiffAt_fst hf
    exact CAt.thenPost (m.prodMk contDiffAt_snd) (h.low j e)

theorem Reg.wp_slots (h : Q.Reg k p (Slot.lower u none)) :
    CAt k (fun z : P × (Slot ι → ℝ) => Q.wp (z.1, Slot.lower z.2 none)) (p, u) := by
  have hs : CAt k Prod.snd (p, u) := contDiffAt_snd
  have hl : CAt k (fun z => Slot.lower z.2 none) (p, u) :=
    CAt.pi_iff.mpr fun i => CAt.pi_iff.mp hs _
  exact CAt.thenPost (contDiffAt_fst.prodMk hl) h.wp

theorem Reg.rhs (h : Q.Reg k p (Slot.lower u none)) :
    CAt k (Function.uncurry Q.rhs) (p, u) := by
  have hs : CAt k Prod.snd (p, u) := contDiffAt_snd
  have hl : CAt k (fun z => Slot.lower z.2) (p, u) :=
    CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => CAt.pi_iff.mp hs _
  have hh (i j) : CAt k (fun z => Slot.hess z.2 i j) (p, u) :=
    CAt.pi_iff.mpr fun _ => CAt.pi_iff.mp hs _
  have T := CAt.thenPost (contDiffAt_fst.prodMk hl) (h.low _ rfl)
  unfold Function.uncurry QSym.rhs WP.rhs
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) T
  · refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact (CAt.pi_iff.mp (CAt.pi_iff.mp h.wp_slots.fst i) j).smul (hh _ _)
  · exact ContDiffAt.sum fun i _ =>
      (contDiffAt_const.mul (CAt.pi_iff.mp h.wp_slots.snd i)).smul (hh _ _)

theorem Reg.rhs_right (h : Q.Reg k p (Slot.lower u none)) :
    CAt k (Q.rhs p) u :=
  h.rhs.right

/-- Regularity of the linearization jointly in base point and slots. -/
theorem Reg.coeff (h : Q.Reg (k + 1) p (Slot.lower u none)) :
    CAt k (Function.uncurry Q.coeff) (p, u) := by
  classical
  have w := (h.of_le (l := k) le_self_add).wp_slots
  refine ContDiffAt.prodMk w ?_
  refine CAt.pi_iff.mpr fun a => CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j => ?_
  exact CAt.pi_iff.mp (h.rhs.pd_snd (.inl a, j) le_rfl) i

/-- The linearization indeed gives the derivative in an arbitrary jet direction.
Lower slots: read off the coefficients (coordinate partial derivatives).
Second derivative slots: already enter affinely via the principal part. -/
theorem Reg.fderiv_rhs (h : Q.Reg 1 p (Slot.lower u none)) (v : Slot ι → ℝ) :
    fderiv ℝ (Q.rhs p) u v = (Q.coeff p u).rhs v := by
  classical
  let w := Slot.make 0 (Slot.hess v)
  have dw : fderiv ℝ (Q.rhs p) u w = (Q.wp (p, Slot.lower u none)).rhs v := by
    refine (h.rhs_right.diff1.along_line w).unique ?_
    convert hasDerivAt_affine (Q.rhs p u) _ _ using 1
    funext t
    have eq : Slot.lower (u + t • w) = Slot.lower u := by
      change Slot.lower u + t • (0 : Option (Fin 4) → ι → ℝ) = _
      rw [smul_zero, add_zero]
    rewrite [QSym.rhs, eq, WP.rhs_add, WP.rhs_smul, add_right_comm]
    rfl
  have split : v = w + ∑ k, ∑ i, Slot.lower v k i • axis (Slot ι → ℝ) (.inl k, i) := by
    ext ⟨k | ij, a⟩ <;>
      simp [Finset.sum_apply, -Fintype.sum_option, ite_and, w, Slot.make, Slot.lower, Slot.hess]
  nth_rw 1 [split]
  rw [map_add, dw, Coeff.rhs]
  refine congrArg _ ?_
  ext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Coeff.lower]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rewrite [mul_comm]
  rfl

end QSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
