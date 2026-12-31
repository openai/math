module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet.SecondCircleJet

-- internal

/-!
# Unit-scale pencil on actual fields

Install actual profiles into the polynomial algebra of `Pencil`.
In particular, identify the total input with the real reduced-equation
jets on the sampled wave (using the core chain rule in `CircleJet`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- Pencil at a point. -/
def Pencil.here {α : Type} (P : Pencil (α → ℝ)) (x : α) : Pencil ℝ :=
  fun i => P i x

/-- Real unit-scale pencil, as fields in (lab point, angle). -/
def unitPen (ports : Ports ScalF) (period : ℝ) (G : TenF) (Φ : ScalF)
    (A : X 4 × ℝ → Ten ℝ) : Pencil (X 4 × ℝ → ℝ) :=
  pencil (fun i => pd (.inl i)) 0 (pd (.inr ()))
    (fun _ => period) (fun i z => ports i z.1)
    (fun l z => G z.1 l) (fun i z => pd i Φ z.1) (fun l z => A z l)

open CircleJet -- internal

/-- Exact unit-scale chain rule, with phase shift `b`. -/
theorem unitPen.chain (ports : Ports ScalF) {p : ℝ} (hp : p ≠ 0) {G : TenF}
    {Φ : ScalF} {A : X 4 × ℝ → Ten ℝ} (b : ℝ)
    {x : X 4} (h : CAt 2 Φ x) (hG : CAt 2 G x)
    (hA : CAt 2 A (x, p⁻¹ * Φ x + b)) :
    let g : TenF := fun y => G y + p • A (y, p⁻¹ * Φ y + b)
    ((unitPen ports p G Φ A).here (x, p⁻¹ * Φ x + b)).total p⁻¹ =
      Inp.mk (g x) (grad4 g x) (hes4 g x) (fun i => ports (.setting i) x) := /-impl-/ by
  intro g
  let z := (x, p⁻¹ * Φ x + b)
  change CAt 2 A (turned p⁻¹ Φ b x) at hA
  have G₂ := CAt.pi_iff.mp hG
  have A₂ := CAt.pi_iff.mp hA
  have hg : CAt 2 g x := hG.add (tone_reg (a := p) h hA)
  have le : (1 : ℕ∞) ≤ 2 := by decide
  have G₂' (l) : CAt 2 (fun y => G y.1 l) z := (G₂ l).comp z contDiffAt_fst
  have hk := mul_inv_cancel₀ hp
  funext e
  cases e with
  | g | data => rfl
  | p i l =>
    refine Eq.trans ?_ (pd_apply i (hg.diff le) l)
    refine Eq.trans ?_ (live_first hk ((G₂ l).lower le) (h.lower le) ((A₂ l).lower le) i).symm
    simp only [Pencil.total, Inp.mk, Pencil.g1, Pi.add_apply, Pi.smul_apply,
      Pencil.p, Pencil.G1, Pencil.q, Pencil.A1, Pencil.dot, Pencil.here, unitPen, pencil,
      Pi.zero_apply, zero_mul, sub_zero, turned]
    rw [pd_inl i ((G₂' l).diff le)]
  | q i j l =>
    refine Eq.trans ?_ (pds_apply [i, j] hg l)
    refine Eq.trans ?_ (live_second hk (G₂ l) h (A₂ l) i j).symm
    simp only [Pencil.total, Inp.mk, Pencil.g2, Pi.add_apply, Pi.smul_apply,
      Pencil.p, Pencil.G2, Pencil.q, Pencil.q1, Pencil.A2, Pencil.dot, Pencil.dot1,
      Pencil.ddot, Pencil.here, unitPen, pencil, Pi.zero_apply, zero_mul, sub_zero, mul_zero]
    have Gij : pd (.inl i) (pd (.inl j) (fun y => G y.1 l)) z =
        pd i (pd j (fun y => G y l)) x := (pds_left [i, j] (G₂' l)).symm
    have q : CAt 1 (fun y => pd j Φ y.1) z := (h.pd j (l := 1) le_rfl).comp z contDiffAt_fst
    rw [Gij, pd_inl i q.diff1, pd_comm (.inl j) (.inr ()) (A₂ l), pd_comm (.inl i) (.inr ()) (A₂ l),
      ← add_assoc, ← add_assoc, turned]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
