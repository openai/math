module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxMarks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Tiny grid changes

Also a quantitative separation strengthening of `Theory.row_freq`.

As a wrapper of ray geometry, tiny changes of grid that do not add
absent sites preserve the box rules, when the strip, canopy data etc.
are held fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Wave.Loom] {k : ℝ}

namespace Wave.Grid

lemma Reg.tiny {g g' : Grid} (h : g.Reg k) (hk : 10 * Jj ≤ k)
    (hq : Lifts g'.q) (hu : Lifts g'.u)
    (ha : ∀ i, g'.u i = 0 ↔ g.u i = 0)
    (pq : Price (2*k) (g'.q - g.q)) (pu : Price (2*k) (g'.u - g.u)) :
    g'.Reg k where
  lifts_q := hq
  lifts_u := hu
  q_price := by zprice [h.q_price, pq, hk]
  nonneg i := by
    by_cases hi : g.u i = 0
    · rw [(ha i).mpr hi]
    have pi : Price (2*k) (g'.u i - g.u i) := pu i
    zprice +sign [pi, h.lower i, hi, h.nonneg i, hk]
  small := by zprice [h.small, pu, hk]
  lower i := by
    have pi : Price (2*k) (g'.u i - g.u i) := pu i
    zprice [pi, h.lower i, ha i, hk]
  apart {i j} hi hj hij := by
    have hij' := h.apart ((ha i).not.mp hi) ((ha j).not.mp hj) hij
    have ps : Price (2*k) (K.sin (g'.q i - g'.q j) - K.sin (g.q i - g.q j)) := by
      apply Price.sin_sub
      rw [sub_sub_sub_comm]
      exact (pq i).sub (pq j)
    zprice [ps, hij', hk]

end Wave.Grid

namespace Echo.Plan
open Wave
variable {P Q : Plan} {g : Grid}

lemma Valid.change_grid [Box.MotionTheory]
    (h : P.Valid k) (hg : g.Reg k)
    (ha : ∀ i, g.u i = 0 ↔ P.g.u i = 0)
    (pq : Price (2*k) (g.q - P.g.q))
    (hu : ∀ i, P.g.u i ≠ 0 → ExactPrice 0 (g.u i / P.g.u i)) :
    Valid {P with g := g} k := by
  refine ⟨h.lower, h.tier, h.heat, h.strip, hg,
    fun i hi => h.grid i ((ha i).not.mp hi),
    h.fit.of_tiny (by price [h.lower]) h.strip h.reg hg ha (fun i _ => pq i) hu, ?_⟩
  change g.u 0 ≠ 0 → ∀ i, (P.c 0).flag i ≠ 0 →
    (P.ext = true ↔ Switch P.s g P.c P.p i)
  intro h0 i hi
  have h0' := (ha 0).not.mp h0
  rw [h.mode h0' i hi]
  have hL : ExactPrice 0 (P.s.L (g.q 0) / P.s.L (P.g.q 0)) := by
    have hq : Price (2*k) (K.sin (g.q 0 - P.g.q 0)) :=
      (pq 0).sin_of
    zprice +sign [h.strip.lip (g.q 0) (P.g.q 0), hq, h.strip.floor (P.g.q 0),
      h.strip.pos (P.g.q 0), h.lower]
  unfold Switch
  zprice [hL, hu 0 h0']

lemma refines_grid [Rays.Theory] (h : P.Valid k) (hg : Valid {P with g := g} k)
    (pq : Price (2*k) (g.q - P.g.q)) (pu : Price (2*k) (g.u - P.g.u)) :
    Refines {P with g := g} P := by
  refine refines_of_tiny h hg rfl (Refines.refl h).strip (.refl _) ?_
  intro i _ _
  have mr {x : K} (hx : Price (2*k) x) : Price P.p (x / P.g.u i) := by
    rw [div_eq_mul_inv]
    exact (hx.mul (h.reg.lower i)).mono (by price [h.tier.2, h.lower])
  exact ⟨mr (pu i), mr (pq i), by simp, rfl, rfl, rfl, rfl⟩

lemma Valid.tiny_grid [Rays.Theory] [Box.MotionTheory]
    (h : P.Valid k) (hq : Lifts g.q) (hu : Lifts g.u)
    (ha : ∀ i, g.u i = 0 ↔ P.g.u i = 0)
    (pq : Price (2*k) (g.q - P.g.q)) (pu : Price (2*k) (g.u - P.g.u)) :
    Valid {P with g := g} k ∧ Refines {P with g := g} P ∧ Refines P {P with g := g} := by
  have hg : Valid {P with g := g} k := by
    refine h.change_grid (h.reg.tiny h.lower hq hu ha pq pu) ha pq (fun i hi => ?_)
    have pi : Price (2*k) (g.u i - P.g.u i) := pu i
    zprice [pi, h.reg.lower i, h.lower, hi]
  exact ⟨hg, refines_grid h hg pq pu, refines_grid hg h pq.sub_symm pu.sub_symm⟩

end Echo.Plan

namespace Echo.Rays
open Wave

/-- Separation at a common energy lower bound. -/
class RowSeparation : Prop where
  gap : ∀ {C : Canopy} {primary p a} {e₁ e₂ : Bool} {w₁ w₂},
    C.Valid primary p →
    (∀ i, C.flag i ≠ 0 → Low a (C.f i 0)) →
    C.Shot w₁ → C.Shot w₂ → w₁ ≠ w₂ →
    (e₁ = true → primary = true) → (e₂ = true → primary = true) →
    ∀ φ, Low a ((C.row e₁ w₁).F φ - (C.row e₂ w₂).F φ)

end Echo.Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
