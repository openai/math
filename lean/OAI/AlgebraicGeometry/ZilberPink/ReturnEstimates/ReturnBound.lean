module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.FaceModel
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Returns
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ReturnPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PullbackComponents
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.LiftDegree
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RatioCancellation
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnSupply

/-!
# Packet supply from Reach

Quantitative projection price. Uses ReturnBounds.Net's private harvest;
adapts ReturnCostBounds and Ceiling (no extra corner or projection height charge here).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems ReturnBounds

/-- Price with window parameters and cost factor `q`. -/
def Quote (q H ρ d h δ : ℝ) : Prop :=
  1 + h ≤ q * H ∧ ρ ≤ d * δ * q^2

variable {ι : Type} [Fintype ι]

open Period Groups

structure Ticket {i : FI} {X : AffineSystem i} (D : RootModel ι X) (π : i → ι)
    (j : X.patch) (r : Root ι) (x : ι → ℂ) (q : ℝ) : Prop where
  aligned : D.Aligned π j r x
  faced : Faced D.Y D.cc r
  imag : Complex.I ∈ D.Y.E
  cost : r.e.Costs q
  field : (Module.finrank ℚ D.Y.E : ℝ) ≤ q

variable {i : FI} {X : AffineSystem i} {D : RootModel ι X} {π : i → ι} {j : X.patch}
variable {r : Root ι} {x : ι → ℂ} {q : ℝ}

theorem Ticket.one_le (h : Ticket D π j r x q) : 1 ≤ q :=
  le_trans (by exact_mod_cast Module.finrank_pos) h.field

open MvPolynomial in
private theorem ceiling {Y : Hall} {cc : ι → Y.A} (h : Faced Y cc r)
    (T : Type) [CommRing T] [Nontrivial T] [Algebra Y.E T] [Algebra Y.A T]
    [IsScalarTower Y.E Y.A T] [Module.Finite Y.A T] [Algebra.Etale Y.A T] :
    let n := sheetDegree Y.E (algebraMap Y.A T ∘ cc ∘ r.idx)
    0 < n ∧ n ≤ r.e.degree * Module.finrank Y.A T := by
  let y := cc ∘ r.idx
  obtain ⟨ey,cy⟩ := h.face.colored
  let t := aeval (R := Y.E) (algebraMap Y.A T ∘ y)
  let := t.toAlgebra
  have sq : t.toRingHom = (algebraMap Y.A T).comp (aeval (R := Y.E) y).toRingHom := by
    apply ringHom_ext
    · simp [t, ← IsScalarTower.algebraMap_apply]
    · simp [t]
  have : Algebra.Etale (MvPolynomial r.σ Y.E) T := show t.toRingHom.Etale by
    rw [sq]
    exact etale_comp ey (RingHom.etale_algebraMap.mpr inferInstance)
  apply Colors.bounds
  change Colors t.toRingHom _
  rw [sq]
  exact cy.comp (Colors.of_finite le_rfl)

open Arith in
private theorem Ticket.offers (ticket : Ticket D π j r x q)
    {P : ReturnBounds.Disk D.Y r.σ} (onP : P.On (D.cc ∘ r.idx))
    {H ρ} (hr : 0 < ρ) (reach : Reaches P.ball H ρ) :
    Offers D.Y P.ball P.pt D.cc (fun d => Quote q H ρ d) := by
  intro T _ _ _ _ _
  let := Algebra.compHom T (algebraMap D.Y.E D.Y.A)
  have : IsScalarTower D.Y.E D.Y.A T := .of_algebraMap_eq' rfl
  have : Algebra.Smooth D.Y.E T := .comp D.Y.E D.Y.A T
  obtain ⟨pos,le⟩ := ceiling ticket.faced T
  obtain ⟨c,-,hc,low,eq⟩ := harvest Ratio.of_prerequisites onP pos hr 1
    (reach.onSpot _ ticket.imag _ pos _ one_ne_zero)
  have hq := ticket.one_le
  refine ⟨c,hc,?_,?_⟩
  · have : NumberField c.D := {}
    let t := c.point.comp (algebraMap D.Y.A T)
    have ht {α : Type} [Fintype α] (v : α → D.Y.A) : c.ht v = affineHeight (t ∘ v) :=
      affineHeight_map (algebraMap c.D ℂ) _
    rw [ht] at low ⊢
    exact (ticket.cost.height (ticket.faced.face.solves.map t)).trans
      (mul_le_mul_of_nonneg_left low (by positivity))
  · have posF : 0 < Module.finrank ℚ D.Y.E := Module.finrank_pos
    rw [mul_comm _ c.δ, mul_assoc]
    rw [eq_div_iff (by positivity)] at eq
    rw [← eq]
    apply mul_le_mul_of_nonneg_left _ c.pos.le
    rw [sq,← mul_assoc]
    refine mul_le_mul ((Nat.cast_le.mpr le).trans ?_) ticket.field
      (by positivity) (by positivity)
    rw [Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ticket.cost.degree (by positivity)

theorem Ticket.supply (ticket : Ticket D π j r x q)
    {P : Port D.Y r.σ} (onP : P.surface.On (D.cc ∘ r.idx))
    {H ρ} (hr : 0 < ρ) (reach : Reaches P.disk H ρ)
    {R} (maps : Set.MapsTo P.mark P.disk R) :
    Supply D.Y D.cc R (Quote q H ρ) :=
  supply_of_offers maps (ticket.offers onP hr reach) fun _ _ _ _ le cost =>
    ⟨cost.1,cost.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by positivity)) (sq_nonneg _))⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
