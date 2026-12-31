module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf

/-!
# Retarded recovery through the wall

Physical-half version of the retarded gauges on perturbations (differences
of histories; no equations required). ADS "Changing representatives with the past held fixed".

* Work with global smooth fields subject to conditions on the closed
  half-slab through a given time. No information is used about their
  extensions off that slab. Define one-sided smooth operators by doubling,
  applying the homotopy and extending the result from the physical half.
  Thus we can use global smoothness again when forming subsequent inputs.
* Exact recovery of connection, potential, split curvature by regularizing
  operators. The derivatives on the right also admit pointwise recovery
  formulas in terms of the phase values and residuals
  (`Adapter.connDiff_eq`, `Adapter.highDiff₂_eq`).
* Conversely, a vertical connection condition suffices to enforce the first
  gauge. Used with `Adapter.drive` in the local construction.

API: `[Recovery]`. These results concern **smooth fields**; there is no
claim about a completion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Reflection CEFE RM Adapter
open scoped ContDiff FastInstances FastInstances.Normed

/-! ## One-sided operators -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def oneSide (H : PhysicalOp E F) (T : S3 → E → E) (f : ESU → E) :=
  halfExt (H (doubled T f))

/-- Properties of the one-sided operators. -/
structure HalfGain (T : (ESU → E) → ESU → F) : Prop where
  linear : IsLinearMap ℝ T
  cm {f} : Cm ESU ∞ f → Cm ESU ∞ (T f)
  memory {f g} {p : ESU} :
    EqOn f g (iSlab (Icc (p.1 - 1) p.1)) → T f p = T g p
  span (k : ℕ) (L : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {a b : ℝ}, a ≤ b → b ≤ a + L → ∀ {f}, Cm ESU ∞ f →
      dNorm (k+1) (iSlabVol (Icc a b)) (T f) ≤
        C * dNorm k (iSlabVol (Icc (a-1) b)) f
  span_zero (k : ℕ) (L : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {a b : ℝ}, a ≤ b → b ≤ a + L → ∀ {f}, Cm ESU ∞ f →
      EqOn f 0 (iSlab (Iic a)) →
      dNorm (k+1) (iSlabVol (Icc a b)) (T f) ≤
        C * dNorm k (iSlabVol (Icc a b)) f

namespace HalfGain
variable {T : (ESU → E) → ESU → F} (h : HalfGain T)
include h

lemma zero : T 0 = 0 := h.linear.map_zero
lemma add (f g) : T (f+g) = T f + T g := h.linear.map_add ..
lemma sub (f g) : T (f-g) = T f - T g := h.linear.map_sub ..
lemma smul (c : ℝ) (f) : T (c • f) = c • T f := h.linear.map_smul ..

lemma through {f g t} (he : EqOn f g (iSlab (Iic t))) :
    EqOn (T f) (T g) (iSlab (Iic t)) := by
  intro p hp
  have pt : p.1 ≤ t := hp.1
  exact h.memory (fun _ hx => he ⟨hx.1.2.trans pt, hx.2⟩)

lemma through_zero {f t} (he : EqOn f 0 (iSlab (Iic t))) :
    EqOn (T f) 0 (iSlab (Iic t)) := by
  rw [← h.zero]
  exact h.through he

lemma gain (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {a b : ℝ}, a ≤ b → b ≤ a + 1 → ∀ {f}, Cm ESU ∞ f →
      dNorm (k+1) (iSlabVol (Icc a b)) (T f) ≤
        C * dNorm k (iSlabVol (Icc (a-1) b)) f :=
  h.span k 1

end HalfGain

end

section
variable [Primitive]

def halfA₁ := oneSide ha₁ (viaConn .wall)

def halfA₂ := oneSide ha₂ (fun q x => -turnTwo turnAlg q x)

def halfC₂ := oneSide hc₂ (turnTwo turnLor)

def halfC₃ := oneSide hc₃ (turnTri turnLor)

def halfR₂ := oneSide rc₂ (turnTwo turnLor)

lemma halfA₁_eq (f) {p} (hp : p ∈ ESU.half) :
    halfA₁ f p = ha₁ (doubled (viaConn .wall) f) p := halfExt_half hp

lemma halfA₂_eq (f) {p} (hp : p ∈ ESU.half) :
    halfA₂ f p = ha₂ (doubled (fun q x => -turnTwo turnAlg q x) f) p := halfExt_half hp

lemma halfC₂_eq (f) {p} (hp : p ∈ ESU.half) :
    halfC₂ f p = hc₂ (doubled (turnTwo turnLor) f) p := halfExt_half hp

lemma halfC₃_eq (f) {p} (hp : p ∈ ESU.half) :
    halfC₃ f p = hc₃ (doubled (turnTri turnLor) f) p := halfExt_half hp

lemma halfR₂_eq (f) {p} (hp : p ∈ ESU.half) :
    halfR₂ f p = rc₂ (doubled (turnTwo turnLor) f) p := halfExt_half hp

/-- Gauge in physical-half form on perturbations. -/
structure HalfGauged (t : ℝ) (u : ESU → Phase) : Prop where
  conn : EqOn (halfA₁ (fun p => (u p).a)) 0 (iSlab (Iic t))
  potential : EqOn (fun p => (u p).c) (halfC₂ (high u)) (iSlab (Iic t))

end

/-- Admissible connection perturbation. -/
structure ConnVariation (t : ℝ) (a : ESU → Frm TAlg) : Prop where
  smooth : Cm ESU ∞ a
  fixes : ∀ p ∈ iSlab (Iic t), ∀ i, Fixes p (a p i)
  wall : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → pull₁ (tangent p) (a p) = 0

/-- Admissible phase perturbation. -/
structure PhaseVariation (t : ℝ) (u : ESU → Phase) : Prop where
  smooth : Cm ESU ∞ u
  fixes : ∀ p ∈ iSlab (Iic t), ∀ i, Fixes p ((u p).a i)
  wall : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → Edge p (u p)

/-! ## Operator properties and recovery -/

set_option genSizeOf false in
set_option genInjectivity false in
class Recovery [Primitive] : Prop where
  gain_halfA₁ : HalfGain halfA₁
  gain_halfA₂ : HalfGain halfA₂
  gain_halfC₂ : HalfGain halfC₂
  gain_halfC₃ : HalfGain halfC₃
  gain_halfR₂ : HalfGain halfR₂

  conn_exact {t a} (ha : ConnVariation t a) :
    EqOn (connDiff₀ (halfA₁ a) + halfA₂ (connDiff a)) a (iSlab (Iic t))
  halfA₁_fixes {t a} (ha : ConnVariation t a) :
    ∀ p ∈ iSlab (Iic t), Fixes p (halfA₁ a p)
  halfA₁_wall {t a} (ha : ConnVariation t a) :
    ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → halfA₁ a p = 0
  halfA₂_connDiff {t a} (ha : ConnVariation t a) :
    ConnVariation t (halfA₂ (connDiff a))
  conn_wall_time {t a} (ha : ConnVariation t a) :
    ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → a p 0 = 0

  high_exact {U : ESU → Two LorAlg} {t : ℝ} (hu : Cm ESU ∞ U)
      (hw : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → traceTwo p (U p)) :
    EqOn (highDiff (halfC₂ U) + halfC₃ (highDiff₂ U))
      (U + halfR₂ U) (iSlab (Iic t))
  traceOne_halfC₂ {U : ESU → Two LorAlg} (hu : Cm ESU ∞ U) :
    ∀ p, ESU.z p = 0 → traceOne p (halfC₂ U p)

  /-- Vertical test for the connection gauge. -/
  conn_vertical {t a} (ha : ConnVariation t a)
      (hz : EqOn a 0 (iSlab (Iic 0))) :
    EqOn (halfA₁ a) 0 (iSlab (Iic t)) ↔
      ∀ p ∈ iSlab (Iic t), a p 0 = halfA₂ (connDiff a) p 0

  gauged_iff [StagePt] {t f} (hu : Cm ESU ∞ (f - pump)) :
    Gauged t f ↔ HalfGauged t (f - pump)

  conn_variation {t u} (hu : PhaseVariation t u) :
    ConnVariation t (fun p => (u p).a)
  trace_high {t u} (hu : PhaseVariation t u) :
    ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → traceTwo p (high u p)
  phase_variation_sub {t u v} (hu : PhaseVariation t u) (hv : PhaseVariation t v) :
    PhaseVariation t (u - v)
  phase_variation_of_book [StagePt] [Period] {s t f}
      (hb : Background pump) (hf : Book s t f) : PhaseVariation t (f - pump)
  halfGauged_sub {t} {u v : ESU → Phase} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    HalfGauged t u → HalfGauged t v → HalfGauged t (u - v)

  recover_conn {t u} (hu : PhaseVariation t u) (hg : HalfGauged t u) :
    EqOn (fun p => (u p).a)
      (halfA₂ (connDiff (fun p => (u p).a))) (iSlab (Iic t))
  recover_F {t u} (hu : PhaseVariation t u) (hg : HalfGauged t u) :
    EqOn (fun p => (u p).F)
      (halfC₃ (highDiff₂ (high u)) - halfR₂ (high u)) (iSlab (Iic t))
  cm_high {f} (hf : Cm ESU ∞ f) : Cm ESU ∞ (high f)

export Recovery
  (gain_halfA₁ gain_halfA₂ gain_halfC₂ gain_halfC₃ gain_halfR₂ conn_exact halfA₁_fixes
   halfA₁_wall halfA₂_connDiff conn_wall_time high_exact traceOne_halfC₂ conn_vertical gauged_iff
   conn_variation trace_high phase_variation_sub phase_variation_of_book halfGauged_sub
   recover_conn recover_F cm_high)

lemma high_sub [SplitAPI] {f g} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    high (f - g) = high f - high g := by
  let c (u : ESU → Phase) := fun x => (u x).c
  have e : c (f-g) = c f - c g := rfl
  funext p
  change highDiff (c (f-g)) p + ((f p).F - (g p).F) =
    highDiff (c f) p + (f p).F - (highDiff (c g) p + (g p).F)
  have h₁ : CmAt ESU 1 (c f) p := (cm_phase_c hf p).of_le (by decide)
  have h₂ : CmAt ESU 1 (c g) p := (cm_phase_c hg p).of_le (by decide)
  rw [e, highDiff_sub h₁ h₂, add_sub_add_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
