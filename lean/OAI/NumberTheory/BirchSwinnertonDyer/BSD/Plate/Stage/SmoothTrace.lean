module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.SmoothCalibration

/-!
# Trace and integration

Comparison for compact supports, hence integral formula for the Poincaré pairing.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Function Set Sing Filter _root_.Topology Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Stage X) (B : Stage Y)
  {F : Filter X} {a b : A.Form}

theorem kι_periodK (ha : A.HoldsK F a) :
    (kι F ℂ).H (A.periodK F a) = A.period a := by
  rw [A.periodK_cl ha,A.kι_perK,A.period_cl ha.holds,DG.Hom.H_cl]
  rfl

theorem kι_periodCompact (ha : A.HoldsCompact a) :
    (kι _ ℂ).H (A.periodCompact a) = A.period a :=
  A.kι_periodK ha

theorem compactFull_period [CompactSpace X] (ha : A.Holds a) :
    (compactFull X ℂ).H (A.period a) = A.periodCompact a := by
  rw [← A.kι_periodCompact ha.fullCompact, kFull_kι_H]

theorem periodK_mul_right (ha : A.HoldsK F a) (hb : A.Holds b) :
    A.periodK F (a*b) = (kRight F ℂ).H (A.periodK F a) (A.period b) := by
  rw [← A.kι_periodK (hb.full rfl), kRight,kRightWith_kι_H]
  exact A.periodK_mul ha (hb.full rfl) _

theorem periodK_mul_left (ha : A.Holds a) (hb : A.HoldsK F b) :
    A.periodK F (a*b) = (kLeft F ℂ).H (A.period a) (A.periodK F b) := by
  rw [← A.kι_periodK (ha.full rfl), kLeft,kLeftWith_kι_H]
  exact A.periodK_mul (ha.full rfl) hb _

theorem periodCompact_mul_right (ha : A.HoldsCompact a) (hb : A.Holds b) :
    A.periodCompact (a*b) = (kRight _ ℂ).H (A.periodCompact a) (A.period b) :=
  A.periodK_mul_right ha hb

theorem periodCompact_mul_left (ha : A.Holds a) (hb : A.HoldsCompact b) :
    A.periodCompact (a*b) = (kLeft _ ℂ).H (A.period a) (A.periodCompact b) :=
  A.periodK_mul_left ha hb

namespace Orientation

variable {A B} (o : A.Orientation) (p : B.Orientation)
  {n : ℕ} (h : ∀ x, A.dim x = n)

private theorem flux_pointC (x) (m : ℂ) : o.flux (o.pointC x m) = m := by
  have h := smoothCalibration.pointC o x
  rw [smoothCalibration_J,kCoeff_pointC] at h
  simp at h
  rw [show m = m • (1:ℂ) by simp, pointC_smul, map_smul,h]

include h

private theorem flux_trace (x) : o.trace ℂ x = o.flux x := by
  induction x using o.compact_induction h with
  | add _ _ x y => rw [map_add,x,y,map_add]
  | pt => rw [flux_pointC,o.trace_pointC h]
  | low i hi x hx =>
    rw [o.trace_zero h hx hi.ne]
    obtain ⟨a,ha,d,rfl⟩ := A.periodCompact_rep_deg hx
    rw [flux_period o ha]
    refine (o.integral_eq_zero fun x => ?_).symm
    rw [h]
    exact (d.apply x).zero_of_ne hi.ne'

/-- **Trace = integral.** -/
theorem trace_periodCompact (ha : A.HoldsCompact a) :
    o.trace ℂ (A.periodCompact a) = o.integral a := by
  rw [o.flux_trace h,o.flux_period ha]

theorem trace_perCompact {a} (ha : A.dRCompact.Cycle a) :
    o.trace ℂ (A.perCompact (A.dRCompact.cl a ha)) = o.integral a.val.val := by
  rw [← periodCompact_val,o.trace_periodCompact h (A.holdsK_val ha)]

theorem classic_period [CompactSpace X] (ha : A.Holds a) :
    o.classic ℂ (A.period a) = o.integral a := by
  rw [classic_eq,A.compactFull_period ha, o.trace_periodCompact h ha.fullCompact]

theorem classic_per [CompactSpace X] {a} (ha : A.dR.Cycle a) :
    o.classic ℂ (A.per (A.dR.cl a ha)) = o.integral a.val := by
  rw [← period_val,o.classic_period h (A.holds_val ha)]

theorem pd_period (ha : A.HoldsCompact a) (hb : A.Holds b) :
    o.pd ℂ (A.periodCompact a) (A.period b) = o.integral (a*b) := by
  rw [pd_eq, ← A.periodCompact_mul_right ha hb, o.trace_periodCompact h (ha.mul_right hb)]

theorem pd_per {a b} (ha : A.dRCompact.Cycle a) (hb : A.dR.Cycle b) :
    o.pd ℂ (A.perCompact (A.dRCompact.cl a ha)) (A.per (A.dR.cl b hb)) =
      o.integral (a.val.val*b.val) := by
  rw [← periodCompact_val, ← period_val]
  exact o.pd_period h (A.holdsK_val ha) (A.holds_val hb)

theorem pd_period_left (he : Even n) (ha : A.Holds a) (hb : A.HoldsCompact b) :
    o.pd ℂ (A.periodCompact b) ((Betti X ℂ).odd (A.period a)) = o.integral (a*b) := by
  rw [← o.trace_left_even_mul h he, ← A.periodCompact_mul_left ha hb,
    o.trace_periodCompact h (hb.mul_left ha)]

/-- Represent a Betti functional by a compactly supported smooth closed form. -/
theorem exists_pd_period [Module.Finite ℂ (Betti X ℂ)] (ℓ : Betti X ℂ →ₗ[ℂ] ℂ) :
    ∃ a, A.HoldsCompact a ∧ o.pd ℂ (A.periodCompact a) = ℓ := by
  obtain ⟨h₁,-⟩ := o.pd_perfect h ℂ
  obtain ⟨x,rfl⟩ := h₁.2 ℓ
  obtain ⟨_,ha,rfl⟩ := A.periodCompact_rep x
  exact ⟨_,ha,rfl⟩

theorem exists_pd_period_deg [Module.Finite ℂ (Betti X ℂ)]
    {i j : ℤ} (e : i+j = n)
    (ℓ : Betti X ℂ →ₗ[ℂ] ℂ) (hℓ : ∀ x, ℓ ((Betti X ℂ).part j x) = ℓ x) :
    ∃ a, A.HoldsCompact a ∧ A.Deg i a ∧ o.pd ℂ (A.periodCompact a) = ℓ := by
  obtain ⟨a,ha,rfl⟩ := o.exists_pd_period h ℓ
  refine ⟨_,ha.part i,A.deg_part i a, LinearMap.ext fun x => ?_⟩
  rw [A.periodCompact_part ha,o.pdOver_parts h e]
  exact hℓ x

/-- Extending the functional represented by a compact period to an open. -/
theorem pd_period_pull {f : Y → X} (he : IsOpenEmbedding f) (hs : p.Preserves o f)
    (ha : A.HoldsCompact a) (hk : A.supp a ⊆ range f) (x) :
    p.pd ℂ (B.periodCompact (B.pull A f a)) (bPull he.continuous ℂ x) =
      o.pd ℂ (A.periodCompact a) x := by
  rw [← p.pd_push o h he hs, B.bCompactPush_periodCompact_pull A ha
    (show B.Smooth A f from fun y => (hs y).smooth) he hk]

theorem period_zero_iff_integrals (hb : A.Holds b) :
    A.period b = 0 ↔ ∀ a, A.HoldsCompact a → o.integral (a*b) = 0 := by
  constructor
  · intro e a ha; rw [← o.pd_period h ha hb, e,map_zero]
  · intro he
    apply (o.duality h ℂ).1
    rw [map_zero]
    apply LinearMap.ext; intro x
    obtain ⟨a,ha,rfl⟩ := A.periodCompact_rep x
    rw [LinearMap.flip_apply,o.pd_period h ha hb,he a ha]
    rfl

theorem periodCompact_zero_iff_integrals (ha : A.HoldsCompact a) :
    A.periodCompact a = 0 ↔ ∀ b, A.Holds b → o.integral (a*b) = 0 := by
  constructor
  · intro e b hb; rw [← o.pd_period h ha hb,e,map_zero]; rfl
  · intro he
    apply o.pd_injective h ℂ
    rw [map_zero]
    apply LinearMap.ext; intro x
    obtain ⟨b,hb,rfl⟩ := A.period_rep x
    rw [o.pd_period h ha hb,he b hb]
    rfl

end Orientation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
