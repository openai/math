module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Concrete semantics of the seam objects

Here `TuneOn` states the equations in terms of the linearizations for
the reduced system and for the slots, with minimal regularity. In
particular there are no restrictions on the tape or the exogenous
forcing. Although the slot dynamics read the field near the tip, the tape
plays no role in either equation. Rather it enters at *slicing*, where
remainder data are formed after cusp subtraction.

With feedback we use this formulation on intervals with prepared left
endpoint, so no history variables are needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

local notation "Field" => Ground (Ten ℝ)

def Song.tip : Song θ →ₗ[ℝ] Cusp.Input θ where
  toFun s := (s.rates, 0, s.u, s.slots)
  map_add' _ _ := Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (smul_zero _).symm rfl)

variable (s : Song θ)

@[simp] theorem Song.tip_r : s.tip.r = s.rates := rfl
@[simp] theorem Song.tip_s : s.tip.s = 0 := rfl
@[simp] theorem Song.tip_u : s.tip.u = s.u := rfl
@[simp] theorem Song.tip_q : s.tip.q = s.slots := rfl

namespace Take

variable [Cusp.Engine] (τ : Take θ)

def dcusp : Song θ →ₗ[ℝ] Field :=
  ((τ.tip.dplay₁ τ.cut τ.P).flip (fun _ => τ.tape)).comp Song.tip +
    (τ.tip.play τ.cut τ.P).comp (Drive.tape.comp Song.drive)

def drem : Song θ →ₗ[ℝ] Field :=
  Body.u.comp Song.body - τ.dcusp

theorem dcusp_apply (τ : Take θ) (s : Song θ) :
    τ.dcusp s = τ.tip.dplay s.tip τ.cut τ.P (fun _ => τ.tape) s.tape := rfl

theorem drem_apply (τ : Take θ) (s : Song θ) :
    τ.drem s = s.u - τ.dcusp s := rfl

theorem drem_add (τ : Take θ) (s : Song θ) :
    τ.drem s + τ.dcusp s = s.u := sub_add_cancel ..

structure TuneOn (τ : Take θ) (feedback : Bool) (T : Set ℝ) (s : Song θ) : Prop where
  smooth : s.u.Class (θ.xt / 100) T
  per : s.u.Per T
  fits : Ha.shopI.FitsOn T s.u
  slots : s.tip.QClass 2 T
  law : τ.tip.DLaw s.tip T
  eqn : ∀ t ∈ T, EqOn (τ.linF feedback s.u t) (s.force t) Ha.ki

theorem TuneOn.mono {τ : Take θ} {fb : Bool} {T U : Set ℝ} {s : Song θ}
    (h : τ.TuneOn fb T s) (hU : U ⊆ T) : τ.TuneOn fb U s where
  smooth := h.smooth.mono hU
  per _ ht := h.per _ (hU ht)
  fits _ ht := h.fits _ (hU ht)
  slots := h.slots.mono hU
  law := h.law.mono hU
  eqn _ ht := h.eqn _ (hU ht)

end Take

namespace Take

variable {τ : Take θ} {fb : Bool}

theorem Start.period_mul [Cusp.Engine] (h : τ.Basic) (n : ℤ) :
    τ.Start fb (n * τ.P) :=
  fun _ => ⟨n * τ.setup.reps τ.P, by
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc, h.studio.periodic.setup.reps]⟩

end Take

class LawAPI [Cusp.Engine] [Tracks] : Prop where
  st_iff {θ : Turf} {j M : ℝ} {x : State θ} :
    stGauge θ j x M ↔ Ha.shopI.state j 0 x.pair M ∧ ‖x.slots‖ ≤ M

  flow_iff {θ : Turf} {τ : Take θ} {fb : Bool} {T : Set ℝ} {s : Song θ}
    (h : τ.Basic) (hT : τ.StageOn fb T) :
    τ.FlowOn fb T s ↔ τ.TuneOn fb T s

  drem_class {θ : Turf} {τ : Take θ} {fb : Bool} {T : Set ℝ} {s : Song θ}
    (h : τ.Basic) (hs : τ.TuneOn fb T s) (hp : τ.Spool s.tape) :
    (τ.drem s).Class 1 T

  drem_fits {θ : Turf} {τ : Take θ} {fb : Bool} {T : Set ℝ} {s : Song θ}
    (h : τ.Basic) (hs : τ.TuneOn fb T s) (hp : τ.Spool s.tape) (hT : Ground.Span T) :
    Ha.shopI.FitsOn T (τ.drem s)

  slice_slots {θ : Turf} (τ : Take θ) (t : ℝ) (s : Song θ) :
    (τ.slice t s).slots = s.slots t

  slice_pair {θ : Turf} {τ : Take θ} {T : Set ℝ} {s : Song θ} {t : ℝ}
    (hs : (τ.drem s).Class 1 T) (ht : t ∈ T) :
    (τ.slice t s).pair = (τ.drem s).pair t

namespace Take

export LawAPI (slice_slots)

variable [Cusp.Engine] [Tracks] [LawAPI] {τ : Take θ} {T : Set ℝ} {fb : Bool}
  {s : Song θ} {t j M : ℝ}

theorem FlowOn.tune (hs : τ.FlowOn fb T s) (h : τ.Basic) (hT : τ.StageOn fb T) :
    τ.TuneOn fb T s :=
  (LawAPI.flow_iff h hT).mp hs

theorem Flows.tune (hs : τ.Flows s) (h : τ.Basic) : τ.TuneOn true univ s :=
  FlowOn.tune hs h .univ

theorem TuneOn.flow (hs : τ.TuneOn fb T s) (h : τ.Basic) (hT : τ.StageOn fb T) :
    τ.FlowOn fb T s :=
  (LawAPI.flow_iff h hT).mpr hs

theorem TuneOn.slice_pair (hs : τ.TuneOn fb T s) (h : τ.Basic) (hp : τ.Spool s.tape)
    (ht : t ∈ T) :
    (τ.slice t s).pair = (τ.drem s).pair t :=
  LawAPI.slice_pair (LawAPI.drem_class h hs hp) ht

theorem TuneOn.slice_iff (hs : τ.TuneOn fb T s) (h : τ.Basic) (hp : τ.Spool s.tape)
    (hT : Ground.Span T) (ht : t ∈ T) :
    stGauge θ j (τ.slice t s) M ↔
      Ground.Phase.gauge j ((τ.drem s).pair t) M ∧ ‖s.slots t‖ ≤ M := by
  rw [LawAPI.st_iff, hs.slice_pair h hp ht, slice_slots]
  refine and_congr_left' ⟨fun h => h.2, fun hg => ?_⟩
  exact ⟨LawAPI.drem_fits h hs hp hT _ ht, hg⟩

theorem TuneOn.slice_mem (hs : τ.TuneOn fb T s) (h : τ.Basic) (hp : τ.Spool s.tape)
    (hT : Ground.Span T) (ht : t ∈ T) :
    (stGauge θ j).mem (τ.slice t s) ↔
      (Ground.Phase.gauge j).mem ((τ.drem s).pair t) :=
  ⟨fun ⟨_, hM⟩ => ⟨_, ((hs.slice_iff h hp hT ht).mp hM).1⟩,
   fun ⟨_, hM⟩ => ⟨_, (hs.slice_iff h hp hT ht).mpr
    ⟨Ground.Phase.gauge_valid.mono hM (le_max_left ..), le_max_right ..⟩⟩⟩

theorem TuneOn.slices_iff (hs : τ.TuneOn fb T s) (h : τ.Basic) (hp : τ.Spool s.tape)
    (hT : Ground.Span T) :
    (∀ t ∈ T, stGauge θ j (τ.slice t s) M) ↔
      Ground.Wave j T (τ.drem s) M ∧ ∀ t ∈ T, ‖s.slots t‖ ≤ M := by
  simp +contextual only [hs.slice_iff h hp hT, forall_and]
  refine and_congr_left' ⟨fun hM => ?_, fun h => h.pair⟩
  obtain ⟨_, ht⟩ := hT.nonempty
  exact ⟨Ground.Phase.gauge_valid.nonneg (hM _ ht), LawAPI.drem_class h hs hp, hM⟩

end Take

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
