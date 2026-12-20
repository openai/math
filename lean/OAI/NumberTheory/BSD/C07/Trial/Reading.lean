module

public import OAI.NumberTheory.BSD.C07.Trial.Ctx
public import OAI.NumberTheory.BSD.Prob.Access
public import OAI.NumberTheory.BSD.C09.Wave.Phase
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open Set MeasureTheory Filter HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace

variable {B : Box} {L : Type*} [RankLat L]

structure Meter (C : Ctx B L) where
  ok : C.OK
  D : Stone L
  dense : closure (hull C.gens : Set L) = (D : Set L)
  t : D.Ω → ℝ
  u : D.Ω → ℝ
  measurable_t : Measurable t
  measurable_u : Measurable u
  rep_slot {b : Box} (hb : b ≤ B) :
    D.Represents (C.slot b) ((fun p ↦ (t p, u p)) ⁻¹' b.Ioc)

attribute [fun_prop] Meter.measurable_t Meter.measurable_u

namespace Meter

variable {C : Ctx B L} (O : Meter C)

def base (p : O.D.Ω) : ℝ × ℝ := (O.t p, O.u p)

@[fun_prop] lemma measurable_base : Measurable O.base :=
  O.measurable_t.prodMk O.measurable_u

lemma closed : IsClosed (O.D : Set L) := O.dense ▸ isClosed_closure

lemma mem {x : L} (h : Gen C.gens x) : x ∈ O.D := by
  change x ∈ (O.D : Set L)
  rw [← O.dense]
  exact subset_closure h

lemma slot_mem {b : Box} (hb : b ≤ B) : C.slot b ∈ O.D := (O.rep_slot hb).mem

lemma hit_mem {i : C.I} {e : ℝ} (h : (C.dial i).Good B e) (k : Sig) :
    C.hit i e k ∈ O.D := O.mem (.base (C.hit_gen h k))

lemma rep_base {b : Box} (hb : b ≤ B) :
    O.D.Represents (C.slot b) (O.base ⁻¹' b.Ioc) := O.rep_slot hb

lemma ae_base : ∀ᵐ p ∂O.D.mass, O.base p ∈ B.Ioc := by
  have h := (O.rep_base le_rfl).ae.le
  rw [O.ok.slot.self, O.D.truth_top] at h
  filter_upwards [h] with p hp using hp trivial

lemma law_event {x : L} {s : Set O.D.Ω} (h : O.D.Represents x s) :
    (O.D.mass.restrict s).map O.base = boxMass B C.slot x := by
  refine (IsBoxMass.boxMass_eq ⟨inferInstance, ?_, ?_⟩).symm
  · exact (ae_map_iff O.measurable_base.aemeasurable B.measurableSet_Ioc_box).mpr
      (ae_restrict_of_ae O.ae_base)
  · intro b hb
    rw [Measure.real, Measure.map_apply O.measurable_base b.measurableSet_Ioc_box,
      Measure.restrict_apply (b.measurableSet_Ioc_box.preimage O.measurable_base), inter_comm]
    exact (h.inf (O.rep_base hb)).len_eq.symm

lemma law :
    O.D.mass.map O.base = ENNReal.ofReal (total L / B.m) • B.vol := by
  simpa only [Measure.restrict_univ, O.ok.slot.boxMass_top] using
    O.law_event O.D.represents_top

/-- Indicator of a hit. -/
def I (i : C.I) (e : ℝ) (k : Sig) : O.D.Ω → ℝ :=
  (O.D.truth (C.hit i e k)).indicator 1

@[fun_prop] lemma measurable_I (i : C.I) (e : ℝ) (k : Sig) : Measurable (O.I i e k) :=
  measurable_const.indicator (O.D.truth_meas _)

def J (i : C.I) (e : ℝ) (q : Fin 4) (p : O.D.Ω) : ℝ :=
  (∑ σ, O.I i e (q, σ) p) / 2

/-- Contrast statistic; see `Dial` on sign convention. -/
def V (i : C.I) (e : ℝ) (p : O.D.Ω) : ℍ :=
  ∑ q, ((∑ σ, sign σ * O.I i e (q, σ) p) / (4 * (C.dial i).b)) • qb q

def nu (p : O.D.Ω) : ℝ := Real.exp (O.t p)
def weight (d : Dial) (e : ℝ) (p : O.D.Ω) : ℝ := d.D e (O.t p) (O.u p)

def loss (i : C.I) (e : ℝ) (v : ℍ) (p : O.D.Ω) : ℝ :=
  (O.nu p + ‖v‖ ^ 2) * O.weight (C.dial i) e p - 2 * ⟪v, O.V i e p⟫

end Meter

/-- An empirical phase, before calibration. -/
structure Reading (C : Ctx B L) extends Meter C where
  γ : D.Ω → ℍ
  measurable_γ : Measurable γ
  bound : ∃ c, ∀ᵐ p ∂D.mass, ‖γ p‖ ≤ c
  residual {i : C.I} {e : ℝ} (h : (C.dial i).Good B e) :
    ∫ p, toMeter.loss i e (Real.sqrt (toMeter.nu p) • γ p) p ∂D.mass = 0
  rates_any {d : Dial} {e : ℝ} (h : d.Good B e) (k : Sig)
      (w : ℕ → C.I) (winj : Function.Injective w) (wd : ∀ m, C.dial (w m) = d) :
    TendstoInMeasure D.mass
      (fun (n : ℕ) p ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, toMeter.I (w m) e k p) atTop
      (fun p ↦ d.rate e k (t p) (u p) (γ p))

attribute [fun_prop] Reading.measurable_γ

/-- Observe a full unit quaternion phase (fallback away from unit norm). -/
def observe (g : ℍ) : ↥(⊤ : PhaseGroup) :=
  if h : ‖g‖ = 1 then ⟨UQuat.mk g h, PhaseGroup.mem_top _⟩ else 1

lemma observe_coe {g : ℍ} (h : ‖g‖ = 1) : (observe g : ℍ) = g := by
  rw [observe, dite_eq_left h]
  rfl

@[fun_prop] lemma measurable_observe : Measurable observe := by
  apply measurable_comap_iff.mpr
  apply measurable_comap_iff.mpr
  have e : (fun g ↦ (observe g : ℍ)) = fun g ↦ if ‖g‖ = 1 then g else (1 : ℍ) := by
    funext g
    by_cases h : ‖g‖ = 1
    · rw [ite_eq_left h, observe_coe h]
    · rw [observe, dite_eq_right h, ite_eq_right h]
      rfl
  change Measurable (fun g ↦ (observe g : ℍ))
  rw [e]
  exact measurable_id'.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const

namespace Reading

variable {C : Ctx B L} (O : Reading C)

lemma rates {d : Dial} (hd : d.Rational) {e : ℝ} (h : d.Good B e) (k : Sig) :
    TendstoInMeasure O.D.mass
      (fun (n : ℕ) p ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
        O.I (C.batch (index d hd m)) e k p) atTop
      (fun p ↦ d.rate e k (O.t p) (O.u p) (O.γ p)) :=
  O.rates_any h k (fun m ↦ C.batch (index d hd m))
    (fun _ _ he ↦ congrArg Prod.snd (O.ok.batch_inj he)) (O.ok.dial_index hd)

def phase (p : O.D.Ω) : ℝ × ℍ := (O.t p, O.γ p)
def z (p : O.D.Ω) : Z ⊤ := .mk (O.t p) (observe (O.γ p))

@[fun_prop] lemma measurable_phase : Measurable O.phase :=
  O.measurable_t.prodMk O.measurable_γ

@[fun_prop] lemma measurable_z : Measurable O.z :=
  Z.measurable_mk O.measurable_t (measurable_observe.comp O.measurable_γ)

def IsUnit : Prop := ∀ᵐ p ∂O.D.mass, ‖O.γ p‖ = 1

lemma IsUnit.coe_z {O : Reading C} (h : O.IsUnit) :
    ∀ᵐ p ∂O.D.mass, ((O.z p).g : ℍ) = O.γ p :=
  h.mono fun _ hp ↦ observe_coe hp

end Reading
end OAI.NumberTheory.BSD.C07.Trial
