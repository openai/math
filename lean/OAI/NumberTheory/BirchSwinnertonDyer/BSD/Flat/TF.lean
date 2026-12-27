module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorDefs
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tensor functionals, with varying logarithmic valuation.
Costs are measured using natural logs throughout. Geometry
(widths and distances) therefore divides binary costs by `Real.log 2`.
Use the intrinsically defined topology of pointwise convergence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Filter Topology

/-- Nonarchimedean log absolute value -/
structure LogVal (K : Type) [Field K] where
  toFun : K → WithBot ℝ
  map_zero : toFun 0 = ⊥
  map_one : toFun 1 = 0
  map_mul (x y) : toFun (x*y) = toFun x + toFun y
  map_add_le_max (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)

variable [Field K]

instance : CoeFun (LogVal K) (fun _ => K → WithBot ℝ) := ⟨LogVal.toFun⟩

namespace LogVal

@[ext] theorem ext {v w : LogVal K} (h : ∀ x, v x = w x) : v = w := by
  cases v; cases w; cases funext h; rfl

attribute [simp] map_zero map_one map_mul

@[simp] theorem eq_bot_iff (v : LogVal K) (x : K) : v x = ⊥ ↔ x = 0 := by
  refine ⟨fun h => by_contra fun hne => ?_, fun e => by rw [e,map_zero]⟩
  have h' := v.map_mul x (x⁻¹)
  simp [hne,h] at h'

open Classical in
/-- Trivial log absolute value -/
def trivial (K : Type) [Field K] : LogVal K where
  toFun x := if x = 0 then ⊥ else 0
  map_zero := by simp
  map_one := by simp
  map_mul x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0 <;> simp [hx,hy]
  map_add_le_max x y := by
    by_cases hx : x = 0
    · simp [hx]
    simp only [_root_.ite_eq_right hx]
    apply le_trans _ (le_max_left ..)
    split <;> simp

theorem trivial_of_ne {x : K} (hx : x ≠ 0) :
    trivial K x = 0 := by simp [trivial,hx]

instance : TopologicalSpace (LogVal K) := .induced toFun inferInstance

theorem isEmbedding :
    IsEmbedding (toFun : LogVal K → K → WithBot ℝ) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩

instance : T2Space (LogVal K) := isEmbedding.t2Space

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → LogVal K} {v} :
    Tendsto f l (𝓝 v) ↔ ∀ x, Tendsto (fun a => f a x) l (𝓝 (v x)) :=
  isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : α → LogVal K} :
    Continuous f ↔ ∀ x, Continuous (fun a => f a x) :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_apply (x : K) :
    Continuous (fun v : LogVal K => v x) := continuous_iff.mp continuous_id x

end LogVal

structure TF (P K : Type) [Field K] where
  toFun : Ten P K → WithBot ℝ
  logVal : LogVal K
  ne_bot_iff (t) : toFun t ≠ ⊥ ↔ t.NZ
  scalar (x) : toFun (Ten.scalar x) = logVal x
  mul (t u) : toFun (t * u) = toFun t + toFun u
  act_le {b c : Box P} (k : Ker b c K) (h : ∀ i j, logVal (k.val i j) ≤ 0) (u : b.I → K) :
    toFun (c.tensor (k.act u)) ≤ toFun (b.tensor u)
  add_bound (s : Finset P) : ∃ C : ℝ, ∀ (b : Box P), b.On s → ∀ u v : b.I → K,
    toFun (b.tensor (u+v)) ≤ max (toFun (b.tensor u)) (toFun (b.tensor v)) + C

instance : CoeFun (TF P K) (fun _ => Ten P K → WithBot ℝ) := ⟨TF.toFun⟩

namespace TF

attribute [simp] scalar mul

@[ext] theorem ext {F G : TF P K} (h : ∀ t, F t = G t) : F = G := by
  have hv : F.logVal = G.logVal := LogVal.ext fun x => by rw [← F.scalar,← G.scalar,h]
  cases F; cases G; cases hv; cases funext h; rfl

abbrev on (F : TF P K) {I : Type} [Finite I] (f : Format P I) (u : I → K) : WithBot ℝ :=
  F (Ten.of f u)

/-- Real value (or zero when tensor zero). -/
def real (F : TF P K) (t : Ten P K) : ℝ := (F t).unbotD 0

def width (F : TF P K) (s : Finset P) : ℝ :=
  F.real (Ten.diag K s Bool) / Real.log 2

def dist (F : TF P K) (p q : P) : ℝ :=
  F.real (Ten.wire K p q Bool) / Real.log 2

/-- Functional for the trivial valuation -/
def Triv (F : TF P K) : Prop := F.logVal = LogVal.trivial K

def Normalized [Finite P] (F : TF P K) : Prop := F.Triv ∧ F.width (full P) = 1

@[simp] theorem eq_bot_iff (F : TF P K) (t) : F t = ⊥ ↔ ¬ t.NZ := by
  rw [← F.ne_bot_iff,not_not]

theorem coe_real (F : TF P K) {t : Ten P K} (h : t.NZ) : (F.real t : WithBot ℝ) = F t := by
  unfold real
  have := (F.ne_bot_iff t).mpr h
  generalize F t = x at *
  induction x <;> simp_all

theorem real_eq_zero (F : TF P K) {t : Ten P K} (h : ¬ t.NZ) : F.real t = 0 := by
  simp [real, (F.eq_bot_iff t).mpr h]

instance : TopologicalSpace (TF P K) := .induced toFun inferInstance

theorem isEmbedding :
    IsEmbedding (toFun : TF P K → Ten P K → WithBot ℝ) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩

instance : T2Space (TF P K) := isEmbedding.t2Space

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → TF P K} {F} :
    Tendsto f l (𝓝 F) ↔ ∀ t, Tendsto (fun a => f a t) l (𝓝 (F t)) :=
  isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : α → TF P K} :
    Continuous f ↔ ∀ t, Continuous (fun a => f a t) :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_apply (t : Ten P K) :
    Continuous (fun F : TF P K => F t) := continuous_iff.mp continuous_id t

@[fun_prop] theorem continuous_real (t : Ten P K) :
    Continuous (fun F : TF P K => F.real t) := by
  by_cases h : t.NZ
  · exact (WithBot.continuousOn_unbotD 0).comp_continuous (continuous_apply t)
      (fun F => (F.ne_bot_iff t).mpr h)
  · simpa only [fun F => real_eq_zero F h] using continuous_const

@[fun_prop] theorem continuous_logVal : Continuous (logVal : TF P K → LogVal K) :=
  LogVal.continuous_iff.mpr fun x => by simpa using continuous_apply (P := P) (Ten.scalar x)

@[fun_prop] theorem continuous_width (s : Finset P) :
    Continuous (fun F : TF P K => F.width s) := (continuous_real _).div_const _

@[fun_prop] theorem continuous_dist (p q : P) :
    Continuous (fun F : TF P K => F.dist p q) := (continuous_real _).div_const _

end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
