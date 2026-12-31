module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change

/-!
# Solving for the gauge

Given smooth physical histories through some time (without gauge), solve
for the change of representative putting them in the retarded homotopy
gauge. This includes splitting with a potential recovered in that gauge.
Compare ADS `xlocal` (persistence, gauge construction).
Here we focus on local existence and continuation. Quantitative control
on the launch strip is separate.

`Picard` contract:

* uniqueness (no derivative bound);
* local continuation from any gauged prefix;
* existence through the whole desired interval if solutions through
  intermediate times have low bounds and margins;
* joint continuity in compact families, including all frame derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

open Adapter CEFE RM Set
open scoped ContDiff FastInstances FastInstances.Normed

structure Ambient [StagePt] : Prop where
  smooth : Cm ESU ∞ pump
  good : ∀ p, (pump p).Good p
  zero : ∀ p, (pump p).c = 0

/-- Input through `R`, not required on shell. -/
structure Source [StagePt] (R : ℝ) (f : ESU → Phase) : Prop
    extends Book (R+1) R f where
  det : ∀ p ∈ iSlab (Iic R), (f p).solder.det ≠ 0

variable [Kinematics] [Primitive]

structure Change (t : ℝ) (σ : ESU → TAlg) (c : ESU → Frm LorAlg) : Prop where
  cm : Cm ESU ∞ σ
  cm_c : Cm ESU ∞ c
  zero : EqOn σ 0 (iSlab (Iic 0))
  zero_c : EqOn c 0 (iSlab (Iic 0))
  fixes : ∀ p ∈ iSlab (Iic t), Fixes p (σ p)
  wall : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → σ p = 0
  trace : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → traceOne p (c p)

structure Admissible (R t : ℝ) (σ : ESU → TAlg) : Prop where
  small : ∀ p ∈ iSlab (Iic t), ‖σ p‖ < radius
  early : ∀ p ∈ iSlab (Iic t), (moved σ p).1 < R

structure Solution [StagePt] (R : ℝ) (f : ESU → Phase) (t : ℝ)
    (σ : ESU → TAlg) (c : ESU → Frm LorAlg) : Prop
    extends Change t σ c, Admissible R t σ where
  gauged : Gauged t (gauging σ c f)

/-- Quantitative margin and low a priori control. -/
structure Regular (R t : ℝ) (σ : ESU → TAlg) (c : ESU → Frm LorAlg)
    (ε B : ℝ) : Prop where
  small : ∀ p ∈ iSlab (Iic t), ‖σ p‖ ≤ radius - ε
  early : ∀ p ∈ iSlab (Iic t), (moved σ p).1 ≤ R - ε
  low (w : List (Fin 4)) (hw : w.length ≤ 5) :
    ∀ p ∈ iSlab (Iic t), ‖Ederivs w σ p‖ ≤ B ∧ ‖Ederivs w c p‖ ≤ B

def Joins {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set X) (t : ℝ) (f : X → ESU → E) : Prop :=
  ∀ w : List (Fin 4), ContinuousOn (fun p : X × ESU => Ederivs w (f p.1) p.2)
    (K ×ˢ iSlab (Iic t))

class Picard : Prop where
  initial [StagePt] (ha : Ambient) {R f} (h : Source R f) {t}
    (ht : t ∈ Ico 0 R) (he : EqOn f pump (iSlab (Iic t))) :
    Solution R f t 0 0
  mono [StagePt] {R f t σ c} (hz : Solution R f t σ c) {s} (hs : s ≤ t) :
    Solution R f s σ c
  book [StagePt] (ha : Ambient) {R f} (h : Source R f) {t σ c}
    (ht : t ∈ Ico 0 R) (hz : Solution R f t σ c) {a}
    (hactual : ∀ p ∈ iSlab (Icc a t), residual f (moved σ p) = 0) :
    Book a t (gauging σ c f)

  uniq [StagePt] (ha : Ambient) {R f} (h : Source R f) {t σ c σ' c'}
    (ht : t ∈ Ico 0 R)
    (hz : Solution R f t σ c) (hz' : Solution R f t σ' c') :
    EqOn σ σ' (iSlab (Iic t)) ∧ EqOn c c' (iSlab (Iic t))
  extend [StagePt] (ha : Ambient) {R f} (h : Source R f) {t σ c}
    (ht : t ∈ Ico 0 R) (hz : Solution R f t σ c) :
    ∃ s ∈ Ioo t R, ∃ σ' c', Solution R f s σ' c'

  complete [StagePt] (ha : Ambient) {R f} (h : Source R f)
    {a t} (ht : t < R) (hst : a ∈ Icc 0 t) (hi : ∃ σ c, Solution R f a σ c)
    {ε B} (hε : 0 < ε)
    (hb : ∀ s ∈ Icc a t, ∀ σ c, Solution R f s σ c → Regular R s σ c ε B) :
    ∃ σ c, Solution R f t σ c

  family [StagePt] (ha : Ambient)
    {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X} (hK : IsCompact K)
    {R} {f : X → ESU → Phase} (h : ∀ x ∈ K, Source R (f x)) (hj : Joins K R f)
    {t} (ht : t ∈ Ico 0 R) {σ : X → ESU → TAlg} {c : X → ESU → Frm LorAlg}
    (hz : ∀ x ∈ K, Solution R (f x) t (σ x) (c x))
    {ε B} (hε : 0 < ε) (hb : ∀ x ∈ K, Regular R t (σ x) (c x) ε B) :
    Joins K t σ ∧ Joins K t c ∧ Joins K t (fun x => gauging (σ x) (c x) (f x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
