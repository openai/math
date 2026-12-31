module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ordinary.Response
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Joint readiness for an ordinary diagram
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Ordinary

open Filter NumberField Thin Desk PF
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem]

structure Diagram (V : Venue) (L I : Type) where
  backdrop : Background V L
  actor : I → Actor L

namespace Diagram
variable {V : Venue} {L I : Type} [Finite L] [Fintype I] (d : Diagram V L I)

def stack : Stack V L := home d.backdrop.stack (roll d.actor)

def moved (σ : Scale) (t : I → ℝ) : Pad V L :=
  d.backdrop.board σ ⊔ ⨆ i, (d.actor i).b.send (d.actor i).x σ (t i)

def bump (σ : Scale) (t : I → ℝ) : ℝ :=
  (d.moved σ t).rate - (d.moved σ 0).rate

omit [VerticalSystem] in
private lemma sup_roll {X : Type*} [CompleteLattice X] (f : I → X) :
    (roll f).sup = ⨆ i, f i := by
  rw [roll_eq]
  exact (Finset.sup_eq_iSup ..).trans (by simp)

lemma zero (σ r) : d.stack σ r = d.moved σ 0 := by
  simp [stack,home,map_roll,sup_roll,moved,Background.stack]

lemma walk_eq (t : I → ℝ) (σ r) :
    walk d.backdrop.stack (roll fun i => (d.actor i,t i)) σ r =
      d.moved σ (fun i => r * t i) := by
  rw [walk,map_roll,sup_roll]
  rfl

omit [Finite L] in
private lemma split {D : Drift L} (h : D.cast = roll d.actor) :
    ∃ t : I → ℝ, D = roll (fun i => (d.actor i,t i)) := by
  obtain ⟨l,u,rfl,m,k⟩ := roll_pick d.actor Prod.fst (t := 0) (s := D) (by rw [add_zero]; exact h)
  have : u = 0 := by simpa using k
  exact ⟨fun i => (l i).2, by simp [this,← m]⟩

variable [Nonempty L] [SaveAPI]

lemma nice (σ t) : (d.moved σ t).Nice := by
  have k := d.backdrop.sound.walk (roll fun i => (d.actor i,t i)) σ 1
  simpa [d.walk_eq] using k

lemma half (σ x y) :
    2 * d.bump σ (x+y) ≤ d.bump σ ((2:ℝ) • x) + d.bump σ ((2:ℝ) • y) := by
  let u := (2:ℝ) • x
  let v := (2:ℝ) • y
  have arc : Pad.Arc (1/2) (d.moved σ (x+y)) (d.moved σ u) (d.moved σ v) := by
    refine (Pad.arc_const _ _).sup (Pad.Arc.iSup fun i => ?_)
    rw [show (x+y) i = (1-1/2)*u i + (1/2)*v i by
      simp only [u,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring]
    apply Post.arc
  have k := arc.rate_bound (by norm_num) (d.nice ..) (d.nice ..) (d.nice ..)
  unfold bump
  linarith

lemma ready_at {C : Stack V L} (hc : Sound C) (eq : ∀ σ, C σ 0 = d.backdrop.board σ)
    (sep : ∀ i (t : I → ℝ), (∀ j, j ≠ i → t j = 0) →
      Tendsto (fun σ => d.bump σ t) through (𝓝 (t i * (d.actor i).e)))
    (back : ∀ i, ∃ f : Scale → ℝ, Tendsto f through atTop ∧
      ∀ σ, (d.actor i).b.send (d.actor i).x σ (-f σ) ≤ d.backdrop.board σ) :
    Ready (home C (roll d.actor)) (roll d.actor) := by
  have ht σ : home C (roll d.actor) σ 0 = d.stack σ 0 := by
    simp [home,stack,eq,Background.stack]
  have hw D σ r : walk C D σ r = walk d.backdrop.stack D σ r := by
    simp [walk,eq,Background.stack]
  refine ⟨C,hc,rfl,?_,?_⟩
  · intro D e r
    obtain ⟨t,rfl⟩ := d.split e
    simp only [ht, hw, walk_eq, zero, Drift.slope_roll, finsum_eq_sum_of_fintype,
      Finset.mul_sum, ← mul_assoc]
    exact response d.bump (fun i => (d.actor i).e)
      (by simp [bump]) d.half sep (fun i => r * t i)
  · intro D e r a t x ha hx
    have : a ∈ D.cast := Multiset.mem_map.mpr ⟨(a,t),ha,rfl⟩
    rw [e, mem_roll] at this
    obtain ⟨i,rfl⟩ := this
    obtain ⟨c,h,k⟩ := back i
    filter_upwards [h.eventually (eventually_ge_atTop (-x))] with σ hσ
    change -x ≤ c σ at hσ
    apply Post.interpolate _ _ _ (neg_le.mp hσ) hx _ (walk_has _ _ ha σ r)
    apply le_trans _ (core_walk _ _ _ _)
    rw [eq]
    exact k _

end Diagram

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
