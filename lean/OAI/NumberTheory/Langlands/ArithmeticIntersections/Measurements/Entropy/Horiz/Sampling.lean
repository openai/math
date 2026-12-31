module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Arithmetic
import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Sampling the bounded-price version

Includes essentially bounded on the sampled sets. Price
measurability packaged separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

open PF PF.Wide Arith _root_.MeasureTheory
open scoped PrimeCentral

section

variable {α : Type} [MeasurableSpace α]

/-- Quality of a price function: measurable, bounded above. -/
def Visible (f : α → EReal) :=
  Measurable f ∧ ∃ b : ℝ, ∀ i, f i ≤ b

/-- Finite prices: it suffices to bound below a.e.,
thanks to boundedness above. -/
def Affordable (ν : Measure α) (f : α → EReal) :=
  ∃ b : ℝ, ∀ᵐ i ∂ν, b ≤ f i


private theorem estimate {ν : Measure α}
    {f : α → EReal} (hv : Visible f) (ha : Affordable ν f) :
    ∃ g : α → ℝ, HasBound g ∧ Measurable g ∧ (∀ i, f i ≤ g i) ∧
      (∀ᵐ i ∂ν, f i = g i) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨hm,b,hb⟩ := hv
  refine ⟨_,Mean.hasBound_trunc hb a,by fun_prop,fun i =>
    (le_max_left ..).trans_eq (Mean.coe_trunc hb a i).symm, ?_⟩
  filter_upwards [ha] with i hi
  rw [Mean.coe_trunc hb,max_eq_left hi]

variable {ν : Measure α} {μ : Mean α} {f : α → EReal}

theorem Visible.integrable [IsFiniteMeasure ν] (hv : Visible f) (ha : Affordable ν f) :
    (∀ᵐ i ∂ν, ((f i).toReal : EReal) = f i) ∧ Integrable (fun i => (f i).toReal) ν := by
  obtain ⟨g,b,m,_,k⟩ := estimate hv ha
  constructor
  · filter_upwards [k] with i hi; rw [hi,EReal.toReal_coe]
  · obtain ⟨c,_,hc⟩ := b.exists_pos_norm_le
    have h : Integrable g ν := (integrable_const c).mono' m.aestronglyMeasurable (.of_forall hc)
    exact h.congr (k.mono fun i hi => by dsimp; rw [hi,EReal.toReal_coe])

private lemma majorant (h : μ.Extends ν) (hv : Visible f) (ha : Affordable ν f) :
    ∃ g : α → ℝ, HasBound g ∧ (∀ i, f i ≤ g i) ∧ μ g = ∫ i, (f i).toReal ∂ν := by
  obtain ⟨g,b,m,k,e⟩ := estimate hv ha
  refine ⟨g,b,k,(h g b m.aemeasurable).trans (integral_congr_ae ?_)⟩
  filter_upwards [e] with i hi; rw [hi,EReal.toReal_coe]

private lemma conditional (h : μ.Extends ν) (hv : Visible f) {s : Set α}
    (hs : MeasurableSet s) (m : 0 < ν.real s) (ha : Affordable (ν.restrict s) f) :
    ∃ A, 0 < μ.mass A ∧ ∃ g : α → ℝ, HasBound g ∧ (∀ i ∈ A, (g i : EReal) ≤ f i) ∧
      μ (A.indicator g) / μ.mass A = (∫ i in s, (f i).toReal ∂ν) / ν.real s := by
  obtain ⟨g,b,j,_,e⟩ := estimate hv ha
  let A := s ∩ {i | f i = g i}
  have hm : MeasurableSet A := hs.inter (measurableSet_eq_fun hv.1 (by fun_prop))
  have k : A =ᵐ[ν] s := by
    filter_upwards [(ae_restrict_iff' hs).mp e] with i hi
    exact propext ⟨fun g => g.1, fun g => ⟨g,hi g⟩⟩
  have mk : μ.mass A = ν.real s := by
    calc
      _ = ∫ i, A.indicator (fun _ => (1 : ℝ)) i ∂ν :=
        h _ ((HasBound.const _).indicator _) (measurable_const.indicator hm).aemeasurable
      _ = _ := by simp [integral_indicator hm, Measure.restrict_congr_set k]
  refine ⟨A,mk.symm ▸ m,g,b,fun i hi => hi.2.ge,?_⟩
  rw [mk,h _ (b.indicator _) (j.indicator hm).aemeasurable,
    integral_indicator hm, Measure.restrict_congr_set k]
  congr 1
  apply integral_congr_ae
  filter_upwards [e] with i hi; rw [hi,EReal.toReal_coe]

end

variable [VerticalSystem]
  {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {I : Type} {r : I → Request}
  {S : Station X} {a : Apt N} {E : Finset Nat.Primes}

namespace Input

variable (d : Input S a r)

def P₀ (p) (z) (i) := (d.supporting z p i).price
def P (p) (i) := (d.measured p i).price

end Input

structure Visibility (S : Station X) (a : Apt N)
    (E : Finset Nat.Primes) (r : I → Request) : Prop where
  left (d : Input S a r) : d.Valid E → ∀ p z, 0 < z → Visible (d.P₀ p z)
  right (d : Input S a r) : d.Valid E → ∀ p, Visible (d.P p)

/-- One instance of the comparison inequality in measurements:N:pf. -/
structure Demand (S : Station X) (a : Apt N) (E : Finset Nat.Primes) (r : I → Request) where
  d : Input S a r
  valid : d.Valid E
  p : Nat.Primes
  mem : p ∈ E
  z : ℝ
  pos : 0 < z
  event : Set (X.world p)
  measurable : MeasurableSet event
  mass : 0 < (X.world p).law.real event
  finite₀ : Affordable ((X.world p).law.restrict event) (d.P₀ p z)
  finite (j) : j ∈ E → Affordable (X.world j).law (d.P j)
  fee : ℝ
  stat : d.Admits E fee

def Demand.Bound (q : Demand S a E r) (Y : ∀ i, (r i).idx → Ridge.Report) :=
    (E.card / q.z) *
      ((∫ i in q.event, (q.d.P₀ q.p q.z i).toReal ∂(X.world q.p).law) /
        (X.world q.p).law.real q.event) ≤
      (∑ j ∈ E, ∫ i, (q.d.P j i).toReal ∂(X.world j).law) + q.fee +
        ∑ᶠ i, (r i).charge E.card (Y i)

lemma map_demand' (v : Visibility S a E r) (q : Demand S a E r) :
    ∃ w : Reward S a E r, w.d = q.d ∧ ∀ Y, w.Bound Y ↔ q.Bound Y := by
  classical
  obtain ⟨A,m,g,b,l,t⟩ := conditional (X.extendsLaw _)
    (v.left _ q.valid _ _ q.pos) q.measurable q.mass q.finite₀
  choose! F H u k using fun j hj => majorant (X.extendsLaw _)
    (v.right _ q.valid j) (q.finite j hj)
  refine ⟨⟨q.d,q.valid,⟨_,q.mem,A,m,q.z,q.pos,g,b,F,H⟩,⟨l,u⟩,q.fee,q.stat⟩,rfl,?_⟩
  intro h
  simp only [Reward.Bound,Demand.Bound,Sample.av₀,Sample.total,t,
    Finset.sum_congr (s₂ := E) rfl k]

lemma map_demand (v : Visibility S a E r) (q : Demand S a E r) :
    ∃ w : Reward S a E r, ∀ Y, w.Bound Y ↔ q.Bound Y := by
  obtain ⟨w,_,k⟩ := map_demand' v q
  exact ⟨w,k⟩

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
