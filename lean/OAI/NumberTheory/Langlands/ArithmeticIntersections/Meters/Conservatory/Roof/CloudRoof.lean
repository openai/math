module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CloudBill
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI

/-!
# Recovering raw metrics measurably and aggregating
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}

namespace Conservatory

variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

namespace Roof
variable [HaveSys] [Finite D] (r : c.Roof p L)

abbrev site (i) := (r.k i).S

def send (x : c.Cloud p L A) (i : c.Sky p) : r.site i A :=
  (r.k i).map (x.chart i)

variable (x y : c.Cloud p L A)

theorem limit (i : c.Sky p) :
    Tendsto (fun J => J ^ 2 * (x.Q y J i + y.Q x J i - 2)) atTop
      (𝓝 (dist (r.send x i) (r.send y i) ^ 2)) := by
  have h := ((r.k i).expansion (x.chart i) (y.chart i)).add
    ((r.k i).expansion (y.chart i) (x.chart i))
  rw [dist_comm ((r.k i).map (y.chart i)), add_halves] at h
  refine h.congr (fun J => ?_)
  unfold Cloud.Q
  ring

theorem measurable :
    Measurable (fun i => dist (r.send x i) (r.send y i) ^ 2) := by
  let f (n : ℕ) := (n+1 : ℝ)
  have ft : Tendsto f atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine measurable_of_tendsto_metrizable
    (f := fun n i => f n ^ 2 * (x.Q y (f n) i + y.Q x (f n) i - 2)) ?_
    (tendsto_pi_nhds.mpr fun i => (r.limit x y i).comp ft)
  intro n
  have hp : 0 < f n := by unfold f; positivity
  exact measurable_const.mul
    (((r.obs_Q x y hp).measurable.add (r.obs_Q y x hp).measurable).sub_const 2)


theorem integrable :
    Integrable (fun i => dist (r.send x i) (r.send y i) ^ 2) (c.law p) := by
  let P := fun i => 100 * (1 + x.Q y 1 i + y.Q x 1 i)
  have hP : Integrable P (c.law p) :=
    (((integrable_const 1).add ((r.obs_Q x y one_pos).integrable _)).add
      ((r.obs_Q y x one_pos).integrable _)).const_mul _
  refine (hP.mul_const 2).mono' (r.measurable x y).aestronglyMeasurable (.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact le_of_tendsto ((r.k i).expansion (x.chart i) (y.chart i))
    ((eventually_ge_atTop 2).mono fun _ h => (r.k i).upper _ _ h)


theorem inputs :
    LMS.AggregateInputs (c.law p) r.site (fun _ f => ∃ x, r.send x = f) where
  zero A := ⟨Cloud.zero c p L A,funext fun i => (r.k i).map_origin _⟩
  shift := by
    rintro _ _ ⟨x,rfl⟩ t
    exact ⟨x.shift t,funext fun i => (r.k i).map_shift (x.chart i) _⟩
  act := by
    rintro _ _ g _ ⟨x,rfl⟩
    exact ⟨x.act g,funext fun i => (r.k i).map_act g (x.chart i)⟩
  sum := by
    rintro _ _ g _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x.sum g y,funext fun i => (r.k i).map_sum g (x.chart i) (y.chart i)⟩
  mul := by
    rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x.mul y,funext fun i => (r.k i).map_mul (x.chart i) (y.chart i)⟩
  integrable_dist_sq := by
    rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact r.integrable x y


structure Pool where
  T : LMS L.cat
  join : T.Disintegration (c.law p) r.site
  plays {A : Row L.cat} (x : c.Cloud p L A) : join.Represents (r.send x)

theorem pool [LMS.HaveAggregation.{0,0}] : Nonempty r.Pool := by
  obtain ⟨T,d,h⟩ := LMS.exists_aggregate r.inputs
  exact ⟨⟨T,d,fun x => h ⟨x,rfl⟩⟩⟩

end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
