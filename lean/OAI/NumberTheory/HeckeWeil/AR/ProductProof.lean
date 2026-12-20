module

public import OAI.NumberTheory.HeckeWeil.AR.Slab
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import OAI.NumberTheory.HeckeWeil.AR.Displ

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Slab

attribute [local instance] displAPI strikeAPI

variable {X Y Z : Type*} [BT X] [BT Y] [BT Z]

/-- Monotone shift isometric embedding, automatically compatible with clipping. -/
structure Beam (f : X → Z) : Prop where
  mono : Monotone f
  ray x s : f (shift x s) = shift (f x) s
  iso x y : dist (f x) (f y) ^ 2 = dist x y ^ 2

namespace Beam
variable {f : X → Z} (k : Beam f)
include k

lemma rate_eq : rate Z = rate X := by
  have h := k.iso (shift 0 1) 0
  rwa [k.ray, dist_sq_shift, dist_sq_shift, dist_self, dist_self, sub_self, sub_self,
    one_pow, mul_one, mul_one, add_right_inj, mul_one] at h

lemma lengths (x y : X) : len (f y) - len (f x) = len y - len x := by
  have h := k.iso (shift y 1) x
  rw [k.ray, dist_sq_shift, k.iso, k.rate_eq, dist_sq_shift] at h
  linarith

lemma sort (x y : X) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have a := le_inf (k.mono (inf_le_left (a := x) (b := y))) (k.mono inf_le_right)
  have b : f x ⊓ f y ≤ f x ⊔ f y := inf_le_left.trans le_sup_left
  have c : f x ⊔ f y ≤ f (x ⊔ y) := sup_le (k.mono le_sup_left) (k.mono le_sup_right)
  have p := dist_sq_chain a (b.trans c)
  have q := dist_sq_chain b c
  rw [dist_inf_sup, k.iso] at q
  rw [k.iso, dist_inf_sup] at p
  rw [← dist_eq_zero, eq_comm (a := f (x ⊔ y)), ← dist_eq_zero (x := _ ⊔ _)]
  constructor
  · apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (dist (f x ⊔ f y) (f (x ⊔ y))),
      sq_nonneg (dist (f (x ⊓ y)) (f x ⊓ f y))]
  · apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (dist (f x ⊔ f y) (f (x ⊔ y))),
      sq_nonneg (dist (f (x ⊓ y)) (f x ⊓ f y))]

lemma clip (o x : X) (a b : ℝ) :
    f (clipTo o a b x) = clipTo (f o) a b (f x) := by
  rw [clipTo, (k.sort ..).1, (k.sort ..).2, k.ray, k.ray]
  rfl

end Beam

/-- Score modeling x relative to o. Compatible with shifts and clipping. -/
structure Draw (μ : Measure ℝ) (o x : X) (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  law : μ.map u = displ o x

namespace Draw
variable {μ : Measure ℝ} {o x : X} {u : ℝ → ℝ} (d : Draw μ o x u)
include d

lemma slide (s : ℝ) : Draw μ o (shift x s) (fun t => u t + s) :=
  ⟨d.meas.add_const _,
    by rw [displ_shift_right, ← d.law, Measure.map_map (by fun_prop) d.meas]; rfl⟩

lemma clip (a b : ℝ) : Draw μ o (clipTo o a b x) (fun t => within a b (u t)) := by
  refine ⟨(d.meas.sup measurable_const).inf measurable_const, ?_⟩
  rw [clipTo, displ_inf, displ_sup, ← d.law, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) d.meas]
  congr 1
  ext t
  simp [within, max_comm, min_comm]

lemma integrable : Integrable u μ :=
  ((integrable_map_measure measurable_id'.aestronglyMeasurable d.meas.aemeasurable).mp
    (by rw [d.law]; exact displ_int ..))

lemma intSq : Integrable (fun t => u t ^ 2) μ :=
  (integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable d.meas.aemeasurable).mp
    (by rw [d.law]; exact displ_sq ..)

lemma mean : (∫ t, u t ∂μ) = len x - len o := by
  rw [← displ_mean, ← d.law, integral_map d.meas.aemeasurable (by fun_prop)]

lemma sq : (∫ t, u t ^ 2 ∂μ) = dist o x ^ 2 := by
  rw [← area_bt, ← displ_area, ← d.law, integral_map d.meas.aemeasurable (by fun_prop)]

end Draw

/-- Two embedded factors with a common point, orthogonal modulo length:
the cross-distance identity here is at rate one. -/
structure Axes (o : X) (r : Y) (f : X → Z) (g : Y → Z) : Prop where
  left : Beam f
  right : Beam g
  corner : f o = g r
  mixed x y : dist (f x) (g y) ^ 2 = dist o x ^ 2 + dist r y ^ 2 -
    2 * ((len x - len o) * (len y - len r))

namespace Axes

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {o x : X} {r y : Y} {f : X → Z} {g : Y → Z} (k : Axes o r f g)
  {u v : ℝ → ℝ} (d : Draw μ o x u) (e : Draw ν r y v)

include k d e

lemma energy :
    Integrable (fun z => (u z.1 - v z.2) ^ 2) (μ.prod ν) ∧
    (∫ z, (u z.1 - v z.2) ^ 2 ∂μ.prod ν) = dist (f x) (g y) ^ 2 := by
  have p := d.intSq.comp_fst ν
  have q := e.intSq.comp_snd μ
  have m := (d.integrable.mul_prod e.integrable).const_mul 2
  rw [show (fun z : ℝ × ℝ => (u z.1 - v z.2) ^ 2) =
      fun z => u z.1 ^ 2 + v z.2 ^ 2 - 2 * (u z.1 * v z.2) from funext fun z => by ring]
  refine ⟨(p.add q).sub m, ?_⟩
  erw [integral_sub (p.add q) m, integral_add p q,
    integral_fun_fst (fun t => u t ^ 2), integral_fun_snd (fun t => v t ^ 2),
    integral_const_mul, integral_prod_mul, d.sq, e.sq, d.mean, e.mean, k.mixed]
  simp

lemma mean : (∫ z, u z.1 - v z.2 ∂μ.prod ν) = len (f x) - len (g y) := by
  rw [integral_sub (d.integrable.comp_fst ν) (e.integrable.comp_snd μ),
    integral_fun_fst, integral_fun_snd, d.mean, e.mean, ← k.left.lengths, ← k.right.lengths,
    k.corner]
  simp

/-- Slab comparison + mean equality ⇒ bound for the positive part. -/
lemma positive :
    (∫ z, max (u z.1 - v z.2) 0 ∂μ.prod ν) ≤ gap (f x) (g y) := by
  have c := comparison (d.integrable.comp_fst ν) (e.integrable.comp_snd μ)
    (z := f o) (p := f x) (q := g y) (by
      intro a b _
      rw [← k.left.clip, k.corner, ← k.right.clip]
      obtain ⟨i, m⟩ := k.energy (d.clip a b) (e.clip a b)
      exact ⟨i, m.le⟩)
  have w : Integrable (fun z => u z.1 - v z.2) (μ.prod ν) :=
    (d.integrable.comp_fst _).sub (e.integrable.comp_snd _)
  rw [show (fun z : ℝ × ℝ => max (u z.1 - v z.2) 0) =
    fun z => (|u z.1 - v z.2| + (u z.1 - v z.2)) / 2 from
      funext fun z => by rw [abs_eq_max_neg]; grind,
    integral_div, integral_add w.abs w, k.mean d e]
  rw [d1_eq] at c
  linarith [gap_sub_rev (f x) (g y)]

lemma law (rz : rate Z = 1) :
    (μ.prod ν).map (fun z => u z.1 - v z.2) = displ (g y) (f x) := by
  have m := (d.meas.comp measurable_fst).sub (e.meas.comp measurable_snd)
  change Measurable (fun z : ℝ × ℝ => u z.1 - v z.2) at m
  obtain ⟨ip, hp⟩ := k.energy d e
  refine (strike_dominance
    ((integrable_map_measure (by fun_prop) m.aemeasurable).mpr ip)
    (displ_sq ..) ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, rz, map_measureReal_apply m .univ]
    simp
  · rw [displ_mean, integral_map m.aemeasurable (by fun_prop), k.mean d e]
  · intro s
    rw [displ_call, call, strike, integral_map m.aemeasurable (by fun_prop),
      ← k.right.ray]
    simp only [sub_sub]
    exact k.positive d (e.slide s)
  · rw [integral_map m.aemeasurable (by fun_prop), hp, displ_area, area_bt, dist_comm]
    exact lt_irrefl _

end Axes

lemma prob (r : rate X = 1) (a b : X) : IsProbabilityMeasure (displ a b) :=
  ⟨by rw [← ofReal_measureReal, displ_mass, r, ENNReal.ofReal_one]⟩

end Slab
open Slab

attribute [local instance] displAPI

lemma productDisplAPI : ProductDisplAPI where
  displ_prod rX rY f mono sx sy mixed x x' y y' := by
    have k : Axes x y' (fun u => f u y') (fun v => f x v) := by
      refine ⟨⟨fun _ _ h => mono h le_rfl, fun u => sx u _, fun u v => ?_⟩,
        ⟨fun _ _ h => mono le_rfl h, sy x, fun u v => ?_⟩, rfl, fun u v => ?_⟩
      · simp [mixed]
      · simp [mixed]
      · rw [mixed, dist_comm u x]
        ring
    have := prob rX x x'
    have := prob rY y y'
    have d : Draw (displ x x') x x' id := ⟨measurable_id, Measure.map_id⟩
    have e : Draw (displ y y') y' y (fun t => -t) := ⟨measurable_neg, displ_rev ..⟩
    simpa using (k.law d e (k.left.rate_eq.trans rX)).symm

end OAI.NumberTheory.HeckeWeil.AR
