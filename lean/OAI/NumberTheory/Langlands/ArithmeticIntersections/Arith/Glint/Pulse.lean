module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint
public import OAI.NumberTheory.Langlands.ED.FrameWalk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation

/-!
# Pulses

Sequence (or family along a filter) of glints with converging degrees and
eventual integrality, efficient in the limit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint

open ED Division FundamentalCurve Forms Topology Filter

variable {k : Type} [Field k] [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {R : Arith} {s : k →+* R.k} {I : Type}

structure Pulse (l : Filter I) (x : I → Glint s) (q : ℝ) : Prop where
  good (i) : (x i).Good
  rank (i) : (x i).rank = 1
  integral {U W} (a : Arrow U W) : ∀ᶠ i in l, (x i).Integral a
  cost : Tendsto (fun i => (x i).cost) l (𝓝 q)
  self : Tendsto (fun i => (x i).cross (x i).toBrief) l (𝓝 q)
  base : Tendsto (fun i => ((x i).D 0).dAbs 0) l (𝓝 0)
  deg (U) : Tendsto (fun i => ((x i).D U).deg) l (𝓝 ((U.unary:ℝ)*q))

def Focused (l : Filter I) (x : I → Glint s) (q : ℝ) : Prop :=
  ∀ U, Tendsto (fun i => ((x i).D U).dAbs ((U.unary:ℝ)*q)) l (𝓝 0)

namespace Pulse

variable {l : Filter I} {x : I → Glint s} {q} (h : Pulse l x q)
include h

lemma rank_D (i U) : ((x i).D U).rank = 1 := ((x i).D_rank U).trans (h.rank i)

lemma pass {neg} (t : Mix.Test neg) : ∀ᶠ i in l, (x i).Pass t := by
  have hf : ∀ᶠ i in l, ∀ a j, (x i).Integral (t.f a j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => h.integral _
  have hg : ∀ᶠ i in l, ∀ j a, (x i).Integral (t.g j a) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => h.integral _
  filter_upwards [hf, hg] with i f g using ⟨f,g⟩

lemma slope (U) : Tendsto (fun i => (x i).slope U) l (𝓝 ((U.unary:ℝ)*q)) := by
  simpa only [Glint.slope,h.rank,div_one] using h.deg U

lemma slope_zero : Tendsto (fun i => (x i).slope 0) l (𝓝 0) := by
  simpa using h.slope 0

lemma slack : Tendsto (fun i => (x i).slack) l (𝓝 0) := by
  have e : (Mix.four.unary:ℝ) = 4 := by
    rw [Mix.four_diag, Width.unary]
    norm_num [Width.diag]
    change ((4:ℚ):ℝ)=4
    norm_num
  simpa only [e,sub_zero,sub_self] using!
    (((h.slope Mix.four).sub h.slope_zero).sub (h.cost.const_mul 4))

variable [ForkLaw s] {y : I → Glint s} {r} (hy : Pulse l y r)
include hy

lemma fork {neg} (t : Mix.Test neg) : ∀ᶠ i in l, ForkData t (x i) (y i) := by
  filter_upwards [h.pass t, hy.pass t] with i a b
  exact ForkLaw.fork (h.good i) (hy.good i) a b

lemma fork_rank {neg} (t : Mix.Test neg) : ∀ᶠ i in l, t.rank (x i).D (y i).D = 1 := by
  filter_upwards [h.fork hy t] with i a
  rw [a.rank,h.rank,hy.rank,mul_one]

lemma fork_degree {neg} (t : Mix.Test neg) {b : ℝ}
    (hb : Tendsto (fun i => (x i).cross (y i).toBrief) l (𝓝 b)) :
    Tendsto (fun i => t.degree (x i).D (y i).D) l
      (𝓝 (↑(-(2*(q+r+(if neg then -2 else 2)*b)) : ℝ))) := by
  let limit := -(2*(q+r+(if neg then -2 else 2)*b))
  let center (i) := (x i).slope 0 + (y i).slope 0 - (x i).both (y i).toBrief neg
  have hc : Tendsto center l (𝓝 limit) := by
    simpa only [add_zero,zero_sub] using!
      ((h.slope_zero.add hy.slope_zero).sub
        (((h.cost.add hy.cost).add (hb.const_mul (if neg then -2 else 2))).const_mul 2))
  have hl : Tendsto (fun i => center i - (x i).slack - (y i).slack) l (𝓝 limit) := by
    simpa only [sub_zero] using (hc.sub h.slack).sub hy.slack
  have hu : Tendsto (fun i => center i + (x i).slack) l (𝓝 limit) := by
    simpa only [add_zero] using hc.add h.slack
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (EReal.tendsto_coe.mpr hl) (EReal.tendsto_coe.mpr hu) ?_ ?_
  · filter_upwards [h.fork hy t] with i a
    obtain ⟨_, -, hd, hle, -⟩ := a.estimate
    rw [hd,h.rank,hy.rank,mul_one,one_mul,EReal.coe_le_coe_iff]
    exact hle
  · filter_upwards [h.fork hy t] with i a
    obtain ⟨_, -, hd, -, hle⟩ := a.estimate
    rw [hd,h.rank,hy.rank,mul_one,one_mul,EReal.coe_le_coe_iff]
    exact hle
