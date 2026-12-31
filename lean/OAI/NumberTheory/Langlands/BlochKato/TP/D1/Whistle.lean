module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Glare

/-!
# Geometry of a detector crossing a generator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio Filter
open Real (exp)
open scoped _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K]

def gap (f : Flint K) (l h : ℝ) := (f.l + f.h)/2 - (l+h)/2

def depth (f : Flint K) (l h H : ℝ) := 20 * gap f l h * max f.b H

structure Whistle (S : Finset (Place ℚ)) (k c : ℝ) (f : Flint K) (g : Gauge K)
    (l h H : ℝ) : Prop extends Glare g l h H k c where
  short : f.short
  affordable : f.b < c
  far : 2 ≤ gap f l h
  hush (v : Place ℚ) : v ∈ S →
    (h-l + 3*(v.period+1))/(1/2)^2 * (exp h * H) ≤ g.δ/2
  still : exp h * depth f l h H / (1/2)^2 ≤ g.δ/2

variable {S : Finset (Place ℚ)} {k c : ℝ} {f : Flint K} {g : Gauge K}
  {l h H : ℝ}

namespace Whistle
variable (w : Whistle S k c f g l h H)
include w

lemma depth_pos : 0 < depth f l h H :=
  mul_pos (mul_pos (by norm_num) (by linarith [w.far])) (lt_max_of_lt_left f.pos)

lemma f_span : f.h - f.l ≤ 1/2 :=
  w.short.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

lemma g_span : h - l ≤ 1/2 :=
  w.span.trans (by unfold fan; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

lemma apart : f.e.Apart 1 g.F := by
  intro z v e n
  have far := w.far
  unfold gap at far
  exact le_trans (by linarith [(f.sash.span _ e).1,(w.sash.span _ n).2,w.f_span,w.g_span])
    (le_abs_self _)

end Whistle

lemma whistle (S : Finset (Place ℚ)) (k : ℝ) (n : f.short) (a : f.b < c)
    {r : ℝ} (rc : r ≤ fan) :
    Vanish r (fun g => ∃ l h H, Whistle S k c f g l h H) := by
  intro δ d H _
  have e : Tendsto (fun t => exp (t+r)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  have hush : ∀ᶠ t in atBot, ∀ v ∈ S,
      (2*r + 3*(v.period+1))/(1/2)^2 * (exp (t+r)*H) ≤ δ/2 := by
    rw [eventually_all_finset]
    intro v _
    exact ((e.mul_const H).const_mul _).eventually (ge_mem_nhds (by simpa using d))

  have nlim : Tendsto (fun t => (-(t+r)) * exp (t+r)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ r tendsto_id))
  let C := (f.l + f.h)/2 + r
  have zlim : Tendsto (fun t => exp (t+r) * depth f (t-r) (t+r) H / (1/2)^2) atBot (𝓝 0) := by
    have p := ((((e.const_mul C).add nlim).const_mul 20).mul_const (max f.b H)).div_const ((1/2)^2)
    simp only [mul_zero,add_zero,zero_mul,zero_div] at p
    exact p.congr fun _ => by unfold depth gap C; ring
  filter_upwards [glare (K:=K) rc k (f.pos.trans a).le d H,hush,
    zlim.eventually (ge_mem_nhds (half_pos d)),eventually_le_atBot ((f.l+f.h)/2-2)]
    with t glare low tiny far F m
  refine ⟨_,_,_,glare F m,n,a,?_,fun v s => ?_,tiny⟩
  · unfold gap; linarith
  · rw [show t+r-(t-r)=2*r by ring]
    exact low v s

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
