module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loop
public import OAI.NumberTheory.Langlands.BlochKato.SR.Warp
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Speed bounds at words; venue criterion for arena rhythms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

/-- Ingredient speed bounds.
The gauges clause is used also for constructing origins. -/
structure Venue.Beat (A : Venue T) : Prop where
  horiz {a : T.R} (o) {t : Brush T (T.reg · a)} {σ} : t.Limited σ →
    ∀ i, BoundSpeed (A.axis o i (t i)) σ
  rel {Y} (o b) {f} {t : Brush T Y} {σ} :
    0 ≤ f → Surface.Short f → t.Limited σ →
    ∀ i, BoundSpeed (T.relative o i b f (t i)) (bill b f * σ)
  gauges {a : T.R} o r i :
    BoundSpeed (fun y : T.W i a => A.stakeJ o i y r) 1


namespace BoundSpeed
variable {X : Type} [MetricSpace X] {f g : X → ℝ} {C D}

lemma add (h : BoundSpeed f C) (k : BoundSpeed g D) :
    BoundSpeed (fun x => f x + g x) (C+D) := by
  intro x y
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (h ..) (k ..))

lemma mul (h : BoundSpeed f C) (r : ℝ) :
    BoundSpeed (fun x => r * f x) (|r| * C) := by
  intro x y
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ..) (abs_nonneg _)

lemma sum {J : Type} {s : Finset J} {f : J → X → ℝ} {C : J → ℝ}
    (h : ∀ j, BoundSpeed (f j) (C j)) :
    BoundSpeed (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, C j) := by
  intro x y
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j x y)

lemma const (r : ℝ) : BoundSpeed (fun _ : X => r) 0 :=
  fun _ _ => by simp

end BoundSpeed


def Stakes.force (s : Stakes) :=
  ∑ j ∈ Finset.range (s.K+1), stakeW s.C j

namespace Venue.Beat
variable {A : Venue T} (h : A.Beat)
include h

lemma bass o i : BoundSpeed (A.bass (a := a) o i) A.s.force :=
  BoundSpeed.sum fun j => by
    simpa only [abs_of_pos (stakeW.pos A.s.cpos j),mul_one] using
      (h.gauges (a := a) o (5*j) i).mul (stakeW A.s.C j)

lemma priv (o b) {f} {t : Brush T (T.plus · a)} {σ}
    (p : 0 ≤ f) (s : Surface.Short f) (g : t.Limited σ) (M) (i) :
    BoundSpeed (fun y => T.relative o i b f (t i) (T.meter i y M)) (bill b f * σ) := by
  intro x y
  have e : dist (T.meter i x M) (T.meter i y M) = dist x y := dist_tens_tens_right ..
  rw [← e]
  exact
    h.rel o b p s g i (T.meter i x M) (T.meter i y M)

lemma melody (o) {q : Edit T a} (v : q.Valid) b i :
    Continuous (A.melody o q b i) := by
  obtain ⟨_,a⟩ := v.axis
  obtain ⟨_,r⟩ := v.rel
  unfold Venue.melody
  refine Continuous.add (Continuous.add ?_
    (h.rel o b (v.nonneg none) (v.short none) r i).continuous)
    (continuous_finsetSum _ fun j _ => (h.priv o b (v.nonneg (some j)) (v.short (some j))
      (v.priv j) _ i).continuous)
  cases b
  · exact continuous_const.mul (h.horiz o a i).continuous
  exact continuous_const

end Venue.Beat


lemma Render.tune_cont (r : Render a) (h : r.A.Beat) (v : r.q.Valid) b i :
    Continuous (r.tune b i) :=
  continuous_const.add ((h.bass _ i).continuous.add (h.melody _ v b i))

end OAI.NumberTheory.Langlands.BlochKato.SR
