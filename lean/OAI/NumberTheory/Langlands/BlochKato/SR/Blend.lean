module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tracks
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/-!
# Composing exact recovery with sketches
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter UltraRealization
open scoped Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {X : Type} [MetricSpace X]
  {Y : I → Type} [∀ i, MetricSpace (Y i)]
  {Z : I → J → Type} [∀ i j, MetricSpace (Z i j)]
  {s : ∀ i, Y i → ∀ j, Z i j}
  {r : X → ∀ i, Y i}
  (T : @Tracks I X Y _ _ U r) (S : ∀ i, Tracks V (s i))

lemma tendsto_prod {A : Type*} [TopologicalSpace A]
    {a : I × J → A} {b : I → A} {c : A} (h : Tendsto b U.f (𝓝 c))
    (g : ∀ i, Tendsto (fun j => a (i,j)) V.f (𝓝 (b i))) :
    Tendsto a (U.prod V).f (𝓝 c) := by
  intro N hN
  exact (U.eventually_prod).mpr
    ((h.eventually (eventually_eventually_nhds.mpr hN)).mono fun i hi => (g i).eventually hi)

namespace Tracks

@[simp] lemma scale (i) : T.ur.scale i = 1 := rfl

@[simp] lemma rep : T.ur.rep = r := rfl

lemma realizes (u x) :
    T.ur.Realizes u x ↔ Tendsto (fun i => dist (u i) (r x i)) U.f (𝓝 0) := by
  simp [Realizes]

lemma distances {x y u v} (h : T.ur.Realizes u x) (g : T.ur.Realizes v y) :
    Tendsto (fun i => dist (u i) (v i)) U.f (𝓝 (dist x y)) := by
  simpa using h.tendsto_dist g

include T S in
lemma prod : Tracks (Y := fun p => Z p.1 p.2) (U.prod V)
    (fun x p => s p.1 (r x p.1) p.2) :=
  fun x y => tendsto_prod (T x y) (fun i => S i _ _)

lemma combined {x u v} (h : T.ur.Realizes u x)
    (g : ∀ i, (S i).ur.Realizes (fun j => v (i,j)) (u i)) :
    (T.prod S).ur.Realizes v x :=
  ((T.prod S).realizes ..).mpr (tendsto_prod ((T.realizes ..).mp h)
    (fun i => (S i).distances (g i) ((S i).ur.realizes_rep (r x i))))


section
variable [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

lemma prox_criterion {f : Concave X} {g : ∀ i, Concave (Y i)} {c}
    (upper : ∀ x {t}, 0 < t → ∀ b, f.M t x < b →
      ∀ᶠ i in U.f, (g i).M t (r x i) - c i ≤ b)
    (h : ∀ x {t}, 0 < t → ∃ u, T.ur.Lifts f g c u (f.prox t x)) :
    T.ur.Recovers f g c := by
  have both (x) (t) (ht : 0 < t) :
      Tendsto (fun i => (g i).M t (r x i) - c i) U.f (𝓝 (f.M t x)) ∧
        T.ur.Realizes (fun i => (g i).prox t (r x i)) (f.prox t x) := by
    obtain ⟨u,hu⟩ := h x ht
    have b := hu.tendsto.sub (((T.distances
      (T.ur.realizes_rep x) hu.realizes).pow 2).div_const (2*t))
    simp only [value, rep, scale, one_pow, one_mul, ← f.M_eq ht x] at b
    have hm : Tendsto _ _ _ := tendsto_order.mpr (show
        (∀ a < f.M t x, ∀ᶠ i in U.f, a < (g i).M t (r x i) - c i) ∧ _ from by
      constructor
      · intro a ha
        filter_upwards [b.eventually (lt_mem_nhds ha), hu.mem] with i hi hi'
        exact hi.trans_le (by linear_combination (g i).le_M ht (r x i) hi')
      · intro a ha
        obtain ⟨a',l,r⟩ := exists_between ha
        exact (upper x ht _ l).mono fun _ hi => hi.trans_lt r)
    refine ⟨hm, hu.realizes.iff.mpr ?_⟩
    simp only [scale, one_mul]
    have t0 := ((hm.sub b).const_mul (2*t)).sqrt
    rw [sub_self, mul_zero, Real.sqrt_zero] at t0
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t0
    filter_upwards [hu.mem] with i hi
    apply Real.le_sqrt_of_sq_le
    rw [← div_le_iff₀' (show 0 < 2*t from by positivity)]
    linear_combination (g i).gap ht (r x i) hi
  constructor
  · simpa using fun x t ht => (both x t ht).1
  exact fun _ _ ht => (both _ _ ht).2

variable [∀ i j, CAT0 (Z i j)] [∀ i j, CompleteSpace (Z i j)]

lemma compose
    {f : Concave X} {g : ∀ i, Concave (Y i)} {k : ∀ i j, Concave (Z i j)} {c : I → J → ℝ} {e : I → ℝ}
    (h : T.ur.Recovers f g 0)
    (hs : ∀ i, Sketch V (s i) (g i) (k i) (c i) (e i))
    (he : Tendsto e U.f (𝓝 0)) :
    (T.prod S).ur.Recovers f (fun p => k p.1 p.2) (fun p => c p.1 p.2) := by
  apply prox_criterion
  · intro x t ht b hb
    have lim := (h.M x ht).add (he.const_mul t)
    simp only [scale, rep, Pi.zero_apply, one_pow, one_mul, sub_zero, mul_zero, add_zero] at lim
    exact U.eventually_prod.mpr ((lim.eventually (gt_mem_nhds hb)).mono
      fun i hi => (hs i).upper (r x i) ht b hi)
  intro x t ht
  have hx := h.lifts_prox (T.ur.realizes_rep x) ht
  choose u hu hv using fun i => (hs i).approx ((g i).prox_mem ht (r x i))
  refine ⟨fun p => u p.1 p.2, T.combined S hx.realizes (fun i =>
    ((S i).realizes ..).mpr (hu i)), hx.fin,
    U.eventually_prod.mpr (.of_forall fun i => (hv i).dom), ?_⟩
  refine tendsto_prod hx.tendsto (fun i => ?_)
  simpa only [value, scale, rep, one_pow, one_mul, Pi.zero_apply, sub_zero] using (hv i).tendsto

/-- Compose sketches from anchors with an exact recovery in the outer limit.
If tax vanishes, we get exact recovery. -/
lemma composePair
    {f : DegreePair X} {g : ∀ i, DegreePair (Y i)} {k : ∀ i j, DegreePair (Z i j)}
    {ch cv : I → J → ℝ} {e : I → ℝ → ℝ → ℝ}
    (h : T.ur.RecoversPair f g 0 0)
    (hs : ∀ i, SketchPair V (s i) (g i) (k i) (ch i) (cv i) (e i))
    (he : ∀ a b, Tendsto (fun i => e i a b) U.f (𝓝 0)) :
    (T.prod S).ur.RecoversPair f (fun p => k p.1 p.2)
      (fun p => ch p.1 p.2) (fun p => cv p.1 p.2) where
  h := T.compose S h.h (fun i => (hs i).h) (he _ _)
  v := T.compose S h.v (fun i => (hs i).v) (he _ _)
  mix ha hb :=
    T.compose S (by simpa using! h.mix ha hb)
      (fun i => (hs i).mix ha hb) (he _ _)
end


lemma const (U : UFrame I) (X : Type) [MetricSpace X] :
    Tracks (Y := fun _ => X) U (fun x _ => x) :=
  fun _ _ => tendsto_const_nhds

lemma const_recovers (U : UFrame I) (f : Concave X) :
    (const U X).ur.Recovers f (fun _ => f) 0 where
  M _ _ _ := by simp
  prox x t _ := (const U X).ur.realizes_rep (f.prox t x)

lemma const_pair (U : UFrame I) (f : DegreePair X) :
    (const U X).ur.RecoversPair f (fun _ => f) 0 0 where
  h := const_recovers ..
  v := const_recovers ..
  mix _ _ := by simp; exact const_recovers ..

end Tracks
end OAI.NumberTheory.Langlands.BlochKato.SR
