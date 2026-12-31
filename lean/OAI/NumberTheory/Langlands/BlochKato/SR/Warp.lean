module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Blend
public import OAI.NumberTheory.Langlands.Concave.Perturb
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Lipschitz changes and recovery

A change of objective whose strengths are bounded in the Lipschitz seminorm,
and which has a limit as an increment, centered at the origin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter UltraRealization
open scoped Topology

variable {I : Type} {U : UFrame I} {X : Type} [MetricSpace X]
    {Y : I → Type} [∀ i, MetricSpace (Y i)]
    {r : X → ∀ i, Y i} (T : Tracks U r) (o : X)

def BoundSpeed {X : Type} [MetricSpace X] (f : X → ℝ) (C : ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ C * dist x y

/-- Changes centered at origin, converging. -/
structure Warp (φ : ∀ i, Y i → ℝ) (ψ : X → ℝ) : Prop where
  speed : ∃ C, ∀ i, BoundSpeed (φ i) C
  tends {x u} : T.ur.Realizes u x →
    Tendsto (fun i => φ i (u i) - φ i (r o i)) U.f (𝓝 (ψ x))

def offset (r : X → ∀ i, Y i) (o : X) (φ : ∀ i, Y i → ℝ) (c : I → ℝ) (i : I) :=
  c i + φ i (r o i)

/-- Exact change. -/
structure Switch (f : Concave X) (g : Concave X) (ψ : X → ℝ) : Prop where
  dom : g.dom = f.dom
  val x : g x = f x + ψ x

lemma BoundSpeed.mono {f : X → ℝ} {C D} (h : BoundSpeed f C) (le : C ≤ D) :
    BoundSpeed f D :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right le dist_nonneg)

lemma BoundSpeed.continuous {f : X → ℝ} {C} (h : BoundSpeed f C) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨|C|, abs_nonneg C⟩) fun x y =>
    (Real.dist_eq ..).trans_le (h.mono (le_abs_self _) x y)).continuous

namespace Warp

lemma const (c : I → ℝ) : Warp T o (fun i _ => c i) (fun _ => 0) where
  speed := ⟨0, fun _ _ _ => by simp⟩
  tends _ := by simp

variable {T o} {φ σ : ∀ i, Y i → ℝ} {ψ η : X → ℝ}

lemma add (h : Warp T o φ ψ) (k : Warp T o σ η) :
    Warp T o (fun i x => φ i x + σ i x) (fun x => ψ x + η x) where
  speed := by
    obtain ⟨C,hC⟩ := h.speed
    obtain ⟨D,hD⟩ := k.speed
    refine ⟨C+D, fun i x y => ?_⟩
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hC i x y) (hD i x y))
  tends hx := by
    simp only [add_sub_add_comm]
    exact (h.tends hx).add (k.tends hx)


lemma mul (h : Warp T o φ ψ) (a : ℝ) :
    Warp T o (fun i x => a * φ i x) (fun x => a * ψ x) where
  speed := by
    obtain ⟨C,hC⟩ := h.speed
    refine ⟨|a| * C, fun i x y => ?_⟩
    rw [← mul_sub, abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i x y) (abs_nonneg _)
  tends hx := by
    simp only [← mul_sub]
    exact (h.tends hx).const_mul a

lemma sum {J : Type} {s : Finset J}
    {φ : J → ∀ i, Y i → ℝ} {ψ : J → X → ℝ}
    (h : ∀ j ∈ s, Warp T o (φ j) (ψ j)) :
    Warp T o (fun i x => ∑ j ∈ s, φ j i x) (fun x => ∑ j ∈ s, ψ j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const T o 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk => h k (by simp [hk])))


variable (w : Warp T o φ ψ)
include w

lemma diff {x y u v} (hu : T.ur.Realizes u x) (hv : T.ur.Realizes v y) :
    Tendsto (fun i => φ i (u i) - φ i (v i)) U.f (𝓝 (ψ x - ψ y)) := by
  simpa using (w.tends hu).sub (w.tends hv)

lemma bound {C} (h : ∀ i, BoundSpeed (φ i) C) : BoundSpeed ψ C :=
  fun x y => le_of_tendsto_of_tendsto' (w.diff (T.ur.realizes_rep x)
    (T.ur.realizes_rep y)).abs ((T x y).const_mul C) (fun i => h i _ _)

lemma continuous : Continuous ψ :=
  let ⟨_,h⟩ := w.speed
  (w.bound h).continuous

lemma cont (i) : Continuous (φ i) :=
  let ⟨_,h⟩ := w.speed
  (h i).continuous

lemma origin : ψ o = 0 :=
  tendsto_nhds_unique (w.tends (T.ur.realizes_rep o)) (by simp)


variable {g j : ∀ i, Concave (Y i)}
    (shift : ∀ᶠ i in U.f, Switch (g i) (j i) (φ i))
    {f : Concave X} {c : I → ℝ}

include shift

lemma transfer {u x} (hx : T.ur.Lifts f g c u x) :
    (∀ᶠ i in U.f, u i ∈ (j i).dom) ∧
    Tendsto (fun i => T.ur.value j (offset r o φ c) i (u i)) U.f (𝓝 (f x + ψ x)) := by
  constructor
  · filter_upwards [shift,hx.mem] with i hi hu
    rwa [hi.dom]
  apply (hx.tendsto.add (w.tends hx.realizes)).congr'
  filter_upwards [shift] with i hi
  simp only [value, Tracks.scale, offset, hi.val]
  ring

lemma lifts {q : Concave X} (hq : Switch f q ψ) {u x} (hx : T.ur.Lifts f g c u x) :
    T.ur.Lifts q j (offset r o φ c) u x :=
  let ⟨m,t⟩ := w.transfer shift hx
  ⟨hx.realizes, by rw [hq.dom]; exact hx.fin, m, by rwa [hq.val]⟩


variable [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]
    (h : T.ur.Recovers f g c)

include h

lemma upper {u x} (hu : T.ur.Realizes u x) {b : I → ℝ} {a}
    (ha : Tendsto b U.f (𝓝 a))
    (le : ∀ᶠ i in U.f, u i ∈ (j i).dom ∧ b i ≤ T.ur.value j (offset r o φ c) i (u i)) :
    x ∈ f.dom ∧ a ≤ f x + ψ x := by
  rw [← sub_le_iff_le_add]
  apply h.upper hu (ha.sub (w.tends hu))
  filter_upwards [shift,le] with i hi hu
  simpa only [hi.dom, value, offset, Tracks.scale, hi.val, one_pow, one_mul,
    add_sub_add_comm, sub_le_iff_le_add] using hu

lemma concave [U.CI] : GeoConcaveOn f.dom (fun x => f x + ψ x) := by
  refine ⟨f.concave.1, ?_⟩
  intro x hx y hy t ht ht'
  obtain ⟨u,hu⟩ := h.exists_lift hx
  obtain ⟨v,hv⟩ := h.exists_lift hy
  obtain ⟨mu,tu⟩ := w.transfer shift hu
  obtain ⟨mv,tv⟩ := w.transfer shift hv
  refine (w.upper shift h (hu.realizes.interp hv.realizes ht ht')
    ((tu.const_mul (1-t)).add (tv.const_mul t)) ?_).2
  filter_upwards [mu,mv] with i hi hj
  refine ⟨(j i).concave.1 hi hj ht ht', ?_⟩
  simp only [value, Tracks.scale, one_pow, one_mul]
  linear_combination (j i).concave.2 hi hj ht ht'

lemma switch [U.CI] : Switch f (f.perturb ψ) ψ where
  dom := rfl
  val := f.perturb_apply w.continuous (w.concave shift h)


omit [CAT0 X] [CompleteSpace X] in
lemma involve (full : T.ur.Full) (x : X) {t} (ht : 0 < t) :
    ∃ y, T.ur.Realizes (fun i => (j i).prox t (r x i)) y := by
  obtain ⟨C,hC⟩ := w.speed
  apply full _ (f.prox t x) (t * |C| + 1)
  filter_upwards [shift,(h.prox x ht).eventually_le_const zero_lt_one] with i hi hx
  simp only [Tracks.scale, Tracks.rep, one_mul] at *
  refine (dist_triangle _ ((g i).prox t (r x i)) _).trans (add_le_add ?_ hx)
  have d := (j i).dist_prox_change (g i) ht (abs_nonneg C) hi.dom
    (by
      intro x _ y _
      rw [hi.val,hi.val,add_sub_cancel_left,add_sub_cancel_left]
      exact (le_abs_self _).trans ((hC i).mono (le_abs_self C) x y)) (r x i) (r x i)
  simpa using d


lemma recover [U.CI] {q : Concave X} (hq : Switch f q ψ) (full : T.ur.Full) :
    T.ur.Recovers q j (offset r o φ c) := by
  apply T.prox_criterion
  · intro x t ht b hb
    obtain ⟨y,hy⟩ := w.involve shift h full x ht
    by_contra bad
    have h' := Ultrafilter.eventually_not.mpr bad
    push Not at h'
    have p := (((T.distances (T.ur.realizes_rep x) hy).pow 2).div_const (2*t)).const_add b
    obtain ⟨m,le⟩ := w.upper shift h hy p (by
      filter_upwards [h'] with i hi
      refine ⟨(j i).prox_mem ht _, ?_⟩
      rw [(j i).M_eq ht] at hi
      simp only [value, Tracks.rep, Tracks.scale, one_pow, one_mul]
      linarith only [hi])
    have v := q.le_M ht x (show y ∈ q.dom by rwa [hq.dom])
    rw [hq.val] at v
    exact hb.not_ge ((le_sub_iff_add_le.mpr le).trans v)
  · intro x t ht
    obtain ⟨_,k⟩ := h.exists_lift (x := q.prox t x) (by rw [← hq.dom]; exact q.prox_mem ht x)
    exact ⟨_, w.lifts shift hq k⟩

end Warp
end OAI.NumberTheory.Langlands.BlochKato.SR
