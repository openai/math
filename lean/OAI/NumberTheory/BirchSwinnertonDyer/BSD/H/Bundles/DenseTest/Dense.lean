module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Convolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Frame

/-!
# Continuity reduction for the frame criterion
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace DenseTest

open scoped NNReal

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
    (D : Degree L)

/-- Uniform convergence of tilt scores. -/
def Near (p : ℕ → Tilt L) (q : Tilt L) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, |(p n).score x - q.score x| ≤ ε

variable {p p' : ℕ → Tilt L} {q q' : Tilt L}

theorem nil : Near (L := L) (fun _ ↦ []) [] :=
  fun _ h ↦ .of_forall (fun _ _ ↦ by simpa using h.le)

theorem Near.append (h : Near p q) (h' : Near p' q') :
    Near (fun n ↦ p n ++ p' n) (q ++ q') := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with n h₁ h₂ x
  rw [Tilt.score_append, Tilt.score_append, add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (h₁ x) (h₂ x)).trans_eq (add_halves _))

theorem singleton (w : ℝ≥0) {a : ℕ → L} {b : L} (h : Tendsto a atTop (𝓝 b)) :
    Near (fun n ↦ [(a n,w)]) [(b,w)] := by
  have t : Tendsto (fun n ↦ (w : ℝ) * dist (a n) b) atTop (𝓝 0) := by
    simpa using (h.dist (tendsto_const_nhds (x := b))).const_mul (w : ℝ)
  intro ε he
  filter_upwards [t.eventually (ge_mem_nhds he)] with n hn x
  simp only [Tilt.score_cons, Tilt.score_nil, add_zero, ← mul_sub, abs_mul,
    abs_of_nonneg w.coe_nonneg]
  apply le_trans _ hn
  apply mul_le_mul_of_nonneg_left _ w.coe_nonneg
  apply (dist_size_le ..).trans
  simpa using (LengthLattice.lip_inf_left x).dist_le_mul (a n) b

theorem near_via {A : Type*} (w : Tilt A) {f : ℕ → A → L} {g : A → L}
    (h : ∀ a, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Near (fun n ↦ w.via (f n)) (w.via g) := by
  induction w with
  | nil => exact nil
  | cons i _ ih => exact (singleton i.2 (h i.1)).append ih

private theorem call_le (q q' : Tilt L) (s ε : ℝ)
    (h : ∀ x, q.score x - q'.score x ≤ ε) :
    (D.tilt q).call s ≤ (D.tilt q').call s + ε := by
  refine Degree.call_le fun x hx ↦ ?_
  have hr := (Degree.tilt_rat ..).mp hx
  have k := Degree.le_call (hr.tilt q') s
  rw [D.tilt_val _ hr]
  rw [D.tilt_val _ hr] at k
  linarith only [k,h x]

theorem Near.call (h : Near p q) (s : ℝ) :
    Tendsto (fun n ↦ (D.tilt (p n)).call s) atTop (𝓝 ((D.tilt q).call s)) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [h _ (half_pos he)] with n hn
  have h₁ := call_le D (p n) q s _ (fun x ↦ le_of_abs_le (hn x))
  have h₂ := call_le D q (p n) s (ε/2) (fun x ↦ by
    linarith only [(abs_le.mp (hn x)).1])
  exact abs_lt.mpr ⟨by linarith only [h₂,he], by linarith only [h₁,he]⟩

theorem Near.limit (h : Near p q) :
    Degree.CallLimit atTop (fun _ ↦ 1) (fun n ↦ D.tilt (p n)) (D.tilt q) where
  nonneg := .of_forall (fun _ ↦ zero_le_one)
  mass := tendsto_const_nhds.congr (fun _ ↦ (one_mul _).symm)
  deg := by
    refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
    filter_upwards [h _ (half_pos he)] with n hn
    rw [one_mul, D.tilt_val _ D.rat_top, D.tilt_val _ D.rat_top, dist_add_left]
    exact (hn _).trans_lt (half_lt_self he)
  call s := (h.call D s).congr (fun _ ↦ (one_mul _).symm)

variable {M : Type*} [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]
    {N : Type*} [Lattice N] [BoundedOrder N] [MetricSpace N] [LengthLattice N]
    (E : Degree M) (S : Degree N)
    {l : L → N} {r : M → N}

theorem continuous_left (ops : FrameOps l r) : Continuous l := by
  apply LipschitzWith.continuous (K := ⟨size (⊤ : M),size_nonneg _⟩)
  refine lipschitzWith_iff_dist_le_mul.mpr (fun x y ↦ ?_)
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← ops.l_sup, ← ops.l_inf,
      ops.size_l, ops.size_l, ← sub_mul, mul_comm]
  exact le_rfl

private theorem near_twice {A B : Type*} (w : Tilt A) {f : ℕ → A → B} {k : B → L} {g : A → L}
    (h : ∀ a, Tendsto (fun n ↦ k (f n a)) atTop (𝓝 (g a))) :
    Near (fun n ↦ (w.via (f n)).via k) (w.via g) := by
  simp only [Tilt.via_via]
  exact near_via w h

private theorem approx {A : Type*} {f : A → L} (hf : DenseRange f) (p : Tilt L)
    {l : L → N} (hl : Continuous l) :
    ∃ p' : ℕ → Tilt A, Near (fun n ↦ (p' n).via f) p ∧
      Near (fun n ↦ ((p' n).via f).via l) (p.via l) := by
  have seqs (x : L) : ∃ h : ℕ → A, Tendsto (fun n ↦ f (h n)) atTop (𝓝 x) := by
    obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp (hf x)
    choose h e using hu
    exact ⟨h,t.congr fun n ↦ (e n).symm⟩
  choose h t using seqs
  refine ⟨fun n ↦ p.via (fun x ↦ h x n), ?_, ?_⟩
  · simpa only [Tilt.via_id] using
      (near_twice p (f := fun n x ↦ h x n) (k := f) (g := id) t)
  · simp only [Tilt.via_via]
    exact near_via p (fun x ↦ (hl.tendsto x).comp (t x))

/-- The tilted call bound can be tested on arbitrary dense systems of
reference cuts. -/
theorem upper [CompleteSpace L] [CompleteSpace M] (ops : FrameOps l r)
    {A B : Type*} {f : A → L} {g : B → M}
    (hf : DenseRange f) (hg : DenseRange g)
    (h : ∀ (p : Tilt A) (q : Tilt B) (s : ℝ),
      (S.tilt ((p.via f).via l ++ (q.via g).via r)).call s ≤
        (D.tilt (p.via f)).conv (E.tilt (q.via g)) s)
    (p : Tilt L) (q : Tilt M) (s : ℝ) :
    (S.tilt (p.via l ++ q.via r)).call s ≤ (D.tilt p).conv (E.tilt q) s := by
  obtain ⟨p',a,a'⟩ := approx hf p (continuous_left ops)
  obtain ⟨q',b,b'⟩ := approx hg q (continuous_left ops.swap)
  refine le_of_tendsto_of_tendsto' ((a'.append b').call S s)
    ((a.limit D).conv (b.limit E) s) (fun n ↦ ?_)
  rw [one_mul, one_mul]
  exact h (p' n) (q' n) s

end DenseTest
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
