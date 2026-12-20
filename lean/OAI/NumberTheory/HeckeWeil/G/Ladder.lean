module
public import OAI.NumberTheory.HeckeWeil.G.Install

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Core from a sequence of links -/

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

open Filter Topology
open scoped Real

variable {W : Web S.st.F} {D : Web T.st.F}

/-- Range on centers. -/
def Link.ran (a : Link S T W D) (A : F) : Set (D (T.r A)) :=
  a.pt '' {x | Center x}

lemma Link.closed_ran [CompleteCat W] (a : Link S T W D) (A : F) : IsClosed (a.ran A) := by
  have hc : IsComplete {x : W (S.r A) | Center x} := isClosed_center.isComplete
  have := hc.completeSpace_coe
  rw [ran, ← Set.range_domRestrict]
  refine (Isometry.of_dist_eq ?_).isClosedEmbedding.isClosed_range
  intro x y
  exact a.metric x.property y.property

/-- A sequence of links to T, compatible with jumps installing flips. -/
structure Ladder (N : ℕ → Scene ν F) (T : Scene ν F)
    (X : ∀ n, Web (N n).st.F) (D : Web T.st.F) where
  leg (n : ℕ) : Link (N n) T (X n) D
  jump (n : ℕ) : Link (N n) (N (n + 1)) (X n) (X (n + 1))
  comm (n : ℕ) {A : F} {x : X n ((N n).r A)} (hx : Center x) :
    (leg (n + 1)).pt ((jump n).pt x) = (leg n).pt x
  sync {m n} : m < n → (leg n).Sync m
  installs (n : ℕ) : (jump n).Installs n

lemma split_closed [CompleteCat D] {s : Set (D (T.r A))} {t : Set (D (T.r B))}
    (hs : IsClosed s) (ht : IsClosed t) (hc : ∀ x ∈ s, Center x) :
    IsClosed {p | ∃ x ∈ s, ∃ y ∈ t, T.r.zip A B ▷ᵍ (x ⊗ᵍ y) = p} := by
  let f (p : s × t) := T.r.zip A B ▷ᵍ (p.1.val ⊗ᵍ p.2.val)
  have := hs.completeSpace_coe
  have := ht.completeSpace_coe
  have h : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨w, hw⟩, ⟨z, hz⟩⟩
    simp only [f, Prod.dist_eq, Subtype.dist_eq, dist_act, NNReal.coe_one, one_mul]
    apply max_le <;> apply le_of_sq_le_sq _ dist_nonneg <;>
      rw [(hc x hx).dist_sq_ten (hc w hw)] <;>
      nlinarith
  convert (h.isClosedEmbedding ?_).isClosed_range
  · ext
    simp [f]
  apply LipschitzWith.uniformContinuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [f, Prod.dist_eq, Subtype.dist_eq, dist_act, NNReal.coe_ofNat, two_mul]
  exact (dist_ten_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

namespace Ladder

variable {N : ℕ → Scene ν F} {X : ∀ n, Web (N n).st.F}
  (d : Ladder N T X D) {m n : ℕ}

/-- Core candidate. -/
def set (A : F) : Set (D (T.r A)) :=
  closure (⋃ n, (d.leg n).ran A)

lemma closed : IsClosed (d.set A) := isClosed_closure

lemma hit {x : X n ((N n).r A)} (h : Center x) : (d.leg n).pt x ∈ d.set A :=
  subset_closure (Set.mem_iUnion.mpr ⟨n, x, h, rfl⟩)

lemma mono (h : m ≤ n) : (d.leg m).ran A ⊆ (d.leg n).ran A :=
  monotone_nat_of_le_succ (f := fun i => (d.leg i).ran A) (by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨_, (d.jump k).center hx, d.comm _ hx⟩) h

lemma seq {z} (hz : z ∈ d.set A) :
    ∃ x : ∀ n, X n ((N n).r A), (∀ n, Center (x n)) ∧
      Tendsto (fun n => (d.leg n).pt (x n)) atTop (𝓝 z) := by
  obtain ⟨r, _, hr, h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have g (n : ℕ) : ∃ x, Center x ∧
      dist z ((d.leg n).pt x) < Metric.infDist z ((d.leg n).ran A) + r n := by
    obtain ⟨_, ⟨x, c, rfl⟩, k⟩ := (Metric.infDist_lt_iff
      (s := (d.leg n).ran A) (x := z) ⟨_, _, center_zero, rfl⟩).mp (lt_add_of_pos_right _ (hr n))
    exact ⟨x, c, k⟩
  choose x cx hx using g
  refine ⟨x, cx, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨y, hy, k⟩ := Metric.mem_closure_iff.mp hz _ (half_pos hε)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop m, h.eventually_lt_const (half_pos hε)] with n hn hrn
  rw [dist_comm]
  exact (hx n).trans (by linarith [Metric.infDist_le_dist_of_mem (x := z) (d.mono hn hm)])

lemma fixed_at {z : D (T.r A)} (h : z ∈ (d.leg n).ran A) :
    T.f.gate n A ▷ᵍ z = z := by
  obtain ⟨x, c, rfl⟩ := h
  rw [← d.comm _ c, ← (d.sync (Nat.lt_succ_self n)).gate ((d.jump n).center c),
    (d.installs n).fixed c]

variable [∀ n, CompleteCat (X n)] [CompleteCat D]

omit [∀ n, CompleteCat (X n)] [CompleteCat D] in
lemma center {z} (hz : z ∈ d.set A) : Center z := by
  obtain ⟨x, c, h⟩ := d.seq hz
  exact isClosed_center.mem_of_tendsto h (.of_forall fun n => (d.leg n).center (c n))

/-- Tail partial flips detect splitting, by approximating from the finite levels,
using the quantitative bound there and closedness of the product set. -/
lemma factor {z} (hz : z ∈ d.set (A ▣ B))
    (hf : ∀ᶠ n in atTop, T.f.part n A B ▷ᵍ z = z) :
    ∃ a ∈ d.set A, ∃ b ∈ d.set B, T.r.zip A B ▷ᵍ (a ⊗ᵍ b) = z := by
  obtain ⟨x, c, hx⟩ := d.seq hz
  refine (split_closed d.closed d.closed (fun _ => d.center)).closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨n, hn, h⟩ := (hf.and
    (Metric.tendsto_nhds.mp hx (ε / 4) (by positivity))).exists
  obtain ⟨a, b, ca, cb, k⟩ := (d.installs n).approx (c n)
  refine ⟨_, ⟨_, d.hit ca, _, d.hit cb, rfl⟩, ?_⟩
  have cy := (d.jump n).center (c n)
  rw [← (d.leg _).metric cy ((ca.ten cb).act _),
      ← (d.leg (n + 1)).metric cy (cy.act _),
      (d.sync (Nat.lt_succ_self n)).part cy, (d.leg _).ten ca cb, d.comm _ (c n)] at k
  apply (dist_triangle _ ((d.leg n).pt (x n)) _).trans_lt
  rw [dist_comm]
  apply (add_lt_add_of_lt_of_le h (k.trans (mul_le_mul
    (show √2 ≤ 1.5 by rw [Real.sqrt_le_iff]; norm_num)
    (dist_triangle _ z _) dist_nonneg (by norm_num)))).trans
  have g := D.dist_act (T.f.part n A B) z ((d.leg n).pt (x n))
  rw [hn, dist_comm z ((d.leg n).pt (x n))] at g
  linarith

/-- The closure of the union as a core, for an input
landing at level zero. -/
def core {W : Web F} (e : CEmb W D T.r)
    (hi : ∀ {A : F} {x : W A}, Center x → e.pt x ∈ (d.leg 0).ran A) :
    Core e T.f where
  set := d.set
  center := d.center
  closed _ := d.closed
  convex {A} _ _ ha hb t := by
    obtain ⟨x, c, hx⟩ := d.seq ha
    obtain ⟨y, v, hy⟩ := d.seq hb
    have ct : Continuous (fun p : D (T.r A) × D (T.r A) => chord p.1 p.2 t) := by fun_prop
    have h := (ct.tendsto _).comp (hx.prodMk_nhds hy)
    simp only [Function.comp_def] at h
    apply d.closed.mem_of_tendsto h
    filter_upwards with n
    rw [← (d.leg n).chord_pt (c n) (v n)]
    exact d.hit ((c n).chord (v n) _)
  act g _ ha := by
    obtain ⟨x, c, hx⟩ := d.seq ha
    apply d.closed.mem_of_tendsto (hx.gact _)
    filter_upwards with n
    rw [← (d.leg n).act g (c n)]
    exact d.hit ((c n).act _)
  ten ha hb := by
    obtain ⟨x, c, hx⟩ := d.seq ha
    obtain ⟨y, v, hy⟩ := d.seq hb
    apply d.closed.mem_of_tendsto ((hx.gten hy).gact _)
    filter_upwards with n
    rw [← (d.leg n).ten (c n) (v n)]
    exact d.hit (((c n).ten (v n)).act _)
  incl hx := subset_closure (Set.mem_iUnion.mpr ⟨0, hi hx⟩)
  flip_set n _ _ ha := by
    obtain ⟨x, c, hx⟩ := d.seq ha
    apply d.closed.mem_of_tendsto (hx.gact _)
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [← (d.sync hm).gate (c m)]
    exact d.hit ((c m).act _)
  flip_input n _ _ hx := d.fixed_at (d.mono (Nat.zero_le n) (hi hx))
  tail_fixed _ := by
    refine closure_mono ?_
    intro x hx
    refine ⟨subset_closure hx, ?_⟩
    obtain ⟨m, h⟩ := Set.mem_iUnion.mp hx
    filter_upwards [eventually_ge_atTop m] with n hn
    exact d.fixed_at (d.mono hn h)
  flip_part n _ _ _ ha := by
    obtain ⟨x, c, hx⟩ := d.seq ha
    apply d.closed.mem_of_tendsto (hx.gact _)
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [← (d.sync hm).part (c m)]
    exact d.hit ((c m).act _)
  factor _ _ _ hx := d.factor hx

end OAI.NumberTheory.HeckeWeil.G.Scene.Ladder
