import OAI.Geometry.Skein.BallIsotopy.Germ
import OAI.Topology.VanKampen.Transport

/-!
In a Hausdorff manifold of dimension at least two, removing finitely many points from an open
preconnected set preserves preconnectedness.
-/

/-! Move points while avoiding some obstacles. -/

namespace OAI.Geometry.Manifold.Puncture

noncomputable section

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Skein Skein.SeparatingCut

open Metric OAI.Geometry.Manifold.PartialDiffeomorph

/-- Connectivity after removing a thin set. Use with V the obstacle-free set. -/
lemma isPreconnected_inter_of_dense {X : Type*} [TopologicalSpace X] {V U : Set X}
    (v : Dense V) (u : IsOpen U) (c : IsPreconnected U)
    (link : ∀ x ∈ U, x ∉ V → ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsPreconnected (N ∩ V)) :
    IsPreconnected (U ∩ V) := by
  rw [isPreconnected_closed_iff]
  rintro A B a b t ta tb
  let C S := closure (U ∩ V ∩ S)
  have cover : U ⊆ C A ∪ C B :=
    calc
      U ⊆ closure (U ∩ V) := fun x i => u.inter_closure ⟨i, v x⟩
      _ ⊆ closure (U ∩ V ∩ (A ∪ B)) := closure_mono (subset_inter .rfl t)
      _ = C A ∪ C B := by rw [inter_union_distrib_left, closure_union]
  have ne {S} (n : (U ∩ V ∩ S).Nonempty) : (U ∩ C S).Nonempty :=
    let ⟨x, i⟩ := n
    ⟨x, i.1.1, subset_closure i⟩
  obtain ⟨x, i, j, k⟩ := isPreconnected_closed_iff.mp c _ _ isClosed_closure isClosed_closure
    cover (ne ta) (ne tb)
  by_cases h : x ∈ V
  · exact ⟨x, ⟨i, h⟩, closure_minimal inter_subset_right a j,
        closure_minimal inter_subset_right b k⟩
  obtain ⟨N, m, w, r⟩ := link x i h
  have s {S} (e : x ∈ C S) : (N ∩ V ∩ S).Nonempty :=
    let ⟨z, l, uv, d⟩ := mem_closure_iff_nhds.mp e _ m
    ⟨z, ⟨l, uv.2⟩, d⟩
  have sub : N ∩ V ⊆ U ∩ V := inter_subset_inter_left _ w
  exact (isPreconnected_closed_iff.mp r _ _ a b (sub.trans t) (s j) (s k)).mono
    (inter_subset_inter_left _ sub)

variable {S : Ambient} {n : ℕ}

private lemma one_lt_rank (h : 1 < n) : 1 < Module.rank ℝ (Euclidean n) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast h

/-- Punctured ball (used also for meridional disks). -/
lemma isPreconnected_punctured_ball (h : 1 < n) (r : ℝ) :
    IsPreconnected ((ball (0 : Euclidean n) r) \ {0}) := by
  let f (p : ℝ × Euclidean n) := p.1 • p.2
  have e : ball (0 : Euclidean n) r \ {0} = f '' (Ioo 0 r ×ˢ sphere 0 1) := by
    ext x; constructor
    · rintro ⟨i, j⟩
      have p : 0 < ‖x‖ := norm_pos_iff.mpr j
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨p, by simpa using i⟩, ?_⟩, smul_inv_smul₀ p.ne' _⟩
      simp [norm_smul, p.ne']
    rintro ⟨⟨t, y⟩, ⟨i : t ∈ Ioo 0 r, j⟩, rfl⟩
    have m : ‖f (t, y)‖ = t := by
      have d : ‖y‖ = 1 := by simpa using j
      simp [f, norm_smul, d, i.1.le]
    exact ⟨by simpa [m] using i.2, norm_pos_iff.mp (m.symm ▸ i.1)⟩
  rw [e]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (one_lt_rank h) _ _)).image _
    (continuous_fst.smul continuous_snd).continuousOn

namespace FiniteSet

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  (h : 1 < n) {W : Set M}

lemma infinite_of_mem_nhds (hn : 0 < n) {y : M} (w : W ∈ 𝓝 y) : W.Infinite := by
  have : Nontrivial (Euclidean n) := Module.finrank_pos_iff (R := ℝ) |>.mp (by
    rw [finrank_euclideanSpace_fin]; omega)
  exact .of_image _ (_root_.infinite_of_mem_nhds _ ((chartAt (Euclidean n) y).image_mem_nhds
        (mem_chart_source _ y) w))

include h

lemma dense_compl_singleton (x : M) : Dense ({x}ᶜ : Set M) := by
  intro y
  exact mem_closure_iff_nhds.mpr fun _ w =>
    (infinite_of_mem_nhds (Nat.zero_lt_of_lt h) w).exists_notMem_finite (finite_singleton _)

lemma isPreconnected_inter_compl_singleton (w : IsOpen W) (c : IsPreconnected W) (y : M) :
    IsPreconnected (W ∩ {y}ᶜ) := by
  refine isPreconnected_inter_of_dense (dense_compl_singleton h _) w c ?_
  intro x i j
  simp only [mem_compl_iff, mem_singleton_iff, not_not] at j
  subst y
  let a := chartAt (Euclidean n) x
  let b := (Homeomorph.addRight (a x)).toOpenPartialHomeomorph.trans a.symm
  have t : x ∈ a.source := mem_chart_source ..
  have z : 0 ∈ b.source := ⟨trivial, by
    change 0 + a x ∈ a.target
    rw [zero_add]; exact a.map_source t⟩
  have e : b 0 = x := (congrArg a.symm (zero_add _)).trans (a.left_inv t)
  obtain ⟨r, rpos, d⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (b.open_source.mem_nhds z)
      ((b.continuousAt z).preimage_mem_nhds (w.mem_nhds (e.symm ▸ i))))
  have l := d.trans inter_subset_left
  refine ⟨_, e ▸ b.image_mem_nhds z (ball_mem_nhds _ rpos),
    image_subset_iff.mpr (d.trans inter_subset_right), ?_⟩
  have p := (isPreconnected_punctured_ball h r).image _ (b.continuousOn.mono (sdiff_subset.trans l))
  rwa [image_sdiff_of_injOn (b.injOn.mono l) (singleton_subset_iff.mpr (mem_ball_self rpos)),
    image_singleton, e, Set.sdiff_eq] at p

variable [T2Space M]

lemma isPreconnected_diff (w : IsOpen W) (c : IsPreconnected W)
    {K} (k : K.Finite) : IsPreconnected (W \ K) := by
  induction K, k using Set.Finite.induction_on with
  | empty => simpa
  | @insert x K _ f ih =>
    convert isPreconnected_inter_compl_singleton h (w.sdiff f.isClosed) ih x using 1
    ext; simp; tauto

end FiniteSet

end

end OAI.Geometry.Manifold.Puncture
