module

public import OAI.DifferentialTopology.FramedHandles
public import OAI.DifferentialTopology.GeneralPosition
public import OAI.DifferentialTopology.Homotheties

/-! Thickening an arc with prescribed germs at its endpoints. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {Y E : Type}
 [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [SmoothRetract Y] in lemma glue_over_intervals {a b c d : ℝ}
    (ab : a ≤ b) (bc : b<c) (cd : c ≤ d)
    {f g j : ℝ → Y} (l : ContinuousOn f (Icc a b))
    (r : ContinuousOn g (Icc c d)) (m : ContinuousOn j (Icc b c))
    (v : f b = j b) (w : j c = g c) :
    ∃ p : ℝ → Y, ContinuousOn p (Icc a d) ∧ EqOn p f (Icc a b) ∧
        EqOn p g (Icc c d) ∧ EqOn p j (Icc b c) := by
 obtain ⟨h, k, u, t⟩ := glued isClosed_Icc isClosed_Icc l m
    (by rintro x ⟨p, q⟩; simpa [p.2.antisymm q.1] using v)
 rw [Icc_union_Icc_eq_Icc ab bc.le] at k
 obtain ⟨z, p, n, o⟩ := glued isClosed_Icc isClosed_Icc k r
    (by
      rintro x ⟨q, r⟩
      rw [q.2.antisymm r.1, t ⟨bc.le, le_rfl⟩, w])
 rw [Icc_union_Icc_eq_Icc (ab.trans bc.le) cd] at p
 exact ⟨z, p, fun x i => (n ⟨i.1, i.2.trans bc.le⟩).trans (u i),
    o, fun x i => (n ⟨ab.trans i.1, i.2⟩).trans (t i)⟩

variable {f g : ℝ → Y}
lemma interval_nhds {x:ℝ} {p:ℝ→Prop}(a:∀ᶠy in 𝓝 x, p y):
    ∃ u v : ℝ, u<x ∧ x<v ∧ ∀ y ∈ Icc u v, p y := by
  obtain ⟨r, b, h⟩ := Metric.mem_nhds_iff.1 a
  refine ⟨x-r/2, x+r/2, by linarith, by linarith, fun y k => h ?_⟩
  rw [mem_ball, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [k.1], by linarith [k.2]⟩

lemma smoothAt_bridge (a : SmoothAt f 0) (b : SmoothAt g 1)
    (c :∀ x y : Y, Joined x y) :
    ∃ h:ℝ→Y,ContinuousOn h timeInterval ∧ h=ᶠ[𝓝 0]f ∧ h=ᶠ[𝓝 1]g:=by
 obtain ⟨l, m, t, u, p⟩ := interval_nhds (a.eventually.and (Iio_mem_nhds (show (0 : ℝ)<1/2 by norm_num)))
 obtain ⟨n, r, v, w, q⟩ := interval_nhds (b.eventually.and (Ioi_mem_nhds (show 1/2<(1 : ℝ) by norm_num)))
 have y := t.le.trans u.le
 have z := v.le.trans w.le
 have h : m<n := lt_trans (p _ ⟨y, le_rfl⟩).2 (q _ ⟨le_rfl, z⟩).2
 obtain ⟨d⟩ := c (f m) (g n)
 have u': n-m ≠ 0 := sub_ne_zero.mpr h.ne.symm
 obtain ⟨k, cc, A, B, _⟩ := glue_over_intervals (f := f) (g := g) y h z
   (fun i j => (p i j).1.continuousAt.continuousWithinAt) (fun i j => (q i j).1.continuousAt.continuousWithinAt)
   (j := fun s => d.extend ((s-m)/(n-m)))
   (by fun_prop) (by simp) (by simp [u'])
 exact ⟨k, cc.mono (Icc_subset_Icc t.le w.le),
    mem_of_superset (Icc_mem_nhds t u) (fun {_} j => A j),
    mem_of_superset (Icc_mem_nhds v w) (fun {_} j => B j)⟩

def MeetsOnlyAtEnds (p : ℝ → Y) (R : Set Y) := fun x : ℝ => p x ∈ R → x = 0 ∨ x = 1

variable {m n : ℕ} {R : Set Y}
lemma arc_position (c : ContinuousOn f timeInterval)
    (a : ImmersionAt f 0) (b : ImmersionAt f 1) (e : f 0 ≠ f 1)
    (d : HasDimension Y m) (s : 2<m)
    (j : CountablyParametrized n R) (w : n+1<m)
    (l:∀ᶠx in 𝓝 0,MeetsOnlyAtEnds f R x) (r:∀ᶠx in 𝓝 1,MeetsOnlyAtEnds f R x):
    ∃ᶠg in compactOpenNhds timeInterval f, EmbeddingOn g timeInterval ∧ g=ᶠ[𝓝 0] f ∧ g=ᶠ[𝓝 1] f ∧
         ∀ x ∈ timeInterval, MeetsOnlyAtEnds g R x := by
 let K : Set ℝ := {0, 1}
 let k : IsCompact K := isCompact_singleton.insert _
 let u : 0 ∈ K :=.inl rfl
 let v : 1 ∈ K :=.inr rfl
 have t : EmbeddingOn f K := ⟨fun x i => by rcases i with rfl|rfl; exact a; exact b,
    by rintro _ (rfl|rfl) _ (rfl|rfl) <;>simp[e, e.symm]⟩
 obtain ⟨U, o, kU, T⟩ := t.extends_to_open k
 obtain ⟨L, h, hk, jl⟩ := k.exists_compact_nhdsSet_forall (p := fun x => x ∈ U ∧ MeetsOnlyAtEnds f R x)
   (fun x hx => Eventually.and (o.eventually_mem (kU hx))
                         (by rcases hx with rfl|rfl; exact l; exact r))
 have y := embeddingOn_position (k := isCompact_Icc) h c (T.mono (fun _ i => (jl _ i).1))
    (fun _ _ => rfl) j
    (show HasDimension ℝ 1 by intro; simp[localDim_eq_finrank]) d (by omega) (by omega)
 refine y.mono ?_
 rintro g ⟨p, q, j⟩
 let B:g=ᶠ[𝓝ˢ K] f:=mem_of_superset hk (fun _ i=>q.eqOn i)
 refine ⟨p, B.filter_mono (nhds_le_nhdsSet u), B.filter_mono (nhds_le_nhdsSet v),?_⟩
 intro x m z
 by_cases i:x∈L
 · exact (jl _ i).2 (by rwa[←q.eqOn i])
 exact (j _ m i z).elim

variable {j h:ℝ×E→Y}{M:E→L[ℝ] E}

lemma EmbeddingOn.exists_framed_arc (p : EmbeddingOn f timeInterval)
    (d : HasDimension Y (1+finrank ℝ E))
    (a : ThickeningAt j f 0) (b : ThickeningAt h f 1) (c : M.det<0) :
    ∃ N ∈ ({1, M} : Set _),∃ q, (∀ x ∈ timeInterval, ThickeningAt q f x) ∧
       q=ᶠ[𝓝 (0,0)] j ∧ q=ᶠ[𝓝 (1,0)] changeNormalFrame h (fun _=>N):=by
 obtain ⟨w, r⟩ := frame_thickeningAt E isCompact_Icc p.immersionAt
   (by intro x _; rw [d]; simp[localDim_eq_finrank])
   (homotopicOn_star ((convex_Icc _ _).starConvex zero_mem_timeInterval))
 obtain ⟨N, tc, q, n, U, V⟩ := extend_frames_up_to_twist isCompact_Icc r
      isCompact_singleton isCompact_singleton
      (singleton_subset_iff.mpr zero_mem_timeInterval) (singleton_subset_iff.mpr one_mem_timeInterval)
      rfl rfl (by simp) (homotopicOn_star (starConvex_singleton _))
                        (homotopicOn_star (starConvex_singleton _))
      (by rintro _ rfl; exact a) (by rintro _ rfl; exact b) c
 exact ⟨N, tc, q, n, U _ rfl, V _ rfl⟩

lemma exists_arc_neighborhood (t : DiffeoOn h (timeInterval ×ˢ {0})) {D : Set (ℝ×E)}
    (a : D ∈ 𝓝ˢ (timeInterval ×ˢ {0})) :
     ∃ A W, IsOpen A ∧ IsPreconnected A ∧ IsOpen W ∧ timeInterval ⊆ A ∧ (0 : E) ∈ W ∧
          DiffeoOn h (A ×ˢ W) ∧ A ×ˢ W ⊆ D := by
 obtain ⟨U, o, l, p⟩ := t.extends_to_open (isCompact_Icc.prod isCompact_singleton)
 have s := inter_mem (o.mem_nhdsSet.mpr l) a
 rw [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton] at s
 obtain ⟨_, b, _, w, k⟩ := mem_prod_iff.1 s
 obtain ⟨B, c, i, bc⟩ := mem_nhdsSet_iff_exists.1 b
 obtain ⟨W, v, z, wv⟩ := mem_nhdsSet_iff_exists.1 w
 have m : connectedComponentIn B 0 ×ˢ W ⊆ _ :=
     (Set.prod_mono ((connectedComponentIn_subset _ _).trans bc) wv).trans k
 exact ⟨_, _, c.connectedComponentIn, isPreconnected_connectedComponentIn, v,
   isPreconnected_Icc.subset_connectedComponentIn zero_mem_timeInterval i, z rfl,
   p.mono (m.trans inter_subset_left), m.trans inter_subset_right⟩

end DifferentialTopology

end

end

end OAI
