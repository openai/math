module

public import OAI.GeometricTopology.EmbeddedArc.SmoothArc

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Topology TopologicalSpace SmoothEmbedding Filter
open scoped ContDiff NNReal unitInterval
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {U K : Set E}

lemma exists_small_motion {t : ℝ} {V : ℝ → E → E} (h : ContDiff ℝ ∞ (uncurry V))
    (k : IsCompact K) (u : ∀ x, support (V x) ⊆ K)
    (g : V t = fun _=> 0) : ∀ᶠ t' in 𝓝 t, ∃ b : SmoothHomeomorph E, b.SupportedIn K ∧ ∀y,b y=y+V t' y := by
 let X : ℝ≥0 := 1/2
 have i : 0 < X := by unfold X; norm_num
 have V' (t' : ℝ) : ContDiff ℝ ∞ (V t') := h.comp (f := fun x => (t', x)) (contDiff_const.prodMk contDiff_id)
 have v' : ContDiff ℝ ∞ (fun z : ℝ × E => fderiv ℝ (V z.1) z.2) := by
   apply ContDiff.fderiv (m :=∞) (f := fun x : ℝ × E => V x.1) _ contDiff_snd (by simp); exact
     h.comp (f := fun x : (ℝ × E) × E => (x.1.1, x.2)) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
 let J : ℝ × E → ℝ≥0 := fun z=> ‖fderiv ℝ (V z.1) z.2‖₊
 have Q : Continuous J := v'.continuous.nnnorm
 have W (y : E) : J (t, y) = 0 := by dsimp only [J]; rw [g, fderiv_fun_const]; simp
 have k' (y : E) : ∀ᶠ x in 𝓝 (t,y), J x≤ X := by filter_upwards [Q.continuousAt.eventually_lt continuousAt_const (x₀:=(t,y)) (show J (t,y)<X from (W y).trans_lt i)] with x v; exact v.le
 have b : ∀ᶠ t' in 𝓝 t, ∀ y∈K,J (t',y)≤X := k.eventually_forall_of_forall_eventually (fun y _=>k' y)
 filter_upwards [b] with z w
 obtain ⟨b, t⟩ := SmoothHomeomorph.from_lip (V' z) (K := X) (lipschitzWith_of_nnnorm_fderiv_le ((V' z).differentiable (by simp))
    (fun y => by
      by_cases h : y ∈ K; exact w _ h
      rw [image_eq_zero_of_notMem_tsupport (notMem_subset (Subset.trans (tsupport_fderiv_subset ℝ)
          (closure_minimal (u z) k.isClosed)) h)]; simp ) ) (by unfold X; norm_num)
 exact ⟨b, ⟨K, Subset.rfl, k, fun x d => by rw [t _, notMem_support.mp (notMem_subset (u z) d)]; simp⟩, t⟩

/-- The clamped deformation. `P` a parameter window outside the fixed-point sets. -/
def CanSlide (U : Set E) (f : ℝ → ℝ → E) (x y : ℝ) :=
    ∃ p : SmoothHomeomorph E, p.SupportedIn U ∧ ∀ s ∈ parameterInterval, p (f x s) = f y s

namespace CanSlide
variable {f : ℝ → ℝ → E} {a b c : ℝ} {P : Set ℝ}
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma trans (d : CanSlide U f a b) (k : CanSlide U f b c) : CanSlide U f a c := by
 obtain ⟨p, u, i⟩ := d; obtain ⟨q, v, j⟩ := k
 exact ⟨p.compose q, u.compose v, fun x t => (show q (p _) = _ by rw [i x t, j x t])⟩
omit [Nontrivial E] in
lemma symm (d : CanSlide U f a b) : CanSlide U f b a := by
 obtain ⟨p, u, i⟩ := d; exact ⟨p.inverse, u.inverse, fun x d => p.homeomorph.symm_apply_eq.mpr (i x d).symm⟩

theorem eventually_canSlide (u : IsOpen U) (k : a ∈ parameterInterval)
    (h : ∀ x ∈ parameterInterval ×ˢ parameterInterval, SmoothNear (uncurry f) x)
  (d : SmoothArc (f a)) (n : P ⊆ parameterInterval) (i : IsCompact P) (s : MapsTo (f a) P U)
  (q : ∀ x∈parameterInterval,∀ y∈parameterInterval \ P, f x y=f a y) : ∀ᶠ x in 𝓝[parameterInterval] a, CanSlide U f a x := by
 obtain ⟨r, A, H⟩ := d.exists_smooth_leftInverse
 obtain ⟨g, G, t⟩ := exists_smooth_near_compact (isCompact_Icc.prod isCompact_Icc) h
 obtain ⟨b, b', W, B, Q,-⟩ := exists_smooth_cutoff (i.image_of_continuousOn (d.cont.mono n)) u (image_subset_iff.mpr s)
 let V (x : ℝ) (y : E) := b y • (g (x, r y)-g (a, r y))
 have c : ContDiff ℝ ∞ (uncurry V) := (b'.comp contDiff_snd).smul ((G.comp (contDiff_fst.prodMk
   (A.comp contDiff_snd))).sub (G.comp (contDiff_const.prodMk (A.comp contDiff_snd))))
 filter_upwards [nhdsWithin_le_nhds (exists_small_motion (t := a) c B (fun x y h => subset_closure (show y ∈ support b from
   fun h' => h (show V x y = 0 from by unfold V; simp [h']))) (by ext; simp [V])), self_mem_nhdsWithin] with x d E
 obtain ⟨m, w, v⟩ := d; refine ⟨m, w.mono W, fun y k0 =>?_⟩
 rw [v]; unfold V; rw [H k0, t.self_of_nhdsSet (show (x, y) ∈ _ from ⟨E, k0⟩), t.self_of_nhdsSet (show (a, y) ∈ _ from ⟨k, k0⟩)]
 dsimp only [uncurry]; by_cases D : y ∈ P; · rw [Q.self_of_nhdsSet _ (mem_image_of_mem _ D)]; simp
 rw [q x E y ⟨k0, D⟩]; simp

/-- Arc movement along given regular homotopy* **of embeddings**, in every slice, with
movement window on I. Effects on the rest of space controlled through an open set U. -/
theorem slide_endpoints (u : IsOpen U)
    (h : ∀ x ∈ parameterInterval ×ˢ parameterInterval, SmoothNear (uncurry f) x) (i : IsCompact P)
    (n : P ⊆ parameterInterval)
   (d : ∀ x ∈ parameterInterval, SmoothArc (f x)) (L : ∀ x ∈ parameterInterval, MapsTo (f x) P U) (w : ∀ x ∈ parameterInterval, EqOn (f x) (f 0) (parameterInterval\P)) :
   CanSlide U f 0 1 := isPreconnected_Icc.induction₂ _ (fun _x t => eventually_canSlide u t h (d _ t) n i (L _ t)
     (fun _y s _z m => (w _ s m).trans (w _ t m).symm)) (fun _ _ _ _ _ _ => CanSlide.trans) (fun _ _ _ _ => CanSlide.symm) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
end CanSlide

end
end GeometricTopology.EmbeddedArc

end

end OAI
