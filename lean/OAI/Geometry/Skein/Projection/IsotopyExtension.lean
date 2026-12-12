import OAI.Geometry.Skein.Projection.CompactFamilies

/-!
Extend deformations near disjoint compact sets to ambient diffeomorphisms with compact support.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter

open scoped Function
namespace IsotopyExtension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

variable {ι : Type} [Fintype ι]

structure Constraints (ι J E : Type) [TopologicalSpace J]
   [NormedAddCommGroup E] [NormedSpace ℝ E] where
 compactSets : ι→Set (J×E)
 compact : ∀i, IsCompact (compactSets i)
 region : Set (J×E)
 isOpen : IsOpen region
 directions : J→Submodule ℝ E

variable (p : Constraints ι J E) (φ ψ ξ : ι→J→E→E)

def AdmissibleAmbientMap (f : J→E→E) :=
 ∃U : Set (J×E), IsCompact U ∧ U ⊆ p.region ∧ (∀ z ∉ U, f z.1 z.2 = z.2) ∧
 DiffeomorphismFamily f ∧ ∀j x, f j x-x ∈ p.directions j

def AmbientlyRelated (p : Constraints ι J E) (φ ψ : ι→J→E→E) :=
 ∃f : J→E→E, AdmissibleAmbientMap p f ∧ ∀i, ∀ᶠ z in 𝓝ˢ (p.compactSets i), f z.1 (φ i z.1 z.2) =
   ψ i z.1 z.2

variable {p φ ψ ξ}

omit [Fintype ι] in
lemma AmbientlyRelated.symm (h : AmbientlyRelated p φ ψ) : AmbientlyRelated p ψ φ := by
 obtain ⟨f, ⟨U, k, s, o, d, v⟩, r⟩ := h
 refine ⟨d.inv, ⟨U, k, s, ?_, d.back, ?_⟩, ?_⟩

 · exact fun z i => (d.invertible _).bijective.injective ((d.invertible _).right_inv _|>.trans
       (o z i).symm)
 · intro j x
   have a := v j ((d.invertible j).inverse x)
   rw [(d.invertible _).right_inv] at a
   simpa [DiffeomorphismFamily.inv] using (p.directions _).neg_mem a
 exact fun i => (r i).mono fun _ e => (e ▸ (d.invertible _).left_inv _)

omit [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
lemma AmbientlyRelated.trans (h : AmbientlyRelated p φ ψ) (q : AmbientlyRelated p ψ ξ) :
    AmbientlyRelated p φ ξ := by
 obtain ⟨f, ⟨U, k, s, o, d, v⟩, r⟩ := h
 obtain ⟨g, ⟨T, m, w, z, e, a⟩, n⟩ := q
 refine ⟨_, ⟨U∪T, k.union m, union_subset s w, ?_, e.mul d, ?_⟩, ?_⟩
 · exact fun x i=> by rw [o x (fun b=>i (.inl b)),z x (fun b=>i (.inr b))]
 · exact fun j x=> by simpa using (p.directions j).add_mem (a j (f j x)) (v j x)
 intro i
 filter_upwards [r i, n i] with x u y
 exact u.symm ▸ y

variable (p φ)

structure LocalEmbeddings : Prop where
  locallyInvertible : ∀i, ∀x ∈ p.compactSets i, LocallyInvertible (DiffeomorphismFamily.act (φ i)) x
  inj : ∀i, InjOn (DiffeomorphismFamily.act (φ i)) (p.compactSets i)
  mapsTo_region : ∀i, DiffeomorphismFamily.act (φ i) '' (p.compactSets i) ⊆ p.region
  pairwise_disjoint : Pairwise (Disjoint on fun i => DiffeomorphismFamily.act (φ i) '' p.compactSets i)

variable {p φ}

omit [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
lemma LocalEmbeddings.compact_image (h : LocalEmbeddings p φ) i :
    IsCompact (DiffeomorphismFamily.act (φ i) '' (p.compactSets i)) :=
   (p.compact i).image_of_continuousOn (fun x t => (h.locallyInvertible i x
         t).smoothNear.self_of_nhds.continuousAt.continuousWithinAt)

structure LocalIsotopy (p : Constraints ι J E) (C : R→ι→J→E→E) (a : R) : Prop where
   initial : LocalEmbeddings p (C a)
   smooth : ∀i x, x ∈ p.compactSets i→SmoothNear (fun z : R×(J×E) => C z.1 i z.2.1 z.2.2) (a, x)
   tangent : ∀i x, x ∈ p.compactSets i→∀ᶠ z in 𝓝 (a, x),
      C z.1 i z.2.1 z.2.2-C a i z.2.1 z.2.2 ∈ p.directions z.2.1

variable {C : R→ι→J→E→E} {a : R}

private lemma LocalIsotopy.bump (h : LocalIsotopy p C a) (i : ι) :
 ∃ (L : Set (J×E)) (d : R×(J×E)→E), IsCompact L ∧ L ⊆ p.region ∧ ContDiff ℝ ∞ d ∧
   (∀ r x, x ∉ L→ d (r, x) = 0) ∧ (∀ x, d (a, x) = 0) ∧ (∀r x, d (r, x) ∈ p.directions x.1) ∧
   (∀t ∈ p.compactSets i, ∀ᶠ z in 𝓝 (a, t), d (z.1, DiffeomorphismFamily.act (C a i) z.2) =
           C z.1 i z.2.1 z.2.2 - C a i z.2.1 z.2.2) ∧
   ∀j ≠ i, ∀ᶠ z in 𝓝ˢ (p.compactSets j), ∀r, d (r, DiffeomorphismFamily.act (C a j) z) = 0 := by
 let A := fun i => DiffeomorphismFamily.act (C a i)
 obtain ⟨g, l, m⟩ :=
   LocallyInvertible.exists_inverse_near_compact (p.compact i) (h.initial.locallyInvertible i)
     (h.initial.inj i)
 let Q := fun i => A i '' p.compactSets i
 let f := fun z : R×(J×E) => C z.1 i z.2.1 z.2.2 - C a i z.2.1 z.2.2
 let k := fun z : R×(J×E) => f (z.1, z.2.1, (g z.2).2)
 let U := {z:R×(J×E)| ContDiffAt ℝ ∞ k z ∧ k z ∈ p.directions z.2.1 ∧ z.2∈p.region ∧ (∀j≠i,z.2∉Q j)}

 have p0 : U∈𝓝ˢ ({a}×ˢ Q i) := by
   let := FiniteDimensional.complete ℝ (J×E)
   apply eventually_nhdsSet_iff.mpr
   rintro ⟨_, _⟩ ⟨ha, y, u, hy⟩
   simp only at ha hy

   rw [show _ = a from ha, ←hy]
   let b := A i y
   have bp : b ∈ Q i := mem_image_of_mem _ u
   have f0 : LocallyInvertible g b := (eventually_nhdsSet_iff.mp m b bp).self_of_nhds
   let w := fun z : R×(J×E) => (z.1, z.2.1, (g z.2).2)
   have e : SmoothNear w (a, b) := by
      filter_upwards [continuousAt_snd.eventually f0.smoothNear] with z g
      exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (g.comp _ contDiffAt_snd).snd)
   have e0 : w (a, b) = (a, y) := by
      unfold w
      rw [(show g (A i y) = y from (eventually_nhdsSet_iff.mp l y u).self_of_nhds)]
      rfl
   have n := e.self_of_nhds.continuousAt
   rw [ContinuousAt, e0] at n
   have l0 : ∀ᶠ z in 𝓝 b, ∀j, j ≠ i→z ∉ Q j := by
      apply eventually_all.mpr
      intro j;by_cases he : j = i
      · exact Eventually.of_forall fun _ l => (l he).elim
      exact ((h.initial.compact_image j).isClosed.isOpen_compl.eventually_mem
         (Set.disjoint_left.mp (h.initial.pairwise_disjoint (Ne.symm he)) bp)).mono fun _ x _ => x

   have t0 := h.smooth i y u
   have j0 : SmoothNear f (a, y) := by
      have u : ContinuousAt (fun z : R×(J×E) => (a, z.2)) (a, y) :=
        continuousAt_const.prodMk continuousAt_snd
      filter_upwards [t0, u.eventually t0] with x e v
      exact e.sub (v.comp (f := fun z : R×(J×E) => (a, z.2)) _
          (contDiffAt_const.prodMk contDiffAt_snd))
   filter_upwards [n.eventually (h.tangent i y u),
     n.eventually j0, e, continuousAt_snd.eventually l0,
     continuousAt_snd.eventually (p.isOpen.eventually_mem (h.initial.mapsTo_region i bp))]
      with z i j c t v
   exact ⟨j.comp z c, i, v, t⟩
 obtain ⟨d, L, t, g0, b, r, s, w⟩ :=
   exists_cutoff (isCompact_singleton.prod (h.initial.compact_image i)) p0
 refine ⟨_, _, r.image continuous_snd, fun _ m => ?_, smooth_cutoff t r.isClosed w
     (fun _ m => (s m).1),
       fun u x e => ?_, ?_, ?_, ?_, ?_⟩
 · obtain ⟨_, u, rfl⟩ := m; exact (s u).2.2.1
 · rw [w _ (fun y => e (mem_image_of_mem _ y)), zero_smul]
 · intro x; unfold k f;dsimp;rw [sub_self, smul_zero]
 · intro r x; by_cases h : (r, x) ∈ L
   · exact (p.directions _).smul_mem _ (s h).2.1
   rw [w _ h, zero_smul];exact (p.directions _).zero_mem

 · intro y m
   have c := (h.initial.locallyInvertible i y m).smoothNear.self_of_nhds.continuousAt
   have j : ContinuousAt (fun z : R×(J×E) => (z.1, A i z.2)) (a, y) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (x := (a, y)) (g := A i) c continuousAt_snd)
   filter_upwards [j.eventually (eventually_nhdsSet_iff.mp b (a, A i y) ⟨rfl,
           mem_image_of_mem _ m⟩),
     continuousAt_snd.eventually (eventually_nhdsSet_iff.mp l y m)] with z v e
   show d (z.1, A i z.2) • _ = _
   rw [v, one_smul]; unfold k
   dsimp
   rw [e]
   rfl
 intro j e
 apply eventually_nhdsSet_iff.mpr
 intro y m
 have u : A j y ∉ Prod.snd '' L := by
   rintro ⟨z, t, q⟩
   exact (s t).2.2.2 j e (q.symm ▸ mem_image_of_mem _ m)
 filter_upwards [(h.initial.locallyInvertible j y m).smoothNear.self_of_nhds.continuousAt.eventually
     ((r.image continuous_snd).isClosed.isOpen_compl.eventually_mem u)]
    with x w0 a
 rw [w _ (fun y => w0 (mem_image_of_mem _ y)), zero_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
lemma diffeomorphismFamily_of {f : J→E→E} (h : SmoothInvertible (DiffeomorphismFamily.act f)) :
    DiffeomorphismFamily f := by
 refine ⟨fun j => ?_, h.smooth.snd⟩
 let l := fun y : E => (j, y)
 have u(f : J→E→E) : DiffeomorphismFamily.act f ∘ l = fun z => (j, f j z) := rfl
 refine ⟨(h.smooth.snd).comp (contDiff_const.prodMk contDiff_id),
    ⟨fun x y e => congrArg Prod.snd (h.bijective.1
         (show DiffeomorphismFamily.act f (j, x) = DiffeomorphismFamily.act f (j, y) from Prod.ext rfl e)), fun y => ?_⟩, ?_⟩
 · obtain ⟨⟨i, x⟩, g⟩ := h.bijective.2 (j, y)
   have u : i = j := congrArg Prod.fst g
   subst i; exact ⟨_, congrArg Prod.snd g⟩
 intro x v
 obtain ⟨⟨b, w⟩, e⟩ := h.surjective_fderiv (j, x) (0, v)
 rw [show DiffeomorphismFamily.act f = fun z : J×E => (z.1, Function.uncurry f z) from rfl,
    (hasFDerivAt_fst.prodMk
       (show DifferentiableAt ℝ (Function.uncurry f) (j, x) from
        h.smooth.snd.differentiable (by simp) _).hasFDerivAt).fderiv] at e

 have z : b = 0 := congrArg Prod.fst e; subst b
 refine ⟨_, (DFunLike.congr_fun (fiberDeriv_eq (show DifferentiableAt ℝ (Function.uncurry f) (j, x)
     from h.smooth.snd.differentiable (by simp) _)) w).trans (congrArg Prod.snd e)⟩

theorem LocalIsotopy.lift (h : LocalIsotopy p C a) :
    ∀ᶠ t in 𝓝 a, AmbientlyRelated p (C a) (C t) := by
 choose L d k g c z b v u o using h.bump
 let U := iUnion L
 let D := fun t=>∑i, d i t
 let G := fun t : R×(J×E) => ((0 : J), D t)
 have r (x : J×E) (j : x ∉ U) (q : R) : D (q, x) = 0 := Finset.sum_eq_zero
   fun i _ => z i q _ fun m => j (mem_iUnion.mpr ⟨_, m⟩)
 have w : ∀ᶠ t in 𝓝 a, SmoothInvertible (fun y => y+G (t, y)) := SmoothInvertible.supported
     (contDiff_const.prodMk (ContDiff.sum fun i _ => c i))
     (fun x => Prod.ext rfl (Finset.sum_eq_zero fun i _ => b i x))
     (K := U) (isCompact_iUnion k)
     fun t x j => Prod.ext rfl (r x j t)

 have h0 : ∀ᶠ t in 𝓝 a, ∀i, ∀ᶠ x in 𝓝ˢ (p.compactSets i),
    d i (t, DiffeomorphismFamily.act (C a i) x) = C t i x.1 x.2-C a i x.1 x.2 := by
    rw [eventually_all]
    intro i
    obtain ⟨S, hS, T, hT, q⟩ := exists_product_neighborhood isCompact_singleton (p.compact i)
        (P := fun z => d i (z.1, DiffeomorphismFamily.act (C a i) z.2) = C z.1 i z.2.1 z.2.2-C a i z.2.1 z.2.2)
        (fun x (t : x ∈ ({a} : Set R)) => by rw [show x = a from t];exact u i)
    filter_upwards [nhds_le_nhdsSet (mem_singleton a) hS] with a ha
    filter_upwards [hT] with y hy
    exact q _ ha _ hy
 filter_upwards [w, h0] with t i t0
 refine ⟨fun j x => x+D (t, j, x), ⟨U, isCompact_iUnion k, iUnion_subset g, ?_,
       diffeomorphismFamily_of ?_, ?_⟩, ?_⟩
 · intro y e
   exact add_eq_left.mpr (r y e t)
 · convert i using 1
   funext y; exact Prod.ext (add_zero y.1).symm rfl
 · intro j x
   rw [add_sub_cancel_left]
   exact Submodule.sum_mem _ fun i _ => v i t (j, x)
 intro j

 have n0 :
     ∀ᶠ x in 𝓝ˢ (p.compactSets j), ∀m, j ≠ m→d m (t, DiffeomorphismFamily.act (C a j) x) = 0 := by
   rw [eventually_all]
   intro m;by_cases e : j = m
   · exact Eventually.of_forall fun _ i => (i e).elim
   exact (o m j e).mono fun _ q _ => q t
 filter_upwards [t0 j, n0] with y e n
 show C a j y.1 y.2+D (t, DiffeomorphismFamily.act (C a j) y) = _
 unfold D;rw [Fintype.sum_eq_single j (fun m u => n _ (Ne.symm u)), e]
 abel

theorem connect {I : Set R} (q : IsPreconnected I) (h : ∀s ∈ I, LocalIsotopy p C s) {s t}
    (i : s ∈ I) (j : t ∈ I) :
    AmbientlyRelated p (C s) (C t) := by

 let U := {x|AmbientlyRelated p (C s) (C x)}
 have r : I ⊆ interior U ∪ interior Uᶜ := fun x e => by
   by_cases k : x ∈ U
   · exact .inl (mem_interior_iff_mem_nhds.mpr (((h x e).lift).mono fun _ b =>
       AmbientlyRelated.trans k b))
   exact .inr (mem_interior_iff_mem_nhds.mpr (((h x e).lift).mono fun _ b t =>
       k (AmbientlyRelated.trans t b.symm)))
 have u : s ∈ U := (h s i).lift.self_of_nhds
 apply (q.subset_left_of_subset_union ?_ ?_ ?_ r ?_) j |> interior_subset
 · exact isOpen_interior
 · exact isOpen_interior
 · exact (disjoint_compl_right).mono interior_subset interior_subset
 exact ⟨_, i, (r i).resolve_right fun p => interior_subset p u⟩

end IsotopyExtension

end

end OAI.Geometry.Skein.Projection
