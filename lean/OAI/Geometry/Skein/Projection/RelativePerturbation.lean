import OAI.Geometry.Skein.Projection.ResolvedMaps

/-!
Perturb a family of framed movies to make its endpoints generic while fixing a prescribed closed
region.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {a b : ℝ} {B : Set ℝ} {σ : ℝ→FramedSurface}

lemma compact_totalSlab
  (c : IsCompact B)
  (j:∀p∈B,RegularSlab σ p a b) : IsCompact {w:ℝ×SpaceTime|w.1∈B∧w.2∈(σ w.1).slab a b}:=
 (UpperCompactAt.around (Y := ℝ) (s := fun x => (σ x.2).slab a b)
   (p := 0) c fun _ y => UpperCompactAt.back (s := fun z => (σ z).slab a b) Prod.snd continuousAt_snd (j _ y).compact_slab).compact

open GenericProjection GenericProjection.FiberFamily GenericProjection.FiberFamily.IncidenceBounds
  Function GenericSlices
variable {S : Set ℝ}

structure GenericEndpoints (D : Set ℝ) (W : ℝ→FramedSurface) : Prop where
 busy(p)(m : p ∈ unitSegment) : (W p).projectableSlice 0
 white(i : ℚ)(m : (i : ℝ) ∈ unitSegment) : (W i).genericSlice 0
 pale(i : ℚ)(m : (i : ℝ) ∈ unitSegment)(j)(l : j ∈ D) :
     RegularFiber ((W i).slice 0).curve j

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {ν : SpaceTime→Submodule ℝ Θ} {u : FiberFamily SpaceTime parameters Θ}

def badEndpoint (S : Set ℝ) (u : FiberFamily SpaceTime parameters Θ) (i : ℚ) (t : Θ) : Prop :=
  (∃x, Nongeneric u ((i, 0), x) t) ∨ (∃x ∈ S, Singular u ((i, 0), x) t)

lemma LowerDimensional.badEndpointSet (k : S.Countable) (h : u.IncidenceBounds ν) :
 GenericProjection.LowerDimensional {θ|∃i, badEndpoint S u i θ}:=by
 have : Countable S := k
 have y(i:ℚ): GenericProjection.LowerDimensional {θ| badEndpoint S u i θ}:=by
    have a: GenericProjection.LowerDimensional {θ | ∃x,Nongeneric u ((i,0),x) θ}:=by
       apply ((h.nongeneric_bound.along (fun x : ℝ => (((i : ℝ), 0), x))
             (by fun_prop)).lowerDimensional (by simp)).mono
       rintro θ ⟨x, d, q⟩
       obtain ⟨w, l, _, p⟩ := by_contra (p := Tagged u.nongeneric u (((i : ℝ), 0), x) θ 4)
          fun r => q (h.generic_of_avoidance d r)
       exact ⟨x, w, p, l.trans (by decide)⟩
    have b(x:S): GenericProjection.LowerDimensional {θ|Singular u (((i:ℝ),0),x.val) θ}:=by
       apply ((h.singular_bound.along (fun _ : Fin 0→ℝ => (((i : ℝ), 0), x.val))
             (by fun_prop)).lowerDimensional (by simp)).mono
       rintro θ ⟨d, q⟩
       obtain ⟨w, l, _, p⟩ := by_contra (p := Tagged u.singular u (((i : ℝ), 0), x.val) θ 2)
             fun r => q (h.regular_of_avoidance d r)
       exact ⟨0, w, p, l.trans (by decide)⟩
    refine (a.union (LowerDimensional.all b)).mono ?_
    rintro θ (v|⟨x,z,m⟩)
    · exact .inl v
    exact .inr (mem_iUnion.mpr ⟨⟨_, z⟩, m⟩)

 exact (LowerDimensional.all y).mono (fun _ m => mem_iUnion.mpr m)

variable {g : ℝ×SpaceTime→ℝ} {q : PerturbationFamily SpaceTime Θ SpaceTime} {θ : Θ}

omit [FiniteDimensional ℝ Θ] in
lemma GenericEndpoints.make
 (n : ContDiff ℝ ∞ g) (e : InterpolatesPolynomials q 23)
 (f : ∀p ∈ unitSegment, RegularSlice (perturbedMovie σ q g θ) p 0)
 (l : ∀p ∈ unitSegment, ∀ᶠ t in 𝓝 0, ∀x, (sliceEmbedding σ g).Active q ((p, t), x) θ)
 (b : frequentlyGeneric (sliceEmbedding σ g) q θ)
 (v:¬∃i, badEndpoint S ((sliceEmbedding σ g).fiberFamily q) i θ) :
 GenericEndpoints S (perturbedMovie σ q g θ) := by
 let y := (sliceEmbedding σ g).fiberFamily q
 have m(i : ℚ)(h : (i : ℝ) ∈ unitSegment)(x) :
     ((perturbedMovie σ q g θ i).slice 0).GenericAt x := by
    exact by_contra fun j =>
      v ⟨i, .inl ⟨x, (l _ h).self_of_nhds x, by rw[locally_projectable n e];exact j⟩⟩
 refine ⟨fun _ h => (GenericSlices.visible n e b (f _ h) (l _ h)).1, m, fun i h j s => ?_⟩
 have w:¬Singular y (((i : ℝ), 0), j) θ := fun k => v ⟨_, .inr ⟨_, s, k⟩⟩
 have ⟨r, c⟩ := by_contra (fun k => w ⟨(l _ h).self_of_nhds j, k⟩)
 dsimp only [y] at r c
 rw [locally_projectable n e] at r c

 obtain ⟨_, _, d⟩ := ((f _ h).genericFiberAt _ (m i h j)).regular_branches r c
 exact ⟨_, _, d.eventually_sorted.self_of_nhds.1⟩

variable {K : Set Space}

lemma RegularSlab.shift {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
   {σ : J→FramedSurface}{p : J}
    {f : J→SpaceTime→SpaceTime}
 (h : RegularSlab σ p a b) (n : ContDiff ℝ ∞ (uncurry f)) (m : SmoothInvertible (f p))
 (s : ∀e : SpaceTime, e.1 ∉ Ioo a b→ f p e = e)
 (c : ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, ∀e : SpaceTime, e.2 ∉ K→ f q e = e) :
 RegularSlab (fun j => (σ j).pullback (f j)) p a b := by

 have w (e : SpaceTime) (d : e.1 ∈ Icc a b) : (f p e).1 ∈ Icc a b := by
   by_contra b
   have z := s (f p e) (fun i => b (Ioo_subset_Icc_self i))
   exact b ((m.bijective.1 z).symm ▸ d)
 refine fun t g => (RegularSlice.of_framedLocus ?_ ?_)
 · intro v
   exact ((h _ (w (t, v) g)).framedLocus _).pullback
      (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun _ => n.contDiffAt) (m.surjective_fderiv _)
 · obtain ⟨K, k, l⟩ := c
   obtain ⟨H, u, r⟩ := (h t g).upperCompact.locally_compact_bound
   refine ⟨K∪H, k.union u, ((continuousAt_fst (p := (p, t))|>.eventually l).and r).mono ?_⟩
   rintro ⟨z, y⟩ ⟨q, x⟩ v e
   by_cases d : v ∈ K
   · exact .inl d
   exact Or.inr (x (by

      change f z (y, v) ∈ (σ z).support at e
      rw [q _ d] at e
      exact e))

/-- `GenericProjection` perturb E, avoiding closed barrier K. -/
lemma perturb_relative (c : S.Countable)
 (h : ∀p ∈ unitSegment, RegularSlab σ p a b)
 (v : 0 ∈ Ioo a b) (k : IsClosed K)
 (y : ∀p ∈ unitSegment, Disjoint K ((σ p).slice 0).support) :
 ∃f : ℝ→SpaceTime→SpaceTime, GenericEndpoints S (fun p => (σ p).pullback (f p)) ∧
    (∀p ∈ unitSegment, RegularSlab (fun p => (σ p).pullback (f p)) p a b) ∧
    (∀p ∈ unitSegment, SmoothInvertible (f p)) ∧
    (∀p z, z.2 ∈ K ∨ z.1 ∉ Ioo a (b/2) → f p z = z) := by
 let A:Set SpaceTime:={z| z.2∉K ∧ z.1∈ Ioo a (b/2)}
 have o : IsOpen A :=
   (k.isOpen_compl.preimage continuous_snd).inter (isOpen_Ioo.preimage continuous_fst)
 let D:= {w:ℝ×SpaceTime|w.1∈unitSegment∧w.2∈(σ w.1).slab a b}

 obtain ⟨g, n, j, d, l, _⟩ := cutoff (K := D) (compact_totalSlab isCompact_Icc h)
    (o.preimage (Y := SpaceTime) (f := Prod.snd) continuous_snd)
 obtain ⟨Ω, _, _, _, q, i⟩ :=
   InterpolatesPolynomials.exists_polynomial_family SpaceTime SpaceTime 23
 obtain ⟨θ, ⟨F, B⟩, u⟩ := (((mem_closure_iff_frequently.mp
     (((GenericSlices.frequently_generic σ n i).union (LowerDimensional.badEndpointSet c ((smoothEmbedding n).incidenceBounds i))).dense 0)).mono
       (show ∀z, z ∈ _ → frequentlyGeneric (sliceEmbedding σ g) q z∧¬∃i, badEndpoint S ((sliceEmbedding σ g).fiberFamily q) i z from
         fun z r => ⟨by_contra fun v => r (.inl v), fun v => r (.inr v)⟩)).and_eventually (eventually_invertible_perturb (I := unitSegment) isCompact_Icc i n l)).exists

 let f := fun p => perturb q g p θ
 let L := (Prod.snd ∘ Prod.snd) '' (closure (support g))
 have l' : IsCompact L := l.image continuous_snd.snd
 have m(p x)(i : x.2 ∉ L) : f p x = x := perturb_eq_self q
   (by_contra fun y=>i (mem_image_of_mem _ (subset_closure <| mem_support.mpr y))) θ

 have inactive(p z)(r : z.2 ∈ K ∨ z.1 ∉ Ioo a (b/2)) : f p z = z := perturb_eq_self q
  (by_contra fun w => r.elim (d (mem_support.mpr w)).1 (fun m => m (d (mem_support.mpr w)).2)) θ

 have half : Ioo a (b/2) ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (half_le_self v.2.le)
 have layer : ∀p ∈ unitSegment, RegularSlab (perturbedMovie σ q g θ) p a b := fun p r =>
    RegularSlab.shift (h p r) ((smooth_perturb i n).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
     (u p r) (fun _ w => inactive _ _ (.inr fun e => w (half e)))
       ⟨L, l', Eventually.of_forall m⟩
 refine ⟨f, GenericEndpoints.make n i (fun _ e => layer _ e _ (Ioo_subset_Icc_self v)) ?_ F B,
   layer, u, inactive⟩
 intro p e
 filter_upwards [isOpen_Ioo.eventually_mem (show 0 ∈ Ioo a (b/2) from
     ⟨v.1, half_pos v.2⟩),
   (continuousAt_const.prodMk continuousAt_id).eventually
     ((h p e 0 (Ioo_subset_Icc_self v)).upperCompact.eventually_subset k.isOpen_compl
      (Set.disjoint_left.mp (y _ e).symm))] with t a0 r x z mem

 let G := f p (t, x, z)
 have b0 : G.1 ∈ Ioo a b := by
    by_contra h
    have e :=
      (u p e).bijective.1 (show f p G = f p (t, x, z) from inactive _ G (.inr fun v => h (half v)))
    exact h (e.symm ▸ half a0)
 refine ⟨?_, FramedLocus.opens _ ?_ mem⟩
 · intro h
   have n : (t, x, z) ∈ (σ p).support := by
     change f p (t, x, z) ∈ (σ p).support at mem
     rwa[show f p (t, x, z) = _ from perturb_eq_self q h θ] at mem
   exact j (show (p, t, x, z) ∈ D∩ Prod.snd ⁻¹' A from ⟨⟨e, Ioo_subset_Icc_self (half a0), n⟩, r n,
         a0⟩) h
 exact (h _ e _ (Ioo_subset_Icc_self b0)).framedLocus _ |>.pull (r := fun y : parameters => y.1.1)
    (p := ((p, t), x)) (Eventually.of_forall fun _ => contDiffAt_fst.fst)

end

end OAI.Geometry.Skein.Projection
