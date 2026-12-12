import OAI.Geometry.Skein.TangleMovie.ElementaryMaps
import OAI.Geometry.Skein.TangleMovie.RegularEnds
import OAI.Geometry.Skein.TangleMovie.Subdivision

/-!
Bounded horizontal support permits generic perturbations of a movie with regular ends while
preserving the prescribed seams.
-/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open scoped RegularEndTransfer

transfer_to_regular_ends Projection.RegularSlice.projectableSlice => RegularSlice.projectableSlice
transfer_to_regular_ends Projection.RegularSlice.countable_fiber => RegularSlice.countable_fiber
transfer_to_regular_ends Projection.FramedSurface.genericMovie => genericMovie

noncomputable section

open Projection.GenericProjection Projection.GenericProjection.FiberFamily
  Projection.GenericProjection.FiberFamily.IncidenceBounds
open Projection.GenericSlices

section
variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {g : ℝ×SpaceTime→ℝ} {σ : ℝ→FramedSurface} {p t : ℝ}
variable {q : PerturbationFamily SpaceTime Θ SpaceTime} {θ : Θ}

lemma projectable_of_perturbation (n : ContDiff ℝ ∞ g) (i : InterpolatesPolynomials q 23)
   (b : frequentlyGeneric (sliceEmbedding σ g) q θ)
   (h : RegularEnds.RegularSlice (perturbedMovie σ q g θ) p t)
   (a : ∀ᶠ w in 𝓝 t, ∀x, (sliceEmbedding σ g).Active q ((p, w), x) θ ∨
                RegularFiber ((perturbedMovie σ q g θ p).slice w).curve x) :
    ProjectableTime (perturbedMovie σ q g θ p) t := by
 have m := (b.1 p t).and_eventually (eventually_nhdsWithin_of_eventually_nhds a)
 let u := ((sliceEmbedding σ g).fiberFamily q)
 refine ⟨fun _ _ => ⟨fun x _ => (b.2.1 (p, t) x).mono ?_, fun x _ => ?_, fun x _ => ?_⟩, m.mono ?_⟩
 · intro v y
   have w:¬ Singular u ((p, t), v) θ := y
   obtain n'|b:=a.self_of_nhds v
   · have L := by_contra (fun k => w ⟨n', k⟩)
     unfold u at L; rw [locally_projectable n i] at L
     obtain ⟨A, r, c⟩ :=
       (h.genericFiberAt v (FramedCurve.generic_of_regular _ _ L.1 L.2)).regular_branches L.1 L.2
     exact ⟨_, _, c.eventually_sorted.self_of_nhds.1⟩
   exact b

 · apply h.countable_fiber
   obtain n'|b:=a.self_of_nhds x
   · have j:{z∈u.fiber ((p,t),x) θ | vx (u.conormal ((p,t),x) θ z)=0}.Countable:=
      by_contra fun k => b.2.2 ⟨((p, t), x), n', .inr k⟩
     unfold FiberFamily.fiber FiberFamily.conormal u at j
     rw [locally_projectable n i] at j
     exact j
   obtain ⟨d, f, b⟩ := b
   exact (b.range_eq_fiber ▸ countable_range f : (OAI.Geometry.Skein.Projection.OrientedCurve.fiber _ _).Countable).mono
     inter_subset_left
 · intro y v
   obtain e|c:=a.self_of_nhds x
   · refine Projection.visible _ fun ⟨j₂, j₁⟩ => b.2.2 ⟨((p, t), x), e,
       .inl ⟨_, y, ⟨⟨e, v, rfl⟩, ?_, ?_⟩⟩⟩
     · unfold FiberFamily.conormal;rw [locally_projectable n i];exact j₁
     unfold FiberFamily.conormal;rw [locally_projectable n i];exact j₂
   refine Projection.visible _ fun ⟨j, _⟩ => (regularFiber_params c).1 _ v ?_
   have j : ((perturbedMovie σ q g θ p).slice t).conormal (x, y) e₃ = 0 := j
   simp [vx, j, det]
 rintro s ⟨w, y⟩ x
 obtain j|c:=y x
 · exact by_contra fun f => w ⟨x, j, by rw [locally_projectable n i]; exact f⟩
 exact FramedCurve.generic_of_regular _ _ (regularFiber_params c).1 (regularFiber_params c).2

end

variable {a b : ℝ} {B : Set ℝ} {σ : ℝ→FramedSurface} {U : Set TransversePlane}

lemma exists_regular_tails {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {σ : J→FramedSurface} {K : Set (J×ℝ)} (k : IsCompact K)
    (h : ∀w ∈ K, RegularEnds.RegularSlice σ w.1 w.2) :
    ∃ R, ∀ w∈K, ∀ x:ℝ, R≤|x| → RegularFiber ((σ w.1).slice w.2).curve x:=by
  let D w R:= ∀ x:ℝ,R≤|x| → RegularFiber ((σ (Prod.fst w)).slice (Prod.snd w)).curve x

  have a (w : J×ℝ) : ∃R, w ∈ K → ∀ᶠ y in 𝓝 w, D y R := by
     by_cases m : w ∈ K
     · exact (h w m).regular_ends.imp (fun _ e _ => e)
     exact ⟨0, m.elim⟩
  choose R g using a
  obtain ⟨T,-,e⟩:=k.elim_nhds_subcover (fun z=>{y|D y (R z)}) g

  obtain ⟨C, c⟩ : BddAbove (R '' T) := (T.finite_toSet.image R).bddAbove
  refine ⟨C, fun z i x t => ?_⟩
  obtain ⟨w, u, m⟩ := mem_iUnion₂.mp (e i)
  exact m x ((c ⟨_, u, rfl⟩).trans t)

lemma deriv_eq_id_of_vanishing {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g : ℝ×SpaceTime→ℝ} {q : PerturbationFamily SpaceTime Θ SpaceTime} {p : ℝ} {x : SpaceTime}
    (n : ContDiff ℝ ∞ g) (i : InterpolatesPolynomials q 23)
    (z : g (p, x) = 0)
    (d : ∀ w, 0 ≤ g w)
    (θ : Θ) :
    fderiv ℝ (perturb q g p θ) x = .id ℝ SpaceTime := by
  have c : ContDiff ℝ ∞ _ := n.comp (f := fun v => (p, v)) (contDiff_const.prodMk contDiff_id)
  have v := IsLocalMin.fderiv_eq_zero (f := g ∘ Prod.mk p) (a := x)
    (Eventually.of_forall fun u => show g (p, x) ≤ g (p, u) by rw [z];exact d _)

  erw [((hasFDerivAt_id x).add ((c.differentiable (by simp) x).hasFDerivAt.smul
      ((i.smooth.comp (f := fun v => (v, θ)) (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) x).hasFDerivAt)).fderiv,v]
  simp [z]

structure AdmissiblePerturbation (B : Set ℝ) (σ : ℝ→FramedSurface) (U : Set TransversePlane)
    (a b : ℝ)
    (f : ℝ→SpaceTime→SpaceTime) : Prop where
 smooth : ContDiff ℝ ∞ (uncurry f)
 invertible(p : ℝ)(h : p ∈ B) : SmoothInvertible (f p)
 fixedOutside(p : ℝ)(e : SpaceTime)(h : (p, e.1) ∉ U) : f p e = e
 compact_support : ∃K : Set Space, IsCompact K ∧ ∀p e, e.2 ∉ K→f p e = e
 regularMovie(p : ℝ)(h : p ∈ B) : RegularEnds.RegularMovie (fun z => (σ z).pullback (f z)) p a b

structure GenericPerturbation (B : Set ℝ) (σ : ℝ→FramedSurface) (U : Set TransversePlane) (a b : ℝ)
    (f : ℝ→SpaceTime→SpaceTime) : Prop extends RegularEnds.AdmissiblePerturbation B σ U a b f where
 projectableTime (p : ℝ) (h : p ∈ B) (w : ℝ) (k : (p, w) ∈ U) : ProjectableTime ((σ p).pullback (f p)) w

lemma exists_genericPerturbation
 (c : IsCompact B)
 (j : ∀p ∈ B, RegularEnds.RegularMovie σ p a b)
 (u : IsOpen U)
 (e : U ⊆ Prod.snd ⁻¹' Ioo a b) :
 ∃(Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ) (_ : FiniteDimensional ℝ Θ),

  ∃f : Θ→ℝ→SpaceTime→SpaceTime, ContDiff ℝ ∞ (fun x : (Θ×ℝ)×SpaceTime => f x.1.1 x.1.2 x.2)
   ∧ f 0 = (fun _ v => v)
   ∧ (∃K : Set Space, IsCompact K ∧ ∀θ p v, v.2 ∉ K→ f θ p v = v)
   ∧ (∀ᶠ θ in 𝓝 (0 : Θ), RegularEnds.AdmissiblePerturbation B σ U a b (f θ))
   ∧ ∃ᶠ θ in 𝓝 (0 : Θ), RegularEnds.GenericPerturbation B σ U a b (f θ) := by
 obtain ⟨R, yers⟩ :=
   exists_regular_tails (σ := σ) (c.prod (show IsCompact (Icc a b) from isCompact_Icc)) fun w
     y => (j _ y.1).regularSlab _ y.2
 let D:Set (ℝ×SpaceTime):={x|x.1∈B ∧ x.2∈ (σ x.1).rectangle a b (-R) R}
 have k : IsCompact D :=
   (UpperCompactAt.around (Y := ℝ) (s := fun x => (σ x.2).rectangle a b (-R) R)
   (p := 0) c fun x y => UpperCompactAt.back (s := fun z => (σ z).rectangle a b (-R) R) Prod.snd continuousAt_snd (j x y).regularSlab.compact_rectangle).compact
 let A: Set (ℝ×SpaceTime):= {x| (x.1,x.2.1)∈U ∧ x.2.2.1 ∈ Ioo (-R) R}
 obtain ⟨g, n, v, t, l, ub⟩ := cutoff k (show IsOpen A from (u.preimage
     (continuous_fst.prodMk continuous_snd.fst)).inter (isOpen_Ioo.preimage continuous_snd.snd.fst))
 obtain ⟨Θ, _, _, _, q, i⟩ :=
   InterpolatesPolynomials.exists_polynomial_family SpaceTime SpaceTime 23
 let f := fun θ p => perturb q g p θ
 let L := (Prod.snd ∘ Prod.snd) '' (closure (support g))
 have l' : IsCompact L := l.image continuous_snd.snd
 have d(θ p x)(m : x.2 ∉ L) : f θ p x = x := perturb_eq_self q
   (by_contra fun y=>m (mem_image_of_mem _ (subset_closure <| mem_support.mpr y))) θ

 have p(θ p)(x : SpaceTime) (m : (p, x.1) ∉ U) : f θ p x = x := perturb_eq_self q
   (by_contra fun y => m (t (mem_support.mpr y)).1) θ
 have event : ∀ᶠ θ in 𝓝 (0 : Θ), RegularEnds.AdmissiblePerturbation B σ U a b (f θ) := by
   filter_upwards [eventually_invertible_perturb c i n l] with θ w
   have o := (smooth_perturb i n).comp (f := fun z : ℝ×SpaceTime => ((z.1, θ), z.2))
     ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
   exact ⟨o, w, p θ, ⟨L, l', d θ⟩, fun x y => (j x y).pullback_spatial
       o (w x y) (fun z b => p θ _ _ (fun m => b (e m))) ⟨L, l', Eventually.of_forall (d θ)⟩⟩
 refine ⟨Θ, _, _, inferInstance, f, (smooth_perturb i n).comp
      ((contDiff_fst.snd.prodMk contDiff_fst.fst).prodMk contDiff_snd),
      funext fun z => perturb_zero .., ⟨L, l', d⟩, event, ?_⟩
 have h : ∃ᶠ θ in 𝓝 (0 : Θ), frequentlyGeneric (sliceEmbedding σ g) q θ :=
    ((mem_closure_iff_frequently.mp ((GenericSlices.frequently_generic σ n i).dense 0))).mono fun _ w => not_not.mp w
 refine (h.and_eventually event).mono ?_
 rintro θ ⟨k, dθ⟩
 refine ⟨dθ, fun x y w m => projectable_of_perturbation n i k
    ((dθ.regularMovie x y).regularSlab _ (Ioo_subset_Icc_self (e m))) ?_⟩
 filter_upwards [((continuousAt_const (x := w)).prodMk continuousAt_id).eventually
    (u.eventually_mem m)] with z hza v'
 by_cases nn : v' ∈ Ioo (-R) R
 case neg =>
   right
   replace nn: R≤|v'|:=le_of_not_gt (by rwa [abs_lt])
   refine regularFiber_of_fixed (yers ((x, z)) ⟨y, Ioo_subset_Icc_self (e hza)⟩ v' nn) ?_
   intro v
   have o : g (x, z, v', v) = 0 := by_contra fun d => nn.not_gt (abs_lt.mpr (t d).2)
   exact ⟨perturb_eq_self q o _, deriv_eq_id_of_vanishing n i o ub _⟩
 left
 intro E mem

 let r : SpaceTime := f θ x (z, v', E)
 have h : r.1 ∈ Ioo a b := by
   by_contra w
   have o := p θ x r (fun i => w (e i))
   have k : r = (z, v', E) := (dθ.invertible x y).bijective.1 o
   rw [k] at w
   exact w (e hza)
 refine ⟨?_, FramedLocus.opens _ ?_ mem⟩
 · intro none
   have m : f θ x (z, v', E) = (z, v', E) := perturb_eq_self q none θ
   exact v (show (x, z, v', E) ∈ D∩A from ⟨⟨y, ⟨Ioo_subset_Icc_self (e hza), m ▸
     show f θ x (z, v', E) ∈ (σ x).support from mem⟩, Ioo_subset_Icc_self nn⟩, hza, nn⟩) none
 exact ((j x y).regularSlab _ (Ioo_subset_Icc_self h)).framedLocus r.2 |>.pull
    (r := fun z : parameters => z.1.1) (p := ((x, z), v')) (Eventually.of_forall fun _ => contDiffAt_fst.fst)

regular_end_substitution Projection.exists_genericPerturbation =>
  RegularEnds.exists_genericPerturbation
regular_end_substitution Projection.AdmissiblePerturbation => RegularEnds.AdmissiblePerturbation
regular_end_substitution Projection.AdmissiblePerturbation.smooth =>
  RegularEnds.AdmissiblePerturbation.smooth
regular_end_substitution Projection.AdmissiblePerturbation.invertible =>
  RegularEnds.AdmissiblePerturbation.invertible
regular_end_substitution Projection.AdmissiblePerturbation.fixedOutside =>
  RegularEnds.AdmissiblePerturbation.fixedOutside
regular_end_substitution Projection.AdmissiblePerturbation.uniformSupport =>
  RegularEnds.AdmissiblePerturbation.compact_support
regular_end_substitution Projection.AdmissiblePerturbation.regularMovie =>
  RegularEnds.AdmissiblePerturbation.regularMovie
regular_end_substitution Projection.GenericPerturbation => RegularEnds.GenericPerturbation
regular_end_substitution Projection.GenericPerturbation.projectableTime =>
  RegularEnds.GenericPerturbation.projectableTime
regular_end_substitution Projection.GenericPerturbation.toAdmissiblePerturbation =>
  RegularEnds.GenericPerturbation.toAdmissiblePerturbation

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

open Set Filter Function
open scoped Classical _root_.Topology ContDiff Matrix

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Projection

open scoped RegularEndTransfer

structure RegularSides (W : FramedSurface) (a b l r : ℝ) : Prop where
    regular : RegularEnds.AdmissibleMovie W a b
    width_pos : l < r
    left : W.regularSide a b l
    right : W.regularSide a b r

regular_end_substitution Equivariant.RegularSides => RegularEnds.RegularSides
regular_end_substitution Equivariant.RegularSides.mk => RegularEnds.RegularSides.mk
regular_end_substitution Equivariant.RegularSides.regular => RegularEnds.RegularSides.regular
regular_end_substitution Equivariant.RegularSides.width_pos => RegularEnds.RegularSides.width_pos
regular_end_substitution Equivariant.RegularSides.left => RegularEnds.RegularSides.left
regular_end_substitution Equivariant.RegularSides.right => RegularEnds.RegularSides.right

def deformationFamily (a b l r : ℝ) : PathCondition FramedSurface where
    valid σ p := RegularEnds.RegularMovie σ p a b ∧ l < r ∧ (σ p).regularSide a b l ∧ (σ p).regularSide a b r
    germ e h := ⟨(RegularEnds.movieCondition ..).germ e h.1, e.self_of_nhds ▸ h.2⟩
    reparam c v := ⟨v.1.pull c, v.2⟩

regular_end_substitution Equivariant.deformationFamily => RegularEnds.deformationFamily
abbrev Deforms (W Z : FramedSurface) (a b l r : ℝ) : Prop :=
  (deformationFamily a b l r).ConnectedBy W Z
regular_end_substitution Equivariant.Deforms => RegularEnds.Deforms

transfer_to_regular_ends Equivariant.RegularSides.movie => RegularSides.movie
transfer_to_regular_ends Equivariant.RegularSides.time_lt => RegularSides.time_lt
transfer_to_regular_ends Equivariant.RegularSides.constantFamily => RegularSides.constantFamily
transfer_to_regular_ends Equivariant.RegularSides.refl => RegularSides.refl

transfer_to_regular_ends Equivariant.RegularSides.of_deformation => RegularSides.of_deformation

transfer_to_regular_ends Equivariant.deforms_of_preconnected => together
transfer_to_regular_ends Equivariant.tiledMap_of_deforms => tiledMap_of_deforms
transfer_to_regular_ends Equivariant.equivalent_of_deforms => equivalent_of_deforms

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open scoped RegularEndTransfer
open GenericProjection

structure RegularOutside (W : FramedSurface) (A : PerturbationRegion) : Prop where
  movie : RegularEnds.AdmissibleMovie W A.a A.b
  regular_slice (t : ℝ) (u : t ∈ Icc A.a A.b) (i : t ∉ A.times) : W.genericSlice t
  regular_seam (x : ℝ) (w : x ∉ A.positions) : W.regularSide A.a A.b x

regular_end_substitution GenericProjection.RegularOutside => RegularEnds.RegularOutside
regular_end_substitution GenericProjection.RegularOutside.mk => RegularEnds.RegularOutside.mk
regular_end_substitution GenericProjection.RegularOutside.movie => RegularEnds.RegularOutside.movie
regular_end_substitution GenericProjection.RegularOutside.regular_slice =>
  RegularEnds.RegularOutside.regular_slice
regular_end_substitution GenericProjection.RegularOutside.regular_seam =>
  RegularEnds.RegularOutside.regular_seam

transfer_to_regular_ends GenericProjection.SupportedIsotopy.regularMovie =>
  AdmissibleMovie.regularMovie
transfer_to_regular_ends GenericProjection.SupportedIsotopy.regular_slice =>
  AdmissibleMovie.regular_slice
transfer_to_regular_ends GenericProjection.SupportedIsotopy.regular_seam =>
  AdmissibleMovie.regular_seam
transfer_to_regular_ends GenericProjection.SupportedIsotopy.regularOutside =>
  RegularOutside.regularOutside

transfer_to_regular_ends GenericProjection.regularPoint => RegularSlice.regularPoint
transfer_to_regular_ends GenericProjection.RegularOutside.regularPoint =>
  RegularOutside.regularPoint
transfer_to_regular_ends GenericProjection.RegularOutside.fold_mem => RegularOutside.fold_mem
transfer_to_regular_ends GenericProjection.RegularOutside.coincidence_mem =>
  RegularOutside.coincidence_mem
transfer_to_regular_ends GenericProjection.RegularOutside.timeCritical_mem =>
  RegularOutside.timeCritical_mem
transfer_to_regular_ends GenericProjection.SupportedIsotopy.mem_criticalPoints_iff =>
  mem_criticalPoints_iff
transfer_to_regular_ends GenericProjection.SupportedIsotopy.morseTime => morseTime
variable {W : FramedSurface} {A : PerturbationRegion}

lemma exists_jetPerturbation (x : RegularEnds.RegularOutside W A)
    {l r : ℝ} (n : A.positions ⊆ Icc l r)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ),
      FiniteDimensional ℝ Θ ∧ Nonempty (JetPerturbation W A Θ E) := by
  have k : IsCompact (W.rectangle A.a A.b l r) :=
    (RegularMovie.regularSlab x.movie).compact_rectangle.compact
  obtain ⟨ψ, g, y, e, m, v⟩ := cutoff k A.isOpen_region
  obtain ⟨Θ, i, h, u, ⟨p⟩⟩ := PolynomialFamily.exists_family E 24
  let f := fun θ z => ψ z • p.eval θ z
  refine ⟨Θ, i, h, u, ⟨{
    displacement := f
    smooth := (g.comp contDiff_snd).smul p.smooth
    add:=fun a b=>funext fun z=>by simp [f,p.add,smul_add]
    smul:=fun r a=>funext fun z=>by simp [f,p.smul,smul_comm r]
    compact_support := ⟨_, m, fun z l θ => by
      rw [show f θ z = ψ z • _ from rfl,
        show ψ z = 0 from by_contra fun j => l (subset_closure j), zero_smul]⟩
    vanishes_outside := ?_
    jets_surjective := ?_
  }⟩⟩

  · intro z l θ
    have w : ψ z = 0 := by_contra fun j => l (e j)
    have d := IsLocalMin.fderiv_eq_zero (f := ψ) (a := z)
      (Eventually.of_forall fun u => w.symm ▸ v u)
    dsimp only [f]
    erw [((g.differentiable (by simp) z).hasFDerivAt.smul
      ((p.smooth.comp (g := uncurry p.eval) (f := fun v => (θ, v)) (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) z).hasFDerivAt).fderiv,d,w]
    simp
  intro _ o c a b u l r t
  obtain ⟨G, j, q⟩ :=
    interpolate_jets g c b t a u (fun i => y ⟨⟨⟨Ioo_subset_Icc_self (A.times_subset (l i).1),
    (c i).mapsTo _ (u i)⟩, n (l i).2⟩, l i⟩) r
  obtain ⟨θ, z⟩ := p.represents (j.mono (by omega))
  exact ⟨θ, funext fun i => by simpa only [f, z] using q i⟩

open MeasureTheory Module
variable {l₀ r₀ : ℝ}

theorem exists_isotopy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SpaceTime→L[ℝ]E} {C : Set (GenericProjection.SurfaceChart W)} [FiniteDimensional ℝ E]
      {G : AtlasProperty}
    (n : A.positions ⊆ Icc l₀ r₀) (v : RegularEnds.RegularOutside W A)
    (ct : C.Countable) (l : ∀c ∈ C, SurfaceChart.Linear c)
    {j : E→L[ℝ]SpaceTime} (x : LeftInverse L j) (h : AlmostEveryPerturbation A L C G) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      G (r.imageSurface W) (r.pushChart '' C) ∧
       (∀ t y, f t y-y ∈ Set.range j) := by
  obtain ⟨Θ, _, _, _, ⟨p⟩⟩ := exists_jetPerturbation v n E
  let := borel Θ
  let : BorelSpace Θ := ⟨rfl⟩
  let μ : Measure Θ := Measure.addHaar
  have w :
      ∃ᶠ θ in 𝓝 0, ∀r : SupportedIsotopy A (p.isotopy j θ), G (r.imageSurface W)
        (r.pushChart '' C) := by
    intro e
    obtain ⟨U, m, o, y⟩ := mem_nhds_iff.mp e
    exact (o.measure_pos μ ⟨_, y⟩).ne'
      (measure_mono_null m (ae_iff.mp (h.ae p μ x ct l)))
  obtain ⟨θ, q, r⟩ := (w.and_eventually (p.eventually_isotopy j)).exists
  exact ⟨_, r, q r, fun t y => ⟨_, (add_sub_cancel_left ..).symm⟩⟩

private def timeGradient : JetTest 1 ℝ TransversePlane TransversePlane where
  points w := ![w]
  condition _ y := ((y 0).2.1, (y 0).2.2.1)

private def coincidentCriticalValues :
    JetTest 2 ℝ (TransversePlane×TransversePlane) (TransversePlane×TransversePlane×ℝ) where
  points w := ![w.1, w.2]
  condition _ y := (((y 0).2.1, (y 0).2.2.1),
    ((y 1).2.1, (y 1).2.2.1), (y 0).1-(y 1).1)

variable {C : Set (GenericProjection.SurfaceChart W)}

private lemma generic_time_tests :
    AlmostEveryPerturbation A dt C (fun _ D => RegularEnds.timeGradient.Transverse A dt D ∧
        RegularEnds.coincidentCriticalValues.AvoidsZero A dt D) := by
  apply AlmostEveryPerturbation.and
  · apply JetTest.Regular.generic_transverse (t := RegularEnds.timeGradient)
    · refine ⟨by decide, ?_, ?_, ?_⟩
      · intro i;fin_cases i;exact contDiff_id
      · dsimp [RegularEnds.timeGradient, uncurry];fun_prop
      intro _ w
      exact ⟨![(0, w.1, w.2, 0, 0)], fun _ _ => rfl⟩
    · simp
  apply JetTest.Regular.generic_avoidance (t := RegularEnds.coincidentCriticalValues)
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact contDiff_fst; exact contDiff_snd
    · dsimp [RegularEnds.coincidentCriticalValues, uncurry];fun_prop
    intro _ w
    refine ⟨![(w.2.2, w.1.1, w.1.2, 0, 0), (0, w.2.1.1, w.2.1.2, 0, 0)], fun r y => ?_⟩
    ext <;> simp [RegularEnds.coincidentCriticalValues, Matrix.vecHead, Matrix.vecTail];ring
  simp [TransversePlane, finrank_prod]

private lemma morseTime_of_tests
    (h : RegularEnds.RegularOutside W A) (y : ∀p ∈ timeCriticalPoints W A, ∃ c ∈ C,
        SurfaceChart.Contains c p)
    (v : RegularEnds.timeGradient.Transverse A dt C ∧
        RegularEnds.coincidentCriticalValues.AvoidsZero A dt C) :
    MorseTime W A := by
  constructor
  · intro p u
    obtain ⟨c, b, w, e, rfl⟩ := y _ u
    exact ⟨_, _, e, rfl, v.1 ![c] w (valid_single ⟨b, e, h.timeCritical_mem u.1 u.2⟩)
      ((timeCritical_iff_partials c e).mp u.2)⟩

  intro p u q i t
  obtain ⟨c, b, w, e, rfl⟩ := y _ u
  obtain ⟨d, z, r, k, rfl⟩ := y _ i
  exact by_contra fun m => v.2 ![c, d] (w, r)
    (valid_pair ⟨b, e, h.timeCritical_mem u.1 u.2⟩ ⟨z, k, h.timeCritical_mem i.1 i.2⟩ m)
      (Prod.ext ((timeCritical_iff_partials c e).mp u.2)
        (Prod.ext ((timeCritical_iff_partials d k).mp i.2)
          (show c.time w - d.time r = 0 from sub_eq_zero.mpr t)))

private abbrev timeInclusion : ℝ→L[ℝ]SpaceTime := .inl ℝ ℝ Space

theorem exists_morseTime (n : A.positions ⊆ Icc l₀ r₀) (h : RegularEnds.RegularOutside W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      MorseTime (r.imageSurface W) A := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (movingLocus W A) false (fun _ => h.regularPoint)
    (by intros; contradiction)

  obtain ⟨f, r, q, _⟩ :=
    exists_isotopy n h u.countable u.linear (j := RegularEnds.timeInclusion)
      (fun _ => rfl) RegularEnds.generic_time_tests
  have y := RegularOutside.regularOutside r.inverse h 1
  refine ⟨_, r, RegularEnds.morseTime_of_tests y ?_ q⟩
  intro p e
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  obtain ⟨c, w, j⟩ := u.covers p
    ⟨(r.mem_imageSurface _).mp e.1.2, (r.mem_region_iff _ _).mp (y.timeCritical_mem e.1 e.2)⟩
  exact ⟨_, mem_image_of_mem _ w, r.pushChart_contains _ j⟩

open GenericProjection.Multijet

structure GenericAtlas (A : PerturbationRegion) {W : FramedSurface}
    (C : Set (GenericProjection.SurfaceChart W))
    extends MorseTime W A, Multijet.TransverseEvents A C, Multijet.AvoidsDegeneracies A C where
  regularOutside : RegularEnds.RegularOutside W A
  regular_chart (p : SpaceTime) (e : p ∈ regularLocus W A) :
    ∃ c ∈ C, SurfaceChart.Timed c ∧ SurfaceChart.Contains c p
  critical_chart (p : SpaceTime) (e : p ∈ timeCriticalPoints W A) :
    RegularTime A C p.1 ∧
    ∃ c ∈ C, ∃ v ∈ SurfaceChart.domain c, SurfaceChart.parametrization c v = p ∧ SeparatedPoint A C v p.1
  frequently_regularTime (t : ℝ) : ∃ᶠ y in 𝓝[>] t, RegularTime A C y ∧ ∀ p ∈ timeCriticalPoints W A, p.1 ≠ y

private abbrev planeInclusion : TransversePlane→L[ℝ]SpaceTime :=
  .prod 0 (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ) (.prod (.snd ℝ ℝ ℝ) 0))

regular_end_substitution GenericProjection.GenericAtlas => RegularEnds.GenericAtlas
regular_end_substitution GenericProjection.GenericAtlas.mk => RegularEnds.GenericAtlas.mk
regular_end_substitution GenericProjection.GenericAtlas.toMorseTime =>
  RegularEnds.GenericAtlas.toMorseTime
regular_end_substitution GenericProjection.GenericAtlas.toTransverseEvents =>
  RegularEnds.GenericAtlas.toTransverseEvents
regular_end_substitution GenericProjection.GenericAtlas.toAvoidsDegeneracies =>
  RegularEnds.GenericAtlas.toAvoidsDegeneracies
regular_end_substitution GenericProjection.GenericAtlas.regularOutside =>
  RegularEnds.GenericAtlas.regularOutside
regular_end_substitution GenericProjection.GenericAtlas.regular_chart =>
  RegularEnds.GenericAtlas.regular_chart
regular_end_substitution GenericProjection.GenericAtlas.critical_chart =>
  RegularEnds.GenericAtlas.critical_chart
regular_end_substitution GenericProjection.GenericAtlas.frequently_regularTime =>
  RegularEnds.GenericAtlas.frequently_regularTime

lemma exists_genericAtlas (n : A.positions ⊆ Icc l₀ r₀) (h : RegularEnds.RegularOutside W A)
    (z : MorseTime W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f)
      (C : Set (GenericProjection.SurfaceChart (r.imageSurface W))),
      RegularEnds.GenericAtlas A C := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (regularLocus W A) true
    (fun _ e => h.regularPoint e.1) (fun _ e _ => e.2)
  obtain ⟨v⟩ := Atlas.nonempty_atlas W (timeCriticalPoints W A) false
    (fun _ e => RegularSlice.regularPoint (RegularMovie.regularSlab h.movie _ e.1.1) e.1.2) (by intros;contradiction)
  let := z.countable_criticalPoints.to_subtype
  choose c b w a g using fun y : timeCriticalPoints W A => v.covers y y.prop
  let R := (Prod.fst '' timeCriticalPoints W A)ᶜ
  obtain ⟨B, d, o⟩ := TopologicalSpace.exists_countable_dense ↥R
  have ρ : Dense (Subtype.val '' B) :=
    (show DenseRange ((↑) : R→ℝ) from (z.countable_criticalPoints.image Prod.fst).dense_compl ℝ
       |>.mono fun _ y => ⟨⟨_, y⟩, rfl⟩).dense_image continuous_subtype_val o
  let := d.to_subtype
  obtain ⟨f, r, ⟨⟨q, i⟩, j, k⟩, s⟩ := exists_isotopy n h (u.countable.union v.countable)
    (fun _ h => h.elim (u.linear _) (v.linear _)) (j := RegularEnds.planeInclusion) (L := planeProjection)
    (fun _ => rfl)

    ((generic_transversality.and generic_avoidance).and
     ((AlmostEveryPerturbation.forall_countable fun t : B => generic_regularTime (t.val : ℝ)).and
      (AlmostEveryPerturbation.forall_countable fun p : timeCriticalPoints W A =>
        (generic_regularTime p.val.1).and (generic_separation (w p) p.val.1))))
  have e (p : SpaceTime) : dt (f 1 p) = dt p :=
    let ⟨_, x⟩ := s 1 p
    sub_eq_zero.mp ((map_sub dt ..).symm.trans (congrArg dt x.symm))

  refine ⟨_, r, _, RegularEnds.morseTime r e h z, q, i, RegularOutside.regularOutside r.inverse h 1,
      ?_, ?_, ?_⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    have I : p ∈ movingLocus W A :=
      ⟨(r.mem_imageSurface _).mp l.1.1, (r.mem_region_iff _ _).mp l.1.2⟩
    obtain ⟨g, y, n⟩ := u.covers p ⟨I, (r.timeCritical_iff e (h.regularPoint I)).not.mp l.2⟩
    exact ⟨_, mem_image_of_mem _ (Or.inl y), fun _ l => (congrFun (r.chart_time_eq e g) _).trans
      (u.timed_charts _ y rfl _ l), r.pushChart_contains _ n⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    let t : timeCriticalPoints W A := ⟨_, (RegularEnds.mem_criticalPoints_iff r e h _).mp l⟩
    specialize k t
    change RegularTime _ _ p.1 ∧ SeparatedPoint _ _ _ p.1 at k

    rw [show (f 1 p).1 = p.1 from e _]
    exact ⟨k.1, _, mem_image_of_mem _ (Or.inr (b t)), w t, a t, congrArg (f 1) (g t), k.2⟩
  intro t l
  obtain ⟨y, g, m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp l
  obtain ⟨_, ⟨x, y, rfl⟩, u⟩ := ρ.exists_between g
  apply m u
  refine ⟨j ⟨x, y⟩, fun p i η => x.prop ?_⟩
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  exact ⟨_, (RegularEnds.mem_criticalPoints_iff r e h _).mp i, (e _).symm.trans η⟩

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

/-! ## Perturbing and preparing -/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open scoped RegularEndTransfer
open GenericProjection

variable {t : ℝ}

lemma GenericEvents.countable_singularities {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J]
    {σ : J→FramedSurface} {q : J} (h : GenericProjection.GenericEvents (σ q) (timeSlice (σ q) t))
      (s : RegularEnds.RegularSlice σ q t)
    (d:{p∈timeSlice (σ q) t| HorizontalCritical (σ q) p ∧ ¬ NondegenerateFold (σ q) p}.Countable) :
    (σ q).projectableSlice t := by
  let W := σ q
  intro l r
  refine ⟨fun x _=> ?_,fun x _=>s.countable_fiber <|
    ((countable_folds d).image (fun v=>v.2.2)).mono fun v h=> show v∈ (fun y:SpaceTime=>y.2.2) '' {p∈timeSlice W t|HorizontalCritical W p} from
      ⟨(t, x, v), ⟨⟨h.1, rfl⟩, h.2⟩, rfl⟩, fun x _ v i => visible_of_generic
        fun e => (h.morse _ ⟨i, rfl⟩ e).1⟩
  have a : ∀p ∈ timeSlice W t, RegularPoint W p :=
    fun p h => RegularSlice.regularPoint (h.2.symm ▸ s) (show p ∈ W.support from h.1)

  obtain ⟨R, n⟩ := s.regular_ends
  let K := timeSlice W t ∩ {z:SpaceTime|dx z∈Icc (-R) R}
  have i : K ⊆ timeSlice W t := inter_subset_left
  have c : IsCompact K := by
    convert (s.locallyCompact_strip (-R) R).compact.image (f := fun v => (t, v)) (continuous_const.prodMk continuous_id)
    ext ⟨u, v⟩
    simp [timeSlice, W, framedSlices, FramedSurface.slice, K, dx, Space, SpaceTime];grind
  have b {y z} (w : y ∈ timeSlice W t) (e : z ∈ timeSlice W t) (k : Coincide y z) : y ∈ K := by
    refine ⟨w, abs_le.mp (le_of_not_gt fun l => ?_)⟩
    have j := e.1;rw [k.coordinates.1] at j
    exact k.coordinates.2.1 ((regularFiber_params (w.2.symm ▸ n.self_of_nhds (dx y) (le_of_lt l) :
      RegularFiber (W.slice y.1).curve _)).2 w.1 j k.coordinates.2.2)
  have y:({z:SpaceTime×SpaceTime|(z.1∈timeSlice W t ∧ z.2∈timeSlice W t)∧Coincide z.1 z.2 ∧ Tangent W z.1 z.2}).Finite:=((h.mono i).finite_tangencies (fun _ m=>a _ (i m)) c).subset
    fun _ w => ⟨⟨b w.1.1 w.1.2 w.2.1, b w.1.2 w.1.1 w.2.1.symm⟩, w.2⟩
  refine (frequently_outside_countable ((((countable_crossings a).union
      y.countable).image
       (fun z => dx z.1)).union ((countable_folds d).image dx)) x).mono fun y z => ?_
  let u := (W.slice t)
  have reg : u.transverse y := fun v m h => z (.inr ⟨(t, y, v), ⟨⟨m, rfl⟩, h⟩, rfl⟩)
  have clean : u.separated y := by
    intro v m w n e
    by_contra g
    have k : Coincide (t, y, v) (t, y, w) := ⟨fun d => g (congrArg (fun p : SpaceTime => p.2.2) d),
      Prod.ext rfl (Prod.ext rfl e)⟩
    apply z
    refine .inl ⟨((t, y, v), (t, y, w)), ?_, rfl⟩
    by_cases h : Tangent W (t, y, v) (t, y, w)
    exacts [.inr ⟨⟨⟨m, rfl⟩, n, rfl⟩, k, h⟩, .inl ⟨⟨m, rfl⟩, ⟨n, rfl⟩, k, h⟩]
  obtain ⟨_, _, e⟩ :=
    (s.genericFiberAt y (FramedCurve.generic_of_regular _ _ reg clean)).regular_branches reg clean
  exact e.regularFiber

regular_end_substitution GenericProjection.GenericEvents.countable_singularities =>
  RegularEnds.GenericEvents.countable_singularities
transfer_to_regular_ends GenericProjection.SlicePoint.reidemeisterI => SlicePoint.reidemeisterI
transfer_to_regular_ends GenericProjection.SlicePoint.deriv_eq_smul => SlicePoint.deriv_eq_smul
transfer_to_regular_ends GenericProjection.SlicePoint.reidemeisterII => SlicePoint.reidemeisterII
transfer_to_regular_ends GenericProjection.SlicePoint.reidemeisterIII => SlicePoint.reidemeisterIII
transfer_to_regular_ends GenericProjection.SlicePoint.no_quadruple => SlicePoint.no_quadruple
transfer_to_regular_ends GenericProjection.GenericAtlas.exists_slicePoint =>
  GenericAtlas.exists_slicePoint
transfer_to_regular_ends GenericProjection.GenericAtlas.transverse_projection =>
  GenericAtlas.transverse_projection
transfer_to_regular_ends GenericProjection.GenericAtlas.regular_of_crossing =>
  GenericAtlas.regular_of_crossing
transfer_to_regular_ends GenericProjection.GenericAtlas.exists_crossing_point =>
  GenericAtlas.exists_crossing_point
transfer_to_regular_ends GenericProjection.GenericAtlas.exists_fold_point =>
  GenericAtlas.exists_fold_point
transfer_to_regular_ends GenericProjection.GenericAtlas.critical_separate_crossings =>
  GenericAtlas.critical_separate_crossings
transfer_to_regular_ends GenericProjection.GenericAtlas.genericEvents => GenericAtlas.genericEvents
transfer_to_regular_ends GenericProjection.GenericAtlas.events_subset => GenericAtlas.events_subset
transfer_to_regular_ends GenericProjection.GenericAtlas.unique_criticalPoint =>
  GenericAtlas.unique_criticalPoint
transfer_to_regular_ends GenericProjection.GenericAtlas.events_subsingleton => GenericAtlas.unique_event
transfer_to_regular_ends GenericProjection.GenericAtlas.degenerateFolds_subset =>
  GenericAtlas.degenerateFolds_subset
transfer_to_regular_ends GenericProjection.GenericAtlas.countable_singularities =>
  GenericAtlas.countable_singularities
transfer_to_regular_ends GenericProjection.GenericAtlas.regular_slice => GenericAtlas.regular_slice
transfer_to_regular_ends GenericProjection.GenericAtlas.separatedEvents =>
  GenericAtlas.separatedEvents

theorem exists_generic_movie {W : FramedSurface} {A : PerturbationRegion}
    (h : RegularEnds.RegularOutside W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime), SupportedIsotopy A f ∧ SeparatedEvents
      (W.pullback (f 1)) A.a A.b := by
  obtain ⟨R, e⟩ := exists_regular_tails (σ := fun _ : ℝ => W)
    (show IsCompact ({0} ×ˢ Icc A.a A.b) from isCompact_singleton.prod isCompact_Icc) (by
      rintro ⟨_, t⟩ ⟨rfl, v⟩
      exact RegularMovie.regularSlab h.movie t v)
  let U : PerturbationRegion := {A with
     positions := A.positions∩Ioo (-R) R
     isOpen_positions := A.isOpen_positions.inter isOpen_Ioo}
  have n : U.positions ⊆ Icc (-R) R := inter_subset_right.trans Ioo_subset_Icc_self
  have y : RegularEnds.RegularOutside W U := {h with
    regular_seam := fun x d => if i : x ∈ A.positions
      then fun t v => e (0, t) ⟨rfl, v⟩ x (le_of_not_gt fun m => d ⟨i, abs_lt.mp m⟩)
      else h.regular_seam _ i }
  obtain ⟨_, r, z⟩ := RegularEnds.exists_morseTime n y
  obtain ⟨_, s, D, v⟩ :=
    RegularEnds.exists_genericAtlas n (RegularOutside.regularOutside r.inverse y 1) z
  have w := r.inverse.comp s.inverse
  have j : U.region ⊆ A.region := fun _ m => ⟨m.1, m.2.1⟩
  exact ⟨_, {w with fixes_outside := fun t p d => w.fixes_outside t p fun i => d (j i)},
    r.inverse.pullback_comp s.inverse 1 ▸ v.separatedEvents⟩

regular_end_substitution GenericProjection.exists_generic_movie => RegularEnds.exists_generic_movie

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds
