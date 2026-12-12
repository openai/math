import OAI.Geometry.ExoticSphere.Diagram.ChargeRealization

/-!
A compact cooriented surface joins the correction links and meets the protected strands in finitely
many points.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Sweep
open ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)

open scoped ComplexConjugate

def area (a b : ℂ) := a.re * b.im - a.im * b.re

lemma wedge_area (p q : Skein.Euclidean 2) : wedge p q = area (inPlane p) (inPlane q) := by
  obtain ⟨p, rfl⟩ := inPlane.symm.surjective p
  obtain ⟨q, rfl⟩ := inPlane.symm.surjective q
  rw [inPlane.apply_symm_apply, inPlane.apply_symm_apply]
  simp [area, wedge]

lemma area_mul (z a b : ℂ) : area (z * a) (z * b) = ‖z‖ ^ 2 * area a b := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [area]; ring

lemma area_conj (a b : ℂ) : area (conj a) (conj b) = -area a b := by
  simp [area]; ring

def mirror : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  (inPlane.toContinuousLinearEquiv.trans Complex.conjCLE).trans
    inPlane.symm.toContinuousLinearEquiv

lemma mirror_eq (v) : inPlane (mirror v) = conj (inPlane v) := inPlane.apply_symm_apply _

lemma shade_conj (z) : argument (conj z) = (argument z)⁻¹ := by
  by_cases ne : z = 0
  · simp [ne, argument_zero]
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj, argument_coe ne, argument_coe (by simp [ne])]
  simp

lemma turn_mirror (v) : unitDirection (mirror v) = (unitDirection v)⁻¹ := by
  rw [← argument_plane, mirror_eq, shade_conj, argument_plane]

lemma wedge_mirror (v w) : wedge (mirror v) (mirror w) = - wedge v w := by
  rw [wedge_area, wedge_area, mirror_eq, mirror_eq, area_conj]

section Reverse
variable {n : ℕ} {M : OpenManifold n} {w : Frame M} {x : M.X}

def reverse (w : Frame M) : Frame M :=
  fun x => mirror.toContinuousLinearMap.comp (w x)

lemma reverse_supp : TangleCategory.support (reverse w) = TangleCategory.support w := by
  ext x
  change reverse w x ≠ 0 ↔ w x ≠ 0
  constructor
  · intro m e
    exact m (by rw [reverse, e]; simp)
  · intro m e
    exact m (ContinuousLinearMap.ext fun v =>
      mirror.injective ((DFunLike.congr_fun e v).trans (map_zero mirror).symm))

lemma reverse_at (h : RegularFrameAt M w x) :
    RegularFrameAt M (reverse w) x ∧
      Line.view univ x (phaseLine M (reverse w)) =
      Line.view univ x (phaseLine M w)⁻¹ := by
  obtain ⟨f, a, d⟩ := h
  have b := a.post mirror mirror.contDiff (TangleCategory.Euclidean 2).atlas.dim
  have cut : ∀ᶠ y in 𝓝 x,
      (mirror (f y) = 0 ↔ y ∈ TangleCategory.support (reverse w)) ∧
      (y ∈ TangleCategory.support (reverse w) → Surjective (reverse w y) ∧
        derivAt M (TangleCategory.Euclidean 2) (mirror ∘ f) y = reverse w y) := by
    rw [reverse_supp]

    filter_upwards [a.near, d] with y ay h
    refine ⟨by simpa using! h.1,fun m =>
      ⟨mirror.surjective.comp (h.2 m).1, ?_⟩⟩
    exact (ay.d_post mirror.toContinuousLinearMap (TangleCategory.Euclidean 2).atlas.dim).trans
      (by erw [(h.2 m).2]; rfl)
  have n : RegularFrameAt M (reverse w) x := ⟨_, b, cut⟩
  refine ⟨n, ?_⟩
  by_cases m : x ∈ TangleCategory.support w
  · have m' : x ∈ TangleCategory.support (reverse w) := reverse_supp.symm ▸ m
    have p := RegularFrameAt.phase ⟨_, a, d⟩ m
      ⟨a.cOneAt, d.mono (fun _ h => h.1.mpr), (d.self_of_nhds.2 m).2⟩
    have r := n.phase (f := mirror ∘ f) m'
      ⟨b.cOneAt, cut.mono (fun _ h => h.1.mpr), (cut.self_of_nhds.2 m').2⟩
    rw [show unitDirection ∘ mirror ∘ f = (unitDirection ∘ f)⁻¹ from funext fun _ => turn_mirror
        _] at r
    exact (Eq.symm r).trans p.inv
  rw [view_phaseLine_off (reverse_supp.symm ▸ m), map_inv, view_phaseLine_off m, inv_one]

lemma reverse_tidy (h : CompactFraming M w) : CompactFraming M (reverse w) :=
  ⟨fun x => (reverse_at (h.frameRegularity x)).1, by rw [reverse_supp]; exact h.compact⟩

lemma reverse_phase (h : CompactFraming M w) : phaseLine M (reverse w) = (phaseLine M w)⁻¹ :=
  Line.eqOn_univ.mp fun x _ => (reverse_at (h.frameRegularity x)).2

lemma reverse_charge [T2Space M.X] (h : CompactFraming M w) :
    cohomologyClass M (reverse w) = -cohomologyClass M w :=
  of_pic (by rw [reverse_phase h]; exact h.pic.inv)

end Reverse

/-- Arranged comparison. -/
structure Pair (M : OpenManifold 3) where
  start : ColoredLink M
  stop : ColoredLink M
  blue_eq : start.blue = stop.blue
  split : Disjoint (TangleCategory.support start.red) (TangleCategory.support stop.red)

variable {M : OpenManifold 3}

namespace Pair
variable (p : Pair M) {x : M.X}

def fixedBlue := p.start.blue

lemma tidyBlue : CompactFraming M p.fixedBlue := p.start.compactFramingBlue

lemma apartStart : Disjoint (TangleCategory.support p.fixedBlue) (TangleCategory.support p.start.red) := p.start.disjointSupports

lemma apartStop : Disjoint (TangleCategory.support p.fixedBlue) (TangleCategory.support p.stop.red) := by
  rw [fixedBlue, p.blue_eq]; exact p.stop.disjointSupports

def boundary : Frame M := p.start.red + reverse p.stop.red

lemma split' : Disjoint (TangleCategory.support p.start.red) (TangleCategory.support (reverse p.stop.red)) :=
  reverse_supp.symm ▸ p.split

lemma edge : TangleCategory.support p.boundary = TangleCategory.support p.start.red ∪ TangleCategory.support p.stop.red := by
  rw [boundary, supp_join p.split', reverse_supp]

lemma away : Disjoint (TangleCategory.support p.fixedBlue) (TangleCategory.support p.boundary) := by
  rw [p.edge]; exact p.apartStart.union_right p.apartStop

lemma boundaryStart (m : x ∈ TangleCategory.support p.start.red) : p.boundary x = p.start.red x := by
  rw [boundary, Pi.add_apply, zero_of_off (disjoint_left.mp p.split' m), add_zero]

lemma boundaryStop (m : x ∈ TangleCategory.support p.stop.red) : p.boundary x = reverse p.stop.red x := by
  rw [boundary, Pi.add_apply, zero_of_off (disjoint_left.mp p.split.symm m), zero_add]

lemma tidyBoundary : CompactFraming M p.boundary :=
  p.start.compactFramingRed.add (reverse_tidy p.stop.compactFramingRed) p.split'

lemma boundary_charge_zero [T2Space M.X]
    (eq : cohomologyClass M p.start.red = cohomologyClass M p.stop.red) :
    cohomologyClass M p.boundary = 0 := by
  rw [boundary, p.start.compactFramingRed.cohomologyClass_add
      (reverse_tidy p.stop.compactFramingRed) p.split',
    reverse_charge p.stop.compactFramingRed, eq, add_neg_cancel]

end Pair

/-- Scalar derivative. -/
abbrev diff (M : OpenManifold 3) (r : M.X → ℝ) (x : M.X) : ModelSpace M →L[ℝ] ℝ :=
  derivAt M R r x

abbrev rankTwo (M : OpenManifold 3) (r n : M.X → ℝ) (x : M.X) : Prop :=
  Surjective ((diff M r x).prod (diff M n x))

def orient (M : OpenManifold 3) (r n : M.X → ℝ) (x : M.X) (v w : ModelSpace M) : ℝ :=
  diff M r x v * diff M n x w - diff M n x v * diff M r x w

def levelSurface {X : Type} (r n : X → ℝ) := {x | 0 ≤ r x ∧ n x = 0}

def Needle (p : Pair M) (n : M.X → ℝ) (x : M.X) :=
  ∃ g t, g t = x ∧ SmoothAt R M g t ∧
    _root_.Filter.map g (𝓝 t) = 𝓝[TangleCategory.support p.fixedBlue] x ∧ LocalDiffeoAt R R (n ∘ g) t

structure SweepData (p : Pair M) where
  realPart : M.X → ℝ
  imagPart : M.X → ℝ
  smoothAt_r (x) : SmoothAt M R realPart x
  smoothAt_n (x) : SmoothAt M R imagPart x
  compact : IsCompact (levelSurface realPart imagPart)
  regular (x) : imagPart x = 0 → Surjective (diff M imagPart x)
  boundary (x) : x ∈ TangleCategory.support p.boundary ↔ realPart x = 0 ∧ imagPart x = 0
  rank : ∀ x ∈ TangleCategory.support p.boundary, rankTwo M realPart imagPart x
  sign : ∀ x ∈ TangleCategory.support p.boundary, ∀ v w,
    0 < orient M realPart imagPart x v w ↔ 0 < wedge (p.boundary x v) (p.boundary x w)
  needle : ∀ x ∈ TangleCategory.support p.fixedBlue, imagPart x = 0 → Needle p imagPart x

lemma iff_surj {j : ℕ} {A B : OpenManifold j} (D : ModelSpace A →L[ℝ] ModelSpace B) :
    Injective D ↔ Surjective D :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (A.atlas.dim.trans B.atlas.dim.symm)

lemma here_onto {j : ℕ} {A B : OpenManifold j} {f x} (h : SmoothAt A B f x)
    (s : Surjective (derivAt A B f x)) : LocalDiffeoAt A B f x :=
  h.localDiffeoAt ⟨(iff_surj _).mpr s, s⟩

namespace SweepData
variable {p : Pair M}

private def tiltProjection (a : ℝ) : ℂ →L[ℝ] ℝ := Complex.imCLM + a • Complex.reCLM

private lemma tiltProjection_apply (a z) : tiltProjection a z = z.im + z.re * a :=
  congrArg (z.im + ·) (mul_comm _ _)

lemma torusInduction [T2Space M.X] [SecondCountableTopology M.X]
    (eq : cohomologyClass M p.start.red = cohomologyClass M p.stop.red) :
    Nonempty (SweepData p) := by
  obtain ⟨f, g, h, w, tail⟩ := RealizesFrameAt.global p.tidyBoundary (p.boundary_charge_zero eq)
  let r (x) := (f x).re
  let i (x) := (f x).im
  have hr (x) : SmoothAt M R r x := (h x).smoothAt.post _ Complex.reCLM.contDiff _
  have hi (x) : SmoothAt M R i x := (h x).smoothAt.post _ Complex.imCLM.contDiff _
  have mid : ∀ x ∈ TangleCategory.support p.fixedBlue, InteriorPoint M (TangleCategory.support p.fixedBlue) x :=
    fun x m => Tangle.OrientedCut.interior_of_regularFrame (p.tidyBlue.frameRegularity x) m
  obtain ⟨a, ⟨ambient, curve⟩, ne⟩ :=
    ((haarAE_frequently
      ((usual_bumpPerturbation (E := ℝ) M R.atlas.dim i r).and
        (usual_prick hi hr (fun x m => Or.inl (mid x m)))) 1).and_eventually
      (isOpen_ne.eventually_mem (show (1 : ℝ) ≠ 0 from one_ne_zero))).exists
  let n : M.X → ℝ := bumpPerturbation i r a
  have hn (x) : SmoothAt M R n x := bumpPerturbation_smoothAt (hi x) (hr x) a

  have tilt : n = tiltProjection a ∘ f := funext (fun _ => (tiltProjection_apply ..).symm)
  have dr (x v) : diff M r x v = (jet M f x v).re :=
    DFunLike.congr_fun ((h x).smoothAt.d_post Complex.reCLM R.atlas.dim) v
  have dn (x v) :
      diff M n x v = (jet M f x v).im + (jet M f x v).re * a := by
    rw [tilt]
    exact (DFunLike.congr_fun ((h x).smoothAt.d_post (tiltProjection a) R.atlas.dim) v).trans
      (tiltProjection_apply ..)
  have test x : x ∈ TangleCategory.support p.boundary ↔ f x = 0 := w ▸ (h x).test
  have boundary (x) : x ∈ TangleCategory.support p.boundary ↔ r x = 0 ∧ n x = 0 := by
    rw [test, tilt, comp_apply, tiltProjection_apply]
    constructor
    · intro e; simp [r, e]
    · rintro ⟨h, k⟩
      exact Complex.ext h (by simpa only [show (f x).re = 0 from h, zero_mul, add_zero] using! k)
  have rank : ∀ x ∈ TangleCategory.support p.boundary, rankTwo M r n x := by
    rintro x m ⟨u, v⟩
    obtain ⟨w, e⟩ := (h x).surj ((test x).mp m) ⟨u, v-u*a⟩
    exact ⟨w, Prod.ext ((dr x w).trans (congrArg Complex.re e))
      ((dn x w).trans (by rw [e]; simp))⟩

  refine ⟨r, n, hr, hn, ?_, ?_, boundary, rank, ?_, ?_⟩
  · obtain ⟨K, k, l⟩ := mem_cocompact.mp tail
    have cr : Continuous r := continuous_iff_continuousAt.mpr (fun x => (hr x).continuous)
    have cn : Continuous n := continuous_iff_continuousAt.mpr (fun x => (hn x).continuous)
    have closed : IsClosed (Sweep.levelSurface r n) :=
      (isClosed_Ici.preimage cr).inter (isClosed_singleton.preimage cn)
    refine k.of_isClosed_subset closed (fun x m => ?_)
    by_contra d
    have e : f x = 1 := l d
    exact ne (by simpa [tilt, e, tiltProjection_apply] using m.2)
  · intro x z
    by_cases e : r x = 0
    · intro u
      obtain ⟨v, d⟩ := rank x ((boundary x).mpr ⟨e, z⟩) (0, u)
      exact ⟨v, congrArg Prod.snd d⟩
    exact ambient x z e (hi x) (hr x)
  · intro x m u v
    have z := (test x).mp m
    rw [wedge_area, ← w, (h x).phaseFrame_jet z, (h x).phaseFrame_jet z, area_mul,
      mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero ((h x).no_common_zero z))))]
    refine iff_of_eq (congrArg (0 < ·) ?_)
    rw [orient, dr, dr, dn, dn, area]
    ring

  · intro x m z
    obtain ⟨g, t, rfl, im, e, s⟩ := curve x m z (fun y =>
      disjoint_left.mp p.away m ((boundary x).mpr ⟨y, z⟩))
    exact ⟨_, _, rfl, im.smoothAt, e mid, here_onto (im.smoothAt.comp_smoothMap (hn _)) s⟩

end SweepData

lemma Needle.param {p : Pair M} {n x}
    (h : Needle p n x) :
    ∃ f : ℝ → M.X, f (n x) = x ∧ SmoothAt R M f (n x) ∧
      _root_.Filter.map f (𝓝 (n x)) = 𝓝[TangleCategory.support p.fixedBlue] x ∧
      n ∘ f =ᶠ[𝓝 (n x)] id := by
  obtain ⟨g, t, rfl, sm, e, d⟩ := h
  rw [show n (g t) = (n ∘ g) t from rfl]
  refine ⟨g ∘ d.inv, congrArg g d.at_inv,
    d.localDiffeoAt_inv.smoothAt.comp_smoothMap (by rw [d.at_inv]; exact sm),
    ?_, d.right⟩
  rw [← map_map, d.localDiffeoAt_inv.map, d.at_inv, e]

lemma finite_if_isolated {X : Type} [TopologicalSpace X] {s : Set X}
    (k : IsCompact s)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, y = x) : s.Finite := by
  refine k.finite (isDiscrete_iff_nhdsWithin.mpr (fun x m => le_antisymm ?_ ?_))
  · exact fun u n => (h x m).mono fun _ e => e.symm ▸ (show x ∈ u from n)
  · exact fun u n => show x ∈ u from mem_of_mem_nhdsWithin m n

namespace SweepData

variable {p : Pair M} (F : SweepData p)

abbrev levelSurface := Sweep.levelSurface F.realPart F.imagPart

def markedIntersections := F.levelSurface ∩ TangleCategory.support p.fixedBlue

lemma realPart_pos {x} (m : x ∈ F.markedIntersections) : 0 < F.realPart x :=
  m.1.1.lt_of_ne fun e => disjoint_left.mp p.away m.2
    ((F.boundary x).mpr ⟨e.symm, m.1.2⟩)

lemma markedIntersections_finite [T2Space M.X] : F.markedIntersections.Finite := by
  refine finite_if_isolated (F.compact.inter_right p.tidyBlue.compact.isClosed) ?_
  intro x m
  obtain ⟨g, e, _, k, r⟩ := (F.needle x m.2 m.1.2).param
  have h : ∀ᶠ y in 𝓝[TangleCategory.support p.fixedBlue] x, F.imagPart y = F.imagPart x → y = x := by
    rw [← k, eventually_map]
    exact r.mono fun _ eq z => (congrArg g (eq.symm.trans z)).trans e
  filter_upwards [self_mem_nhdsWithin, h.filter_mono (nhdsWithin_mono _ inter_subset_right)]
    with _ n i using i (n.1.2.trans m.1.2.symm)

end SweepData

end Sweep
end Diagram

end

end OAI.Geometry.ExoticSphere
