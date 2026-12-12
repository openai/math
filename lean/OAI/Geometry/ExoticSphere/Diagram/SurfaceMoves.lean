import OAI.Geometry.ExoticSphere.Diagram.CorrectionSurface

/-!
Regular zero sets on a compact surface represent correction links. Cutting and pasting away from a
protected subset relates these links by local moves.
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

structure ProtectedSurface (M : OpenManifold 3) where
  blueFrame : Frame M
  tidy : CompactFraming M blueFrame
  surface : Set M.X
  protectedPoints : Set M.X
  definingFunction : M.X → ℝ
  compact : IsCompact surface
  protectedSet : IsCompact protectedPoints
  sub : protectedPoints ⊆ surface
  smoothAt (x) : SmoothAt M R definingFunction x
  zero : ∀ x ∈ surface, definingFunction x = 0
  regular : ∀ x ∈ surface, Surjective (diff M definingFunction x)
  soft : ∀ x ∈ surface, x ∉ protectedPoints → ∀ᶠ y in 𝓝 x, definingFunction y = 0 → y ∈ surface
  contact : surface ∩ TangleCategory.support blueFrame ⊆ protectedPoints

namespace ProtectedSurface

variable {M : OpenManifold 3} (L : ProtectedSurface M)

structure RegularAt (h : M.X → ℝ) (x : M.X) : Prop where
  smoothAt : SmoothAt M R h x
  rank : h x = 0 → rankTwo M h L.definingFunction x
  ne : x ∈ L.protectedPoints → h x ≠ 0

structure TransverseCut where
  h : M.X → ℝ
  regularAt : ∀ x ∈ L.surface, L.RegularAt h x

def complexChart : (ℝ × ℝ) ≃L[ℝ] Skein.Euclidean 2 :=
  Complex.equivRealProdCLM.symm.trans inPlane.symm.toContinuousLinearEquiv

lemma wedge_complexChart (a b) :
    wedge (complexChart a) (complexChart b) = a.1 * b.2 - a.2 * b.1 := by
  have e x : inPlane (complexChart x) = Complex.equivRealProdCLM.symm x :=
    inPlane.apply_symm_apply _
  rw [wedge_area, e, e]; rfl

variable {L}

namespace TransverseCut

variable (t : L.TransverseCut) {x : M.X}

lemma smoothAt (m : x ∈ L.surface) : SmoothAt M R t.h x := (t.regularAt x m).smoothAt

lemma ne (m : x ∈ L.protectedPoints) : t.h x ≠ 0 := (t.regularAt x (L.sub m)).ne m

def mark : M.X → Skein.Euclidean 2 := fun y => complexChart (t.h y, L.definingFunction y)

lemma smooth_mark (m : x ∈ L.surface) : SmoothAt M (TangleCategory.Euclidean 2) t.mark x :=
  ((t.smoothAt m).prodVec (L.smoothAt x)).post complexChart complexChart.contDiff _

lemma jet (m : x ∈ L.surface) :
    derivAt M (TangleCategory.Euclidean 2) t.mark x = complexChart.toContinuousLinearMap.comp
      ((diff M t.h x).prod (diff M L.definingFunction x)) := by
  have e :=
    ((t.smoothAt m).prodVec (L.smoothAt x)).d_post complexChart.toContinuousLinearMap
      (TangleCategory.Euclidean 2).atlas.dim
  rw [(t.smoothAt m).d_prodVec (L.smoothAt x)] at e
  exact e

def line := L.surface ∩ {y | t.h y = 0}

lemma compact [T2Space M.X] : IsCompact t.line := by
  have c : ContinuousOn t.h L.surface :=
    fun _ m => (t.smoothAt m).continuous.continuousWithinAt
  exact L.compact.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed L.compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left

lemma surj (m : x ∈ t.line) : Surjective (derivAt M (TangleCategory.Euclidean 2) t.mark x) := by
  rw [t.jet m.1]
  exact complexChart.surjective.comp ((t.regularAt _ m.1).rank m.2)

open Classical in
def red : Frame M := fun y =>
  if y ∈ t.line then derivAt M (TangleCategory.Euclidean 2) t.mark y else 0

lemma red_mem (m : x ∈ t.line) :
    t.red x = derivAt M (TangleCategory.Euclidean 2) t.mark x := ite_eq_left m

lemma red_out (n : x ∉ t.line) : t.red x = 0 := ite_eq_right n

lemma supp_red : TangleCategory.support t.red = t.line := by
  ext x
  refine ⟨fun h => by_contra fun n => h (t.red_out n), fun m => ?_⟩
  change t.red x ≠ 0
  rw [t.red_mem m]
  intro e
  obtain ⟨v, n⟩ := exists_ne (0 : Skein.Euclidean 2)
  obtain ⟨w, rfl⟩ := t.surj m v
  rw [e] at n
  exact n rfl

lemma away (m : x ∈ t.line) : x ∉ L.protectedPoints := fun n => t.ne n m.2

lemma disjoint_supports : Disjoint (TangleCategory.support L.blueFrame) (TangleCategory.support t.red) := by
  rw [supp_red]
  exact disjoint_left.mpr fun _ m n => t.away n (L.contact ⟨n.1, m⟩)

lemma sign (m : x ∈ t.line) (v w) :
    wedge (t.red x v) (t.red x w) = orient M t.h L.definingFunction x v w := by
  rw [t.red_mem m, t.jet m.1]
  exact wedge_complexChart _ _

lemma tidy [T2Space M.X] : CompactFraming M t.red := by
  refine ⟨fun x => ?_, by rw [supp_red]; exact t.compact⟩
  by_cases m : x ∈ t.line
  · refine ⟨_, t.smooth_mark m.1, ?_⟩
    rw [supp_red]
    filter_upwards [L.soft x m.1 (t.away m)] with y s
    refine ⟨?_, fun n => by rw [t.red_mem n]; exact ⟨t.surj n, rfl⟩⟩
    have k : t.mark y = 0 ↔ t.h y = 0 ∧ L.definingFunction y = 0 := by
      simp [mark, Prod.mk_eq_zero]
    exact k.trans ⟨fun h => ⟨s h.2, h.1⟩, fun h => ⟨h.2, L.zero _ h.1⟩⟩
  · refine regularFrameAt_zero.congr ?_
    filter_upwards [t.compact.isClosed.isOpen_compl.mem_nhds m] with y n
    exact (t.red_out n).symm

def coloredDiagram [T2Space M.X] : ColoredLink M :=
  ⟨L.blueFrame, t.red, L.tidy, t.tidy, t.disjoint_supports⟩

lemma red_off (n : x ∉ L.surface) : t.red x = 0 :=
  t.red_out (fun m => n m.1)

lemma red_congr {t' : L.TransverseCut} (m : x ∈ L.surface → t.h =ᶠ[𝓝 x] t'.h) :
    t.red x = t'.red x := by
  by_cases k : x ∈ L.surface
  · have e := m k
    by_cases z : t.h x = 0
    · rw [t.red_mem ⟨k, z⟩, t'.red_mem ⟨k, (e.eq_of_nhds).symm.trans z⟩]
      apply d_congr
      exact e.mono fun _ h => congrArg complexChart (Prod.ext h rfl)
    · rw [t.red_out (fun w => z w.2), t'.red_out (fun w => z (e.eq_of_nhds.trans w.2))]
  rw [t.red_off k, t'.red_off k]

lemma coloredDiagram_eq [T2Space M.X] {t' : L.TransverseCut} (r : t.red = t'.red) :
    t.coloredDiagram = t'.coloredDiagram := by
  unfold coloredDiagram
  congr 1

lemma coloredDiagram_congr [T2Space M.X] {t' : L.TransverseCut} (h : t.h =ᶠ[𝓝ˢ L.surface] t'.h) :
    t.coloredDiagram = t'.coloredDiagram :=
  t.coloredDiagram_eq (funext fun _ => t.red_congr fun k => h.filter_mono (nhds_le_nhdsSet k))

end TransverseCut

lemma TransverseCut.red_off_region [T2Space M.X] {s : Set M.X} (t t' : L.TransverseCut)
    (e : t.h =ᶠ[𝓝ˢ (s ∩ L.surface)] t'.h) :
    t.red =ᶠ[𝓝ˢ s] t'.red := by
  refine eventually_nhdsSet_iff_forall.mpr (fun x m => ?_)
  by_cases k : x ∈ L.surface
  · exact (e.filter_mono (nhds_le_nhdsSet ⟨m, k⟩)).eventually_nhds.mono
      fun _ h => t.red_congr (fun _ => h)
  filter_upwards [L.compact.isClosed.isOpen_compl.mem_nhds k] with y n
  rw [t.red_off n, t'.red_off n]

namespace RegularAt

variable {h g : M.X → ℝ} {x : M.X}

lemma congr (p : L.RegularAt h x) (e : h =ᶠ[𝓝 x] g) : L.RegularAt g x :=
  ⟨p.smoothAt.congr e, by
    rw [rankTwo, diff, ← d_congr (A := M) (B := R) e, ← e.eq_of_nhds]
    exact p.rank, by rw [← e.eq_of_nhds]; exact p.ne⟩

lemma near [T2Space M.X] (p : L.RegularAt h x) : ∀ᶠ y in 𝓝 x, L.RegularAt h y := by
  by_cases z : h x = 0
  · have outside :=
      L.protectedSet.isClosed.isOpen_compl.mem_nhds (show x ∉
          L.protectedPoints from fun m => p.ne m z)
    have q := p.smoothAt.pair (L.smoothAt x)
    have r := q.surjective_near (by rw [p.smoothAt.d_pair (L.smoothAt x)]; exact p.rank z)
    filter_upwards [p.smoothAt.near, outside, r] with y sy out d
    rw [sy.d_pair (L.smoothAt y)] at d
    exact ⟨sy, fun _ => d, fun m => (out m).elim⟩
  filter_upwards [p.smoothAt.near, p.smoothAt.continuous.eventually (isOpen_ne.mem_nhds z)]
    with y sy n
  exact ⟨sy, fun m => (n m).elim, fun _ => n⟩

end RegularAt

section Spread

variable [T2Space M.X] [SecondCountableTopology M.X]

omit [T2Space M.X] in
private lemma generic_transversality (L : ProtectedSurface M) {h b : M.X → ℝ}
    (sh : ∀ x, SmoothAt M R h x) (sb : ∀ x, SmoothAt M R b x) :
    ∀ᶠ p in haarAE ℝ, ∀ x ∈ L.surface, b x ≠ 0 →
      bumpPerturbation h b p x = 0 → rankTwo M (bumpPerturbation h b p) L.definingFunction x := by
  let F := uncurry (bumpPerturbation h b)
  let G := fun z : ℝ × M.X => (F z, L.definingFunction z.2)
  filter_upwards [haarAE_slice R.atlas.dim M (R.prod R) G (0, 0)] with p hp
  intro x m ne z

  have f : SmoothAt (R.prod M) R F (p, x) :=
    (smoothAt_snd.comp_smoothMap (sh x)).add ((smoothAt_snd.comp_smoothMap (sb x)).smul smoothAt_fst)
  have g := f.pair (smoothAt_snd.comp_smoothMap (L.smoothAt x))
  rw [rankTwo, diff, diff, ← (bumpPerturbation_smoothAt (sh x) (sb x) p).d_pair (L.smoothAt x)]
  refine hp x (Prod.ext z (L.zero x m)) g ?_
  rintro ⟨a, d⟩
  obtain ⟨v, w⟩ := L.regular x m d
  change ℝ at a
  let DF : ModelSpace (R.prod M) →L[ℝ] ℝ := derivAt (R.prod M) R F (p, x)
  let u : ℝ := (a - DF (0, v)) / b x
  refine ⟨(u, v), ?_⟩
  change derivAt (R.prod M) (R.prod R) (fun z => (F z, (L.definingFunction ∘ Prod.snd) z))
    (p, x) _ = _
  rw [f.d_pair (smoothAt_snd.comp_smoothMap (L.smoothAt x)), (L.smoothAt x).d_comp smoothAt_snd,
      d_snd]
  refine Prod.ext (?_ : DF (u, v) = a) w
  have r : DF (u, 0) = b x * u := by
    let k : ℝ →L[ℝ] ℝ := b x • ContinuousLinearMap.id ℝ ℝ
    have j : derivAt R R (fun y : ℝ => F (y, x)) p = k := by
      rw [d_self]
      exact (k.hasFDerivAt.const_add (h x)).fderiv
    exact (f.d_slice_left u).symm.trans (DFunLike.congr_fun j u)
  rw [show (u, v) = (u, 0) + (0, v) by simp, map_add, r]
  dsimp [u]
  rw [mul_div_cancel₀ _ ne, sub_add_cancel]

omit [T2Space M.X] [SecondCountableTopology M.X] in
private lemma diff_nib {x} {f b : M.X → ℝ} (hf : SmoothAt M R f x)
    (hb : SmoothAt M R b x) (z : b x = 0) (p : ℝ) :
    diff M (bumpPerturbation f (fun y => b y * b y) p) x = diff M f x := by
  let g := fun y => b y • p
  have hsmooth : SmoothAt M R g x := hb.smul (smoothAt_const (B := R) _)
  have e : g x = 0 := by simp [g,z]
  have a : bumpPerturbation f (fun y => b y * b y) p = fun y => f y + b y • g y := by
    funext y; rw [bumpPerturbation, mul_smul]
  rw [a, diff]
  erw [hf.d_add (hb.smul hsmooth), hb.d_smul hsmooth, e, z]
  erw [zero_smul ℝ (A := ModelSpace M →L[ℝ] ℝ)]
  ext v
  simp [diff]

theorem spread {C : Set M.X} {h : M.X → ℝ} (k : IsCompact C)
    (sub : L.protectedPoints ⊆ C) (good : ∀ x ∈ C, L.RegularAt h x) :
    ∃ t : L.TransverseCut, t.h =ᶠ[𝓝ˢ C] h := by
  have := locallyCompact M
  obtain ⟨U, op, inU, G⟩ := eventually_nhdsSet_iff_exists.mp
    (eventually_nhdsSet_iff_forall.mpr (fun x m => (good x m).near))
  obtain ⟨D, c, inD, dU⟩ := exists_compact_between k op inU
  obtain ⟨F, hF, e⟩ : ∃ F : M.X → ℝ, (∀ x, SmoothAt M R F x) ∧ EqOn F h D :=
    extend_vec M R.atlas.dim c.isClosed (fun x m => (G x (dU m)).smoothAt.smoothGermWithin)
  obtain ⟨r, hr, _, k0, k1⟩ := bump M k.isClosed
    (isOpen_interior (s := D)).isClosed_compl (disjoint_left.mpr (fun _ m n => n (inD m)))
  let b (x) : ℝ := r x * r x
  have hb : ∀ x, SmoothAt M R b x := fun x => (hr x).mul (hr x)
  obtain ⟨p, hp⟩ := (generic_transversality L hF hb).exists
  have eq : bumpPerturbation F b p =ᶠ[𝓝ˢ C] h := by
    filter_upwards [k0, isOpen_interior.mem_nhdsSet.mpr inD] with x z m
    simp [bumpPerturbation, b, show r x = 0 from z, e (interior_subset m)]

  refine ⟨⟨bumpPerturbation F b p, fun x m => ?_⟩, eq⟩
  refine ⟨bumpPerturbation_smoothAt (hF x) (hb x) p, ?_, ?_⟩
  · by_cases z : b x = 0
    · have rz : r x = 0 := by simpa [b] using z
      have d : x ∈ interior D := by
        by_contra n
        have : r x = 1 := (k1.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
        linarith
      have sf := (G x (dU (interior_subset d))).congr
        (e.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp d))
      rw [rankTwo, diff_nib (hF x) (hr x) rz, bumpPerturbation, z, zero_smul, add_zero]
      exact sf.rank
    exact hp x m z
  · intro k
    rw [(eq.filter_mono (nhds_le_nhdsSet (sub k))).eq_of_nhds]
    exact (good x (sub k)).ne k

theorem spread_two {C D : Set M.X} {h g : M.X → ℝ}
    (c : IsCompact C) (d : IsCompact D) (sub : L.protectedPoints ⊆ C ∪ D)
    (good : ∀ x ∈ C, L.RegularAt h x) (good' : ∀ x ∈ D, L.RegularAt g x)
    (e : h =ᶠ[𝓝ˢ (C ∩ D)] g) :
    ∃ t : L.TransverseCut, t.h =ᶠ[𝓝ˢ C] h ∧ t.h =ᶠ[𝓝ˢ D] g := by
  classical
  have := locallyCompact M
  obtain ⟨U, o, l, w⟩ := eventually_nhdsSet_iff_exists.mp e
  obtain ⟨V, op, m, r⟩ := normal_exists_closure_subset c.isClosed
    (d.isClosed.isOpen_compl.union o) (fun x hx => by
      by_cases n : x ∈ D
      · exact Or.inr (l ⟨hx, n⟩)
      exact Or.inl n)
  let f := fun x => if x ∈ V then h x else g x
  have left : f =ᶠ[𝓝ˢ C] h :=
    eventually_of_mem (op.mem_nhdsSet.mpr m) (fun _ k => ite_eq_left k)
  have right : f =ᶠ[𝓝ˢ D] g := by
    refine eventually_nhdsSet_iff_forall.mpr (fun x hx => ?_)
    by_cases n : x ∈ closure V
    · filter_upwards [o.eventually_mem ((r n).resolve_left (fun d => d hx))]
        with y u using by simp [f,w y u]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds n]
      with y d using ite_eq_right (fun m => d (subset_closure m))

  obtain ⟨t, q⟩ := ProtectedSurface.spread (c.union d) sub (h := f) (fun x n => n.elim
    (fun hc => (good x hc).congr ((left.filter_mono (nhds_le_nhdsSet hc)).symm))
    (fun hd => (good' x hd).congr ((right.filter_mono (nhds_le_nhdsSet hd)).symm)))
  exact ⟨t, (q.filter_mono (nhdsSet_mono subset_union_left)).trans left,
    (q.filter_mono (nhdsSet_mono subset_union_right)).trans right⟩

end Spread

section Shift

variable [T2Space M.X]

/-- Local principle for a compact patch. -/
def SupportInvariance (L : ProtectedSurface M) (o : Orientation.Field M) (u : Set M.X) : Prop :=
  ∀ t t' : L.TransverseCut, t.h =ᶠ[𝓝ˢ (L.surface \ u)] t'.h →
    RedConnected o t.coloredDiagram t'.coloredDiagram

def LocalInvariance (L : ProtectedSurface M) (o : Orientation.Field M) : Prop :=
  ∀ x ∈ L.surface, x ∉ L.protectedPoints → ∃ u ∈ 𝓝 x, L.SupportInvariance o u

variable [SecondCountableTopology M.X] {o : Orientation.Field M}

lemma adjust (t s : L.TransverseCut) (like : ∀ x ∈ L.protectedPoints, 0 < t.h x ↔ 0 < s.h x) :
    ∃ t' : L.TransverseCut, t.coloredDiagram = t'.coloredDiagram ∧
      s.h =ᶠ[𝓝ˢ L.protectedPoints] t'.h := by
  let ok (x) := (0 < t.h x ∧ 0 < s.h x) ∨ (t.h x < 0 ∧ s.h x < 0)
  have span : ∀ᶠ x in 𝓝ˢ L.protectedPoints, ok x := by
    refine eventually_nhdsSet_iff_forall.mpr (fun x m => ?_)
    have g : ContinuousAt t.h x := (t.smoothAt (L.sub m)).continuous
    have h : ContinuousAt s.h x := (s.smoothAt (L.sub m)).continuous
    by_cases p : 0 < t.h x
    · exact ((g.eventually (Ioi_mem_nhds p)).and
        (h.eventually (Ioi_mem_nhds ((like x m).mp p)))).mono fun _ => Or.inl

    · have q := mt (like x m).mpr p
      exact ((g.eventually (Iio_mem_nhds ((not_lt.mp p).lt_of_ne (t.ne m)))).and
        (h.eventually (Iio_mem_nhds ((not_lt.mp q).lt_of_ne (s.ne m))))).mono fun _ => Or.inr
  obtain ⟨u, ou, m, r⟩ := eventually_nhdsSet_iff_exists.mp span
  obtain ⟨b, sb, pos, edge, border⟩ := bump M L.protectedSet.isClosed ou.isClosed_compl
    (disjoint_left.mpr (fun _ k n => n (m k)))
  let h := fun x => s.h x + b x * (t.h x - s.h x)
  have out {x} (n : x ∉ u) : t.h =ᶠ[𝓝 x] h := by
    filter_upwards [border.filter_mono (nhds_le_nhdsSet n)] with y e
    simp [h, show b y = 1 from e]
  have good x (k : x ∈ u) : t.h x ≠ 0 ∧ h x ≠ 0 := by
    obtain ⟨p, q⟩ := pos x
    rcases r x k with ⟨a,c⟩|⟨a,c⟩
    · refine ⟨a.ne', ne_of_gt ?_⟩
      dsimp only [h]
      rcases le_or_gt (t.h x) (s.h x) with d|d <;> nlinarith
    · refine ⟨a.ne, ne_of_lt ?_⟩
      dsimp only [h]
      rcases le_or_gt (t.h x) (s.h x) with d|d <;> nlinarith

  have safe : ∀ x ∈ L.surface, L.RegularAt h x := by
    intro x k
    by_cases n : x ∈ u
    · exact ⟨(s.smoothAt k).add ((sb x).mul ((t.smoothAt k).sub (s.smoothAt k))),
        fun z => ((good x n).2 z).elim, fun _ => (good x n).2⟩
    exact (t.regularAt x k).congr (out n)
  let t' : L.TransverseCut := ⟨h, safe⟩
  refine ⟨t', t.coloredDiagram_eq ?_, ?_⟩
  · funext x
    by_cases n : x ∈ u
    · rw [t.red_out (fun z => (good x n).1 z.2), t'.red_out (fun z => (good x n).2 z.2)]
    exact t.red_congr fun _ => out n
  · change s.h =ᶠ[𝓝ˢ L.protectedPoints] h
    filter_upwards [edge] with x e
    simp [h, show b x = 0 from e]

variable {u v : Set M.X}

omit [SecondCountableTopology M.X] in
lemma SupportInvariance.mono (h : L.SupportInvariance o u) (sub : v ⊆ u) :
    L.SupportInvariance o v :=
  fun t s e => h t s (e.filter_mono (nhdsSet_mono (fun _ m =>
    ⟨m.1, fun k => m.2 (sub k)⟩)))

lemma SupportInvariance.union (a : L.SupportInvariance o u) (b : L.SupportInvariance o v)
    (p : IsOpen u) (q : IsOpen v) (safe : u ⊆ L.protectedPointsᶜ) : L.SupportInvariance o
      (u ∪ v) := by
  intro t s e
  obtain ⟨k, g, h⟩ := spread_two (L.compact.diff p) (L.compact.diff q)
    (fun _ m => Or.inl ⟨L.sub m, fun n => safe n m⟩)
    (fun x m => t.regularAt x m.1) (fun x m => s.regularAt x m.1)
    (e.filter_mono (nhdsSet_mono (fun _ m => ⟨m.1.1, fun n => n.elim m.1.2 m.2.2⟩)))
  exact .trans _ _ _ (a t k g.symm) (b k s h)

/-- Main consequence of the local principle. -/
lemma LocalInvariance.equiv (a : L.LocalInvariance o)
    (t s : L.TransverseCut) (like : ∀ x ∈ L.protectedPoints, 0 < t.h x ↔ 0 < s.h x) :
    RedConnected o t.coloredDiagram s.coloredDiagram := by
  obtain ⟨t', r, e⟩ := adjust t s like
  obtain ⟨U, op, m, k⟩ := eventually_nhdsSet_iff_exists.mp e.symm
  have cover :
      ∃ V, IsOpen V ∧ L.surface \ U ⊆ V ∧ V ⊆ L.protectedPointsᶜ ∧ L.SupportInvariance o V := by
    refine (L.compact.diff op).induction_on ?_ ?_ ?_ ?_

    · refine ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, ?_⟩
      intro r s k
      rw [sdiff_empty] at k
      rw [r.coloredDiagram_congr k]; exact .refl _
    · rintro _ _ n ⟨V, o, l, k, p⟩
      exact ⟨V, o, n.trans l, k, p⟩
    · rintro _ _ ⟨V, o, l, k, p⟩ ⟨W, o', l', k', p'⟩
      exact ⟨_, o.union o', union_subset_union l l', union_subset k k', p.union p' o o' k⟩
    · intro x j
      have n : x ∉ L.protectedPoints := fun z => j.2 (m z)
      obtain ⟨u, f, p⟩ := a x j.1 n
      let W := interior u ∩ L.protectedPointsᶜ
      have g : IsOpen W := isOpen_interior.inter L.protectedSet.isClosed.isOpen_compl
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (g.mem_nhds ⟨mem_interior_iff_mem_nhds.mpr f, n⟩),
        W, g, Subset.rfl, inter_subset_right, p.mono (fun _ d => interior_subset d.1)⟩
  obtain ⟨V, _, l, _, p⟩ := cover
  rw [r]
  refine p t' s (eventually_nhdsSet_iff_exists.mpr ⟨U, op, ?_, k⟩)
  exact fun _ d => by_contra fun z => d.2 (l ⟨d.1, z⟩)

end Shift

structure IsolatedPoint (L : ProtectedSurface M) (x : M.X) : Prop where
  prot : x ∈ L.protectedPoints
  isolated : IsCompact (L.protectedPoints \ {x})
  soft : ∀ᶠ y in 𝓝 x, L.definingFunction y = 0 → y ∈ L.surface
  needle : ∃ g : ℝ → M.X, g 0 = x ∧ SmoothAt R M g (0 : ℝ) ∧
    _root_.Filter.map g (𝓝 0) = 𝓝[TangleCategory.support L.blueFrame] x ∧ L.definingFunction ∘ g =ᶠ[𝓝 (0 : ℝ)] id

def SignInvariance [T2Space M.X] (L : ProtectedSurface M) (o : Orientation.Field M) (x : M.X) :
    Prop :=
  ∀ t s : L.TransverseCut, (∀ y ∈ L.protectedPoints \ {x}, 0 < t.h y ↔ 0 < s.h y) →
    RedConnected o t.coloredDiagram s.coloredDiagram

theorem LocalInvariance.regularAt [T2Space M.X] [SecondCountableTopology M.X]
    {o : Orientation.Field M}
    (a : L.LocalInvariance o) {P : Set M.X} (p : P.Finite)
    (pin : ∀ x ∈ P, L.IsolatedPoint x)
    (flip : ∀ x ∈ P, L.SignInvariance o x)
    (t s : L.TransverseCut) (like : ∀ y ∈ L.protectedPoints \ P, 0 < t.h y ↔ 0 < s.h y) :
    RedConnected o t.coloredDiagram s.coloredDiagram := by
  induction P, p using Set.Finite.induction_on generalizing t with
  | empty =>
    rw [sdiff_empty] at like
    exact a.equiv t s like
  | @insert x P n _ ih =>
    let px := pin x (mem_insert _ _)
    have ex := px.prot

    obtain ⟨r, l, k⟩ := spread_two px.isolated (isCompact_singleton (x := x))
      (L := L) (by grind)
      (fun y m => t.regularAt y (L.sub m.1))
      (fun y m => s.regularAt y (L.sub (mem_singleton_iff.mp m ▸ ex)))
      (by rw [show (L.protectedPoints \ {x}) ∩ {x} = ∅ by grind, nhdsSet_empty]; exact eventually_bot)
    refine .trans _ r.coloredDiagram _ (flip x (mem_insert _ _) t r ?_)
      (ih (fun y m => pin y (Or.inr m)) (fun y m => flip y (Or.inr m)) r ?_)
    · intro y m; rw [(l.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds]
    · intro y m
      by_cases e : y ∈ ({x} : Set M.X)
      · rw [(k.filter_mono (nhds_le_nhdsSet e)).eq_of_nhds]
      rw [(l.filter_mono (nhds_le_nhdsSet ⟨m.1, e⟩)).eq_of_nhds]
      exact like y ⟨m.1, fun n => n.elim e m.2⟩

end ProtectedSurface

structure LocalTheory : Prop where
  album {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X] (L : ProtectedSurface M)
    (o : Orientation.Field M) : L.LocalInvariance o
  flip {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X] (L : ProtectedSurface M)
    (o : Orientation.Field M) {x} : L.IsolatedPoint x → L.SignInvariance o x

namespace SweepData

variable {M : OpenManifold 3} {p : Pair M}

structure CutoffRegion (F : SweepData p) where
  cutoff : M.X → ℝ
  smoothAt (x) : SmoothAt M R cutoff x
  vals (x) : cutoff x ∈ Icc (0 : ℝ) 1
  left : cutoff =ᶠ[𝓝ˢ (TangleCategory.support p.start.red)] 0
  right : cutoff =ᶠ[𝓝ˢ (TangleCategory.support p.stop.red)] 1
  transitionRegion : Set M.X
  compact : IsCompact transitionRegion
  sub : F.levelSurface ⊆ interior transitionRegion
  edge : ∀ x ∈ transitionRegion, F.realPart x < 0 → (cutoff x = 0 ∨ cutoff x = 1) ∧ x ∉ TangleCategory.support p.fixedBlue

variable [T2Space M.X]

lemma cutoffRegion [SecondCountableTopology M.X] (F : SweepData p) : Nonempty (CutoffRegion F) := by
  obtain ⟨b, sb, v, l, r⟩ :=
    bump M p.start.compactFramingRed.compact.isClosed p.stop.compactFramingRed.compact.isClosed
    p.split
  have e : ∀ᶠ x in 𝓝ˢ F.levelSurface, F.realPart x < 0 →
      (b x = 0 ∨ b x = 1) ∧ x ∉ TangleCategory.support p.fixedBlue := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x m
    rcases m.1.lt_or_eq with h|h
    · have c : ContinuousAt F.realPart x := (F.smoothAt_r x).continuous
      filter_upwards [c.eventually (Ioi_mem_nhds h)] with y d using fun n => (d.not_gt n).elim

    · have d := (F.boundary x).mpr ⟨h.symm, m.2⟩
      have n := p.tidyBlue.compact.isClosed.isOpen_compl.mem_nhds
        (disjoint_left.mp p.away.symm d)
      rw [p.edge] at d
      rcases d with k|k
      · filter_upwards [n, l.filter_mono (nhds_le_nhdsSet k)] with y z e using
          fun _ => ⟨Or.inl e, z⟩
      · filter_upwards [n, r.filter_mono (nhds_le_nhdsSet k)] with y z e using
          fun _ => ⟨Or.inr e, z⟩
  have := locallyCompact M
  obtain ⟨U, o, m, h⟩ := eventually_nhdsSet_iff_exists.mp e
  obtain ⟨W, k, d, w⟩ := exists_compact_between F.compact o m
  exact ⟨b, sb, v, l, r, W, k, d, fun x m => h x (w m)⟩

namespace CutoffRegion

variable {F : SweepData p} (P : CutoffRegion F) {x : M.X}

def supportOnSurface := P.transitionRegion ∩ {y | F.imagPart y = 0}

def hem := P.supportOnSurface \ interior P.transitionRegion

omit [T2Space M.X] in
lemma fits : F.levelSurface ⊆ P.supportOnSurface := fun _ m => ⟨interior_subset (P.sub m), m.2⟩

omit [T2Space M.X] in
lemma isCompact_supportOnSurface : IsCompact P.supportOnSurface := by
  have c : Continuous F.imagPart :=
    continuous_iff_continuousAt.mpr (fun x => (F.smoothAt_n x).continuous)
  exact P.compact.inter_right (isClosed_singleton.preimage c)

omit [T2Space M.X] in
lemma hem_compact : IsCompact P.hem := P.isCompact_supportOnSurface.diff isOpen_interior

def protectedSurface : ProtectedSurface M where
  blueFrame := p.fixedBlue
  tidy := p.tidyBlue
  surface := P.supportOnSurface
  protectedPoints := P.hem ∪ F.markedIntersections
  definingFunction := F.imagPart
  compact := P.isCompact_supportOnSurface
  protectedSet := P.hem_compact.union F.markedIntersections_finite.isCompact
  sub := union_subset sdiff_subset (inter_subset_left.trans P.fits)
  smoothAt := F.smoothAt_n
  zero _ m := m.2
  regular x m := F.regular x m.2
  contact := by
    rintro x ⟨m, i⟩
    rcases lt_or_ge (F.realPart x) 0 with h|h
    · exact ((P.edge x m.1 h).2 i).elim
    · exact Or.inr ⟨⟨h, m.2⟩, i⟩
  soft := by
    intro x m n
    have k : x ∈ interior P.transitionRegion := by_contra (fun h => n (Or.inl ⟨m, h⟩))
    filter_upwards [mem_interior_iff_mem_nhds.mp k] with y h using fun z => ⟨h, z⟩

lemma isolatedPoint (m : x ∈ F.markedIntersections) : P.protectedSurface.IsolatedPoint x where
  prot := Or.inr m
  isolated := by
    have e := P.sub m.1
    rw [show P.protectedSurface.protectedPoints = P.hem ∪ F.markedIntersections from rfl,
      union_sdiff_distrib,show P.hem \ {x} = P.hem by grind [hem]]
    exact P.hem_compact.union (F.markedIntersections_finite.subset sdiff_subset).isCompact
  soft := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (P.sub m.1)] with y h using fun z => ⟨h, z⟩
  needle := by
    have n := (F.needle x m.2 m.1.2).param
    rw [m.1.2] at n; exact n

omit [T2Space M.X] in
lemma out (m : x ∈ P.hem) : F.realPart x < 0 :=
  lt_of_not_ge (fun h => m.2 (P.sub ⟨h, m.1.2⟩))

lemma far {x} (m : x ∈ P.protectedSurface.protectedPoints) : F.realPart x ≠ 0 :=
  m.elim (fun n => (P.out n).ne) (fun n => (F.realPart_pos n).ne')

def low (y) := (1 - P.cutoff y) * F.realPart y + P.cutoff y

def high (y) := P.cutoff y * (-F.realPart y) - (1 - P.cutoff y)

omit [T2Space M.X] in
lemma lowLeft (m : x ∈ TangleCategory.support p.start.red) : P.low =ᶠ[𝓝 x] F.realPart := by
  filter_upwards [P.left.filter_mono (nhds_le_nhdsSet m)] with y e
  simp [low, show P.cutoff y = 0 from e]

omit [T2Space M.X] in
lemma highRight (m : x ∈ TangleCategory.support p.stop.red) : P.high =ᶠ[𝓝 x] fun y => -F.realPart y := by
  filter_upwards [P.right.filter_mono (nhds_le_nhdsSet m)] with y e
  simp [high, show P.cutoff y = 1 from e]

omit [T2Space M.X] in
lemma exterior (m : x ∈ P.transitionRegion) (h : F.realPart x < 0) :
    P.low x ≠ 0 ∧ P.high x ≠ 0 ∧ (0 < P.low x ↔ 0 < P.high x) := by
  rcases (P.edge x m h).1 with b|b
  · simp [low, high, b, h.ne, h.not_gt]
  · simp [low, high, b, h.ne, h]

omit [T2Space M.X] in
lemma tests (m : x ∈ P.supportOnSurface) :
    (P.low x = 0 ↔ x ∈ TangleCategory.support p.start.red) ∧
    (P.high x = 0 ↔ x ∈ TangleCategory.support p.stop.red) := by
  by_cases z : F.realPart x = 0
  · have d := (F.boundary x).mpr ⟨z, m.2⟩
    rw [p.edge] at d
    rcases d with k|k
    · have b : P.cutoff x = 0 := (P.left.filter_mono (nhds_le_nhdsSet k)).eq_of_nhds
      simp [low, high, z, b, k, disjoint_left.mp p.split k]
    · have b : P.cutoff x = 1 := (P.right.filter_mono (nhds_le_nhdsSet k)).eq_of_nhds
      simp [low, high, z, b, k, disjoint_left.mp p.split.symm k]
  have n : x ∉ TangleCategory.support p.boundary := fun h => z ((F.boundary x).mp h).1
  rw [p.edge, mem_union, not_or] at n
  simp only [n.1, n.2, iff_false]
  rcases lt_or_gt_of_ne z with h|h
  · exact ⟨(P.exterior m.1 h).1, (P.exterior m.1 h).2.1⟩
  · obtain ⟨b, c⟩ := P.vals x
    unfold low high
    constructor <;> rcases le_or_gt (F.realPart x) 1 <;> nlinarith

omit [T2Space M.X] in
lemma diffLeft (m : x ∈ TangleCategory.support p.start.red) :
    diff M P.low x = diff M F.realPart x := d_congr (P.lowLeft m)

omit [T2Space M.X] in
lemma diffRight (m : x ∈ TangleCategory.support p.stop.red) :
    diff M P.high x = -diff M F.realPart x := by
  have e : P.high =ᶠ[𝓝 x] fun y => (0:ℝ) - F.realPart y := by simpa using P.highRight m
  refine (d_congr (A := M) (B := R) e).trans ?_
  erw [(smoothAt_const (B := R) (0 : ℝ)).d_sub (F.smoothAt_r x), d_const, zero_sub]

lemma low_regularAt (m : x ∈ P.protectedSurface.surface) :
    P.protectedSurface.RegularAt P.low x := by
  refine ⟨(((smoothAt_const (B := R) (1 : ℝ)).sub (P.smoothAt x)).mul
    (F.smoothAt_r x)).add (P.smoothAt x), ?_, ?_⟩
  · intro z
    have w := (P.tests m).1.mp z
    rw [rankTwo, P.diffLeft w]
    exact F.rank _ (p.edge ▸ Or.inl w)
  · exact fun n z => P.far n ((F.boundary x).mp (p.edge ▸ Or.inl ((P.tests m).1.mp z))).1

lemma high_regularAt (m : x ∈ P.protectedSurface.surface) :
    P.protectedSurface.RegularAt P.high x := by
  refine ⟨((P.smoothAt x).mul (F.smoothAt_r x).neg).sub
    ((smoothAt_const (B := R) (1 : ℝ)).sub (P.smoothAt x)), ?_, ?_⟩
  · intro z
    have w := (P.tests m).2.mp z
    rw [rankTwo, P.diffRight w]
    rintro ⟨a, b⟩
    obtain ⟨v, e⟩ := F.rank x (p.edge ▸ Or.inr w) (-a, b)
    refine ⟨v, Prod.ext ?_ (show diff M F.imagPart x v = b from congrArg Prod.snd e)⟩
    have h : diff M F.realPart x v = -a := congrArg Prod.fst e
    exact neg_eq_iff_eq_neg.mpr h
  · exact fun n z => P.far n ((F.boundary x).mp (p.edge ▸ Or.inr ((P.tests m).2.mp z))).1

def enter : P.protectedSurface.TransverseCut := ⟨P.low, fun _ => P.low_regularAt⟩

def leave : P.protectedSurface.TransverseCut := ⟨P.high, fun _ => P.high_regularAt⟩

lemma red_connected {a : ColoredLink M} (t : P.protectedSurface.TransverseCut)
    (o : Orientation.Field M)
    (blue : p.fixedBlue = a.blue)
    (e : t.line = TangleCategory.support a.red)
    (s : ∀ x ∈ TangleCategory.support a.red, ∀ v w,
       0 < orient M t.h F.imagPart x v w ↔ 0 < wedge (a.red x v) (a.red x w)) :
    RedConnected o t.coloredDiagram a := by
  refine .rel _ _ (.reframe blue ⟨t.supp_red.trans e, ?_⟩)

  intro x v w
  change 0 < wedge (t.red x v) (t.red x w) ↔ _
  by_cases m : x ∈ TangleCategory.support a.red
  · rw [t.sign (e ▸ m)]
    exact s x m v w
  rw [zero_of_off m, t.red_out (e ▸ m)]

omit [T2Space M.X] in
lemma fits_boundary (m : x ∈ TangleCategory.support p.boundary) : x ∈ P.supportOnSurface :=
  let ⟨a, b⟩ := (F.boundary x).mp m
  P.fits ⟨a.ge, b⟩

lemma initial_connected (o : Orientation.Field M) :
    RedConnected o P.enter.coloredDiagram p.start := by
  apply P.red_connected _ _ rfl
  · ext x
    exact ⟨fun m => (P.tests m.1).1.mp m.2, fun n =>
      let k := P.fits_boundary (p.edge ▸ Or.inl n)
      ⟨k, (P.tests k).1.mpr n⟩⟩
  · intro x m v w
    have q := F.sign x (p.edge ▸ Or.inl m) v w
    rw [p.boundaryStart m] at q
    change 0 < orient M P.low _ _ _ _ ↔ _
    rw [orient, P.diffLeft m]
    exact q

lemma final_connected (o : Orientation.Field M) : RedConnected o P.leave.coloredDiagram p.stop := by
  apply P.red_connected _ _ p.blue_eq
  · ext x
    exact ⟨fun m => (P.tests m.1).2.mp m.2, fun n =>
      let k := P.fits_boundary (p.edge ▸ Or.inr n)
      ⟨k, (P.tests k).2.mpr n⟩⟩
  · intro x m v w
    have q := F.sign x (p.edge ▸ Or.inr m) w v
    rw [p.boundaryStop m] at q
    convert q using 2
    · change orient M P.high F.imagPart x v w = orient M F.realPart F.imagPart x w v
      rw [orient, P.diffRight m, orient]
      simp; ring
    · change wedge _ _ = wedge (mirror (p.stop.red x w)) (mirror (p.stop.red x v))
      rw [wedge_mirror]
      rw [wedge, wedge]
      ring

end CutoffRegion

end SweepData

namespace LocalTheory

open SweepData

variable (T : LocalTheory)
include T

variable {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X]

lemma connect (p : Pair M) (o : Orientation.Field M)
    (h : cohomologyClass M p.start.red = cohomologyClass M p.stop.red) :
    RedConnected o p.start p.stop := by
  obtain ⟨F⟩ := SweepData.torusInduction h
  obtain ⟨P⟩ := F.cutoffRegion
  refine .trans _ _ _ (.symm _ _ (P.initial_connected o))
    (.trans _ _ _ ((T.album P.protectedSurface o).regularAt F.markedIntersections_finite (fun _ => P.isolatedPoint)
      (fun _ m => T.flip _ _ (P.isolatedPoint m))
      P.enter P.leave ?_) (P.final_connected o))
  intro x m
  have z : x ∈ P.hem := m.1.resolve_right m.2
  exact (P.exterior z.1.1 (P.out z)).2.2

theorem redCorrectionInvariant : RedCorrectionInvariant where
  toChargeRealization := chargeRealization
  red {M} _ _ o {m n} blue h := by
    let t := ({TangleCategory.support m.blue, TangleCategory.support m.red, TangleCategory.support n.red} : Set (Set M.X))
    have c {w} (k : CompactFraming M w) : CompactCurve M (TangleCategory.support w) :=
      ⟨k.compact, fun x r => Or.inl (Tangle.OrientedCut.interior_of_regularFrame (k.frameRegularity x) r)⟩
    have v : ∀ s ∈ t, CompactCurve M s := by
      simpa [t] using (And.intro (c m.compactFramingBlue) (And.intro (c m.compactFramingRed)
            (c n.compactFramingRed)))
    obtain ⟨w, k, e, d⟩ :=
      chargeRealization.exists_disjoint_representative (cohomologyClass M m.red) (by simp [t]) v
    let b : ColoredLink M := ⟨m.blue, w, m.compactFramingBlue, k, (d _ (by simp [t])).symm⟩
    exact .trans _ _ _
      (T.connect ⟨m, b, rfl, (d _ (by simp [t])).symm⟩ o e.symm)
      (T.connect ⟨b, n, blue, d _ (by simp [t])⟩ o (e.trans h))

end LocalTheory

end Sweep
end Diagram

end

end OAI.Geometry.ExoticSphere
