import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.ExoticSphere.PlanarTrace.StrandEndpoints
import OAI.Geometry.Skein.FramedCurve.TubularCharts

/-!
A local change of framing extends along the strand and can be made simultaneously for matching
colorings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Skein
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E →L[ℝ] Skein.Euclidean 2}

lemma exists_upright_factor (h : SameNormalOrientation x y) (s : Surjective x) :
    ∃ N, PositiveDet N ∧ y = N.comp x := by
  obtain ⟨l, e⟩ := x.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s)
  have k (v) : x (l v) = v := DFunLike.congr_fun e v
  let N := y.comp l.toContinuousLinearMap
  have p : PositiveDet N := by
    rw [PositiveDet, det_wedge]
    refine (h (l firstUnit) (l secondAxis)).mp ?_
    rw [k, k, firstUnit, secondAxis, wedge_one]; exact one_pos
  have sp : Surjective y := Surjective.of_comp p.bij.2
  have eq (t) : x t = 0 → y t = 0 := by
    intro u
    have z (v) : wedge (y t) v = 0 := by
      obtain ⟨a, rfl⟩ := sp v
      have q := h t a
      have r := h a t
      simp only [u, wedge] at q r ⊢
      simp at q r
      linarith
    ext i
    fin_cases i
    · simpa [wedge, secondAxis, zip2_fst, zip2_snd] using z secondAxis
    · simpa [wedge, firstUnit, zip2_fst, zip2_snd] using z firstUnit
  refine ⟨N, p, DFunLike.ext _ _ fun v => ?_⟩
  have a := eq (v - l (x v)) ((map_sub ..).trans (sub_eq_zero.mpr (k _).symm))
  exact sub_eq_zero.mp ((map_sub ..).symm.trans a)

end

variable {M : OpenManifold 3} {w : Frame M} {s : Set M.X} {f : M.X → Skein.Euclidean 2}

structure DefiningFunctionAt (w : Frame M) (f : M.X → Skein.Euclidean 2) (x : M.X) : Prop where
  smooth : SmoothAt M (TangleCategory.Euclidean 2) f x
  zero : f x = 0
  derivative_compatible : SameNormalOrientation (w x) (derivAt M (TangleCategory.Euclidean 2) f x)

lemma DefiningFunctionAt.congr {x} (h : DefiningFunctionAt w f x) {g} (e : f =ᶠ[𝓝 x] g) :
    DefiningFunctionAt w g x :=
  ⟨h.smooth.congr e, e.eq_of_nhds.symm.trans h.zero,
    d_congr (B := TangleCategory.Euclidean 2) e ▸ h.derivative_compatible⟩

structure DefiningFunction (w : Frame M) (f : M.X → Skein.Euclidean 2) : Prop where
  at_support : ∀ x ∈ TangleCategory.support w, DefiningFunctionAt w f x

open Classical in
def frameOfFunction (w : Frame M) (f : M.X → Skein.Euclidean 2) : Frame M := fun x =>
  if x ∈ TangleCategory.support w then derivAt M (TangleCategory.Euclidean 2) f x else 0

lemma frameOfFunction_here {x} (m : x ∈ TangleCategory.support w) :
    frameOfFunction w f x = derivAt M (TangleCategory.Euclidean 2) f x :=
  ite_eq_left m

lemma frameOfFunction_off {x} (m : x ∉ TangleCategory.support w) : frameOfFunction w f x = 0 :=
  ite_eq_right m

lemma definingFunction_of_frameFunction {v} (e : SameOrientation w v) (q : DefiningMap M v f) :
    DefiningFunction w f ∧ frameOfFunction w f = v := by
  constructor
  · refine ⟨fun x m => ?_⟩
    have j := q x (e.supp ▸ m)
    exact ⟨j.smoothAt, j.zero, by rw [j.jet]; exact e.same _⟩
  funext x
  by_cases m : x ∈ TangleCategory.support w
  · exact (frameOfFunction_here m).trans (q x (e.supp ▸ m)).jet
  · exact (frameOfFunction_off m).trans (zero_of_off (e.supp ▸ m)).symm

lemma frameOfFunction_congr {w' : Frame M} {f'} (e : w =ᶠ[𝓝ˢ s] w')
    (q : f =ᶠ[𝓝ˢ s] f') :
    frameOfFunction w f =ᶠ[𝓝ˢ s] frameOfFunction w' f' := by
  refine eventually_nhdsSet_iff_forall.mpr fun _ m => ?_
  filter_upwards [e.filter_mono (nhds_le_nhdsSet m),
    (q.filter_mono (nhds_le_nhdsSet m)).eventually_nhds]
    with y h k
  have a : y ∈ TangleCategory.support w ↔ y ∈ TangleCategory.support w' := by
    change w y ≠ 0 ↔ _; rw [h]; rfl
  by_cases l : y ∈ TangleCategory.support w
  · rw [frameOfFunction_here l, frameOfFunction_here (a.mp l)]; exact d_congr k
  · rw [frameOfFunction_off l, frameOfFunction_off (a.not.mp l)]

open Classical in
private def frameChange (w : Frame M) (f : M.X → Skein.Euclidean 2) (x : M.X) : PlaneEnd :=
  if h : ∃ N, PositiveDet N ∧ derivAt M (TangleCategory.Euclidean 2) f x =
    N.comp (w x) then h.choose else 1

private lemma frameChange_here {x} (h : DefiningFunctionAt w f x) (t : CompactFraming M w)
    (m : x ∈ TangleCategory.support w) :
    PositiveDet (frameChange w f x) ∧ derivAt M (TangleCategory.Euclidean 2) f x =
      (frameChange w f x).comp (w x) := by
  have p := exists_upright_factor h.derivative_compatible ((t.frameRegularity x).surjective m)
  rw [frameChange, dite_eq_left p]; exact p.choose_spec

section

private lemma smooth_frameChange {x} (t : CompactFraming M w)
    (u : ∀ᶠ y in 𝓝[TangleCategory.support w] x, DefiningFunctionAt w f y) (m : x ∈ TangleCategory.support w) :
    SmoothGermWithin M planeEndSpace (frameChange w f) (TangleCategory.support w) x := by
  obtain ⟨g, a, j⟩ := t.frameRegularity x
  obtain ⟨c, h⟩ := a.split (by rw [(j.self_of_nhds.2 m).2]; exact (j.self_of_nhds.2 m).1)
  let k y := (c y, g y)
  let P := (TangleCategory.Euclidean (3 - 2)).prod (TangleCategory.Euclidean 2)
  have r : g ∘ h.inv =ᶠ[𝓝 (k x)] Prod.snd := h.right.fun_comp Prod.snd
  have col (v : Skein.Euclidean 2) :
      SmoothGermWithin M (TangleCategory.Euclidean 2) (fun y => frameChange w f y v) (TangleCategory.support w) x := by
    have b : VelocityAlong M M id (fun y => derivAt P M h.inv (k y) (0, v)) (TangleCategory.support w) x :=
      (((VelocityAlong.zero h.smoothAt.fst.smoothGermWithin).pair
          (velocityAlong_vec a.smoothGermWithin (smoothAt_const (B := TangleCategory.Euclidean 2) v).smoothGermWithin)).post m
        h.localDiffeoAt_inv.smoothAt).congr (h.left.filter_mono nhdsWithin_le_nhds) .rfl
    refine (b.post m (u.self_of_nhdsWithin m).smooth).vec.congr ?_
    filter_upwards [self_mem_nhdsWithin, u,
      nhdsWithin_le_nhds a.near, nhdsWithin_le_nhds j,
      h.left.filter_mono nhdsWithin_le_nhds,
      (h.continuous.eventually (h.localDiffeoAt_inv.smoothAt.near.and r.eventually_nhds)).filter_mono nhdsWithin_le_nhds]
      with y my hy a j l ⟨s, e⟩
    change h.inv (k y) = y at l
    change g ∘ h.inv =ᶠ[𝓝 (k y)] Prod.snd at e
    erw [id_eq, (frameChange_here hy t my).2,
      ContinuousLinearMap.comp_apply, ← (j.2 my).2]
    congr 1
    have a' : SmoothAt M (TangleCategory.Euclidean 2) g (h.inv (k y)) := l.symm ▸ a
    have z := DFunLike.congr_fun
      ((a'.d_comp (show SmoothAt P M h.inv (k y) from s)).symm.trans ((d_congr e).trans d_snd)) (0, v)
    rw [l] at z; exact z
  exact (smooth_planeEnd (col firstUnit) (col secondAxis)).congr
    (Eventually.of_forall fun _ => planeEnd_eq _)

end

lemma DefiningFunction.frameOfFunction_compatible (h : DefiningFunction w f)
    (t : CompactFraming M w) :
    CompactFraming M (frameOfFunction w f) ∧ SameOrientation w (frameOfFunction w f) ∧
      DefiningMap M (frameOfFunction w f) f := by
  have a {x} (m : x ∈ TangleCategory.support w) := frameChange_here (h.at_support x m) t m
  have i (x) (m : x ∈ TangleCategory.support w) := (a m).1.bij
  have e : frameOfFunction w f = adjust w (frameChange w f) := by
    funext x
    by_cases m : x ∈ TangleCategory.support w
    · rw [frameOfFunction_here m]; exact (a m).2
    · exact (frameOfFunction_off m).trans (zero_of_off (supp_adjust i ▸ m)).symm
  have s : TangleCategory.support w = TangleCategory.support (frameOfFunction w f) := by rw [e,supp_adjust i]
  refine ⟨?_, ⟨s, fun x => ?_⟩, ?_⟩
  · rw [e]
    exact t.adjusted i (fun _ m =>
      smooth_frameChange t (eventually_of_mem self_mem_nhdsWithin h.at_support) m)
  · by_cases m : x ∈ TangleCategory.support w
    · rw [frameOfFunction_here m]; exact (h.at_support x m).derivative_compatible
    rw [frameOfFunction_off m, zero_of_off m]
    exact SameNormalOrientation.refl _
  rw [DefiningMap, ← s]
  exact fun x m => ⟨(h.at_support x m).smooth, (h.at_support x m).zero,
      (frameOfFunction_here m).symm⟩

variable [SecondCountableTopology M.X]

private lemma avoid (t : CompactFraming M w) (f : M.X → Skein.Euclidean 2) :
    ∃ p, ∀ x ∈ TangleCategory.support w, SmoothAt M (TangleCategory.Euclidean 2) f x → f x ≠ p := by
  suffices h : ∀ᶠ p in haarAE (Skein.Euclidean 2), ∀ x,
      (x ∈ TangleCategory.support w ∧ SmoothAt M (TangleCategory.Euclidean 2) f x) → f x ≠ p by
    obtain ⟨p, h⟩ := h.exists
    exact ⟨p, fun x a b => h x ⟨a, b⟩⟩
  apply haarAE_local
  intro x a
  obtain ⟨g, z, rfl, h, e⟩ := t.closedCurve.interiorPoint _ a.1
  have m : ∀ᶠ x in map g (𝓝 z), x ∈ g '' {y | SmoothAt R M g y} := image_mem_map h.smoothAt.near
  rw [e] at m
  refine ⟨_, eventually_nhdsWithin_iff.mp m, ?_⟩
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  filter_upwards [haarAE_regular (TangleCategory.Euclidean 2).atlas.dim R (f ∘ g)] with p k y i l d
  obtain ⟨u, s, rfl⟩ := i l.1
  have w := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (derivAt R (TangleCategory.Euclidean 2) _ _).toLinearMap from k u d (l.2.comp s))
  rw [R.atlas.dim, (TangleCategory.Euclidean 2).atlas.dim] at w
  omega

variable [T2Space M.X]

private lemma extend_frameChange (t : CompactFraming M w) (c : IsClosed s)
    {N : M.X → PlaneEnd}
    (p : ∀ x ∈ s ∩ TangleCategory.support w,
      PositiveDet (N x) ∧ SmoothGermWithin M planeEndSpace N (TangleCategory.support w) x) :
    ∃ N', EqOn N' N (s ∩ TangleCategory.support w) ∧
      (∀ x ∈ TangleCategory.support w, PositiveDet (N' x) ∧ SmoothAt M planeEndSpace N' x) := by
  have cs := c.inter t.compact.isClosed
  obtain ⟨H, h, eq⟩ := extend_vec M planeEndSpace.atlas.dim cs
    (fun _ m => (p _ m).2.mono (mem_of_superset self_mem_nhdsWithin inter_subset_right))
  change M.X → PlaneEnd at H
  have col x v := smoothAt_action (h x) (smoothAt_const (B := TangleCategory.Euclidean 2) v)
  obtain ⟨b, d, _, z, _⟩ := exists_smooth_separator M cs isClosed_empty (disjoint_empty _)
  obtain ⟨v, k⟩ := avoid t (fun x => (b x)⁻¹ • H x firstUnit)
  let Q x := planeEnd (H x firstUnit - b x • v) (H x secondAxis)
  have q (x) : SmoothAt M planeEndSpace Q x :=
    smoothAt_planeEnd ((col x _).sub ((d x).smul (smoothAt_const (B := TangleCategory.Euclidean 2) v))) (col x _)
  have eqQ : EqOn Q N (s ∩ TangleCategory.support w) := by
    intro x m
    rw [← eq m]; dsimp only [Q]
    rw [(z x).mp m, zero_smul, sub_zero, planeEnd_eq]
  have nz (x) (m : x ∈ TangleCategory.support w) : Q x firstUnit ≠ 0 := by
    by_cases i : b x = 0
    · rw [eqQ ((z _).mpr i)]
      exact (p x ((z _).mpr i)).1.maps firstAxis_ne
    · dsimp only [Q]; rw [planeEnd_firstAxis]
      refine fun e => k x m (((d x).inv i).smul (col x _)) ?_
      rw [sub_eq_zero.mp e, inv_smul_smul₀ i]
  have good : IsOpen {x | PositiveDet (Q x)} := isOpen_lt continuous_const
    (ContinuousLinearMap.continuous_det.comp
      (continuous_iff_continuousAt.mpr fun x => (q x).continuous))
  obtain ⟨r, d, l, z, o⟩ := exists_smooth_separator M cs good.isClosed_compl
    (disjoint_left.mpr fun x m k => k (show PositiveDet (Q x) from eqQ m ▸ (p _ m).1))
  refine ⟨fun x => interpolate (r x) (Q x), ?_, fun x m => ⟨?_, ?_⟩⟩
  · intro x m; dsimp only; rw [(z x).mp m, interpolate_zero, eqQ m]
  · by_cases i : PositiveDet (Q x)
    · exact i.interpolatePos (l x)
    · dsimp only; rw [(o x).mp i, interpolate_one]
      exact PositiveDet.spinny _
  · refine (((smoothAt_const (B := R) (1 : ℝ)).sub (d x)).smul (q x)).add
      ((d x).smul ((smoothAt_action (q x) (smoothAt_const (B := TangleCategory.Euclidean 2) firstUnit)).comp_smoothMap
        ((smoothAt_direction (nz x m)).comp_smoothMap (smoothAt_rotationMatrix _))))

theorem extend (t : CompactFraming M w) (c : IsClosed s)
    (dye : ∀ᶠ x in 𝓝ˢ s, x ∈ TangleCategory.support w → DefiningFunctionAt w f x) :
    ∃ g, DefiningFunction w g ∧ g =ᶠ[𝓝ˢ s] f := by
  let := locallyCompact M
  obtain ⟨K, h, cK, k⟩ := exists_mem_nhdsSet_isClosed_subset
    (show ∀ᶠ x in 𝓝ˢ s, ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support w → DefiningFunctionAt w f y from
      eventually_nhdsSet_iff_forall.mpr fun _ m =>
        (dye.filter_mono (nhds_le_nhdsSet m)).eventually_nhds) c
  have key {x} (m : x ∈ K ∩ TangleCategory.support w) :=
    frameChange_here ((k m.1).self_of_nhds m.2) t m.2
  obtain ⟨N, eq, n⟩ := extend_frameChange t cK (fun _ m =>
    ⟨(key m).1, smooth_frameChange t (eventually_nhdsWithin_iff.mpr (k m.1)) m.2⟩)
  have i (x) (m : x ∈ TangleCategory.support w) := (n x m).1.bij
  have e : SameOrientation w (adjust w N) := by
    refine ⟨(supp_adjust i).symm, fun x => ?_⟩
    by_cases m : x ∈ TangleCategory.support w
    · exact SameNormalOrientation.adjust _ (n x m).1
    rw [zero_of_off (supp_adjust i ▸ m : x ∉ TangleCategory.support (adjust w N)), zero_of_off m]
    exact SameNormalOrientation.refl _
  obtain ⟨g, d, r⟩ := (t.adjusted i (fun _ m => (n _ m).2.smoothGermWithin)).definingMap_rel
    (f := f) c (by
      rw [supp_adjust i]
      filter_upwards [dye, h] with x d k m
      exact ⟨(d m).smooth, (d m).zero, (key ⟨k, m⟩).2.trans
        (congrArg (fun L : PlaneEnd => L.comp (w x)) (eq ⟨k, m⟩).symm)⟩)
  exact ⟨_, (definingFunction_of_frameFunction e d).1, r⟩

theorem extend_pair (t : CompactFraming M w) {p : Set M.X} {v : Frame M} {f'}
    (c : IsClosed s) (d : IsClosed p) (h : s ∪ p = univ)
    (e : w =ᶠ[𝓝ˢ p] v)
    (a : ∀ᶠ x in 𝓝ˢ s, x ∈ TangleCategory.support w → DefiningFunctionAt w f x)
    (b : ∀ᶠ x in 𝓝ˢ s, x ∈ TangleCategory.support v → DefiningFunctionAt v f' x)
    (same : f =ᶠ[𝓝ˢ (s ∩ p ∩ TangleCategory.support v)] f') :
    ∃ g g', (DefiningFunction w g ∧ g =ᶠ[𝓝ˢ (s ∩ TangleCategory.support w)] f) ∧
      (DefiningFunction v g' ∧ g' =ᶠ[𝓝ˢ (s ∩ TangleCategory.support v)] f') ∧
      g =ᶠ[𝓝ˢ (p ∩ TangleCategory.support v)] g' ∧ frameOfFunction w g =ᶠ[𝓝ˢ p] frameOfFunction v g' := by
  classical
  obtain ⟨g, j, r⟩ := extend t c a
  let g' x := if x ∈ p then g x else f' x
  have one {x} (m : x ∈ s ∩ p ∩ TangleCategory.support v) : g =ᶠ[𝓝 x] f' :=
    (r.filter_mono (nhds_le_nhdsSet m.1.1)).trans
      (same.filter_mono (nhds_le_nhdsSet m))
  have l {x} (m : x ∈ s ∩ TangleCategory.support v) : g' =ᶠ[𝓝 x] f' := by
    by_cases q : x ∈ p
    · filter_upwards [one ⟨⟨m.1, q⟩, m.2⟩] with y hy
      simp [g', hy]
    · exact eventually_of_mem (d.isOpen_compl.mem_nhds q) fun _ k => ite_eq_right k
  have r' {x} (m : x ∈ p ∩ TangleCategory.support v) : g =ᶠ[𝓝 x] g' := by
    by_cases q : x ∈ s
    · exact (one ⟨⟨q, m.1⟩, m.2⟩).trans (l ⟨q, m.2⟩).symm
    · filter_upwards [c.isOpen_compl.mem_nhds q] with y ny
      exact (ite_eq_left (Or.resolve_left (h.symm.subset (mem_univ y)) ny)).symm
  refine ⟨g, g', ⟨j, r.filter_mono (nhdsSet_mono inter_subset_left)⟩,
    ⟨⟨?_⟩, eventually_nhdsSet_iff_forall.mpr (fun _ => l)⟩,
    eventually_nhdsSet_iff_forall.mpr (fun _ => r'), ?_⟩
  · intro x k
    rcases show x ∈ s ∪ p by rw [h]; trivial with m|m
    · exact ((b.filter_mono (nhds_le_nhdsSet m)).self_of_nhds k).congr (l ⟨m, k⟩).symm
    · have i := (e.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds
      have dx := j.at_support x (show w x ≠ 0 from i.symm ▸ (show v x ≠ 0 from k))
      exact DefiningFunctionAt.congr ⟨dx.smooth, dx.zero, i ▸ dx.derivative_compatible⟩ (r' ⟨m, k⟩)
  refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
  have eq := e.filter_mono (nhds_le_nhdsSet m)
  by_cases k : x ∈ TangleCategory.support v
  · have r := r' ⟨m, k⟩
    rw [← nhdsSet_singleton] at eq r ⊢
    exact frameOfFunction_congr eq r
  have m : x ∉ TangleCategory.support w := by change ¬ (w x ≠ 0); rw [eq.eq_of_nhds]; exact k
  filter_upwards [eq, t.compact.isClosed.isOpen_compl.mem_nhds m]
    with y h m
  rw [frameOfFunction_off m, frameOfFunction_off (by change ¬ (v y ≠ 0); rw [← h]; exact m)]

end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram

lemma drop_smooth {k l n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold n}
    {f : A.X → B.X} {g : B.X → C.X} {x}
    (h : LocalDiffeoAt A B f x) (p : SmoothAt A C (g ∘ f) x) : SmoothAt B C g (f x) :=
  have p' : SmoothAt A C (g ∘ f) (h.inv (f x)) := by rw [h.at_inv]; exact p
  (p'.comp h.localDiffeoAt_inv.smoothAt).congr (h.right.fun_comp g)

variable {M : OpenManifold 3} {o : Orientation.Field M}

def LocallyDefinesFrame (w : Frame M) (q : M.X → Skein.Euclidean 2) (x : M.X) :=
  ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support w → DefiningFunctionAt w q y

lemma LocallyDefinesFrame.off {w : Frame M} (q : M.X → Skein.Euclidean 2) {x}
    (n : RegularFrameAt M w x)
    (m : x ∉ TangleCategory.support w) : LocallyDefinesFrame w q x :=
  (n.off m).mono fun _ k i => (k i).elim

section
variable {A : OpenManifold 1} {u : Orientation.Field A} {f : A.X → M.X} {w : Frame M}
  {D : A.X × Skein.Euclidean 2 → M.X} {q : M.X → Skein.Euclidean 2} {t : A.X}

lemma definingFunctionAt_tube (h : CompatibleOrientation u o w f t) (s : Tube (tubular u) o f D t)
    (r : q ∘ D =ᶠ[𝓝 (t, 0)] Prod.snd) : DefiningFunctionAt w q (f t) := by
  have p : SmoothAt M (TangleCategory.Euclidean 2) q (D (t, 0)) :=
    drop_smooth s.localDiffeoAt (smoothAt_snd.congr r.symm)
  have k : CompatibleOrientation u o (derivAt M (TangleCategory.Euclidean 2) q) f t := by
    refine CompatibleOrientation.congr ((CompatibleOrientation.post_iff (o := tubular u) (p := o)
          (t := t) D _ (smoothAt_id.pair
      (smoothAt_const (B := TangleCategory.Euclidean 2) 0)) s.positive).mpr ?_) s.center
    exact CompatibleOrientation.standard _ _ _ _
      ((p.d_comp s.smoothAt).symm.trans ((d_congr r).trans d_snd))
  have e := s.center.eq_of_nhds
  exact ⟨e ▸ p, (congrArg q e.symm).trans r.eq_of_nhds, h.sameNormalOrientation k⟩

lemma locallyDefinesFrame_tube (h : CompatibleOrientation u o w f t) (s : Tube (tubular u) o f D t)
    (r : q ∘ D =ᶠ[𝓝 (t, 0)] Prod.snd)
    (n : RegularFrameAt M w (f t)) (m : ∀ᶠ y in 𝓝 t, f y ∈ TangleCategory.support w) :
    LocallyDefinesFrame w q (f t) := by
  have sf : SmoothAt A M f t :=
    (((smoothAt_id (A := A) (x := t)).pair (smoothAt_const (B := TangleCategory.Euclidean 2) 0)).comp_smoothMap s.smoothAt).congr s.center
  apply eventually_nhdsWithin_iff.mp
  rw [← h.axis n sf m]
  refine eventually_map.mpr ?_
  filter_upwards [h.near n sf m, s.near,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually r.eventually_nhds]
    with y h s r using definingFunctionAt_tube h s r

end

def DefinesFrameNearCylinder (w : BarrelFrame) (q : Solid → Skein.Euclidean 2) :=
  ∀ x ∈ barrel, LocallyDefinesFrame w q x

namespace TubularCover
attribute [local instance] finite
variable {w : BarrelFrame} (S : TubularCover w)

variable {S}

lemma HasNormalCoords.definesFrameNearCylinder {q} (r : S.HasNormalCoords q) :
    DefinesFrameNearCylinder w q := by
  intro x h
  by_cases m : x ∈ TangleCategory.support w
  · obtain ⟨i, t, k, rfl⟩ := S.cover ⟨h, m⟩
    have b := S.tubular i
    exact locallyDefinesFrame_tube (b.head t k) (b.tube t k) (r i t k) (S.cut.regular _ h)
      (b.toStrandGerm.near S.cut b.brace' k)
  exact LocallyDefinesFrame.off q (S.cut.regular _ h) m

lemma HasNormalCoords.congr {q q'} (r : S.HasNormalCoords q) (h : q =ᶠ[𝓝ˢ (trimmedSupport w)] q') :
    S.HasNormalCoords q' := by
  intro i t m
  have k : S.tubularChart i (t, 0) ∈ trimmedSupport w :=
    (S.tubular i).at_zero m ▸ (S.tubular i).toStrandGerm.mem m
  exact ((h.symm.filter_mono (nhds_le_nhdsSet k)).comp_tendsto
    ((S.tubular i).tube t m).smoothAt.continuous).trans (r i t m)

variable (S)

abbrev zeroSection (i : S.ι) := (S.shape i).span ×ˢ ({0} : Set (Skein.Euclidean 2))

local instance : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)

lemma separable (i : S.ι) :
    ∃ u : Set Solid, IsOpen u ∧ S.core i '' (S.shape i).span ⊆ u ∧
      ∀ j, i ≠ j → S.core j '' (S.shape j).span ⊆ (closure u)ᶜ := by
  have c (k) : IsClosed (S.core k '' (S.shape k).span) :=
    (S.strands.embeddedArc k).compact.isClosed
  let K := {k : S.ι // i ≠ k}
  obtain ⟨u, o, m, h⟩ := normal_exists_closure_subset (c i)
    (isClosed_iUnion_of_finite (fun k : K => c k)).isOpen_compl
    (fun _ a b => by
      obtain ⟨k, b⟩ := mem_iUnion.mp b
      exact disjoint_left.mp (S.strands.sep k.2) a b)
  exact ⟨u, o, m, fun j n _ a b => h b (mem_iUnion.mpr ⟨⟨j, n⟩, a⟩)⟩

lemma single_inj (i : S.ι) :
    ∃ P ∈ 𝓝ˢ (S.zeroSection i), InjOn (S.tubularChart i) P := by
  refine immersion_inj_near (B := ambientSpace) (A := (S.shape i).dom.prod
      (TangleCategory.Euclidean 2))
    ((S.shape i).compact.prod isCompact_singleton) ?_ ?_
  · rintro ⟨t, _⟩ ⟨m, rfl⟩
    exact ((S.tubular i).tube t m).localDiffeoAt.immersionAt
  rintro ⟨a, _⟩ ⟨ma, rfl⟩ ⟨b, _⟩ ⟨mb, rfl⟩ h
  rw [(S.tubular i).at_zero ma, (S.tubular i).at_zero mb] at h
  exact Prod.ext ((S.tubular i).inj ma mb h) rfl

lemma exists_disjoint_neighborhoods :
    ∃ P : ∀ i : S.ι, Set ((S.shape i).dom.X × Skein.Euclidean 2),
      (∀ i, P i ∈ 𝓝ˢ (S.zeroSection i)) ∧
      (∀ i, InjOn (S.tubularChart i) (P i)) ∧
      Pairwise (fun i j => Disjoint (S.tubularChart i '' P i) (S.tubularChart j '' P j)) := by
  choose P N I using S.single_inj
  choose u o m h using S.separable
  let v (i) := {x ∈ u i | ∀ j, x ∈ u j → j = i}
  refine ⟨fun i => P i ∩ S.tubularChart i ⁻¹' v i, ?_,
    fun i => (I i).mono inter_subset_left, ?_⟩
  · intro i
    refine inter_mem (N i) (mem_nhdsSet_iff_forall.mpr ?_)
    rintro ⟨a, _⟩ ⟨k, rfl⟩
    have e : S.tubularChart i (a, 0) ∈ S.core i '' (S.shape i).span :=
      (S.tubular i).at_zero k ▸ mem_image_of_mem _ k
    apply ((S.tubular i).tube a k).smoothAt.continuous.preimage_mem_nhds
    exact (((o i).eventually_mem (m i e)).and (eventually_all.mpr (fun j => by
      by_cases n : j = i
      · exact Eventually.of_forall fun _ _ => n
      exact ((isClosed_closure.isOpen_compl.eventually_mem (h j i n e))).mono
        fun _ a b => (a (subset_closure b)).elim)))
  intro i j n
  apply disjoint_left.mpr
  rintro _ ⟨x, a, rfl⟩ ⟨y, b, h⟩
  exact n (b.2.2 i (h ▸ a.2.1))

lemma exists_hasNormalCoords : ∃ q, S.HasNormalCoords q := by
  obtain ⟨P, m, inj, sep⟩ := S.exists_disjoint_neighborhoods
  have point (x : Solid) :
      ∃ v : Skein.Euclidean 2, ∀ i, ∀ p ∈ P i, S.tubularChart i p = x → v = p.2 := by
    by_cases e : ∃ i, x ∈ S.tubularChart i '' P i
    · obtain ⟨i, p, k, rfl⟩ := e
      refine ⟨p.2, fun j q l h => ?_⟩
      obtain rfl : i = j := by_contradiction fun n =>
        disjoint_left.mp (sep n) ⟨p, k, rfl⟩ ⟨q, l, h⟩
      exact congrArg Prod.snd (inj i k l h.symm)
    exact ⟨0, fun i p k h => (e ⟨i, p, k, h⟩).elim⟩
  choose q h using point
  exact ⟨q, fun i t k =>
    eventually_of_mem (mem_nhdsSet_iff_forall.mp (m i) _ ⟨k, rfl⟩)
      (fun p a => h _ i p a rfl)⟩

end TubularCover

variable {w v : Frame M} {c : Chart o} {q q' : Solid → Skein.Euclidean 2} {x : Solid}

lemma DefiningFunctionAt.of_chart {A : OpenManifold 3} {f : A.X → M.X} {g} {y : A.X}
    (h : DefiningFunctionAt (pullFrame A f w) (g ∘ f) y) (i : LocalDiffeoAt A M f y) :
    DefiningFunctionAt w g (f y) := by
  have k := drop_smooth i h.smooth
  refine ⟨k, h.zero, fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := i.bij.2 a
  obtain ⟨b, rfl⟩ := i.bij.2 b
  have p := h.derivative_compatible a b
  rw [k.d_comp i.smoothAt] at p
  exact p

lemma near_area (m : x ∈ trimmedSupport (c.read w)) :
    c.f x ∈ c.area ∩ TangleCategory.support w :=
  ⟨⟨x, m.1, rfl⟩, (c.regular m.1).supp_iff.mp m.2⟩

lemma congr_read (e : w =ᶠ[𝓝ˢ c.slotᶜ] v) :
    c.read w =ᶠ[𝓝ˢ rim] c.read v := by
  refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
  have k : c.f x ∈ c.slotᶜ := (c.mem_slot m.1).not.mpr m.2
  exact ((c.regular m.1).continuous.eventually (e.filter_mono (nhds_le_nhdsSet k))).mono
    fun _ h => pullFrame_mono h

variable [T2Space M.X]

lemma DefinesFrameNearCylinder.exists_definingFunction (h : DefinesFrameNearCylinder (c.read w) q) :
    ∃ g : M.X → Skein.Euclidean 2,
      (∀ᶠ y in 𝓝ˢ c.area, y ∈ TangleCategory.support w → DefiningFunctionAt w g y) ∧
      g ∘ c.f =ᶠ[𝓝ˢ barrel] q := by
  obtain ⟨U, n, inj⟩ := immersion_inj_near compact_barrel (A := ambientSpace)
    (fun _ m => (c.regular m).immersionAt) c.inj
  let : Nonempty ambientSpace.X := ⟨(0 : Solid)⟩
  let g := q ∘ invFunOn c.f U
  have e : g ∘ c.f =ᶠ[𝓝ˢ barrel] q :=
    eventually_of_mem n fun _ m => congrArg q (inj.leftInvOn_invFunOn m)
  refine ⟨g, eventually_nhdsSet_iff_forall.mpr ?_, e⟩
  rintro _ ⟨x, m, rfl⟩
  refine (c.regular m).lift ?_
  have d := (e.filter_mono (nhds_le_nhdsSet m)).eventually_nhds
  filter_upwards [d, h x m, (c.regular m).near] with y k p i l
  exact ((p (i.supp_iff.mpr l)).congr (EventuallyEq.symm k)).of_chart i

variable [SecondCountableTopology M.X]

lemma DefinesFrameNearCylinder.single (h : DefinesFrameNearCylinder (c.read w) q)
    (t : CompactFraming M w) :
    ∃ g, DefiningFunction w g ∧ g ∘ c.f =ᶠ[𝓝ˢ barrel] q := by
  obtain ⟨f, a, e⟩ := h.exists_definingFunction
  obtain ⟨g, d, k⟩ := extend t c.compact_area.isClosed a
  refine ⟨g, d, EventuallyEq.trans ?_ e⟩
  exact eventually_nhdsSet_iff_forall.mpr fun _ m =>
    (c.regular m).continuous.eventually (k.filter_mono (nhds_le_nhdsSet ⟨_, m, rfl⟩))

structure MatchingColorings (c : Chart o) (w v : Frame M) (g g' : M.X → Skein.Euclidean 2) :
    Prop where
  left : DefiningFunction w g
  right : DefiningFunction v g'
  same : frameOfFunction w g =ᶠ[𝓝ˢ c.slotᶜ] frameOfFunction v g'
  share : ∀ x ∈ c.slotᶜ, x ∈ TangleCategory.support w → g =ᶠ[𝓝 x] g'

lemma DefinesFrameNearCylinder.pair (h : DefinesFrameNearCylinder (c.read w) q)
    (k : DefinesFrameNearCylinder (c.read v) q')
    (t : CompactFraming M w) (e : w =ᶠ[𝓝ˢ c.slotᶜ] v)
    (z : ∀ x ∈ rim, x ∈ TangleCategory.support (c.read w) → q =ᶠ[𝓝 x] q') :
    ∃ g g', MatchingColorings c w v g g' ∧
      g ∘ c.f =ᶠ[𝓝ˢ (trimmedSupport (c.read w))] q ∧
      g' ∘ c.f =ᶠ[𝓝ˢ (trimmedSupport (c.read v))] q' := by
  obtain ⟨f, a, l⟩ := h.exists_definingFunction
  obtain ⟨f', b, r⟩ := k.exists_definingFunction
  have eq {x} (m : x ∈ c.slotᶜ) : x ∈ TangleCategory.support w ↔ x ∈ TangleCategory.support v := by
    change w x ≠ 0 ↔ _
    rw [(e.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds]; rfl
  have u : c.area ∪ c.slotᶜ = univ := by
    rw [eq_univ_iff_forall]; intro x; by_cases m : x ∈ c.slot
    · exact Or.inl (c.subset_area m)
    exact Or.inr m
  have same : f =ᶠ[𝓝ˢ (c.area ∩ c.slotᶜ ∩ TangleCategory.support v)] f' := by
    refine eventually_nhdsSet_iff_forall.mpr ?_
    rintro _ ⟨⟨⟨x, m, rfl⟩, n⟩, s⟩
    have d := z x ⟨m, (c.mem_slot m).not.mp n⟩
      ((c.regular m).supp_iff.mpr ((eq n).mpr s))
    exact (c.regular m).lift ((l.filter_mono (nhds_le_nhdsSet m)).trans
      (d.trans (r.symm.filter_mono (nhds_le_nhdsSet m))))
  obtain ⟨g, g', ⟨dg, j⟩, ⟨dg', j'⟩, d, s⟩ :=
    extend_pair t c.compact_area.isClosed c.open_slot.isClosed_compl u e a b same
  exact ⟨g, g', ⟨dg, dg', s, fun _ m n => d.filter_mono
      (nhds_le_nhdsSet ⟨m, (eq m).mp n⟩)⟩,
    eventually_nhdsSet_iff_forall.mpr (fun _ m =>
      ((j.filter_mono (nhds_le_nhdsSet (near_area m))).comp_tendsto (c.regular m.1).continuous).trans
        (l.filter_mono (nhds_le_nhdsSet m.1))),
    eventually_nhdsSet_iff_forall.mpr (fun _ m =>
      ((j'.filter_mono (nhds_le_nhdsSet (near_area m))).comp_tendsto (c.regular m.1).continuous).trans
        (r.filter_mono (nhds_le_nhdsSet m.1)))⟩

lemma TubularCover.pair (S : TubularCover (c.read w)) (T : TubularCover (c.read v))
    (t : CompactFraming M w) (e : w =ᶠ[𝓝ˢ c.slotᶜ] v) :
    ∃ g g', MatchingColorings c w v g g' ∧ S.HasNormalCoords (g ∘ c.f) ∧ T.HasNormalCoords
      (g' ∘ c.f) := by
  obtain ⟨q, l⟩ := S.exists_hasNormalCoords
  obtain ⟨q', r⟩ := T.exists_hasNormalCoords
  obtain ⟨g, g', d, h, k⟩ := l.definesFrameNearCylinder.pair r.definesFrameNearCylinder t e (by
    intro x m n
    obtain ⟨b, rfl, _⟩ := S.cut.ends _ m n
    have u := ((congr_read e).filter_mono (nhds_le_nhdsSet m)).eq_of_nhds
    have v : b.point ∈ TangleCategory.support (c.read v) :=
      show (c.read v) b.point ≠ 0 from u ▸ n
    exact (l.endpoint_formula n).trans (endpointOrientation_congr u ▸ (r.endpoint_formula v).symm))
  exact ⟨g, g', d, l.congr h.symm, r.congr k.symm⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
