import OAI.Geometry.ExoticSphere.Sweep.UniquenessAcrossGaps
import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability

/-!
Perturb a family of sweep charts to find an empty slice near a given cut.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.GapPerturbation
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open Skein
open TopologicalSpace (Opens)
open Manifold.Collars.InteriorCuts (openPart openInclusion)
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}
variable {w : Frame M.inside.toOpenManifold}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma restrictParameters {P : E → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∃ a : E → E, (∀ p, SmoothAt (vec E) (vec E) a p) ∧ a =ᶠ[𝓝 0] id ∧ ∀ p, P (a p) := by
  have : SecondCountableTopology (vec E).X := inferInstanceAs (SecondCountableTopology E)
  obtain ⟨u, hu, ou, mu⟩ := mem_nhds_iff.mp (radial h)
  obtain ⟨b, sb, hb, b0, b1⟩ := bump (vec E) ou.isClosed_compl
    (isClosed_singleton (X := E) (x := 0)) (disjoint_singleton_right.mpr (not_not.mpr mu))
  refine ⟨fun p => b p • p, fun p => (sb p).smul smoothAt_id, ?_, ?_⟩
  · rw [nhdsSet_singleton] at b1
    filter_upwards [b1] with p hp
    rw [show b p = 1 from hp, one_smul]
    rfl
  intro p
  dsimp only
  by_cases m : p ∈ u
  · exact hu m (b p) (hb p)
  rw [show b p = 0 from b0.self_of_nhdsSet m, zero_smul]
  exact h.self_of_nhds

private lemma uniformPerturbation {n j : ℕ} (A : Manifold.Collars.OrientedManifold n)
    {g : E → A.X → A.X} {u : Set A.X}
    (ku : IsCompact (closure u))
    (hg : Perturbation A.toOpenManifold A.toOpenManifold id u j g) :
    ∃ p : E → Manifold.Collars.OrientedEmbedding A A,
      (∀ z, SmoothAt ((vec E).prod A.toOpenManifold) A.toOpenManifold (fun x => (p x.1).f x.2) z) ∧
      (fun a => (p a).f) =ᶠ[𝓝 0] g := by
  have home := diffeoNearId_open (P := vec E) (A := A.toOpenManifold) (f := uncurry g)
    (p := (0 : E)) (s := univ) trivial
    (fun x => (hg.smoothAt.self_of_nhds x smoothAt_id).smoothGermWithin)
    (fun x => congrFun hg.zero x) ku (Eventually.of_forall fun p x hx =>
      hg.fixed _ _ (fun h => hx (subset_closure h)))
  rw [nhdsWithin_univ] at home
  obtain ⟨a, sa, ae, ha⟩ := restrictParameters (E := E) (hg.smoothAt.and home)
  let k := g ∘ a
  have k0 : k 0 = id := (congrArg g ae.self_of_nhds).trans hg.zero
  have sk (z) : SmoothAt ((vec E).prod A.toOpenManifold) A.toOpenManifold (uncurry k) z := by
    have l := ((sa z.1).comp (smoothAt_fst (B := A.toOpenManifold) (z := z))).pair smoothAt_snd
    exact l.comp_smoothMap ((ha z.1).1 z.2 smoothAt_id)
  have reg q : A.atlas.LocalDiffeo A.atlas (k q) ∧ Injective (k q) := by
    obtain ⟨e, he⟩ := (ha q).2
    rw [show k q = e from funext (fun x => (he x).symm)]
    exact ⟨localDiffeoAt_diffeo e, e.injective⟩
  have pos q : Manifold.Orientation.PreservesOrientation A.orientation A.orientation (k q) :=
    Manifold.Orientation.PreservesOrientation.along (P := vec E) k (isPreconnected_univ (α := E))
      (fun _ _ _ => (sk _).self_of_nhds) (fun _ _ => (reg _).1)
      (Set.mem_univ (0 : E)) trivial (k0.symm ▸ Manifold.Orientation.PreservesOrientation.identity A.orientation)
  exact ⟨fun q => ⟨_, pos q, (reg q).2⟩, sk, ae.mono fun _ e => congrArg g e⟩

private lemma still_d {n} {B : OpenManifold n} {f : E → B.X} {p q : E}
    (h : SmoothAt (vec E) B f p) (eq : ∀ t : ℝ, f (p + t • q) = f p) :
    derivAt (vec E) B f p q = 0 := by
  let l := fun t : ℝ => p + t • q
  have sl : SmoothAt R (vec E) l 0 := (smoothAt_const _).add (smoothAt_id.smul (smoothAt_const _))
  have l0 : l 0 = p := by simp [l]
  have h' : SmoothAt (vec E) B f (l 0) := l0.symm ▸ h
  have e := h'.d_comp sl
  erw [show f ∘ l = fun _ => f p from funext eq, d_const, l0] at e
  have dl : derivAt R (vec E) l 0 (1 : ℝ) = q :=
    speed_line (A := R) (x := 0) (fun _ => p) (fun _ => q) rfl
  exact (congrArg (derivAt (vec E) B f p) dl).symm.trans (DFunLike.congr_fun e.symm (1 : ℝ))

lemma both {n} {B : OpenManifold n} {u : Set B.X} {g : E → B.X → B.X} {p : E}
    (h : PerturbationAt B B u 1 g p) {x y} (hx : x ∈ u) (hy : y ∈ u) (ne : x ≠ y)
    (v w : ModelSpace B) :
    ∃ q, derivAt (vec E) B (fun r => g r x) p q = v ∧
      derivAt (vec E) B (fun r => g r y) p q = w := by
  obtain ⟨q, hq, sq⟩ := h.move x hx {y} (by simp) (by simpa using ne) v
  obtain ⟨r, hr, sr⟩ := h.move y hy {x} (by simp) (by simpa using ne.symm) w
  refine ⟨q+r, ?_, ?_⟩
  · have e := still_d (q := r) ((h.smoothAt x hx).slice_left) (fun t => (sr t x (by simp)).1)
    erw [map_add, hq, e, add_zero]
  have e := still_d (q := q) ((h.smoothAt y hy).slice_left) (fun t => (sq t y (by simp)).1)
  erw [map_add, hr, e, zero_add]

lemma d_then {l m n} {A : OpenManifold l} {B : OpenManifold m} {C : OpenManifold n}
    {f : A.X → B.X} {g : B.X → C.X} {x}
    (sf : SmoothAt A B f x) (sg : SmoothAt B C g (f x)) :
    derivAt A C (g ∘ f) x = (derivAt B C g (f x)).comp (derivAt A B f x) :=
  sg.d_comp sf

lemma generic_transversePerturbation (s : RegularFrame M w)
    (u : Set M.inside.X) (g : E → M.inside.X → M.inside.X)
    (A : OpenManifold 3) [SecondCountableTopology A.X]
    (i j : A.X → M.inside.X) (si : ∀ x, SmoothAt A M.inside.toOpenManifold i x)
    (sj : ∀ x, SmoothAt A M.inside.toOpenManifold j x) :
    ∀ᶠ p in haarAE E, ∀ x,
      PerturbationAt M.inside.toOpenManifold M.inside.toOpenManifold u 1 g p →
      i x ∈ u → j x ∈ u → i x ≠ j x →
      w (g p (i x)) = 0 ∨ w (g p (j x)) = 0 := by
  apply haarAE_avoid (E := E) rfl A
  intro p x bad
  push Not at bad
  obtain ⟨h, hi, hj, ne, mi, mj⟩ := bad
  let fi := fun y : E × A.X => g y.1 (i y.2)
  let fj := fun y : E × A.X => g y.1 (j y.2)
  have fp := smoothAt_fst (A := vec E) (B := A) (z := (p, x))
  have fx := smoothAt_snd (A := vec E) (B := A) (z := (p, x))
  have li : SmoothAt ((vec E).prod A) M.inside.toOpenManifold fi (p, x) :=
    (fp.pair (fx.comp_smoothMap (si x))).comp_smoothMap (h.smoothAt _ hi)
  have lj : SmoothAt ((vec E).prod A) M.inside.toOpenManifold fj (p, x) :=
    (fp.pair (fx.comp_smoothMap (sj x))).comp_smoothMap (h.smoothAt _ hj)
  obtain ⟨di, si, ni⟩ := s (fi (p, x))
  obtain ⟨dj, sj, nj⟩ := s (fj (p, x))
  refine ⟨4, by decide, (TangleCategory.Euclidean 2).prod (TangleCategory.Euclidean 2), _, (li.comp_smoothMap si).pair (lj.comp_smoothMap sj), ?_, ?_⟩
  · erw [(li.comp_smoothMap si).d_pair (lj.comp_smoothMap sj),
      d_then li si, d_then lj sj,
      (ni.self_of_nhds.2 mi).2, (nj.self_of_nhds.2 mj).2]
    rintro ⟨v, v'⟩
    obtain ⟨a, ha⟩ := (ni.self_of_nhds.2 mi).1 v
    obtain ⟨b, hb⟩ := (nj.self_of_nhds.2 mj).1 v'
    obtain ⟨q, eqi, eqj⟩ := both h hi hj ne a b
    refine ⟨(q, 0), ?_⟩
    change (w _ (derivAt ((vec E).prod A) M.inside.toOpenManifold fi _ _),
      w _ (derivAt ((vec E).prod A) M.inside.toOpenManifold fj _ _)) = _
    erw [← li.d_slice_left, ← lj.d_slice_left, eqi, eqj, ha, hb]
  filter_upwards [li.continuous.eventually ni, lj.continuous.eventually nj] with z yi yj bad
  push Not at bad
  obtain ⟨_, _, _, _, ubi, ubj⟩ := bad
  exact Prod.ext ((yi.1.mpr ubi).trans (ni.self_of_nhds.1.mpr mi).symm)
    ((yj.1.mpr ubj).trans (nj.self_of_nhds.1.mpr mj).symm)

theorem admitsPerturbation (c : AnnularChart U M) (s : RegularFrame M w)
    (H : ℝ × Circle → U.X) (sH : ∀ x, SmoothAt (R.prod smoothCircle) U.toOpenManifold H x) :
    AdmitsPerturbation c w H := by
  have cH : Continuous H := continuous_iff_continuousAt.mpr (fun x => (sH x).continuous)
  have k : IsCompact (c.f '' ((H '' (seg ×ˢ univ)) ×ˢ univ)) :=
    (((compact_seg.prod isCompact_univ).image cH).prod isCompact_univ).image (annularChart_continuous c)
  obtain ⟨u, hu, ku, _⟩ := compact_neighborhood M.inside k isOpen_univ (subset_univ _)
  have active (t : ℝ) (ht : t ∈ seg) (x y) : c.f (H (t, x), y) ∈ u :=
    hu ⟨_, ⟨⟨_, ⟨ht, trivial⟩, rfl⟩, trivial⟩, rfl⟩
  obtain ⟨m, g, hg⟩ := exists_perturbation M.inside.toOpenManifold M.inside.toOpenManifold
    (f := id) u.isOpen ku (fun _ _ => smoothAt_id) 1
  obtain ⟨p, sp, pg⟩ := uniformPerturbation M.inside ku hg
  refine ⟨m, fun a => c.post (p a), ?_, ?_, ?_⟩
  · intro x
    have hp :=
      smoothAt_fst (A := vec (Skein.Euclidean m)) (B := U.toOpenManifold.prod smoothCircle) (z := x)
    have h :=
      smoothAt_snd (A := vec (Skein.Euclidean m)) (B := U.toOpenManifold.prod smoothCircle) (z := x)
    exact (hp.pair (h.comp_smoothMap (annularChart_here c _).smoothAt)).comp_smoothMap (sp _)
  · apply AnnularChart.ext
    change (p 0).f ∘ _ = _
    rw [show (p 0).f = id from pg.self_of_nhds.trans hg.zero, id_comp]
  let A := R.prod (smoothCircle.prod smoothCircle)
  have : SecondCountableTopology A.X :=
    inferInstanceAs (SecondCountableTopology (ℝ × Circle × Circle))
  let i := fun x : A.X => c.f (H (x.1, x.2.1), spin 1)
  let j := fun x : A.X => c.f (H (x.1, x.2.2), spin (1/2))
  have l (x : A.X) := smoothAt_fst (A := R) (B := smoothCircle.prod smoothCircle) (z := x)
  have y (x : A.X) := smoothAt_snd (A := R) (B := smoothCircle.prod smoothCircle) (z := x)
  have si x : SmoothAt A M.inside.toOpenManifold i x :=
    ((((l x).pair (y x).fst).comp_smoothMap (sH _)).pair
      (smoothAt_const (B := smoothCircle) (spin 1))).comp_smoothMap (annularChart_here c _).smoothAt
  have sj x : SmoothAt A M.inside.toOpenManifold j x :=
    ((((l x).pair (y x).snd).comp_smoothMap (sH _)).pair
      (smoothAt_const (B := smoothCircle) (spin (1/2)))).comp_smoothMap (annularChart_here c _).smoothAt
  have ne : spin 1 ≠ spin (1/2) := by
    intro e
    have := spin_bij.injOn (x₁ := 1) (x₂ := 1/2)
      (by constructor <;> norm_num) (by constructor <;> norm_num) e
    norm_num at this
  have sep x : i x ≠ j x := fun e => ne (congrArg Prod.snd (c.inj e))
  have h :=
    haarAE_frequently (E := Skein.Euclidean m) (generic_transversePerturbation s u g A i j si sj) 0
  apply (h.and_eventually (pg.and hg.perturbation)).mono
  rintro a ⟨ha, e, r⟩ t ht
  change ∃ z, ∀ x, w ((p a).f (c.f (H (t, x), spin z))) = 0
  rw [show (p a).f = g a from e]
  by_contra! bad
  obtain ⟨x, hx⟩ := bad 1
  obtain ⟨z, hz⟩ := bad (1/2)
  exact (ha (t, x, z) r (active t ht _ _) (active t ht _ _) (sep _)).elim hx hz

/-- Transversality at zero level, with chart adapted to the wire and level. -/
def TransverseBoundary (A : OpenManifold 3) (b : Frame A) (h : A.X → ℝ) :=
  ∀ x, h x = 0 → x ∈ TangleCategory.support b →
    ∃ g : A.X → Skein.Euclidean 2,
      LocalDiffeoAt A ((TangleCategory.Euclidean 2).prod R) (fun y => (g y, h y)) x ∧
      ∀ᶠ y in 𝓝 x, (g y = 0 ↔ y ∈ TangleCategory.support b) ∧
        (y ∈ TangleCategory.support b → derivAt A (TangleCategory.Euclidean 2) g y = b y)

lemma here_surj {n} {A B : OpenManifold n} {f : A.X → B.X} {x}
    (sf : SmoothAt A B f x) (sur : Surjective (derivAt A B f x)) : LocalDiffeoAt A B f x :=
  sf.localDiffeoAt ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (A.atlas.dim.trans B.atlas.dim.symm) (f := (derivAt A B f x).toLinearMap)).mpr sur, sur⟩

lemma generic_transverseBoundary {A : OpenManifold 3} [SecondCountableTopology A.X]
    {b : Frame A} (s : ∀ x, RegularFrameAt A b x)
    (h : A.X → ℝ) (sh : ∀ x, SmoothAt A R h x) :
    ∀ᶠ t in haarAE ℝ, TransverseBoundary A b (fun x => h x - t) := by
  apply haarAE_patch
  intro t x _
  obtain ⟨g, sg, ng⟩ := s x
  refine ⟨_, continuousAt_snd.eventually (sg.near.and ng.eventually_nhds), ?_⟩
  let F := fun z : ℝ × A.X => (g z.2, h z.2 - z.1)
  filter_upwards [haarAE_slice (E := ℝ) R.atlas.dim A ((TangleCategory.Euclidean 2).prod R) F
      (0, 0)]
    with r hr
  rintro y ⟨sy, ny⟩ zero mem
  refine ⟨g, ?_, ny.mono (fun _ hz => ⟨hz.1, fun m => (hz.2 m).2⟩)⟩
  have p := smoothAt_snd (A := R) (B := A) (z := (r, y))
  have l := p.comp_smoothMap sy
  have v := p.comp_smoothMap (sh y)
  have w := v.sub smoothAt_fst
  refine here_surj (l.pair w).slice (hr y
    (Prod.ext (ny.self_of_nhds.1.mpr mem) zero) (l.pair w) ?_)
  obtain ⟨sur, e⟩ := ny.self_of_nhds.2 mem
  erw [l.d_pair w, v.d_sub smoothAt_fst, d_then p sy, d_then p (sh y), d_snd, d_fst, e]
  rintro ⟨a, z⟩
  obtain ⟨u, hu⟩ := sur a
  exact ⟨(derivAt A R h y u - z, u), Prod.ext hu (sub_sub_cancel _ _)⟩

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc in
lemma lowCohomologyVanishes (p : Manifold.Collars.OrientedEmbedding V U)
    (h : ∀ x, ∃ y ∈ connectedComponent x, y ∉ range p.f) :
    LowCohomologyVanishes V.cylinder := by
  have sub (a : Hc V.X 0) : number (push p.embedding 0 a) = 0 := by
    funext x
    obtain ⟨y, hy, ny⟩ := h x
    exact (isPreconnected_connectedComponent.constant
      (number_spec (push p.embedding 0 a)).continuous.continuousOn mem_connectedComponent hy).trans
      (by rw [number_push, extend_apply' _ _ y ny]; rfl)
  have eq (a b : Hc V.X 0) : a = b :=
    push_injective_zero p.embedding (number_injective ((sub a).trans (sub b).symm))
  have := locallyCompact V.toOpenManifold
  exact ⟨VertexCharge.bandSuspension_0 (X := V.X), ⟨fun _ _ =>
    (VertexCharge.bandSuspension (X := V.X) (n := 0) (by decide)).symm.injective (eq _ _)⟩⟩

lemma regularCut {K : Set U.X} (thin : Dense Kᶜ) :
    ∃ D, IsClosed D ∧ Disjoint D K ∧ ∀ x, ∃ y ∈ connectedComponent x, y ∈ D := by
  have : LocallyConnectedSpace U.X := by
    have : LocallyConnectedSpace U.atlas.H :=
      U.atlas.I.toHomeomorph.locallyConnectedSpace
    exact ChartedSpace.locallyConnectedSpace U.atlas.H _
  have exists_sel : ∃ f : U.X → U.X,
      (∀ x, f x ∈ connectedComponent x ∩ Kᶜ) ∧
      (∀ x, ∀ y ∈ connectedComponent x, f x = f y) := by
    let cc (x : U.X) : {u : Set U.X // (u ∩ Kᶜ).Nonempty} :=
      ⟨connectedComponent x, thin.inter_open_nonempty _ isOpen_connectedComponent
        ⟨_, mem_connectedComponent⟩⟩
    let sel := fun u : {s : Set U.X // (s ∩ Kᶜ).Nonempty} => u.2.choose
    exact ⟨sel ∘ cc, fun x => (cc x).2.choose_spec,
      fun x y h => congrArg sel (Subtype.ext (connectedComponent_eq h))⟩
  obtain ⟨f, hf, ef⟩ := exists_sel
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_const (y := f x)).congr ?_
    exact (isOpen_connectedComponent.eventually_mem
      (mem_connectedComponent (x := x))).mono fun y => ef x y
  refine ⟨_, isClosed_eq continuous_id cf, disjoint_left.mpr ?_,
    fun x => ⟨_, (hf x).1, ef _ _ (hf x).1⟩⟩
  intro x hx
  exact (show x = f x from hx).symm ▸ (hf x).2

end Sweep.GapPerturbation

end

end OAI.Geometry.ExoticSphere
