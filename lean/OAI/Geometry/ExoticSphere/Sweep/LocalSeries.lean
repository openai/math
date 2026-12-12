import OAI.Geometry.ExoticSphere.Sweep.ExtensionAcrossGaps
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.SweepTrace

/-!
Separate the terms of rescaled convolution products by finite interpolation, then extend local loop
series across gaps.
-/

/-! ## Local sweeping input -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SweepTrace
  Sweep
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

namespace AnnularChart

variable {s t : Site} {c : AnnularChart U s.m} {a : s.obj} {i : Interval}

lemma Blank.post_unaryPlacement (h : c.Blank a.w i) (p : UnaryPlacement s t) :
    (c.post p.s).Blank (p.obj a).w i := by
  rintro _ ⟨x, rfl⟩
  have e := h _ ⟨x, rfl⟩
  rw [← p.inner a] at e
  exact ((placeHere p.s _).cancel (b' := 0)).mp e

lemma Gap.post_unaryPlacement (h : c.Gap a.w) (p : UnaryPlacement s t) :
    (c.post p.s).Gap (p.obj a).w :=
  h.imp fun _ r => ⟨r.1, r.2.post_unaryPlacement p⟩

end AnnularChart

def rescaleSeries {A : Type} [AddCommGroup A] [Module ℂ A]
    (r : ℝ) : Algebra.LaurentSeriesAtInfinity A →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity A :=
  Algebra.LaurentSeriesAtInfinity.diagonal (fun i => ((r : ℂ) ^ (-i)) • LinearMap.id)

lemma rescaleSeries_eq {A : Type} [AddCommGroup A] [Module ℂ A]
    (r : ℝ) (x : Algebra.LaurentSeriesAtInfinity A) (i) :
    rescaleSeries r x i = (r : ℂ) ^ (-i) • x i := rfl

def centerLoop (d : BasedLoopClass U.X) : BasedLoopClass U.cylinder.inside.X :=
  postBasedLoopClass ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ d

def LiftsLoops (U : Manifold.Collars.OrientedManifold 2) (l : List (BasedLoopClass U.X)) :=
  ∀ w, RepresentsLink U.cylinder.inside w (l.map centerLoop) →
    ∃ x : PhasedTangle (nil .lifted U.cylinder), x.tangle.w = w

def PolarizationLaw {X : Type} [TopologicalSpace X] {A : Type} [Ring A]
    (T : BasedLoopClass X → A) :=
  ∀ (x : X) (g h j : FramedLink.PathClass x x),
    let t := fun k : FramedLink.PathClass x x => T ⟨_, k⟩
    t g * t h * t j - t g * t (h.trans j) - t h * t (j.trans g) - t j * t (g.trans h)
      + t ((g.trans h).trans j) + t ((g.trans j).trans h) = 0

set_option genInjectivity false
structure LocalSeries (P : TangleCategories) where
  reading {s : Site} (a : s.obj) : LocalReading s.m a.w (Algebra.LaurentSeriesAtInfinity (Morita.CohomologyEnd (P.C s) a))
  graded {s : Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (h d i) :
    Morita.Homogeneous (Morita.denominatorDegree i) ((reading a).read c h d i).val
  commutes_rescaled {s : Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (h d e) (r : ℝ) (high : 1 < r) :
    Commute ((reading a).read c h d) (rescaleSeries r ((reading a).read c h e))
  apart {s : Site} (a : s.obj) {U V : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (b : AnnularChart V s.m)
      (dis : Disjoint (Set.range c.f) (Set.range b.f)) (h k d e) (r : ℝ) (high : 1 < r) :
    Commute ((reading a).read c h d) (rescaleSeries r ((reading a).read b k e))
  constant_loop {s : Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (h) (x : U.X) :
    (reading a).read c h ⟨x, .refl x⟩ = 2
  polarization {s : Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (h) :
    PolarizationLaw ((reading a).read c h)
  place {s t} (p : UnaryPlacement s t) (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m) (h d) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p).onEnd a) ((reading a).read c h d) =
    (reading (p.obj a)).read (c.post p.s) (h.post_unaryPlacement p) d
  integral {s : Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U s.m)
      (empty : ∀ x, a.w (c.f x) = 0) (h d) :
    ((reading a).read c h d).Bound 0

def LiftsProducts {P : TangleCategories} (L : PhaseLift P) (F : LocalSeries P) : Prop :=
  ∀ {s : PhasedSite .lifted} (a : PhasedTangle s) {U : Manifold.Collars.OrientedManifold 2}
    (_ : Nonempty U.X) (c : AnnularChart U s.piece) {i : Interval}
    (h : c.CollaredGap a.tangle.w i)
    (l : List (BasedLoopClass U.X × ℝ)), (∀ r ∈ l, 0 < r.2) → LiftsLoops U (l.map Prod.fst) →
      (l.map fun r => rescaleSeries r.2 ((F.reading a.tangle).read c ⟨_, h.short,
              h.blank⟩ r.1)).prod ∈
        (Algebra.LaurentSeriesAtInfinity.mapAlg ((L.drop s).onEnd a)).range

end Sweep

end

end OAI.Geometry.ExoticSphere

/-! A finite interpolation argument in the gap-to-global sweep construction. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SweepTrace
  Sweep
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

section
variable {A : Type} [AddCommGroup A] [Module ℂ A]

lemma unmix (s : Finset ℤ) (p : Submodule ℂ A) (f : ℤ → A)
    (h : ∀ r : ℝ, 1 < r → ∑ i ∈ s, (r : ℂ) ^ (-i) • f i ∈ p) :
    ∀ i ∈ s, f i ∈ p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    let q := fun i : ℤ => (2 : ℂ) ^ (-i)
    have e : ∀ i ∈ s, (q i - q a) • f i ∈ p := by
      apply ih
      intro r hr
      have k := p.sub_mem (h (2*r) (by linarith)) (p.smul_mem (q a) (h r hr))
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at k
      have eq (i : ℤ) :
          ((2*r : ℝ) : ℂ) ^ (-i) • f i - q a • (r : ℂ) ^ (-i) • f i =
            (r : ℂ) ^ (-i) • (q i - q a) • f i := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zpow, mul_smul,
          ← sub_smul, smul_comm]
      simp_rw [eq] at k
      rwa [Finset.sum_insert ha, sub_self, zero_smul, smul_zero, zero_add] at k
    have m : ∀ i ∈ s, f i ∈ p := by
      intro i hi
      apply (p.smul_mem_iff ?_).mp (e i hi)
      rw [sub_ne_zero]
      intro eq
      have qr : (2 : ℝ) ^ (-i) = (2 : ℝ) ^ (-a) := by
        dsimp only [q] at eq
        apply Complex.ofReal_injective
        push_cast
        exact eq
      have := (zpow_right_strictMono₀ (by norm_num)).injective qr
      exact ha (neg_injective this ▸ hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|m'
    · have t := h 2 (by norm_num)
      rw [Finset.sum_insert ha,
        p.add_mem_iff_left (p.sum_mem fun i hi => p.smul_mem _ (m i hi))] at t
      exact (p.smul_mem_iff (by push_cast; exact zpow_ne_zero _ (by norm_num))).mp t
    · exact m _ m'

variable {B D : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup D] [Module ℂ D]

lemma unmix_rescaleSeries (p : Submodule ℂ D) (f : A →ₗ[ℂ] B →ₗ[ℂ] D)
    (x : Algebra.LaurentSeriesAtInfinity A) (y : Algebra.LaurentSeriesAtInfinity B)
    (h : ∀ r : ℝ, 1 < r → ∀ k, Algebra.LaurentSeriesAtInfinity.convolution f
        (rescaleSeries r x) y k ∈ p) (i j : ℤ) :
    f (x i) (y j) ∈ p := by
  obtain ⟨m, hx⟩ := x.bound
  obtain ⟨n, hy⟩ := y.bound
  have tx (r : ℝ) : (rescaleSeries r x).Bound (max i m) :=
    Algebra.LaurentSeriesAtInfinity.Bound.diagonal _ (hx.weaken (le_max_right ..))
  have := unmix (Finset.Icc (i+j-max j n) (max i m)) p
    (fun l => f (x l) (y (i+j-l))) (fun r hr => by
      simpa [Algebra.LaurentSeriesAtInfinity.Bound.convolution_eq f (tx r)
          (hy.weaken (le_max_right j n)), rescaleSeries_eq]
        using h r hr (i+j))
    i (Finset.mem_Icc.mpr (by omega))
  simpa using this

end

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]

lemma commute_coeffs {x y : Algebra.LaurentSeriesAtInfinity A}
    (h : ∀ r : ℝ, 1 < r → Commute x (rescaleSeries r y)) (i j : ℤ) :
    Commute (x i) (y j) := by
  let f := LinearMap.mul ℂ A
  refine sub_eq_zero.mp (unmix_rescaleSeries ⊥ (f.flip - f) y x ?_ j i)
  intro r hr k
  have e :
      Algebra.LaurentSeriesAtInfinity.convolution f.flip (rescaleSeries r y) x k -
        Algebra.LaurentSeriesAtInfinity.convolution f (rescaleSeries r y) x k = 0 := by
    rw [Algebra.LaurentSeriesAtInfinity.convolution_flip, sub_eq_zero]
    exact congrArg (fun z : Algebra.LaurentSeriesAtInfinity A => z k) (h r hr)
  obtain ⟨_, hx⟩ := x.bound
  obtain ⟨_, hy⟩ := (rescaleSeries r y).bound
  simpa [Algebra.LaurentSeriesAtInfinity.Bound.convolution_eq _ hy hx,
      Finset.sum_sub_distrib] using e

lemma unmix_list {α : Type} (x : α → Algebra.LaurentSeriesAtInfinity A) (i : α → ℤ)
    (l : List α) (p : Submodule ℂ A)
    (h : ∀ w : List (α × ℝ), w.map Prod.fst = l → (∀ t ∈ w, 1 < t.2) →
      ∀ k, (w.map fun t => rescaleSeries t.2 (x t.1)).prod k ∈ p) :
    (l.map fun t => x t (i t)).prod ∈ p := by
  induction l generalizing p with
  | nil => simpa [Algebra.LaurentSeriesAtInfinity.one_eq] using h [] rfl (by simp) 0
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    apply ih (p.comap (LinearMap.mul ℂ A (x a (i a))))
    intro w e hw k
    apply unmix_rescaleSeries p (LinearMap.mul ℂ A) (x a)
    intro r hr
    exact h ((a, r) :: w) (by simp [e]) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hr
      · exact hw t ht)

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

lemma onStrip_basedLoop (p : Manifold.Collars.OrientedEmbedding U V) (d : BasedLoopClass U.X) :
    sendBasedLoopClass (onStrip p) (centerLoop d) = centerLoop (onBasedLoop p d) := by
  obtain ⟨x, q⟩ := d
  induction q using Path.Homotopic.Quotient.ind; rfl

lemma tells_onStrip (p : Manifold.Collars.OrientedEmbedding U V)
    {w : Frame U.cylinder.inside.toOpenManifold} {l : List (BasedLoopClass U.X)}
    (h : RepresentsLink U.cylinder.inside w (l.map centerLoop)) :
    RepresentsLink V.cylinder.inside (pushFrame (onStrip p) w)
      ((l.map (onBasedLoop p)).map centerLoop) := by
  have := h.carry (onStrip p)
  rw [List.map_map] at this ⊢
  exact (show sendBasedLoopClass (onStrip p) ∘ centerLoop = centerLoop ∘ onBasedLoop p from
    funext (onStrip_basedLoop p)) ▸ this

end Sweep

end

end OAI.Geometry.ExoticSphere

/-! ## Descend local sweeps -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SweepTrace
  Sweep
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

variable {P : TangleCategories} {s t : Site}

section
variable {p : Manifold.Collars.OrientedEmbedding V U} {x : V.X} {y : U.X}

def RelatedLoops (p : Manifold.Collars.OrientedEmbedding V U) {x : V.X} {y : U.X}
    (r : FramedLink.PathClass (p.f x) y)
    (f : FramedLink.PathClass x x) (g : FramedLink.PathClass y y) :=
  (f.map (onMap p)).trans r = r.trans g

namespace RelatedLoops
open Path.Homotopic.Quotient
variable {r : FramedLink.PathClass (p.f x) y} {f f' : FramedLink.PathClass x x}
  {g g' : FramedLink.PathClass y y}

lemma refl : RelatedLoops p r (.refl x) (.refl y) := by
  change (Path.Homotopic.Quotient.refl _).trans _ = _
  rw [refl_trans, trans_refl]

lemma trans (h : RelatedLoops p r f g) (k : RelatedLoops p r f' g') :
    RelatedLoops p r (f.trans f') (g.trans g') := by
  unfold RelatedLoops at *
  rw [Conjugate.map_trans, trans_assoc, k, ← trans_assoc, h, trans_assoc]

lemma symm (h : RelatedLoops p r f g) :
    RelatedLoops p r f.symm g.symm := by
  unfold RelatedLoops at *
  have e : f.symm.map (onMap p) = (f.map (onMap p)).symm := by
    clear h; induction f using Path.Homotopic.Quotient.ind; rfl
  rw [e]
  conv_lhs => rw [← trans_refl r, ← trans_symm g, ← trans_assoc r, ← h]
  rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans]

end RelatedLoops

end

namespace LocalSeries

variable (F : LocalSeries P) (W : GapExistence) (a : s.obj)

def extend (c : AnnularChart U s.m) (d : BasedLoopClass U.X) :=
  (F.reading a).extendedValue W (regularFrameAt_tangle a) c d

variable {c : AnnularChart U s.m}

lemma extend_spec {p : Manifold.Collars.OrientedEmbedding V U} (h : (c.pre p).Gap a.w) {d e}
    (r : Conjugate (onBasedLoop p e) d) :
    F.extend W a c d = (F.reading a).read (c.pre p) h e :=
  LocalReading.extendedValue_eq_read _ _ _ _ r

lemma relatedLoops {p : Manifold.Collars.OrientedEmbedding V U} (h : (c.pre p).Gap a.w)
    {x : V.X} {y : U.X} {f g} {r : FramedLink.PathClass (p.f x) y} (e : RelatedLoops p r f g) :
    F.extend W a c ⟨_, g⟩ = (F.reading a).read (c.pre p) h ⟨_, f⟩ :=
  F.extend_spec W a h ⟨r, e⟩

lemma extend_graded (c : AnnularChart U s.m) (d : BasedLoopClass U.X) (i) :
    Morita.Homogeneous (Morita.denominatorDegree i) (F.extend W a c d i).val := by
  obtain ⟨_, p, _, h, _, r⟩ := W.basedLoop c d (regularFrameAt_tangle a)
  rw [F.extend_spec W a h.gap r]
  exact F.graded ..

lemma extend_place (c : AnnularChart U s.m) (p : UnaryPlacement s t) (d : BasedLoopClass U.X) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p).onEnd a) (F.extend W a c d) =
      F.extend W (p.obj a) (c.post p.s) d := by
  obtain ⟨_, q, _, h, _, r⟩ := W.basedLoop c d (regularFrameAt_tangle a)
  rw [F.extend_spec W a h.gap r, F.extend_spec W _ (c := c.post p.s) (p := q) (h.gap.post_unaryPlacement p) r]
  exact F.place ..

lemma extend_apart (c : AnnularChart U s.m) (b : AnnularChart V s.m)
    (dis : Disjoint (range c.f) (range b.f))
    (d e i j) :
    Commute (F.extend W a c d i) (F.extend W a b e j) := by
  obtain ⟨_, p, _, h, _, r⟩ := W.basedLoop c d (regularFrameAt_tangle a)
  obtain ⟨_, q, _, k, _, u⟩ := W.basedLoop b e (regularFrameAt_tangle a)
  rw [F.extend_spec W a h.gap r, F.extend_spec W a k.gap u]
  exact commute_coeffs (F.apart a _ _ (dis.mono
    (fun _ ⟨_, e⟩ => ⟨_, e⟩) (fun _ ⟨_, e⟩ => ⟨_, e⟩)) _ _ _ _) _ _

lemma extend_comm (c : AnnularChart U s.m) (d e i j) :
    Commute (F.extend W a c d i) (F.extend W a c e j) := by
  obtain ⟨_, p, _, h, k⟩ :=
    W.loopFamily c (fun i : Bool => if i then d else e) (regularFrameAt_tangle a)
  obtain ⟨d', r⟩ := k true
  obtain ⟨e', u⟩ := k false
  rw [F.extend_spec W a h.gap (d := d) r, F.extend_spec W a h.gap (d := e) u]
  exact commute_coeffs (F.commutes_rescaled a _ _ _ _) _ _

lemma extend_integral (c : AnnularChart U s.m) (e : ∀ x, a.w (c.f x) = 0) (d) :
    (F.extend W a c d).Bound 0 := by
  obtain ⟨_, p, _, h, _, r⟩ := W.basedLoop c d (regularFrameAt_tangle a)
  rw [F.extend_spec W a h.gap r]
  exact F.integral a (c.pre p) (fun _ => e _) _ _

lemma extend_two (c : AnnularChart U s.m) (x : U.X) :
    F.extend W a c ⟨_, .refl x⟩ = 2 := by
  obtain ⟨_, p, _, h, _, r, _⟩ := W.based c (fun _ : Unit => .refl x) (regularFrameAt_tangle a)
  rw [F.relatedLoops W a (p := p) ⟨_, h.short, h.blank⟩ (.refl (r := r))]
  exact F.constant_loop ..

lemma extend_polarization (c : AnnularChart U s.m) : PolarizationLaw (F.extend W a c) := by
  intro x g h j
  dsimp only
  obtain ⟨_, p, _, k, y, r, f, E⟩ := W.based c
    (fun i : Fin 3 => if i = 0 then g else if i = 1 then h else j) (regularFrameAt_tangle a)
  have G : RelatedLoops p r (f 0) g := E 0
  have H : RelatedLoops p r (f 1) h := E 1
  have J : RelatedLoops p r (f 2) j := E 2
  have t := fun {a' b} (e : RelatedLoops p r a' b) =>
    F.relatedLoops W a (c := c) ⟨_, k.short, k.blank⟩ e
  rw [t G, t H, t J, t (H.trans J), t (J.trans G), t (G.trans H),
    t ((G.trans H).trans J), t ((G.trans J).trans H)]
  exact F.polarization a (c.pre p) _ y _ _ _

lemma extend_conj (c : AnnularChart U s.m) {d e} (h : Conjugate d e) :
    F.extend W a c d = F.extend W a c e :=
  LocalReading.extendedValue_conj _ _ _ _ h

lemma extend_between (c : AnnularChart U s.m) (d : AnnularChart V s.m) (r : C(U.X, V.X))
    (e : ∀ x z, d.f (r x, z) = c.f (x, z)) (b : BasedLoopClass U.X) :
    F.extend W a c b = F.extend W a d (postBasedLoopClass r b) := by
  let p := c.between d r e
  rw [show c = d.pre p from AnnularChart.ext (funext fun x => (e x.1 x.2).symm)]
  exact LocalReading.extendedValue_pre _ _ _ _ p _

end LocalSeries

open scoped ContDiff

private lemma commutesUpTo_regular {m n : ℕ} (A : OpenManifold m) (B : OpenManifold n) :
    (A.prod B).atlas.LocalDiffeo (B.prod A).atlas Prod.swap :=
  (Diffeomorph.prodComm A.atlas.I B.atlas.I A.X B.X ∞).isLocalDiffeomorph

def AnnularChart.strip (c : AnnularChart U s.m) : CircleFamily s U.toOpenManifold where
  f := c.f ∘ Prod.swap
  localDiffeo := SmoothStructure.LocalDiffeo.comp (commutesUpTo_regular smoothCircle U.toOpenManifold) c.pos.regular
  inj := c.inj.comp Prod.swap_injective

namespace OrientationTransfer

variable {A : OpenManifold 2} (c : CircleFamily s A)

def orientedSurface : Manifold.Collars.OrientedManifold 2 :=
  let h := orientable (M := s.m) (c.f ∘ Prod.swap)
    (SmoothStructure.LocalDiffeo.comp (commutesUpTo_regular A smoothCircle) c.localDiffeo)
      (c.inj.comp Prod.swap_injective)
  @Manifold.Collars.OrientedManifold.mk 2 A h.2.2.choose h.1 h.2.1

def annularChart : AnnularChart (OrientationTransfer.orientedSurface c) s.m where
  f := c.f ∘ Prod.swap
  pos :=
    (orientable (M := s.m) _
      (SmoothStructure.LocalDiffeo.comp (commutesUpTo_regular A smoothCircle) c.localDiffeo)
      (c.inj.comp Prod.swap_injective)).2.2.choose_spec
  inj := c.inj.comp Prod.swap_injective

end OrientationTransfer

namespace LocalSeries

open OrientationTransfer
variable (F : LocalSeries P) (W : GapExistence)

lemma extend_same {A : OpenManifold 2} (c : CircleFamily s A)
    (B : Manifold.Cutting.Orientation.Field A)
    [T2Space A.X] [SecondCountableTopology A.X]
    (d : AnnularChart ⟨A, B⟩ s.m) (eq : ∀ x z, c.f (z, x) = d.f (x, z))
    (a : s.obj) (e : BasedLoopClass A.X) :
    F.extend W a (annularChart c) e = F.extend W a d e := by
  rw [F.extend_between W a (annularChart c) d (ContinuousMap.id A.X) (fun _ _ => (eq ..).symm)]
  obtain ⟨x, g⟩ := e
  induction g using Path.Homotopic.Quotient.ind
  rfl

def bareSweep : Skein.SweepTrace.Sweep P where
  trace c a _ g := F.extend W a (annularChart c) ⟨_, g⟩
  homogeneous _ _ _ _ _ := F.extend_graded ..
  comm _ _ _ _ _ _ _ _ := F.extend_comm ..
  commute_of_disjoint c d dis _ _ _ _ _ _ _ :=
    F.extend_apart W _ (annularChart c) (annularChart d) (dis.mono
      (range_comp_subset_range Prod.swap c.f) (range_comp_subset_range Prod.swap d.f)) _ _ _ _
  cyclic c a _ _ u v := F.extend_conj W a (annularChart c) (.cycle u v)
  refl_eq_two _ _ _ := F.extend_two ..
  polarized_identity c _ _ _ _ _ := F.extend_polarization W _ (annularChart c) _ _ _ _
  restrict c d r eq a _ _ := F.extend_between W a (annularChart c) (annularChart d) r (fun _ _ => (eq ..).symm) _
  place {_ _ A} p c d eq a _ g := by
    rw [F.extend_place]
    have : T2Space A.X := (OrientationTransfer.orientedSurface c).hausdorff
    have : SecondCountableTopology A.X := (OrientationTransfer.orientedSurface c).secondCountable
    exact (F.extend_same W d (OrientationTransfer.orientedSurface c).orientation ((annularChart c).post p.s)
      (fun x z => congrFun eq.symm _) _ _).symm
  integral c a e _ _ := F.extend_integral W a (annularChart c) (fun _ => e _) _

lemma bareSweep_strip (c : AnnularChart U s.m) (a : s.obj) {x : U.X}
    (g : FramedLink.PathClass x x) :
    (F.bareSweep W).trace c.strip a g = F.extend W a c ⟨_, g⟩ :=
  F.extend_same W c.strip U.orientation c (fun _ _ => rfl) _ _

end LocalSeries

end Sweep

end

end OAI.Geometry.ExoticSphere
