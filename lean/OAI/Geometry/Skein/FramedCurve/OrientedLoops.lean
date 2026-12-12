import OAI.Geometry.Skein.FramedCurve.NormalFrames

/-!
Local tangent and normal data determine compatible parametrizations of an oriented loop.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.Cutting Skein TangleCategory

variable {M N : OpenManifold 3} {A B : OpenManifold 1}

/-- Tangent of f at t is headed positively according to the frame. Depends only on f t, d f, w
(f t), and point orientations. -/
def CompatibleOrientation (u : Orientation.Field A) (o : Orientation.Field M) (w : Frame M)
    (f : A.X → M.X)
    (t : A.X) : Prop :=
  PositiveNormalForm u t (o.field (f t)) (derivAt A M f t) (w (f t))

namespace CompatibleOrientation

variable {u : Orientation.Field A} {v : Orientation.Field B} {o : Orientation.Field M}
  {p : Orientation.Field N}
    {w : Frame M} {f : A.X → M.X} {t : A.X}

lemma ribbonFamily (h : CompatibleOrientation u o w f t) :
    PositiveNormalForm u t (o.field (f t)) (derivAt A M f t) (w (f t)) := h

lemma excl (h : CompatibleOrientation u o w f t) (k : CompatibleOrientation u.neg o w f t) :
    False :=
  h.ribbonFamily.excl M.atlas.dim k

lemma imm (h : CompatibleOrientation u o w f t) (s : SmoothAt A M f t) :
    ImmersionAt A M f t := ⟨s, h.ribbonFamily.inj⟩

lemma rev (h : CompatibleOrientation u o w f t) : CompatibleOrientation u.neg o (reverse w) f t :=
  h.ribbonFamily.adjust_neg (N := flipUnit.toContinuousLinearMap)
    (by rw [flip_det]; exact neg_neg_of_pos one_pos)

lemma mem (h : CompatibleOrientation u o w f t) : f t ∈ TangleCategory.support w := by
  obtain ⟨x, e⟩ := h.ribbonFamily.surj (zip2 (1, 0))
  intro k
  rw [k] at e
  exact zero_ne_one (congrArg (fun v : Skein.Euclidean 2 => v 0) e)

lemma pre {a : B.X → A.X} {r} (h : CompatibleOrientation u o w f (a r))
    (sf : SmoothAt A M f (a r)) (p : Manifold.Orientation.PreservesOrientationAt v u a r) :
    CompatibleOrientation v o w (f ∘ a) r := by
  have s := LocalDiffeoAt.smoothAt p.regular
  rw [CompatibleOrientation, sf.d_comp s]
  exact h.ribbonFamily.pre (s.positive_iff.mp p)

lemma post_iff (g : M.X → N.X) (w : Frame N)
    (sf : SmoothAt A M f t) (k : Manifold.Orientation.PreservesOrientationAt o p g (f t)) :
    CompatibleOrientation u p w (g ∘ f) t ↔ CompatibleOrientation u o (pullFrame M g w) f t := by
  have s := LocalDiffeoAt.smoothAt k.regular
  rw [CompatibleOrientation, s.d_comp sf]
  exact PositiveNormalForm.post_iff (s.positive_iff.mp k) _

lemma congr (h : CompatibleOrientation u o w f t) {g}
    (e : f =ᶠ[𝓝 t] g) : CompatibleOrientation u o w g t := by
  rw [CompatibleOrientation, ← e.eq_of_nhds, ← d_congr e]
  exact h

lemma frame (h : CompatibleOrientation u o w f t) {w' : Frame M}
    (e : w (f t) = w' (f t)) : CompatibleOrientation u o w' f t := by
  rw [CompatibleOrientation, ← e]; exact h

lemma kill_axis (n : RegularFrameAt M w (f t)) (i : ImmersionAt A M f t)
    (k : ∀ᶠ x in 𝓝 t, f x ∈ TangleCategory.support w) (v) :
    w (f t) (derivAt A M f t v) = 0 := by
  have m := k.self_of_nhds
  have e := LocallyEmbedded.axis (.inl (frameRegularity_interiorPoint n m)) i k
  apply kill_tangent n m
  rw [tangent_imm i e]
  exact ⟨v, rfl⟩

lemma cases (u : Orientation.Field A) (o : Orientation.Field M) (n : RegularFrameAt M w (f t))
    (i : ImmersionAt A M f t) (k : ∀ᶠ x in 𝓝 t, f x ∈ TangleCategory.support w) :
    CompatibleOrientation u o w f t ∨ CompatibleOrientation u.neg o w f t :=
  PositiveNormalForm.cases _ _ _ M.atlas.dim (kill_axis n i k) i.inj
    (n.surjective k.self_of_nhds)

lemma sameNormalOrientation (h : CompatibleOrientation u o w f t) {w'}
    (k : CompatibleOrientation u o w' f t) :
    SameNormalOrientation (w (f t)) (w' (f t)) :=
  h.ribbonFamily.sameNormalOrientation M.atlas.dim k

lemma look (h : CompatibleOrientation u o w f t)
    {w' : Frame M} (n : RegularFrameAt M w' (f t)) (s : SmoothAt A M f t)
    (k : ∀ᶠ x in 𝓝 t, f x ∈ TangleCategory.support w') (e : SameNormalOrientation (w (f t)) (w' (f t))) :
    CompatibleOrientation u o w' f t :=
  h.ribbonFamily.look e (kill_axis n (h.imm s) k)

lemma leftInverse_linear {a : M.X → A.X} (sa : SmoothAt M A a (f t))
    (sf : SmoothAt A M f t) (ret : a ∘ f =ᶠ[𝓝 t] id) :
    LeftInverse (derivAt M A a (f t)) (derivAt A M f t) := by
  have e := d_congr (A := A) (B := A) ret
  rw [d_id, sa.d_comp sf] at e
  exact DFunLike.congr_fun e

lemma leftInverse_iff {a : M.X → A.X} (sa : SmoothAt M A a (f t))
    (sf : SmoothAt A M f t) (ret : a ∘ f =ᶠ[𝓝 t] id)
    {g} (sg : SmoothAt M (TangleCategory.Euclidean 2) g (f t)) (cut :
        derivAt M (TangleCategory.Euclidean 2) g (f t) = w (f t))
    (kill : ∀ v, w (f t) (derivAt A M f t v) = 0) :
    CompatibleOrientation u o w f t ↔
    Manifold.Orientation.PreservesOrientationAt o (tubular u) (fun y => (a y, g y)) (f t) := by
  have e : a (f t) = t := ret.eq_of_nhds
  rw [(sa.pair sg).positive_iff, sa.d_pair sg, e, cut,
    PositiveNormalForm.tubular_val, ← PositiveNormalForm.tubular_val (z := 0)]
  have i := leftInverse_linear sa sf ret
  exact ⟨fun h => h.ribbonFamily.orientation_prod M.atlas.dim i,
    fun h => ⟨kill, _, i, h⟩⟩

lemma near (h : CompatibleOrientation u o w f t) (n : RegularFrameAt M w (f t))
    (s : SmoothAt A M f t)
    (k : ∀ᶠ x in 𝓝 t, f x ∈ TangleCategory.support w) :
    ∀ᶠ x in 𝓝 t, CompatibleOrientation u o w f x := by
  have i := h.imm s
  obtain ⟨a, sa, ret⟩ := i.ret
  have nn := n.near
  obtain ⟨g, sg, cut⟩ := n
  have p := (leftInverse_iff sa s ret sg (cut.self_of_nhds.2 h.mem).2 h.ribbonFamily.kill).mp h
  filter_upwards [i.near, eventually_eventually_nhds.mpr k,
    eventually_eventually_nhds.mpr ret,
    s.continuous.eventually nn, s.continuous.eventually sa.near,
    s.continuous.eventually sg.near, s.continuous.eventually cut, s.continuous.eventually p.eventually]
    with x i j r n a g c q
  exact (leftInverse_iff a i.smoothAt r g (c.2 j.self_of_nhds).2
    (kill_axis n i j)).mpr q

lemma extend (h : CompatibleOrientation u o w f t) {s} (c : IsPreconnected s) (m : t ∈ s)
    (n : ∀ x ∈ s, RegularFrameAt M w (f x)) (i : ∀ x ∈ s, ImmersionAt A M f x)
    (k : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y ∈ TangleCategory.support w) :
    ∀ x ∈ s, CompatibleOrientation u o w f x := by
  intro y my
  refine (c.induction₂ (fun x y => CompatibleOrientation u o w f x ↔
        CompatibleOrientation u o w f y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) m my).mp h
  intro x mx
  apply Eventually.filter_mono nhdsWithin_le_nhds
  rcases cases u o (n x mx) (i x mx) (k x mx) with p|p
  · filter_upwards [p.near (n x mx) (i x mx).smoothAt (k x mx)] with y q
    exact iff_of_true p q
  filter_upwards [p.near (n x mx) (i x mx).smoothAt (k x mx)] with y q
  exact iff_of_false (fun j => j.excl p) (fun j => j.excl q)

lemma axis (h : CompatibleOrientation u o w f t)
    (n : RegularFrameAt M w (f t)) (s : SmoothAt A M f t)
    (k : ∀ᶠ x in 𝓝 t, f x ∈ TangleCategory.support w) :
    map f (𝓝 t) = 𝓝[TangleCategory.support w] (f t) :=
  LocallyEmbedded.axis (.inl (frameRegularity_interiorPoint n h.mem)) (h.imm s) k

lemma param {a : B.X → A.X} {r} (h : CompatibleOrientation u o w f (a r))
    (s : SmoothAt A M f (a r)) (i : LocalDiffeoAt B A a r)
    (k : CompatibleOrientation v o w (f ∘ a) r) :
    Manifold.Orientation.PreservesOrientationAt v u a r := by
  rcases OrientedIso.cases B.atlas.dim (v.field r) (u.field (a r)) i.bij with j|j
  · exact i.smoothAt.positive_iff.mpr j
  exact (k.excl (h.pre s (i.smoothAt.positive_iff.mpr j))).elim

lemma change {g : B.X → M.X} {y}
    (h : CompatibleOrientation u o w f t) (k : CompatibleOrientation v o w g y)
    (sf : SmoothAt A M f t) (sg : SmoothAt B M g y)
    (e : f t = g y) (le : map f (𝓝 t) ≤ map g (𝓝 y)) :
    ∃ a, a t = y ∧ Manifold.Orientation.PreservesOrientationAt u v a t ∧ f =ᶠ[𝓝 t] g ∘ a := by
  obtain ⟨a, rfl, i, j⟩ := (h.imm sf).change (k.imm sg) e (isOpen_univ.uniqueMDiffOn _ trivial)
    (by rwa [nhdsWithin_univ])
  rw [nhdsWithin_univ] at j
  exact ⟨a, rfl, k.param sg (i.localDiffeoAt rfl) (h.congr j), j⟩

lemma standard (u : Orientation.Field A) (t : A.X) (z : Skein.Euclidean 2)
    (w : Frame (A.prod (TangleCategory.Euclidean 2))) (e : w (t, z) = .snd ℝ _ _) :
    CompatibleOrientation u (tubular u) w (fun x => (x, z)) t := by
  have d : derivAt A (A.prod (TangleCategory.Euclidean 2)) (fun x => (x, z)) t =
      ContinuousLinearMap.inl ℝ (ModelSpace A) (Skein.Euclidean 2) := by
    refine (smoothAt_id.d_pair (smoothAt_const _)).trans ?_
    rw [d_id, d_const]
    rfl
  erw [CompatibleOrientation, d, e]; exact PositiveNormalForm.std ..

end CompatibleOrientation

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory Skein

variable {k : ℕ} {P : OpenManifold k} {M : OpenManifold 3}
    {s : Set P.X} {U : P.X → Set M.X}
    {z : P.X × M.X}

def normalDeriv (M : OpenManifold 3) {P : Type}
    (f : P × M.X → Skein.Euclidean 2) (z : P × M.X) :=
  derivAt M (TangleCategory.Euclidean 2) (fun y => f (z.1, y)) z.2

variable {g : P.X × M.X → Skein.Euclidean 2}

private lemma localFamilyParametrization_leftInverse (p : P.X) (t : ℝ) (m : p ∈ s)
    (f : P.X × ℝ → M.X) (i : ImmersionAt (P.prod R) (P.prod M) («over» f) (p, t))
    (sg : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g («over» f (p, t)))
    (zero : g ∘ «over» f =ᶠ[fiberNhds s (p, t)] 0)
    (sur : Surjective (normalDeriv M g («over» f (p, t)))) :
    ∃ a, SmoothAt (P.prod M) R a («over» f (p, t)) ∧
      a ∘ «over» f =ᶠ[𝓝 (p, t)] Prod.snd ∧
      LocalDiffeoAt (P.prod M) (P.prod (R.prod (TangleCategory.Euclidean 2)))
        («over» (fun y => (a y, g y))) («over» f (p, t)) := by
  obtain ⟨c, b, e⟩ := i.ret
  let a := Prod.snd ∘ c
  have r : a ∘ «over» f =ᶠ[𝓝 (p, t)] Prod.snd := e.fun_comp Prod.snd
  refine ⟨a, b.snd, r, ?_⟩
  have ct : ContinuousAt (Prod.mk p) t :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have sa : SmoothAt (P.prod M) R a (p, f (p, t)) := b.snd
  change SmoothAt (P.prod M) _ _ (p, f (p, t)) at sg
  have sf := (imm_slice i).smoothAt
  have ret : (fun x => a (p, x)) ∘ (fun x => f (p, x)) =ᶠ[𝓝 t] id :=
    ct.eventually r
  have vanish : (fun x => g (p, x)) ∘ (fun x => f (p, x))
      =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [ct.eventually (eventually_nhdsWithin_iff.mp zero)]
      with x h using h m
  apply (sa.pair sg).localDiffeoAt_over
  apply (sa.slice.pair sg.slice).localDiffeoAt
  rw [sa.slice.d_pair sg.slice]
  refine PositiveNormalForm.leftInverse_bij M.atlas.dim ?_ sur
    (CompatibleOrientation.leftInverse_linear sa.slice sf ret)
  intro v
  have j := d_congr (A := R) (B := TangleCategory.Euclidean 2) vanish
  erw [sg.slice.d_comp sf, d_const] at j
  exact DFunLike.congr_fun j v

lemma LocalFamilyParametrization.seed (h : LocalFamilyParametrization P M s U z) (m : z.1 ∈ s)
    (sg : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g z)
    (zero : g =ᶠ[𝓝[total s U] z] 0)
    (sur : Surjective (normalDeriv M g z)) :
    ∀ᶠ y in fiberNhds s z, g y = 0 ↔ y.2 ∈ U y.1 := by
  rcases z with ⟨p, x⟩
  simp only [LocalFamilyParametrization] at h
  obtain ⟨f, t, rfl, i, e⟩ := h
  have lim : Tendsto («over» f) (fiberNhds s (p, t)) (𝓝[total s U] (p, f (p, t))) := e.le
  obtain ⟨a, b, r, j⟩ :=
    localFamilyParametrization_leftInverse p t m f i sg (lim.eventually zero) sur
  obtain ⟨v, mv, inj⟩ := j.inj
  have ct : Tendsto («over» a) (fiberNhds s (p, f (p, t))) (fiberNhds s (p, t)) := by
    have d := b.graph.continuous.tendsto
    have w : «over» a («over» f (p, t)) = (p, t) := Prod.ext rfl r.eq_of_nhds
    rw [w] at d
    exact tendsto_nhdsWithin_iff.mpr ⟨d.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have l := lim.comp ct

  filter_upwards [self_mem_nhdsWithin,
    (eventually_nhdsWithin_iff.mp zero).filter_mono nhdsWithin_le_nhds,
    ct.eventually (r.filter_mono nhdsWithin_le_nhds),
    l self_mem_nhdsWithin, l.eventually zero, nhdsWithin_le_nhds mv,
    l (nhdsWithin_le_nhds mv)] with y my z r n g0 vy v'
  refine ⟨fun e => ?_, fun n => z ⟨my, n⟩⟩
  have eq := inj v' vy
    (Prod.ext rfl (Prod.ext r (g0.trans e.symm)))
  exact (show y ∈ total s U from eq ▸ n).2

lemma LocalFamilyParametrization.flatten (h : LocalFamilyParametrization P M s U z) (m : z.1 ∈ s)
    {L : ModelSpace M →L[ℝ] Skein.Euclidean 2}
    (kill : ∀ v ∈ tangent M (U z.1) z.2, L v = 0) :
    ∃ g, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g z ∧
      g =ᶠ[𝓝[total s U] z] 0 ∧ normalDeriv M g z = L := by
  rcases z with ⟨p, x⟩
  simp only [LocalFamilyParametrization] at h
  obtain ⟨f, t, rfl, i, e⟩ := h
  obtain ⟨c, b, l⟩ := i.ret
  let a := Prod.snd ∘ c
  have r : «over» a ∘ «over» f =ᶠ[𝓝 (p, t)] id :=
    l.mono fun _ h => let k := congrArg Prod.snd h; Prod.ext rfl k
  have w : «over» a (p, f (p, t)) = (p, t) := r.eq_of_nhds
  have sf : SmoothAt (P.prod R) M f (p, t) := i.smoothAt.snd
  obtain ⟨g, s, _, dg⟩ :=
    realize_d (A := M) (f (p, t)) (TangleCategory.Euclidean 2).atlas.dim (0 : Skein.Euclidean 2) L
  have v := s.comp sf
  have ag : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) ((g ∘ f) ∘ «over» a) (p, f (p, t)) :=
    b.snd.graph.comp_smoothMap (w.symm ▸ v)
  refine ⟨_, (smoothAt_snd.comp_smoothMap s).sub ag, ?_, ?_⟩
  · rw [← e, EventuallyEq, eventually_map]

    filter_upwards [r.filter_mono nhdsWithin_le_nhds]
      with y h using sub_eq_zero.mpr (congrArg (g ∘ f) h.symm)
  refine (s.d_sub ag.slice).trans ?_
  have T := tangent_imm (imm_slice i) (fiber_slice m sf.continuous e)
  have n :
      derivAt R (TangleCategory.Euclidean 2) (fun y => g (f (p, y))) (a (p, f (p, t))) = 0 := by
    rw [show a _ = t by exact congrArg Prod.snd w]
    refine (s.d_comp sf.slice).trans ?_
    erw [dg]
    exact ContinuousLinearMap.ext fun z => kill _ (T.symm ▸ ⟨z, rfl⟩)
  have vf : SmoothAt R (TangleCategory.Euclidean 2) (fun y => g (f (p, y))) (a (p, f (p, t))) := by
    rw [show a _ = t by exact congrArg Prod.snd w]; exact v.slice
  have sa : SmoothAt (P.prod M) R a (p, f (p, t)) := b.snd
  erw [vf.d_comp sa.slice, n, dg, ContinuousLinearMap.zero_comp, sub_zero]

lemma normalDeriv_kill (m : z.1 ∈ s)
    (sg : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g z)
    (zero : g =ᶠ[𝓝[total s U] z] 0)
    (v) (h : v ∈ tangent M (U z.1) z.2) :
    normalDeriv M g z v = 0 := by
  rcases z with ⟨p, x⟩
  refine (h sg.slice (smoothAt_const 0) ?_).trans ?_
  · have f : Tendsto (Prod.mk p) (𝓝[U p] x) (𝓝[total s U] (p, x)) :=
      (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (fun _ n => ⟨m, n⟩)
    exact f.eventually zero
  rw [d_const]; rfl

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.Cutting Manifold.Surface Skein TangleCategory

variable {M : OpenManifold 3} {o : Orientation.Field M} {w : Frame M}
    {f : Circle → M.X}

/-- A loop headed for the frame. -/
structure OrientedLoop (o : Orientation.Field M) (w : Frame M) (f : Circle → M.X) : Prop where
  smoothAt (t) : SmoothAt smoothCircle M f t
  inj : Injective f
  head (t) : CompatibleOrientation Manifold.Orientation.circleOrientation o w f t

namespace OrientedLoop

lemma imm (h : OrientedLoop o w f) (t) : ImmersionAt smoothCircle M f t :=
  (h.head t).imm (h.smoothAt t)

lemma mem (h : OrientedLoop o w f) (t) : f t ∈ TangleCategory.support w :=
  (h.head t).mem

lemma embeddedArc (h : OrientedLoop o w f) : EmbeddedArc M .loop f :=
  ⟨fun _ _ => h.imm _, h.inj.injOn⟩

lemma ct (h : OrientedLoop o w f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => (h.smoothAt _).continuous

lemma frame (h : OrientedLoop o w f) {w' : Frame M}
    (e : EqOn w w' (range f)) : OrientedLoop o w' f :=
  ⟨h.smoothAt, h.inj, fun _ => (h.head _).frame (e (mem_range_self _))⟩

lemma trace (h : OrientedLoop o w f) (tw : CompactFraming M w) (t) :
    map f (𝓝 t) = 𝓝[TangleCategory.support w] (f t) :=
  (h.head _).axis (tw.frameRegularity _) (h.smoothAt _) (Eventually.of_forall h.mem)

lemma like (h : OrientedLoop o w f) {w' : Frame M} (t : CompactFraming M w')
    (e : SameOrientation w w') :
    OrientedLoop o w' f :=
  ⟨h.smoothAt, h.inj, fun _ => (h.head _).look (t.frameRegularity _) (h.smoothAt _)
    (e.supp ▸ Eventually.of_forall h.mem) (e.same _)⟩

lemma place {X Y : Manifold.Collars.OrientedManifold 3} (p : Manifold.Collars.OrientedEmbedding X Y)
    {w : Frame X.toOpenManifold} {f} (h : OrientedLoop X.orientation w f) :
    OrientedLoop Y.orientation (pushFrame p w) (p.f ∘ f) := by
  refine ⟨fun t => (placeHere p _).smoothAt.comp (h.smoothAt t), p.inj.comp h.inj, fun t => ?_⟩
  rw [CompatibleOrientation.post_iff _ _ (h.smoothAt t) (p.preservesOrientation.pointwise _),
    (PushesFrame.canonical ..).back']
  exact h.head _

lemma inv_orientedLoop (h : ∀ t, CompatibleOrientation Manifold.Orientation.circleOrientation.neg o
      w f t)
    (sf : ∀ t, SmoothAt smoothCircle M f t) (i : Injective f) :
    OrientedLoop o w (fun t => f t⁻¹) := by
  have r (t : Circle) :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation.neg (fun x : Circle => x⁻¹) t :=
    (CurveShape.negative .loop).pointwise t
  exact ⟨fun t => (LocalDiffeoAt.smoothAt (r t).regular).comp_smoothMap (sf _),
    i.comp inv_injective, fun t => (h _).pre (sf _) (r t)⟩

lemma rev (h : OrientedLoop o w f) :
    OrientedLoop o (reverse w) (fun t => f t⁻¹) :=
  inv_orientedLoop (fun _ => (h.head _).rev) h.smoothAt h.inj

end OrientedLoop

lemma EmbeddedArc.range_loop (g : Circle → M.X) :
    g '' CurveShape.loop.span = range g :=
  image_univ

lemma EmbeddedArc.component_loop [T2Space M.X] {s : Set M.X} (c : CompactCurve M s)
    (h : EmbeddedArc M .loop f) (sub : ∀ t, f t ∈ s) {x} (m : x ∈ range f) :
    range f = connectedComponentIn s x := by
  rw [← EmbeddedArc.range_loop] at m ⊢
  have i : f '' CurveShape.loop.span ⊆ s := image_subset_iff.mpr fun _ _ => sub _
  exact h.eq_of_sub (c.component (i m)) isPreconnected_connectedComponentIn
    (h.connected.2.subset_connectedComponentIn m i) (fun _ k => k.elim)

lemma OrientedLoop.component [T2Space M.X] (h : OrientedLoop o w f) (tw : CompactFraming M w)
    {x} (m : x ∈ range f) :
    range f = connectedComponentIn (TangleCategory.support w) x :=
  h.embeddedArc.component_loop tw.closedCurve.curveSet h.mem m

lemma orientedLoop_cases (o : Orientation.Field M) (tw : CompactFraming M w)
    (h : EmbeddedArc M .loop f)
    (m : ∀ t, f t ∈ TangleCategory.support w) :
    OrientedLoop o w f ∨ OrientedLoop o w (fun t => f t⁻¹) := by
  have i (t) : ImmersionAt smoothCircle M f t := h.reg t trivial
  have sf (t) := (i t).smoothAt
  have inj : Injective f := fun _ _ e => h.inj trivial trivial e
  have k t : ∀ᶠ y in 𝓝 t, f y ∈ TangleCategory.support w := Eventually.of_forall m
  have e {u : Orientation.Field smoothCircle} (p : CompatibleOrientation u o w f (1 : Circle)) t :
      CompatibleOrientation u o w f t :=
    p.extend (s := univ) (show IsPreconnected (univ : Set Circle) from isPreconnected_univ) trivial
      (fun _ _ => tw.frameRegularity _) (fun _ _ => i _) (fun _ _ => k _) _ trivial
  rcases CompatibleOrientation.cases Manifold.Orientation.circleOrientation o (tw.frameRegularity _) (i 1) (k _) with p|p
  · exact .inl ⟨sf, inj, e p⟩
  exact .inr (OrientedLoop.inv_orientedLoop (e p) sf inj)

lemma CompactFraming.orientedLoop [T2Space M.X] (o : Orientation.Field M) (tw : CompactFraming M w)
    {x} (m : x ∈ TangleCategory.support w) :
    ∃ f, OrientedLoop o w f ∧ x ∈ range f := by
  obtain ⟨_, _, g, s, e⟩ := loops tw.compact tw.closedCurve.interiorPoint
  rw [← e] at m
  obtain ⟨i, t, _, rfl⟩ := mem_iUnion.mp m
  rcases orientedLoop_cases o tw (s.embeddedArc i)
      (fun y => e ▸ mem_iUnion.mpr ⟨i,y,trivial,rfl⟩) with p|p
  · exact ⟨_, p, mem_range_self _⟩
  exact ⟨_, p, (show g i t ∈ range (fun y : Circle => g i y⁻¹) from
    ⟨(t : Circle)⁻¹, congrArg _ (inv_inv _)⟩)⟩

end

end OAI.Geometry.Skein.FramedCurve
