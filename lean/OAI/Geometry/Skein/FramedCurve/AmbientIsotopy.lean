import OAI.Geometry.Skein.FramedCurve.CompanionFrame
import OAI.Geometry.Skein.FramedFamily.FrameIsotopy

/-!
Ambient isotopies transport ribbons and pairs of disjoint colored links.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory

variable {m : ℕ} {M : OpenManifold m}

private def TopologicalIsotopy (M : OpenManifold m) (a b : ℝ → Frame M) :=
  ∃ g : ℝ → Diffeo M M, (∀ x, g 0 x = x) ∧
    ∀ t ∈ seg, SmoothDiffeoFamily R M M seg g t ∧ pullFrame M (g t) (b t) = a t

variable {a b c : ℝ → Frame M}

private lemma TopologicalIsotopy.trans (h : TopologicalIsotopy M a b)
    (k : TopologicalIsotopy M b c) :
    TopologicalIsotopy M a c := by
  obtain ⟨g, e, h⟩ := h
  obtain ⟨f, d, k⟩ := k
  refine ⟨fun t => (g t).trans (f t), fun x =>
    (congrArg (f 0) (e x)).trans (d x), fun t m =>
      ⟨(h t m).1.trans (k t m).1 m, ?_⟩⟩
  rw [← (h t m).2, ← (k t m).2]
  exact (funext fun x => (localDiffeoAt_diffeo _ x).smoothAt.pullFrame_comp
    (localDiffeoAt_diffeo _ _).smoothAt _).symm

private lemma TopologicalIsotopy.symm (h : TopologicalIsotopy M a b) :
    TopologicalIsotopy M b a := by
  obtain ⟨g, e, h⟩ := h
  exact ⟨fun t => (g t).symm, fun x => fixed_inv _ (e x),
    fun t m => ⟨(h t m).1.symm m, pullFrame_inv (h t m).2⟩⟩

lemma topologicalIsotopy [T2Space M.X] [SecondCountableTopology M.X]
    (h : CompactFamily R M seg a) :
    ∃ g : ℝ → Diffeo M M, (∀ x, g 0 x = x) ∧
      ∀ t ∈ seg, SmoothDiffeoFamily R M M seg g t ∧ pullFrame M (g t) (a t) = a 0 := by
  let p : Unit → Topology.AffinePlot.Piece seg :=
    fun _ => ⟨_, Topology.AffinePlot.intervalCell, subset_rfl⟩
  obtain ⟨_, _, g, q⟩ := pairIsotopy (w := a) (p := p) (fun _ => h)
  let Rl (u v : ℝ) :=
    TopologicalIsotopy M (fun t => a (u*t)) (fun t => a (v*t))
  suffices Rl 0 1 by simpa only [Rl,TopologicalIsotopy,zero_mul,one_mul] using this
  refine isPreconnected_Icc.induction₂ Rl ?_
    (fun _ _ _ _ _ _ => TopologicalIsotopy.trans) (fun _ _ _ _ => TopologicalIsotopy.symm)
    seg_zero seg_one
  intro u mu
  let P := ((vec ℝ).prod (vec ℝ)).prod R
  let s : Set P.X := Prod.fst ⁻¹' (seg ×ˢ seg)
  let f (v t : ℝ) : (ℝ × ℝ) × ℝ := ((u*t, v*t), 1)
  have ct : Continuous (uncurry f) :=
    ((continuous_const.mul continuous_snd).prodMk
      (continuous_fst.mul continuous_snd)).prodMk continuous_const
  have e : ∀ᶠ v in 𝓝 u, ∀ t ∈ seg, f v t ∈ s →
      SmoothDiffeoFamily P M M s g (f v t) ∧ pullFrame M (g (f v t)) (a (v*t)) = a (u*t) := by
    refine compact_seg.eventually_forall_of_forall_eventually fun t _ => ?_

    filter_upwards [(ct.continuousAt (x := (u, t))).eventually (q.near _ rfl)]
      with z hz m
    exact ⟨(hz () () m).1, (hz () () m).2 rfl⟩
  refine eventually_nhdsWithin_iff.mpr (e.mono fun v e mv =>
    ⟨g ∘ f v, q.base (f v 0) (.inl ((mul_zero u).trans (mul_zero v).symm)),
      fun t m => ?_⟩)
  have mlt {a b : ℝ} (x : a ∈ seg) (y : b ∈ seg) :
      a*b ∈ seg :=
    ⟨mul_nonneg x.1 y.1, (mul_le_of_le_one_left y.1 x.2).trans y.2⟩
  have i : MapsTo (f v) seg s :=
    fun _ k => ⟨mlt mu k, mlt mv k⟩
  have r (b : ℝ) : SmoothAt R (vec ℝ) (fun t : ℝ => b*t) t :=
    (smoothAt_const (B := R) b).mul smoothAt_id
  have sf : SmoothAt R P (f v) t :=
    ((r _).pair (r _)).pair (smoothAt_const _)
  obtain ⟨k, b⟩ := e t m (i m)
  exact ⟨k.reparam sf.smoothGermWithin m (eventually_of_mem self_mem_nhdsWithin i), b⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory
variable {X : Manifold.Collars.OrientedManifold 3}

/-- Smooth ambient isotopy (not assumed compact). -/
structure AmbientIsotopy (X : Manifold.Collars.OrientedManifold 3)
    (p : ℝ → Manifold.Collars.OrientedEmbedding X X) :
    Prop where
  start : p 0 = Manifold.Collars.OrientedEmbedding.refl X
  smoothAt (z) : SmoothAt (R.prod X.toOpenManifold) X.toOpenManifold (fun y => (p y.1).f y.2) z
  onto (t) : Surjective (p t).f

lemma AmbientIsotopy.ct {p} (h : AmbientIsotopy X p) :
    Continuous (fun y : ℝ × X.X => (p y.1).f y.2) :=
  continuous_iff_continuousAt.mpr fun _ => (h.smoothAt _).continuous

lemma timer :
    ∃ r : ℝ → ℝ, (∀ t, SmoothAt R R r t) ∧
      (∀ t, r t ∈ seg) ∧ r 0 = 0 ∧ r 1 = 1 := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have : SecondCountableTopology R.X :=
    inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨r, s, m, a, b⟩ := bump R isClosed_singleton isClosed_singleton
    (show Disjoint ({0} : Set ℝ) {1} by simp)
  exact ⟨r, s, m, subset_of_mem_nhdsSet a rfl,
    subset_of_mem_nhdsSet b rfl⟩

lemma family_ambientIsotopy (X : Manifold.Collars.OrientedManifold 3) {a}
    (h : CompactFamily R X.toOpenManifold seg a)
    {r : ℝ → ℝ} (s : ∀ t, SmoothAt R R r t) (i : ∀ t, r t ∈ seg) (e : r 0 = 0) :
    ∃ p, AmbientIsotopy X p ∧ ∀ t, PushesFrame (p t) (a 0) (a (r t)) := by
  obtain ⟨g, hg, j⟩ := topologicalIsotopy h
  let F (t : ℝ) := fun x => g (r t) x
  have f : F 0 = id := funext fun x => by unfold F; rw [e,hg]; rfl
  have sf (z) : SmoothAt (R.prod X.toOpenManifold) X.toOpenManifold (uncurry F) z := by
    exact SmoothGermWithin.smoothAt (SmoothDiffeoFamily.act (P := R) (C := R.prod X.toOpenManifold)
      (f := fun y => r y.1) (v := Prod.snd) (g := g) (t := univ) (x := z) (s := seg)
      (j _ (i _)).1 (smoothAt_fst.comp_smoothMap (s _)).smoothGermWithin smoothAt_snd.smoothGermWithin trivial
      (Eventually.of_forall fun _ => i _)) univ_mem
  have pos (t : ℝ) :
      Manifold.Orientation.PreservesOrientation X.orientation X.orientation (F t) := by
    refine Manifold.Orientation.PreservesOrientation.along (P := R) (s := univ) (p := (0 : ℝ)) F
      (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
      (fun _ _ _ => (sf _).atPoint) (fun _ _ => localDiffeoAt_diffeo _)
      trivial trivial ?_
    rw [f]; exact Manifold.Orientation.PreservesOrientation.identity _
  refine ⟨fun t => ⟨_, pos t, (g _).injective⟩,
    ⟨Manifold.Collars.OrientedEmbedding.ext_fun f, sf, fun _ => (g _).surjective⟩, fun t =>
    ⟨(j _ (i t)).2, ?_⟩⟩
  exact fun x h => (h ((g _).surjective x)).elim

lemma family_ambientIsotopy_end (X : Manifold.Collars.OrientedManifold 3) {a}
    (h : CompactFamily R X.toOpenManifold seg a) :
    ∃ p, AmbientIsotopy X p ∧ PushesFrame (p 1) (a 0) (a (1 : ℝ)) :=
  let ⟨_, s, i, e, f⟩ := timer
  let ⟨p, hp, k⟩ := family_ambientIsotopy X h s i e
  ⟨p, hp, by simpa only [f] using k 1⟩

namespace ColoredLink

variable {m n : ColoredLink X.toOpenManifold}

private lemma eq_of_total (h : m.blue + m.red = n.blue + n.red)
    (e : TangleCategory.support m.blue = TangleCategory.support n.blue) : m = n := by
  have b : m.blue = n.blue := by
    funext x
    by_cases mx : x ∈ TangleCategory.support m.blue
    · have k : m.blue x + m.red x = n.blue x + n.red x := congrFun h x
      rwa [zero_of_off (disjoint_left.mp m.disjointSupports mx),
        zero_of_off (disjoint_left.mp n.disjointSupports (e ▸ mx)), add_zero, add_zero] at k
    · rw [zero_of_off mx]
      rw [e] at mx
      rw [zero_of_off mx]
  rw [b] at h
  exact ext b (add_left_cancel h)

lemma SmoothFamily.ambientIsotopy (X : Manifold.Collars.OrientedManifold 3)
    {a : ℝ → ColoredLink X.toOpenManifold} (j : SmoothFamily a)
    {r : ℝ → ℝ} (s : ∀ t, SmoothAt R R r t) (i : ∀ t, r t ∈ seg) (e : r 0 = 0) :
    ∃ p, AmbientIsotopy X p ∧ ∀ t, (a 0).place (p t) = a (r t) := by
  obtain ⟨p, h, k⟩ := family_ambientIsotopy X
    (family_add j.1 j.2 (fun _ _ => (a _).disjointSupports)) s i e
  have mem (x) (t) : (p t).f x ∈ (a (r t)).s ↔ x ∈ (a 0).s := by
    unfold ColoredLink.s
    rw [← supp_join (a _).disjointSupports, ← supp_join (a 0).disjointSupports]
    exact (k t).iff_mem.symm
  have bl (x) (t) :
      (p t).f x ∈ TangleCategory.support (a (r t)).blue ↔ x ∈ TangleCategory.support (a 0).blue := by
    by_cases hx : x ∈ (a 0).s
    swap
    · exact iff_of_false (fun g => hx ((mem _ _).mp (.inl g))) (fun g => hx (.inl g))
    let U := {t | (p t).f x ∈ TangleCategory.support (a (r t)).blue}
    let V := {t | (p t).f x ∈ TangleCategory.support (a (r t)).red}
    have d : Uᶜ = V := Set.ext fun t =>
      ⟨fun n => ((mem x t).mpr hx).resolve_left n,
       fun v u => disjoint_left.mp (a _).disjointSupports u v⟩

    have ct : Continuous (fun t => (r t, (p t).f x)) :=
      (continuous_iff_continuousAt.mpr (fun t => (s t).continuous)).prodMk
        (h.ct.comp (continuous_id.prodMk continuous_const))
    have cl {w} (f : RegularFamily R X.toOpenManifold seg w) :
        IsClosed {t | (p t).f x ∈ TangleCategory.support (w (r t))} :=
      (show {t | (p t).f x ∈ TangleCategory.support (w (r t))} =
          (fun t => (r t, (p t).f x)) ⁻¹' total seg (TangleCategory.support ∘ w)
        from Set.ext fun t => (and_iff_right (i t)).symm) ▸
        (family_closed f (show IsClosed seg from isClosed_Icc)).preimage ct
    have u : IsClopen U := by
      refine ⟨cl j.1.1, isClosed_compl_iff.mp ?_⟩
      rw [d]; exact cl j.2.1
    have l : t ∈ U ↔ (0 : ℝ) ∈ U :=
      ⟨fun ht => (u.eq_univ ⟨t, ht⟩).symm ▸ trivial,
        fun h0 => (u.eq_univ ⟨0, h0⟩).symm ▸ trivial⟩
    change _ ↔ (p 0).f x ∈ TangleCategory.support (a (r 0)).blue at l
    rw [e, h.start] at l
    exact l

  refine ⟨p, h, fun t => eq_of_total ?_ (Set.ext fun x => ?_)⟩
  · exact (pushesFrame_add ..).symm.trans (k t).eq.symm
  obtain ⟨y, rfl⟩ := h.onto t x
  exact (PushesFrame.canonical (p t) (a 0).blue).iff_mem.symm.trans (bl y t).symm

lemma Isotopic.ambientIsotopy (j : Isotopic m n) :
    ∃ p, AmbientIsotopy X p ∧ m.place (p 1) = n := by
  obtain ⟨a, rfl, rfl, j⟩ := j
  obtain ⟨_, s, i, e, f⟩ := timer
  obtain ⟨p, h, t⟩ := SmoothFamily.ambientIsotopy X j s i e
  exact ⟨p, h, by rw [t, f]⟩

end ColoredLink

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory

lemma family_pushesFrame {k m : ℕ} {P : OpenManifold k} [T2Space P.X] {s : Set P.X}
    {X Y : Manifold.Collars.OrientedManifold m} {a} (h : CompactFamily P X.toOpenManifold s a)
    (p : P.X → Manifold.Collars.OrientedEmbedding X Y) (cs : IsCompact s)
    (r : ∀ t ∈ s, ∀ x, SmoothGermWithin (P.prod X.toOpenManifold) Y.toOpenManifold
      (fun y => (p y.1).f y.2) (Prod.fst ⁻¹' s) (t, x)) :
    CompactFamily P Y.toOpenManifold s (fun t => pushFrame (p t) (a t)) := by
  let b := fun t => pushFrame (p t) (a t)
  let g := fun y : P.X × X.X => (p y.1).f y.2
  have c := family_total h cs
  have eq : total s (support ∘ b) = «over» g '' total s (support ∘ a) := by
    apply Subset.antisymm
    · rintro ⟨t, y⟩ ⟨m, n⟩
      obtain ⟨x, j, e⟩ := ((PushesFrame.canonical (p t) (a t)).supp_eq).subset n
      exact ⟨(t, x), ⟨m, j⟩, Prod.ext rfl e⟩
    · rintro _ ⟨z, ⟨m, n⟩, rfl⟩
      exact ⟨m, (PushesFrame.canonical _ _).iff_mem.mp n⟩
  have cb : IsCompact (total s (support ∘ b)) := by
    rw [eq]; apply c.image_of_continuousOn
    rintro ⟨t, x⟩ ⟨m, _⟩
    exact continuousWithinAt_fst.prodMk
      (((r t m x).continuous m).mono (fun _ => And.left))
  refine family_mk (fun z m => ?_) cb
  by_cases n : z ∈ total s (support ∘ b)
  · obtain ⟨⟨t, x⟩, j, rfl⟩ := eq.subset n
    have f : FiberwiseDiffeoAt P X.toOpenManifold Y.toOpenManifold g s (t, x) :=
      ⟨j.1, r t j.1 x, placeHere (p t) x⟩
    refine f.regularFamily_of_pullback (w := b) ?_
    rw [show pullFamily X.toOpenManifold Y.toOpenManifold g b = a by
      funext t; exact (PushesFrame.canonical (p t) (a t)).back']
    exact h.1 _ j.1
  apply regularFamilyAt_zero.congr
  filter_upwards [self_mem_nhdsWithin,
    (cb.isClosed.isOpen_compl.eventually_mem n).filter_mono nhdsWithin_le_nhds]
    with y m h
  exact (zero_of_off (w := b y.1) (fun a => h ⟨m, a⟩)).symm

lemma pushesFrame_refl {k : ℕ} {X : Manifold.Collars.OrientedManifold k} (w) :
    pushFrame (Manifold.Collars.OrientedEmbedding.refl X) w = w :=
  (PushesFrame.eq (f := Manifold.Collars.OrientedEmbedding.refl X) ⟨pullFrame_id w,
    fun x n => (n ⟨x, rfl⟩).elim⟩).symm

variable {X : Manifold.Collars.OrientedManifold 3}

lemma ColoredLink.place_refl (m : ColoredLink X.toOpenManifold) :
    m.place (Manifold.Collars.OrientedEmbedding.refl X) = m :=
  ext (pushesFrame_refl _) (pushesFrame_refl _)

local instance : T2Space R.X := inferInstanceAs (T2Space ℝ)

lemma AmbientIsotopy.isotopic {p : ℝ → Manifold.Collars.OrientedEmbedding X X}
    (h : AmbientIsotopy X p)
    (m : ColoredLink X.toOpenManifold) : m.Isotopic (m.place (p 1)) :=
  ⟨fun t => m.place (p t), by dsimp only; rw [h.start,m.place_refl],rfl,
    family_pushesFrame (P := R) (family_const _ m.compactFramingBlue) p compact_seg
      (fun _ _ _ => (h.smoothAt _).smoothGermWithin),
    family_pushesFrame (P := R) (family_const _ m.compactFramingRed) p compact_seg
      (fun _ _ _ => (h.smoothAt _).smoothGermWithin)⟩

lemma AmbientIsotopy.trans {p q} (h : AmbientIsotopy X p) (k : AmbientIsotopy X q) :
    AmbientIsotopy X (fun t => (p t).comp (q t)) :=
  ⟨by rw [h.start,k.start]; rfl,
   fun z => ((h.smoothAt z).graph).comp_smoothMap (k.smoothAt _),
   fun _ => (k.onto _).comp (h.onto _)⟩

lemma ColoredLink.place_then {Y Z : Manifold.Collars.OrientedManifold 3}
    (m : ColoredLink X.toOpenManifold)
    (p : Manifold.Collars.OrientedEmbedding X Y) (q : Manifold.Collars.OrientedEmbedding Y Z) :
    m.place (p.comp q) = (m.place p).place q :=
  ext (pushesFrame_then ..) (pushesFrame_then ..)

lemma ColoredLink.Isotopic.trans {m n r : ColoredLink X.toOpenManifold}
    (h : m.Isotopic n) (k : n.Isotopic r) : m.Isotopic r := by
  obtain ⟨p, s, rfl⟩ := h.ambientIsotopy
  obtain ⟨q, t, rfl⟩ := k.ambientIsotopy
  rw [← place_then]; exact (s.trans t).isotopic m

variable {M : OpenManifold 3}

lemma ColoredLink.Isotopic.refl (m : ColoredLink M) : m.Isotopic m :=
  ⟨_, rfl, rfl, family_const _ m.compactFramingBlue, family_const _ m.compactFramingRed⟩

lemma family_cohomologyClass [T2Space M.X] [SecondCountableTopology M.X]
    {a : ℝ → Frame M} (h : CompactFamily R M seg a) :
    cohomologyClass M (a 0) = cohomologyClass M (a 1) :=
  letI := locallyCompact M
  cohomologyClass_path h continuous_subtype_val (fun t => t.prop) 0 1

lemma ColoredLink.Isotopic.charge [T2Space M.X] [SecondCountableTopology M.X]
    {m n : ColoredLink M} (h : m.Isotopic n) : m.charge = n.charge := by
  obtain ⟨p, rfl, rfl, b, r⟩ := h
  rw [ColoredLink.charge, ColoredLink.charge, family_cohomologyClass b, family_cohomologyClass r]

lemma Ribbon.FramedIsotopy.coloredLink {a b : Ribbon X.toOpenManifold}
    (j : Ribbon.FramedIsotopy a b)
    {m : ColoredLink X.toOpenManifold} (fit : a.CompatibleFrame m.blue) :
    ∃ n, b.CompatibleFrame n.blue ∧ m.Isotopic n := by
  obtain ⟨w, h, ha, hb⟩ := j
  obtain ⟨p, r, c⟩ := family_ambientIsotopy_end X h
  let f := p 1
  let n := m.place f
  have k : PushesFrame f m.blue n.blue := PushesFrame.canonical ..
  have e : TangleCategory.support n.blue = b.s := by
    rw [k.supp_eq, fit.supp, ← hb.supp, c.supp_eq, ha.supp]
  refine ⟨n, ⟨e, fun y my => ?_⟩, r.isotopic m⟩
  obtain ⟨x, mx, rfl⟩ : y ∈ f.f '' a.s := by
    rw [← e, k.supp_eq, fit.supp] at my; exact my
  have tw := family_compactFraming h seg_one
  let u := derivAt X.toOpenManifold X.toOpenManifold f.f x (a.v x)
  have l : b.v (f.f x) - u ∈ tangent X.toOpenManifold (TangleCategory.support (w (1 : ℝ))) (f.f x) := by
    have m1 := hb.supp.symm.subset my
    rw [(tw.closedCurve.interiorPoint _ m1).tangent_ker ((tw.frameRegularity _).surjective m1)
      (fun _ => kill_tangent (tw.frameRegularity _) m1)]
    show w (1 : ℝ) _ _ = 0
    rw [map_sub, hb.firstAxis _ my, sub_eq_zero]
    exact ((DFunLike.congr_fun (congrFun c.back' x) (a.v x)).trans (ha.firstAxis x mx)).symm

  rw [hb.supp, ← e] at l
  have g := kill_tangent (n.compactFramingBlue.frameRegularity _) (e.symm.subset my) l
  have s : n.blue (f.f x) u = m.blue x (a.v x) :=
    DFunLike.congr_fun (congrFun k.back' x) (a.v x)
  rw [map_sub, s, sub_eq_zero] at g
  rw [g]
  exact fit.good _ mx

lemma Ribbon.Isotopic.coloredLink {a b : Ribbon X.toOpenManifold} (j : Ribbon.Isotopic a b)
    {m : ColoredLink X.toOpenManifold} (fit : a.CompatibleFrame m.blue) :
    ∃ n, b.CompatibleFrame n.blue ∧ m.Isotopic n := by
  have i := j.framedIsotopy_chain X.orientation
  clear j
  induction i with
  | refl => exact ⟨m, fit, .refl m⟩
  | tail _ k ih =>
    obtain ⟨_, f, l⟩ := ih
    obtain ⟨_, g, s⟩ := k.coloredLink f
    exact ⟨_, g, l.trans s⟩

end

end OAI.Geometry.Skein.FramedCurve
