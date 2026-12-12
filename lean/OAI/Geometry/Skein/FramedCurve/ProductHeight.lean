import OAI.Geometry.Skein.FramedCurve.Pushforward

/-!
Vertical ribbons project to curves in the base and can be moved between height levels. The
transverse framing determines a normal orientation.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {k m n : ℕ} {P : OpenManifold k} {M : OpenManifold m} {N : OpenManifold n}

def vertical (M : OpenManifold m) : ModelSpace (M.prod R) := ((0 : ModelSpace M), (1 : ℝ))

lemma along_vertical {s : Set P.X} {x : P.X} {f}
    (h : SmoothGermWithin P (M.prod R) f s x) :
    VelocityAlong P (M.prod R) f (fun _ => vertical M) s x :=
  (VelocityAlong.zero h.fst).pair (velocityAlong_vec h.snd (smoothAt_const (B := R)
        (1 : ℝ)).smoothGermWithin)

/-- The vertical vector is transverse throughout. -/
abbrev VerticalProjection (M : OpenManifold m) (s : Set (M.X × ℝ)) :=
  TransverseField (M.prod R) s (fun _ => vertical M)

lemma ribbonFamily_vertical {s : Set P.X} {U : P.X → Set (M.X × ℝ)}
    (c : IsCompact (total s U)) (d : ∀ z ∈ total s U, LocalFamilyParametrization P (M.prod R) s U z)
    (out : ∀ z ∈ total s U, vertical M ∉ tangent (M.prod R) (U z.1) z.2) :
    RibbonFamily P (M.prod R) s U (fun _ => vertical M) :=
  ⟨c, d, fun _ _ => along_vertical smoothAt_snd.smoothGermWithin, out⟩

variable {f : N.X → M.X × ℝ} {x : N.X}

lemma vertical_out (h : SmoothAt N (M.prod R) f x) (i : ImmersionAt N M (Prod.fst ∘ f) x) :
    vertical M ∉ (derivAt N (M.prod R) f x).range := by
  rintro ⟨v, e⟩
  change derivAt N (M.prod R) f x v = _ at e
  have a : derivAt N M (Prod.fst ∘ f) x v = 0 := by
    erw [smoothAt_fst.d_comp h, d_fst, ContinuousLinearMap.comp_apply, e]; rfl
  obtain rfl := i.inj (a.trans (map_zero _).symm)
  rw [map_zero] at e
  exact (zero_ne_one (α := ℝ)) (congrArg Prod.snd e)

lemma fst_injective {L : Submodule ℝ (ModelSpace (M.prod R))} (out : vertical M ∉ L)
    {v : ModelSpace M × ℝ} (hv : v ∈ L) (e : v.1 = 0) : v = 0 := by
  by_cases h : v.2 = 0
  · exact Prod.ext e h
  exact (out ((show v.2⁻¹ • v = vertical M by
    apply Prod.ext
    · change v.2⁻¹ • v.1 = 0
      rw [e, smul_zero]
    exact inv_mul_cancel₀ h) ▸ L.smul_mem v.2⁻¹ hv)).elim

lemma imm_fst (i : ImmersionAt N (M.prod R) f x)
    (out : vertical M ∉ (derivAt N (M.prod R) f x).range) :
    ImmersionAt N M (Prod.fst ∘ f) x := by
  refine ⟨i.smoothAt.fst, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro v e
  erw [smoothAt_fst.d_comp i.smoothAt, d_fst] at e
  exact i.inj ((fst_injective out ⟨v, rfl⟩ e).trans (map_zero _).symm)

lemma vertical_transverse {s} (h : SmoothAt N (M.prod R) f x)
    (i : ImmersionAt N M (Prod.fst ∘ f) x)
    (g : 𝓝[s] (f x) ≤ map f (𝓝 x)) :
    vertical M ∉ tangent (M.prod R) s (f x) :=
  fun t => vertical_out h i (tangent_within (i.of_comp h smoothAt_fst) g t)

local instance [T2Space M.X] : T2Space (M.prod R).X := inferInstanceAs (T2Space (M.X × ℝ))

lemma CompactCurve.project [T2Space M.X] {s}
    (h : CompactCurve N s)
    (sf : ∀ x ∈ s, SmoothAt N (M.prod R) f x)
    (i : ∀ x ∈ s, ImmersionAt N M (Prod.fst ∘ f) x)
    (j : InjOn f s) :
    VerticalProjection M (f '' s) :=
  h.transverseField_image (fun x hx => (i x hx).of_comp (sf x hx) smoothAt_fst) j
    (fun x hx => along_vertical (sf x hx).smoothGermWithin)
    (fun x hx v _ e => vertical_out (sf x hx) (i x hx) ⟨v, e⟩)

lemma CompactCurve.graph [T2Space M.X] {s} (h : CompactCurve M s)
    {f : M.X → ℝ} (sf : ∀ x ∈ s, SmoothAt M R f x) :
    VerticalProjection M ((fun x => (x, f x)) '' s) :=
  h.project (fun x hx => smoothAt_id.pair (sf x hx)) (fun _ _ => localDiffeoAt_id.immersionAt)
    (fun _ _ _ _ e => congrArg Prod.fst e)

lemma CompactCurve.level [T2Space M.X] {s} (h : CompactCurve M s) (z : ℝ) :
    VerticalProjection M (s ×ˢ {z}) := by
  rw [show s ×ˢ {z} = (fun x => (x, z)) '' s by ext; simp; aesop]
  exact h.graph (fun _ _ => smoothAt_const _)

/-- A compact unframed link. -/
structure ClosedCurve (M : OpenManifold m) (s : Set M.X) : Prop where
  compact : IsCompact s
  interiorPoint : ∀ x ∈ s, InteriorPoint M s x

lemma Ribbon.closedCurve (a : Ribbon M) : ClosedCurve M a.s := ⟨a.compact, a.interiorPoint⟩

lemma ClosedCurve.curveSet {s} (h : ClosedCurve M s) : CompactCurve M s :=
  ⟨h.compact, fun x hx => Or.inl (h.interiorPoint x hx)⟩

lemma ClosedCurve.image [T2Space N.X] {s} (h : ClosedCurve M s) {g}
    (i : ∀ x ∈ s, ImmersionAt M N g x) (j : InjOn g s) : ClosedCurve N (g '' s) := by
  have c : ContinuousOn g s := fun x hx => (i x hx).continuous.continuousWithinAt
  refine ⟨h.compact.image_of_continuousOn c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h.interiorPoint x hx).map (i x hx) (compact_map h.compact c j hx)

def VerticalProjection.ribbon {s} (h : VerticalProjection M s) (l : ClosedCurve (M.prod R) s) :
    Ribbon (M.prod R) :=
  Ribbon.ofTransverseField _ _ h l.interiorPoint

lemma VerticalProjection.ribbon_v {s} (h : VerticalProjection M s) (l : ClosedCurve (M.prod R) s)
    {x} (hx : x ∈ s) : (h.ribbon l).v x = vertical M :=
  Ribbon.ofTransverseField_v hx

lemma ClosedCurve.level [T2Space M.X] {s} (h : ClosedCurve M s) (z : ℝ) :
    ClosedCurve (M.prod R) (s ×ˢ {z}) := by
  rw [show s ×ˢ {z} = (fun x => (x, z)) '' s by ext; simp; aesop]
  exact h.image
    (fun _ _ => ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt
      (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst)
    (fun _ _ _ _ e => congrArg Prod.fst e)

/-- Blackboard image at constant height z. -/
def ClosedCurve.layer [T2Space M.X] {s} (h : ClosedCurve M s) (z : ℝ) : Ribbon (M.prod R) :=
  (h.curveSet.level z).ribbon (h.level z)

lemma ClosedCurve.layer_s [T2Space M.X] {s} (h : ClosedCurve M s) (z : ℝ) :
    (h.layer z).s = s ×ˢ {z} := rfl

lemma ClosedCurve.layer_v [T2Space M.X] {s} (h : ClosedCurve M s) (z : ℝ) {x}
    (hx : x ∈ s ×ˢ {z}) : (h.layer z).v x = vertical M :=
  VerticalProjection.ribbon_v _ _ hx

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {k m : ℕ} {P : OpenManifold k} {M : OpenManifold m}

abbrev raise {A B : Type*} (g : A × (B × ℝ) → ℝ) (z : A × (B × ℝ)) :=
  (z.2.1, g z)

variable {s : Set P.X} {U : P.X → Set (M.X × ℝ)}

private lemma localFamilyParametrization_height {g : P.X × (M.X × ℝ) → ℝ} {z : P.X × (M.X × ℝ)}
    (hz : z ∈ total s U)
    (d : LocalFamilyParametrization P (M.prod R) s U z)
    (out : vertical M ∉ tangent (M.prod R) (U z.1) z.2)
    (hg : SmoothGermWithin (P.prod (M.prod R)) R g (total s U) z)
    {W} (q : map («over» (raise g)) (𝓝[total s U] z) =
      𝓝[total s W] («over» (raise g) z)) :
    LocalFamilyParametrization P (M.prod R) s W («over» (raise g) z) ∧
    vertical M ∉ tangent (M.prod R) (W z.1) (z.2.1, g z) := by
  rcases z with ⟨p, x⟩
  obtain ⟨f, a, e, i, v⟩ := d
  change f (p, a) = x at e
  subst x
  obtain ⟨r, sr, rq⟩ := hg
  let y := «over» f (p, a)
  have a0 : r y = g y := rq.eq_of_nhdsWithin hz
  let b := fun z => ((f z).1, r («over» f z))
  have sb : SmoothAt (P.prod R) (M.prod R) b (p, a) :=
    i.smoothAt.snd.fst.pair (i.smoothAt.comp_smoothMap sr)
  have c := imm_slice i
  have a1 : map (fun t => f (p, t)) (𝓝 a) = 𝓝[U p] (f (p, a)) :=
    fiber_slice hz.1 i.smoothAt.snd.continuous v
  have k : ImmersionAt R M (fun t => (f (p, t)).1) a :=
    imm_fst c ((tangent_imm c a1) ▸ out)
  have j : ImmersionAt R (M.prod R) (fun t => b (p, t)) a :=
    ImmersionAt.of_comp (g := Prod.fst) k sb.slice smoothAt_fst
  have b0 : «over» b (p, a) = «over» (raise g) y :=
    Prod.ext rfl (Prod.ext rfl a0)
  have b1 : map («over» b) (fiberNhds s (p, a)) = 𝓝[total s W] («over» b (p, a)) := by
    have h : «over» (raise r) =ᶠ[𝓝[total s U] y] «over» (raise g) :=
      rq.mono fun _ e => Prod.ext rfl (Prod.ext rfl e)
    change map («over» (raise r) ∘ «over» f) _ = _
    rw [b0, ← map_map, v]
    exact (map_congr h).trans q
  refine ⟨?_, ?_⟩
  · exact b0 ▸ (show LocalFamilyParametrization P (M.prod R) s W («over» b (p, a)) from
      ⟨_, _, rfl, imm_over sb j, b1⟩)
  · change vertical M ∉ tangent _ (W p) («over» (raise g) y).2
    exact (congrArg Prod.snd b0) ▸ vertical_transverse (N := R) (x := a)
      (f := fun t => b (p, t)) sb.slice k
      (fiber_slice hz.1 sb.continuous b1).ge

lemma RibbonFamily.height [T2Space P.X] [T2Space M.X]
    (h : RibbonFamily P (M.prod R) s U (fun _ => vertical M))
    {g : P.X × (M.X × ℝ) → ℝ}
    (hg : ∀ z ∈ total s U, SmoothGermWithin (P.prod (M.prod R)) R g (total s U) z)
    (j : ∀ p ∈ s, InjOn (fun x => (x.1, g (p, x))) (U p)) :
    RibbonFamily P (M.prod R) s (fun p => (fun x => (x.1, g (p, x))) '' U p)
      (fun _ => vertical M) := by
  let W := fun p => (fun x : M.X × ℝ => (x.1, g (p, x))) '' U p
  have e : «over» (raise g) '' total s U = total s W := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
      exact ⟨hp, ⟨_, hx, rfl⟩⟩
    · rintro ⟨p, y⟩ ⟨hp, x, hx, q⟩
      exact ⟨(p, x), ⟨hp, hx⟩, Prod.ext rfl q⟩
  have c : ContinuousOn («over» (raise g)) (total s U) :=
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      fun z hz => (hg z hz).continuous hz)
  have J : InjOn («over» (raise g)) (total s U) := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩ ⟨q, y⟩ ⟨_, hy⟩ d
    obtain rfl : p = q := congrArg Prod.fst d
    exact Prod.ext rfl (j p hp hx hy (congrArg Prod.snd d))
  have l (z) (hz : z ∈ total s U) :=
    localFamilyParametrization_height hz (h.localFamilyParametrization z hz) (h.out z hz) (hg z hz)
      (W := W) (e ▸ compact_map h.compact c J hz)
  apply ribbonFamily_vertical (U := W)
  · exact e ▸ h.compact.image_of_continuousOn c
  · rw [← e]
    rintro _ ⟨z, hz, rfl⟩
    exact (l z hz).1
  · rw [← e]
    rintro _ ⟨z, hz, rfl⟩
    exact (l z hz).2

variable {a b : Ribbon (M.prod R)}

def Ribbon.Vertical (a : Ribbon (M.prod R)) := ∀ x ∈ a.s, a.v x = vertical M

lemma Ribbon.Vertical.verticalProjection (h : a.Vertical) : VerticalProjection M a.s :=
  a.transverseField.congr h

lemma Ribbon.Vertical.ribbonFamily_const (h : a.Vertical) (cs : IsCompact s) :
    RibbonFamily P (M.prod R) s (fun _ => a.s) (fun _ => vertical M) :=
  RibbonFamily.congr (Ribbon.smoothFamily_const cs a) (fun _ _ => rfl) (fun _ hz => h _ hz.2)

variable [T2Space M.X]

lemma VerticalProjection.loop_fst {u} (h : VerticalProjection M u)
    (l : ClosedCurve (M.prod R) u) (j : InjOn Prod.fst u) :
    ClosedCurve M (Prod.fst '' u) := by
  refine ⟨h.compact.image continuous_fst, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, t, rfl, i, e⟩ := l.interiorPoint x hx
  refine ⟨Prod.fst ∘ f, t, rfl, imm_fst i ((tangent_imm i e) ▸ h.out _ hx), ?_⟩
  rw [← map_map, e]
  exact compact_map h.compact continuous_fst.continuousOn j hx

lemma Ribbon.Vertical.loop_fst (h : a.Vertical) (j : InjOn Prod.fst a.s) :
    ClosedCurve M (Prod.fst '' a.s) :=
  h.verticalProjection.loop_fst a.closedCurve j

omit [T2Space M.X]
variable {u v : Ribbon M}

lemma linear_ribbonFamily (e : u.s = v.s)
    (pos : ∀ x ∈ u.s, ∀ p ∈ seg, (1-p) • u.v x + p • v.v x ∉ tangent M u.s x) :
    RibbonFamily R M seg (fun _ => u.s)
      (fun z : ℝ × M.X => (1-z.1) • u.v z.2 + z.1 • v.v z.2) := by
  have h := Ribbon.smoothFamily_const (P := R) compact_seg u
  have k : RibbonFamily R M seg (fun _ => u.s) (fun z => v.v z.2) := by
    rw [e]; exact Ribbon.smoothFamily_const compact_seg v
  refine ⟨h.compact, h.localFamilyParametrization, fun z hz => ?_, fun z hz => pos _ hz.2 _ hz.1⟩
  exact ((h.along z hz).smul ((smoothAt_const (1 : ℝ)).sub smoothAt_fst).smoothGermWithin hz).add
    ((k.along z hz).smul smoothAt_fst.smoothGermWithin hz) hz

lemma Ribbon.isotopic_linear (e : u.s = v.s)
    (pos : ∀ x ∈ u.s, ∀ p ∈ seg, (1-p) • u.v x + p • v.v x ∉ tangent M u.s x) :
    u.Isotopic v :=
  Ribbon.isotopic (linear_ribbonFamily e pos) rfl (by simp) e.symm (by simp)

lemma Ribbon.isotopic_scale (e : u.s = v.s)
    (pos : ∀ x ∈ u.s, ∃ r : ℝ, 0 < r ∧ v.v x = r • u.v x) :
    u.Isotopic v := by
  apply Ribbon.isotopic_linear e
  intro x hx p hp
  obtain ⟨r, hr, q⟩ := pos x hx
  have h : 0 < 1-p+p*r := by
    rcases hp.1.eq_or_lt with d|d
    · simp [← d]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos d hr)
  rw [q, smul_smul, ← add_smul, Submodule.smul_mem_iff _ h.ne']
  exact u.out x hx

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory

variable {m : ℕ} {M : OpenManifold m} {w : Frame M}

lemma kill_tangent {x} (n : RegularFrameAt M w x) (hx : x ∈ TangleCategory.support w)
    {v} (t : v ∈ tangent M (TangleCategory.support w) x) : w x v = 0 := by
  obtain ⟨f, s, h⟩ := n
  have e : f =ᶠ[𝓝[TangleCategory.support w] x] (fun _ => 0) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with _ h m
    exact h.1.mpr m
  have a := t s (smoothAt_const _) e
  rw [d_const, (h.self_of_nhds.2 hx).2] at a
  exact a

lemma Ribbon.CompatibleFrame.isotopic {a b : Ribbon M} (h : a.CompatibleFrame w)
    (k : b.CompatibleFrame w)
    (t : CompactFraming M w) : a.Isotopic b := by
  apply Ribbon.isotopic_linear (h.supp.symm.trans k.supp)
  intro x hx p hp tan
  have xx : x ∈ TangleCategory.support w := h.supp ▸ hx
  rw [← h.supp] at tan
  have e := kill_tangent (t.frameRegularity _) xx tan
  rw [map_add, map_smul, map_smul] at e
  have z : (1-p)*(w x (a.v x)) 0 + p*(w x (b.v x)) 0 = 0 :=
    congrArg (fun z : Skein.Euclidean 2 => z 0) e
  have s := h.good _ hx
  have q := k.good _ (k.supp ▸ xx)
  obtain ⟨l, r⟩ := hp
  rcases eq_or_lt_of_le l with rfl|g
  · linarith
  nlinarith

lemma test_supp {x} (n : RegularFrameAt M w x) :
    x ∈ TangleCategory.support w ↔ ∃ v, 0 < w x v 0 := by
  constructor
  · intro h
    obtain ⟨v, e⟩ := n.surjective h (EuclideanSpace.single 0 (1 : ℝ))
    exact ⟨v, by simp [e]⟩
  · rintro ⟨v, h⟩ k
    rw [k] at h; exact lt_irrefl (0 : ℝ) h

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory

variable {M : OpenManifold 3}

lemma smoothAtLine {A : OpenManifold 1} (x : A.X) :
    ∃ (f : ℝ → A.X) (t : ℝ), f t = x ∧ LocalDiffeoAt R A f t := by
  obtain ⟨e⟩ : Nonempty (ModelSpace A ≃L[ℝ] ℝ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (A.atlas.dim.trans (Module.finrank_self ℝ).symm)
  obtain ⟨g, s, _, d⟩ := realize_d x (Module.finrank_self ℝ) (0 : ℝ) e
  have i : LocalDiffeoAt A R g x := s.localDiffeoAt (d.symm ▸ e.bijective)
  exact ⟨_, _, i.at_inv, i.localDiffeoAt_inv⟩

lemma LocallyEmbedded.axis {n} {A : OpenManifold 1} {N : OpenManifold n} {s : Set N.X}
    {f : A.X → N.X} {t} (c : LocallyEmbedded N s (f t))
    (i : ImmersionAt A N f t) (k : ∀ᶠ x in 𝓝 t, f x ∈ s) :
    Filter.map f (𝓝 t) = 𝓝[s] (f t) := by
  obtain ⟨g, x, rfl, j⟩ := smoothAtLine t
  rw [← j.map, map_map]
  exact c.full (i.comp j.immersionAt)
    (tendsto_nhdsWithin_iff.mpr ⟨(i.comp j.immersionAt).continuous, j.continuous.eventually k⟩)

lemma frameRegularity_interiorPoint {w : Frame M} {x}
    (n : RegularFrameAt M w x) (m : x ∈ TangleCategory.support w) : InteriorPoint M (TangleCategory.support w) x := by
  obtain ⟨f, s, h⟩ := n
  obtain ⟨k, u, j⟩ := And.imp_right (fun q => q m) h.self_of_nhds
  have z := k.mpr m
  obtain ⟨c, i⟩ := s.split (j.symm ▸ u)
  obtain ⟨g, t, e, a⟩ := smoothAtLine (A := TangleCategory.Euclidean 1) (c x)
  let l : (TangleCategory.Euclidean 1).X → _ := fun y => (y, f x)
  have im :
      ImmersionAt (TangleCategory.Euclidean 1) ((TangleCategory.Euclidean 1).prod
          (TangleCategory.Euclidean 2)) l (c x) :=
    ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst
  have chart : ImmersionAt (TangleCategory.Euclidean 1) M (i.inv ∘ l) (c x) :=
    ImmersionAt.comp i.localDiffeoAt_inv.immersionAt im
  refine ⟨(i.inv ∘ l) ∘ g,t,by rw [comp_apply,e]; exact i.at_inv,
    (e.symm ▸ chart).comp a.immersionAt, ?_⟩
  rw [← map_map, a.map, e]
  have ct : Tendsto (i.inv ∘ l) (𝓝 (c x)) (𝓝 x) := i.tendsto_inv.comp im.continuous
  apply le_antisymm
  · refine tendsto_nhdsWithin_iff.mpr ⟨ct, ?_⟩
    filter_upwards [im.continuous.eventually i.right, ct.eventually h] with y r q
    exact q.1.mp ((congrArg Prod.snd r).trans z)
  · intro p hp
    have tc : ContinuousAt c x := i.continuous.fst
    have mem : ∀ᶠ y in 𝓝 x, i.inv (l (c y)) ∈ p := tc.eventually hp
    change ∀ᶠ y in 𝓝[TangleCategory.support w] x, y ∈ p
    rw [eventually_nhdsWithin_iff]

    filter_upwards [h, mem, i.left] with y q d r a
    have e : l (c y) = (c y, f y) :=
      Prod.ext rfl (z.trans (q.1.mpr a).symm)
    have e' : i.inv (l (c y)) = y := (congrArg i.inv e).trans r
    exact e' ▸ d

lemma CompactFraming.closedCurve {w} (tw : CompactFraming M w) : ClosedCurve M (TangleCategory.support w) :=
  ⟨tw.compact, fun _ => frameRegularity_interiorPoint (tw.frameRegularity _)⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory

def wedge (p q : Skein.Euclidean 2) : ℝ := p 0 * q 1 - p 1 * q 0

variable {n : ℕ} {M : OpenManifold n}

structure SameOrientation (w w' : Frame M) : Prop where
  supp : TangleCategory.support w = TangleCategory.support w'
  same (x v u) : 0 < wedge (w x v) (w x u) ↔ 0 < wedge (w' x v) (w' x u)

end

end OAI.Geometry.Skein.FramedCurve
