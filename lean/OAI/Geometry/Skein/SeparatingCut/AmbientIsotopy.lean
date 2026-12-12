import OAI.Geometry.Manifold.SmoothCutoff
import OAI.Geometry.Skein.SeparatingCut.Cutting
import OAI.Geometry.Skein.SeparatingCut.FamilyInverse

/-!
Smooth ambient motions preserve orientation and factor locally into motions supported on either side
of a band. Families of charts give such motions along compact subsets.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

/-- Smooth route between moves (not necessarily starting at the identity). -/
structure SmoothFamily (S : Ambient) where
  step : ℝ → PositiveDiffeomorph S
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun x : ℝ × S.X => (step x.1).f x.2)
  smooth_rev : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
    (fun x : ℝ × S.X => (step x.1).f.symm x.2)

namespace SmoothFamily

def still (g : PositiveDiffeomorph S) : SmoothFamily S :=
  ⟨fun _ => g,
    g.f.contMDiff.comp contMDiff_snd,
    g.f.symm.contMDiff.comp contMDiff_snd⟩

def trans (p q : SmoothFamily S) : SmoothFamily S :=
  ⟨fun r => (p.step r).trans (q.step r),
    q.smooth.comp (contMDiff_fst.prodMk p.smooth),
    p.smooth_rev.comp (contMDiff_fst.prodMk q.smooth_rev)⟩

def toMotion (p : SmoothFamily S) (e : p.step 0 = PositiveDiffeomorph.refl S) :
    Isotopy (p.step 1).f where
  step t := (p.step t).f
  starts := congrArg PositiveDiffeomorph.f e
  ends := rfl
  smooth := p.smooth
  smooth_inv := p.smooth_rev

end SmoothFamily

structure Preparation (F : ClosedFilling S) (J : Band) where
  motion : PositiveDiffeomorph S
  cut : Cut S
  time_mem : cut.time ∈ Icc J.lo J.hi
  supported : motion.IsotopicIn (S.gap J.lo J.hi)
  collared : (F.moved motion).CanCut cut.face

def poles (F : ClosedFilling S) : Set S.X :=
  (fun s => s.port.center S.orientation) '' {s | s ∈ F.slots}

lemma finite_poles (F : ClosedFilling S) : (poles F).Finite := F.slots.finite_toSet.image _

structure Regularity (S : Ambient) : Prop where

  prepare (F : ClosedFilling S) (J : Band) :
    F.FreeBand J → Nonempty (Preparation F J)
  /-- Diffeotopy preserves orientation. -/
  preserves_orientation {m : PositiveDiffeomorph S} (γ : Isotopy m.f) (t : ℝ) :
    S.orientation.PreservesOrientation S.orientation (γ.step t).toPartialDiffeomorph
  /-- Along any route, locally we can factor the change between steps into changes missing a
  lower and an upper slice respectively. -/
  fragment (γ : SmoothFamily S) {l u : ℝ} (llev : l ∈ levels) (ulev : u ∈ levels)
    (hlt : l < u) (t : ℝ) :
    ∀ᶠ w in 𝓝 t, ∃ m n : PositiveDiffeomorph S,
      m.IsotopicIn (S.gap l S.hi.time) ∧ n.IsotopicIn (S.gap S.lo.time u) ∧
      (γ.step t).trans m = (γ.step w).trans n

  /-- Compress the input ports into any open set containing all their poles. -/
  compress (F : ClosedFilling S) (U : Set S.X) (ho : IsOpen U) (h : poles F ⊆ U) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ.step t).f '' bodies F.slots ⊆ bodies F.slots) ∧
      (γ.step 1).f '' bodies F.slots ⊆ U

lemma Regularity.connect (R : Regularity S)
    {m : PositiveDiffeomorph S} (γ : Isotopy m.f) :
    ∃ p : SmoothFamily S, p.step 0 = PositiveDiffeomorph.refl S ∧ p.step 1 = m :=
  ⟨⟨fun t => ⟨_, R.preserves_orientation (m := m) γ t⟩, γ.smooth, γ.smooth_inv⟩,
    PositiveDiffeomorph.ext γ.starts, PositiveDiffeomorph.ext γ.ends⟩

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Diffeotopy preserves orientation, in the chart definition -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace AmbientSpace M] [IsManifold (𝓡 4) ∞ M]
  (o : Manifold.ChartOrientation AmbientSpace M) {f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M} (γ : Isotopy f)

namespace MotionOrientation

def transition (a b : Manifold.SmoothChart AmbientSpace M) (u : ℝ) :
    Manifold.SmoothChart AmbientSpace AmbientSpace :=
  a.symm.trans ((γ.step u).toPartialDiffeomorph.trans b)

variable (a b : Manifold.SmoothChart AmbientSpace M)

omit [IsManifold (𝓡 4) ∞ M] in
lemma cont_transition {x : M} (hs : x ∈ a.source) {t}
    (e : γ.step t x ∈ b.source) :
    ContinuousAt (fun r => ((transition γ a b r).tangent (a x)).det) t := by
  have g : ContDiffAt ℝ ∞
      (Function.uncurry (fun r : ℝ => (transition γ a b r : AmbientSpace → AmbientSpace))) (t, a x) := by
    have q : ContMDiffAt 𝓘(ℝ, ℝ × AmbientSpace)
        (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
        (fun v : ℝ × AmbientSpace => (v.1, a.symm v.2)) (t, a x) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((a.symm.contMDiffAt (a.mem_target hs)).comp (t, a x) (f := Prod.snd) contDiff_snd.contMDiff.contMDiffAt)
    have v := γ.smooth.contMDiffAt.comp (t, a x) q
    refine (ContMDiffAt.comp (t, a x) (g := b) ?_ v).contDiffAt
    apply contMDiffAt
    change (γ.step t) (a.symm (a x)) ∈ b.source
    rwa [a.symm_apply_apply hs]
  apply ContinuousLinearMap.continuous_det.continuousAt.comp
  have h := ContDiffAt.fderiv (g := fun _ : ℝ => a x) (m := 0)
    g contDiff_const.contDiffAt (by simp)
  simp_rw [tangent, mfderiv_eq_fderiv]
  exact h.continuousAt

omit [IsManifold (𝓡 4) ∞ M] in
lemma compare {x} (hs : x ∈ a.source) {t} (e : γ.step t x ∈ b.source) :
    ((o.pull (γ.step t)).positive a x ↔ o.positive b (γ.step t x)) ↔
      0 < ((transition γ a b t).tangent (a x)).det := by
  change (o.positive ((γ.step t).symm.toPartialDiffeomorph.trans a) (γ.step t x) ↔ _) ↔ _
  rw [o.compatible _ _ _ (by simp [hs]) e]
  simp only [Manifold.PositiveTransition, trans_apply, ofDiffeomorph_apply,
      Diffeomorph.symm_apply_apply]
  apply Eq.to_iff
  exact congrArg (fun f : AmbientSpace →L[ℝ] AmbientSpace => 0 < f.det)
    (tangent_congr _ _ (EventuallyEq.rfl))

lemma constant {x} (hs : x ∈ a.source) :
    IsLocallyConstant (fun t => (o.pull (γ.step t)).positive a x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have c : Continuous (fun r => γ.step r x) :=
    γ.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  let b := ofChartAt AmbientSpace M (γ.step t x)
  have ht : γ.step t x ∈ b.source := mem_ofChartAt_source ..
  let det := fun r => ((transition γ a b r).tangent (a x)).det
  have v : ∀ᶠ u in 𝓝 t, 0 < det u ↔ 0 < det t := by
    have q : det t ≠ 0 := Manifold.tangent_det_ne_zero _ ⟨a.mem_target hs, by
      change a.symm (a x) ∈ ((γ.step t).toPartialDiffeomorph.trans b).source
      simpa [hs] using ht⟩
    have w : ContinuousAt det t := cont_transition γ a b hs ht
    rcases lt_or_gt_of_ne q with e|e
    · filter_upwards [w.eventually (gt_mem_nhds e)] with u h
      exact iff_of_false h.not_gt e.not_gt
    filter_upwards [w.eventually (lt_mem_nhds e)] with u h
    exact iff_of_true h e
  filter_upwards [v, c.continuousAt.eventually (o.local_const b _ ht),
    c.continuousAt.eventually (b.open_source.mem_nhds ht)] with u g h w
  have h1 := compare o γ a b hs ht
  have h2 := compare o γ a b hs w
  unfold det at g
  apply propext
  rw [h, g] at h2
  tauto

end MotionOrientation

lemma pull_positive_iff (a : Manifold.SmoothChart AmbientSpace M) {x} (hs : x ∈ a.source) (t : ℝ) :
    (o.pull (γ.step t)).positive a x ↔ o.positive a x := by
  have e := (MotionOrientation.constant o γ a hs).apply_eq_of_preconnectedSpace t 0
  rw [e, γ.starts]
  exact o.positive_congr ⟨trivial, hs⟩ hs EventuallyEq.rfl

theorem positive_step (t : ℝ) : o.PreservesOrientation o (γ.step t).toPartialDiffeomorph :=
  fun b x hx hy =>
    ((pull_positive_iff o γ ((γ.step t).toPartialDiffeomorph.trans b) ⟨hx, hy⟩ t).symm).trans
      (o.pull_preservesOrientation (γ.step t) b x hx hy)

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Building routes from smooth families through the identity -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Real

def towards (t z : ℝ) (s : ℝ) : ℝ := t + s * (z-t)

lemma towards.mem {a b t z : ℝ} (ht : t ∈ Ioo a b)
    (hz : z ∈ Ioo a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    towards t z s ∈ Ioo a b := by
  change _ ∧ _ at hs ht hz
  rw [mem_Ioo]
  unfold towards
  by_cases j : z ≤ t
  · constructor
    · nlinarith
    nlinarith
  push Not at j
  constructor <;> nlinarith

lemma eventually_between {t : ℝ} {p : ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 t, p z) :
    ∀ᶠ z in 𝓝 t, ∀ s ∈ Icc (0 : ℝ) 1, p (towards t z s) := by
  obtain ⟨a,b,ht,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {z|p z} ∈ 𝓝 t from h)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz s hs
  exact e (towards.mem ht hz hs)

lemma transition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

/-- Global smooth time from 0 to 1, ranging between t and z, both inclusive. -/
def smoothInterpolate (t z : ℝ) (s : ℝ) : ℝ := towards t z (smoothTransition s)

@[simp] lemma smoothInterpolate_zero (t z) : smoothInterpolate t z 0 = t := by
  simp [smoothInterpolate, towards, smoothTransition.zero]

@[simp] lemma smoothInterpolate_one (t z) : smoothInterpolate t z 1 = z := by
  simp [smoothInterpolate, towards, smoothTransition.one]

lemma smoothInterpolate_smooth (t z) : ContDiff ℝ ∞ (smoothInterpolate t z) :=
  contDiff_const.add ((smoothTransition.contDiff (n := ⊤)).mul contDiff_const)

/-- Smooth cutoff, 1 below a, 0 above b. -/
def fade (a b : ℝ) (x : ℝ) : ℝ :=
  smoothTransition ((b-x)/(b-a))

namespace fade

variable {a b x : ℝ}

protected lemma smooth (a b) : ContDiff ℝ ∞ (fade a b) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

protected lemma mem : fade a b x ∈ Icc (0 : ℝ) 1 := transition_mem _

lemma lower (e : a < b) (h : x ≤ a) : fade a b x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr e)).mpr (by linarith))

lemma upper (e : a < b) (h : b ≤ x) : fade a b x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sub_nonneg.mpr e.le))

end fade

variable {S : Ambient}

namespace FamilyInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {f g : ℝ × M → M}

def diffeo {t} (h : FamilyInverse E f g t) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toFun x := f (t, x)
  invFun x := g (t, x)
  left_inv := h.gf
  right_inv := h.fg
  contMDiff_toFun x := (h.smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt
  contMDiff_invFun x := (h.inverse_smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt

def changeTime (k : ℝ → ℝ) (f : ℝ × M → M) (p : ℝ × M) : M := f (k p.1, p.2)

lemma reparam {k : ℝ → ℝ} {t} (hk : ContDiffAt ℝ ∞ k t) (h : FamilyInverse E f g (k t)) :
    FamilyInverse E (changeTime k f) (changeTime k g) t where
  gf := h.gf
  fg := h.fg
  smooth x := (h.smooth x).comp₂ (x := (t, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := f) (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt)
    contMDiff_snd.contMDiffAt
  inverse_smooth x := (h.inverse_smooth x).comp₂ (x := (t, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := g) (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt)
    contMDiff_snd.contMDiffAt

variable {a b : ℝ × S.X → S.X}
    (h : ∀ s, FamilyInverse AmbientSpace a b s)
    (d : ∀ x, a (0, x) = x)

def motion (d : ∀ x, a (0, x) = x) : Isotopy (h 1).diffeo where
  step s := (h s).diffeo
  starts := Diffeomorph.ext d
  ends := rfl
  smooth x := (h x.1).smooth x.2
  smooth_inv x := (h x.1).inverse_smooth x.2

def route (h : ∀ s, FamilyInverse AmbientSpace a b s) (d : ∀ x, a (0, x) = x) : SmoothFamily S where
  step s := ⟨(h s).diffeo, positive_step S.orientation (motion h d) _⟩
  smooth := (motion h d).smooth
  smooth_rev := (motion h d).smooth_inv

lemma route_start : (route h d).step 0 = PositiveDiffeomorph.refl S :=
  PositiveDiffeomorph.ext (motion h d).starts

theorem exists_local_route {t}
    (sm : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a y)
    (same : ∀ x, a (t, x) = x) :
    ∀ᶠ z in 𝓝 t, ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      ∀ s x, (γ.step s).f x = a (smoothInterpolate t z s, x) := by
  obtain ⟨g, u⟩ := exists_local_family sm same
  filter_upwards [eventually_between u] with z v
  let q :
      ∀ s, FamilyInverse _ (changeTime (smoothInterpolate t z) a)
        (changeTime (smoothInterpolate t z) g) s :=
    fun s => reparam (smoothInterpolate_smooth t z).contDiffAt (v _ (transition_mem s))
  let e : ∀ x, changeTime (smoothInterpolate t z) a (0,x) = x := by simpa [changeTime] using same
  exact ⟨route q e, route_start q e, fun _ _ => rfl⟩

end FamilyInverse

namespace SmoothFamily

def symm (γ : SmoothFamily S) : SmoothFamily S :=
  ⟨fun s => (γ.step s).symm, γ.smooth_rev, γ.smooth⟩

def reparam (γ : SmoothFamily S) (k : ℝ → ℝ) (sm : ContDiff ℝ ∞ k) : SmoothFamily S :=
  ⟨fun s => γ.step (k s), γ.smooth.comp ((sm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    γ.smooth_rev.comp ((sm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩

lemma isotopicIn {γ : SmoothFamily S} {A} (e : γ.step 0 = PositiveDiffeomorph.refl S)
    (h : ∀ x ∉ A, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y) :
    (γ.step 1).IsotopicIn A :=
  ⟨γ.toMotion e, h⟩

end SmoothFamily

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Compact supports version of `FamilyInverse` (near the identity) -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

lemma tube_near_set {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (e : IsCompact K)
    {x : X} {p : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ b in 𝓝 (x, y), p b) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ K, p (a, y) := by
  have g : {x} ×ˢ K ⊆ interior {b | p b} := by
    rintro ⟨a, y⟩ ⟨w, j⟩
    cases show a = x from w
    exact mem_interior_iff_mem_nhds.mpr (h y j)
  obtain ⟨U, V, e, _, u, v, k⟩ :=
    generalized_tube_lemma isCompact_singleton e isOpen_interior g
  filter_upwards [e.mem_nhds (u rfl)] with a ha y hy
  exact interior_subset (k (show (a, y) ∈ _ from ⟨ha, v hy⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace FamilyInverse
variable {t : ℝ} {f : ℝ × M → M} {K : Set M}

private lemma inj_near_set [T2Space M] (hk : IsCompact K)
    (h : ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, InjOn (fun x => f (s, x)) K := by
  suffices ∀ᶠ s in 𝓝 t, ∀ z ∈ K ×ˢ K, f (s, z.1) = f (s, z.2) → z.1 = z.2 from
    this.mono fun s w x hx y hy v => w (x, y) ⟨hx, hy⟩ v
  let a := fun z : ℝ × M × M => (z.1, z.2.1)
  let b := fun z : ℝ × M × M => (z.1, z.2.2)
  have q : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have r : Continuous b := continuous_fst.prodMk continuous_snd.snd
  apply tube_near_set (hk.prod hk) (p := fun z => f (a z) = f (b z) → z.2.1 = z.2.2)
  rintro ⟨x, y⟩ _
  have l : ContinuousAt a (t, x, y) := q.continuousAt
  have j : ContinuousAt b (t, x, y) := r.continuousAt
  by_cases k : x = y
  · obtain ⟨Φ, i, u⟩ := h x
    have o : Φ.source ∈ 𝓝 (t, x) := Φ.open_source.mem_nhds i
    have n : Φ.source ∈ 𝓝 (b (t,x,y)) := by subst y; exact o
    filter_upwards [l.eventually o, j.eventually n] with z m v w
    have g := Φ.toPartialEquiv.injOn m v <|
      (u m).symm.trans ((show preserveTime f (a z) = preserveTime f (b z) from Prod.ext rfl w).trans (u v))
    have e := congrArg Prod.snd g
    exact e
  have g : ContinuousAt (preserveTime f ∘ a) (t, x, y) :=
    ContinuousAt.comp (g := preserveTime f) (f := a) (x := (t, x, y)) (h x).contMDiffAt.continuousAt l
  have u : ContinuousAt (preserveTime f ∘ b) (t, x, y) :=
    ContinuousAt.comp (g := preserveTime f) (f := b) (x := (t, x, y)) (h y).contMDiffAt.continuousAt j
  have v : ∀ᶠ z in 𝓝 (t, x, y), f (a z) ≠ f (b z) :=
    (g.snd.prodMk u.snd).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      show f (t, x) ≠ f (t, y)
      rwa [d, d]))
  exact v.mono fun _ hv w => (hv w).elim

private lemma surj_near_set (hk : IsCompact K)
    (h : ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ K, ∃ x, f (s, x) = y := by
  apply tube_near_set hk (p := fun z => ∃ x, f (z.1, x) = z.2)
  intro x hx
  have n : preserveTime f (t, x) = (t, x) := Prod.ext rfl (d x)
  rw [← n]
  filter_upwards [(h x).localInverse_open_source.mem_nhds
    (h x).localInverse_mem_source] with z w
  let y := (h x).localInverse z
  use y.2
  have g : preserveTime f y = z := (h x).localInverse_right_inv w
  nth_rewrite 1 [← show y.1 = z.1 by have e := congrArg Prod.fst g; exact e]
  exact congrArg Prod.snd g

lemma local_id {s : ℝ} {x : M} (e : preserveTime f =ᶠ[𝓝 (s, x)] _root_.id) :
    IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f) (s, x) := by
  exact Manifold.IsLocalDiffeomorphAt.congr ((Diffeomorph.refl (TimeProductModel E)
        (ℝ × M) ∞).isLocalDiffeomorph _) e

theorem supported [FiniteDimensional ℝ E] [T2Space M] [WeaklyLocallyCompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (hk : IsCompact K) (supp : ∀ s x, x ∉ K → f (s, x) = x)
    (h : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ x, f (t, x) = x) :
    ∃ g, ∀ᶠ s in 𝓝 t, FamilyInverse E f g s := by
  classical
  obtain ⟨J, hJ, hkJ⟩ := exists_compact_superset hk
  have kj : K ⊆ J := hkJ.trans interior_subset
  have fits : ∀ᶠ s in 𝓝 t, MapsTo (fun x => f (s, x)) K J := by
    have e : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, f (s, x) ∈ J :=
      tube_near_set hk (p := fun z => f z ∈ J) (fun x hx =>
        (h x).self_of_nhds.continuousAt.eventually (mem_interior_iff_mem_nhds.mp ((d x).symm ▸ hkJ hx)))
    exact e.mono fun s v x hx => v x hx
  have l :
      ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞ (preserveTime f)
        (t, x) :=
    fun x => timed_local (h x) (Eventually.of_forall d)
  have surj : ∀ᶠ s in 𝓝 t, Surjective (fun x => f (s, x)) :=
    (surj_near_set hk l d).mono fun s v x => if hx : x ∈ K then v x hx else ⟨x, supp s _ hx⟩
  have inj : ∀ᶠ s in 𝓝 t, Injective (fun x => f (s, x)) := by
    filter_upwards [fits, inj_near_set hJ l d] with s q r x y (e : f (s, x) = f (s, y))
    by_cases a : x ∈ K <;> by_cases b : y ∈ K
    · exact r (kj a) (kj b) e
    · exact r (kj a) ((supp s y b) ▸ (e ▸ (show f (s, x) ∈ J from q a))) e
    · exact r ((supp s x a) ▸ (e.symm ▸ (show f (s, y) ∈ J from q b))) (kj b) e
    rwa [supp s x a, supp s y b] at e
  let g := fun p : ℝ × M => if e : ∃ y, f (p.1, y) = p.2 then e.choose else p.2
  have gf : ∀ᶠ s in 𝓝 t, ∀ x, g (s, f (s, x)) = x := by
    filter_upwards [inj] with s j x
    let e : ∃ y, f (s, y) = f (s, x) := ⟨_, rfl⟩
    exact (dite_eq_left e).trans (j e.choose_spec)
  have w :
      ∀ᶠ s in 𝓝 t, ∀ x, IsLocalDiffeomorphAt (TimeProductModel E) (TimeProductModel E) ∞
        (preserveTime f) (s, x) := by
    filter_upwards [tube_near_set hk (p := IsLocalDiffeomorphAt _ _ _ _) fun y
        _ => Manifold.IsLocalDiffeomorphAt.eventually (l y)] with s a x
    by_cases u : x ∈ K
    · exact a x u
    apply local_id
    filter_upwards [continuousAt_snd (p := (s, x)) ((hk.isClosed.isOpen_compl).mem_nhds u)] with z
      hz
    exact Prod.ext rfl (supp _ z.2 hz)
  refine ⟨g, ?_⟩
  filter_upwards [w, gf.eventually_nhds, surj] with s hs u v
  refine ⟨u.self_of_nhds, ?_, fun y => (hs y).contMDiffAt.snd, ?_⟩
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e, u.self_of_nhds]
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e]
    apply smooth_inverse _ (hs x)
    filter_upwards [(continuousAt_fst (p := (s, x))).eventually u] with z a
    exact a _

end FamilyInverse

end

end OAI.Geometry.Skein.SeparatingCut

/-! Only needed near a given point of a given smooth path. -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

theorem fragment (γ : SmoothFamily S) {l u : ℝ} (hlt : l < u) (t : ℝ) :
    ∀ᶠ w in 𝓝 t, ∃ m n : PositiveDiffeomorph S,
      m.IsotopicIn (S.gap l S.hi.time) ∧ n.IsotopicIn (S.gap S.lo.time u) ∧
      (γ.step t).trans m = (γ.step w).trans n := by

  obtain ⟨a, la, au⟩ := exists_between hlt
  obtain ⟨b, ab, bu⟩ := exists_between au
  let τ (p : ℝ × S.X) := towards t p.1 (fade a b (S.height p.2))
  let ρ := (SmoothFamily.still (γ.step t).symm).trans γ
  have e : ρ.step t = PositiveDiffeomorph.refl S := PositiveDiffeomorph.symm_trans _
  let f (p : ℝ × S.X) := (ρ.step (τ p)).f p.2
  have sm : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ f := by
    have r : ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ τ :=
      contMDiff_const.add (((fade.smooth a b).contMDiff.comp
        (S.height_smooth.comp contMDiff_snd)).smul (contMDiff_fst.sub contMDiff_const))
    exact ρ.smooth.comp (r.prodMk contMDiff_snd)
  have d (x) : f (t,x) = x := by simp [f,τ,towards,e,PositiveDiffeomorph.refl]
  have h := FamilyInverse.exists_local_route (fun _ => Eventually.of_forall sm) d
  filter_upwards [h] with w β
  obtain ⟨β, z, q⟩ := β

  let Φ := ρ.reparam _ (smoothInterpolate_smooth t w)
  let Γ := Φ.trans β.symm
  have z' : β.symm.step 0 = PositiveDiffeomorph.refl S := by
    rw [SmoothFamily.symm]; dsimp only
    rw [z]; rfl
  refine ⟨Γ.step 1, β.symm.step 1, ?_, ?_, ?_⟩
  · apply SmoothFamily.isotopicIn
    · change (ρ.step (smoothInterpolate _ _ _)).trans (β.symm.step 0) = _
      rw [z', smoothInterpolate_zero, e, PositiveDiffeomorph.refl_trans]
    intro x g
    have k : S.height x < a :=
      (le_of_not_gt (fun r => g ⟨r, (S.bounds x).2⟩)).trans_lt la
    filter_upwards [S.height_cont.continuousAt.eventually (gt_mem_nhds k)] with y v s
    have u : τ (smoothInterpolate t w s, y) = smoothInterpolate t w s := by
      simp [τ, fade.lower ab v.le, towards]
    have r := (q s y).symm
    change (ρ.step (τ _)).f y = _ at r
    rw [u] at r
    show (β.step s).f.symm ((ρ.step _).f y) = y
    rw [r, Diffeomorph.symm_apply_apply]
  · apply SmoothFamily.isotopicIn z'
    intro x g
    have k : b < S.height x :=
      bu.trans_le (le_of_not_gt (fun r => g ⟨(S.bounds x).1, r⟩))
    filter_upwards [S.height_cont.continuousAt.eventually (lt_mem_nhds k)] with y v s
    have v' : (β.step s).f y = y := by
      rw [q]
      simp [f, τ, fade.upper ab v.le, towards, e, PositiveDiffeomorph.refl]
    exact (congrArg (β.step s).f.symm v'.symm).trans ((β.step s).f.symm_apply_apply y)
  · change (γ.step t).trans (((γ.step t).symm.trans (γ.step (smoothInterpolate t w 1))).trans _) = _
    simp [← PositiveDiffeomorph.trans_assoc]

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## `TimeCutoff` a narrow straightening, staying inside the window of invertibility -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

/-- Use a family at time τ(s,z), depending on isotopy parameter s and height z. -/
structure TimeCutoff (t : ℝ) (A : Set ℝ) where
  τ : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ τ
  start z : τ (0, z) = t
  center s : τ (s, t) = t
  outer : ∀ z ∉ A, ∀ᶠ w in 𝓝 z, ∀ s, τ (s, w) = t
  finish : ∀ᶠ w in 𝓝 t, τ (1, w) = w

open Real

lemma schedule {t A} (k : A ∈ 𝓝 t) {P : ℝ → Prop}
    (e : ∀ᶠ z in 𝓝 t, P z) :
    ∃ σ : TimeCutoff t A, ∀ s z, P (σ.τ (s, z)) := by
  obtain ⟨u, q, o, h⟩ := mem_nhds_iff.mp (inter_mem k (eventually_between e))
  obtain ⟨χ, d, j, l, r⟩ :=
    Manifold.exists_smooth_cutoff 𝓘(ℝ, ℝ) o.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr h : t ∉ uᶜ))
  let τ := fun a : ℝ × ℝ => towards t a.2 (smoothTransition a.1 * χ a.2)
  have v : ∀ s z, P (τ (s, z)) := by
    intro s z
    by_cases m : z ∈ u
    · apply (q m).2
      exact ⟨mul_nonneg (smoothTransition.nonneg _) (j _).1,
        (mul_le_of_le_one_left (j _).1 (smoothTransition.le_one _)).trans (j _).2⟩
    simp [τ, (l z m).self_of_nhds, towards]
    exact e.self_of_nhds
  refine ⟨⟨τ, ?_, ?_, ?_, ?_, ?_⟩, v⟩
  · exact contDiff_const.add (((smoothTransition.contDiff.comp contDiff_fst).mul
      (d.contDiff.comp contDiff_snd)).mul (contDiff_snd.sub contDiff_const))
  · simp [τ, towards, smoothTransition.zero]
  · simp [τ, towards]
  · intro z w
    filter_upwards [l z (fun mz => w (q mz).1)] with x g s
    simp [τ, towards, g]
  · filter_upwards [r t rfl] with w b
    simp [τ, towards, b, smoothTransition.one]

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Moving along families of charts -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- Smooth family with a common open domain. -/
structure ChartFamily (S : Ambient)
    (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (V : Set M) where
  chart : ℝ → Manifold.SmoothPartialEquiv E AmbientSpace M S.X
  subset_source (t) : V ⊆ (chart t).source
  isOpen : IsOpen V
  smooth (t : ℝ) (x) (_ : x ∈ V) :
    ContMDiffAt (TimeProductModel E) (𝓡 4) ∞ (fun p => chart p.1 p.2) (t, x)

namespace ChartFamily
variable {V K : Set M} (b : ChartFamily S E M V)
    (k : IsCompact K) (e : K ⊆ V)

def near (t : ℝ) (ρ : S.X → ℝ) : ℝ × S.X → S.X := by
  classical exact fun p =>
    (if p.2 ∈ b.chart t '' V then b.chart (towards t p.1 (ρ p.2)) ((b.chart t).symm p.2) else p.2)

lemma target (t) : IsOpen (b.chart t '' V) :=
  (b.chart t).isOpen_image b.isOpen (b.subset_source t)

lemma near_id (t : ℝ) (ρ : S.X → ℝ) {s x} (u : s = t ∨ ρ x = 0) :
    b.near t ρ (s, x) = x := by
  classical
  unfold near
  split
  · rename_i h
    rw [show towards t s (ρ x) = t from u.elim (by simp +contextual [towards])
        (by simp +contextual [towards]),
      (b.chart t).apply_symm_apply]
    obtain ⟨y, h, rfl⟩ := h
    exact (b.chart t).mem_target (b.subset_source _ h)
  · rfl

lemma near_sm {t : ℝ} {ρ : S.X → ℝ}
    (r : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ)
    (w : ∀ x ∉ (b.chart t '' V), ∀ᶠ y in 𝓝 x, ρ y = 0) :
    ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ (b.near t ρ) := by
  intro p
  by_cases h : p.2 ∈ b.chart t '' V
  · have g : (b.chart t).symm p.2 ∈ V ∧ p.2 ∈ (b.chart t).target := by
      obtain ⟨x, a, v⟩ := h
      rw [← v, (b.chart t).symm_apply_apply (b.subset_source _ a)]
      exact ⟨a, (b.chart t).mem_target (b.subset_source _ a)⟩
    let f : ℝ × S.X → ℝ := fun j => towards t j.1 (ρ j.2)
    have y : ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ f :=
      contMDiff_const.add ((r.comp contMDiff_snd).mul (contMDiff_fst.sub contMDiff_const))
    have j := ((b.chart t).symm.contMDiffAt g.2).comp p
      (contMDiff_snd (I := 𝓘(ℝ, ℝ))).contMDiffAt
    refine ((b.smooth _ _ g.1).comp₂ (x := p) (f := f) (g := _ ∘ Prod.snd)
        (y p) j).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((b.target t).mem_nhds h)] with q a
    simp [near, a, f]
  refine (contMDiff_snd.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
  exact (continuousAt_snd.eventually (w _ h)).mono fun _ a =>
    b.near_id t _ (Or.inr a)

def ExtendsChange (K : Set M) (t s : ℝ) : Prop :=
  ∃ m : PositiveDiffeomorph S, m.IsotopicIn (S.gap S.lo.time S.hi.time) ∧
    ∀ x ∈ K, m.f ∘ b.chart t =ᶠ[𝓝 x] b.chart s

variable {b}

lemma ExtendsChange.symm {t s : ℝ} (w : b.ExtendsChange K t s) : b.ExtendsChange K s t :=
  let ⟨m, h, f⟩ := w
  ⟨m.symm, h.symm, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg m.f.symm a).trans (m.f.symm_apply_apply _)⟩

lemma ExtendsChange.trans {t s d} (w : b.ExtendsChange K t s) (g : b.ExtendsChange K s d) :
    b.ExtendsChange K t d :=
  let ⟨m, h, f⟩ := w
  let ⟨n, j, z⟩ := g
  ⟨m.trans n, h.trans j, fun _ i => ((f _ i).fun_comp n.f).trans (z _ i)⟩

variable (b)
include k e

lemma eventually_extendsChange (t) :
    ∀ᶠ s in 𝓝 t, b.ExtendsChange K t s := by
  let U := b.chart t '' V
  let P := b.chart t '' K
  have p : IsClosed P :=
    (k.image_of_continuousOn ((b.chart t).continuousOn.mono (e.trans (b.subset_source _)))).isClosed
  obtain ⟨ρ, r, _, w, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (b.target t).isClosed_compl p
      (Set.disjoint_left.mpr fun _ a j => a (image_mono e j))
  filter_upwards [FamilyInverse.exists_local_route (t := t) (a := b.near t ρ)
    (fun _ => Eventually.of_forall (b.near_sm r w))
    (fun _ => b.near_id t _ (Or.inl rfl))] with s u
  obtain ⟨γ, a, m⟩ := u
  refine ⟨γ.step 1, by rw [S.lo_time, S.hi_time, S.gap_all]; exact SmoothFamily.isotopicIn a (by simp), ?_⟩
  intro x hx
  have hy : b.chart t x ∈ P := mem_image_of_mem _ hx
  filter_upwards [(b.chart t).continuousAt (b.subset_source t (e hx)) |>.eventually (f _ hy),
    b.isOpen.mem_nhds (e hx)] with y l q
  simp only [comp_apply, m, smoothInterpolate_one, near,
    ite_eq_left (mem_image_of_mem _ q), l, towards, (b.chart t).symm_apply_apply (b.subset_source t q)]
  ring_nf

/-- Ambient extension of compact germs. -/
lemma extendsChange (t s) : b.ExtendsChange K t s := by
  let H := {x | b.ExtendsChange K t x}
  have u : IsOpen H := isOpen_iff_mem_nhds.mpr fun x h =>
    (b.eventually_extendsChange k e x).mono fun _ r => ExtendsChange.trans h r
  have v : IsOpen Hᶜ := isOpen_iff_mem_nhds.mpr fun x h =>
    (b.eventually_extendsChange k e x).mono fun _ r g => h (ExtendsChange.trans g r.symm)
  have a : IsClopen H := ⟨isOpen_compl_iff.mp v, u⟩
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t,
          (b.eventually_extendsChange k e t).self_of_nhds⟩).ge
    trivial : s ∈ H)

end ChartFamily

end

end OAI.Geometry.Skein.SeparatingCut
