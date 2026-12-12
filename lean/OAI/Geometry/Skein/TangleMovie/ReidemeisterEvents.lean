import OAI.Geometry.Skein.TangleMovie.SurfaceJets

/-!
A generic projection has Morse points and the three Reidemeister events. The cusp and transversality
conditions isolate the corresponding singularities.
-/

/-! ## Elementary movies -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

/-- Gradient in patch coordinates. Morse tests take its derivative. -/
def partials (f : TransversePlane → ℝ) (w : TransversePlane) : TransversePlane := (d₁ f w, d₂ f w)

def Cusp (f : TransversePlane → TransversePlane) (w : TransversePlane) : Prop :=
  det (d₂ (d₂ f) w) (d₂ (d₂ (d₂ f)) w) ≠ 0 ∧
  det (d₂ (d₂ f) w) (d₁ (d₂ f) w) ≠ 0

/-- Equations for a tangency. -/
def tangencySystem (f g : TransversePlane → TransversePlane) (z : SpaceTime) :
    TransversePlane × TransversePlane :=
  (f (z.1, z.2.1) - g (z.1, z.2.2.1),
   d₂ f (z.1, z.2.1) - z.2.2.2 • d₂ g (z.1, z.2.2.1))

/-- Equations for a triple point. -/
def tripleSystem (f g h : TransversePlane → TransversePlane) (z : SpaceTime) :
    TransversePlane × TransversePlane :=
  (f (z.1, z.2.1) - g (z.1, z.2.2.1),
   f (z.1, z.2.1) - h (z.1, z.2.2.2))

variable (W : FramedSurface)

def MorsePoint (p : SpaceTime) : Prop :=
  Transverse (W.conormal p) planeProjection ∧
    ∃ (c : GenericProjection.SurfaceChart W) (w : TransversePlane), w ∈ c.domain ∧
      c.parametrization w = p ∧
      Injective (fderiv ℝ (partials c.time) w)

def ReidemeisterI (p : SpaceTime) : Prop :=
  ∃ (c : GenericProjection.SurfaceChart W) (w : TransversePlane), c.Timed ∧ w ∈ c.domain ∧
    c.parametrization w = p ∧ Cusp c.projection w

def ReidemeisterII (p q : SpaceTime) : Prop :=
  ∃ (c d : GenericProjection.SurfaceChart W) (t u v r : ℝ), c.Timed ∧ d.Timed ∧
    (t, u) ∈ c.domain ∧ (t, v) ∈ d.domain ∧ c.parametrization (t, u) = p ∧
      d.parametrization (t, v) = q ∧
    d₂ c.projection (t, u) = r • d₂ d.projection (t, v) ∧
    Injective (fderiv ℝ (tangencySystem c.projection d.projection) (t, u, v, r))

def ReidemeisterIII (p q r : SpaceTime) : Prop :=
  ∃ (c d e : GenericProjection.SurfaceChart W) (t u v w : ℝ), c.Timed ∧ d.Timed ∧ e.Timed ∧
    (t, u) ∈ c.domain ∧ (t, v) ∈ d.domain ∧ (t, w) ∈ e.domain ∧
    c.parametrization (t, u) = p ∧ d.parametrization (t, v) = q ∧ e.parametrization (t, w) = r ∧
    Injective (fderiv ℝ (tripleSystem c.projection d.projection e.projection) (t, u, v, w))

def Coincide (p q : SpaceTime) : Prop := p ≠ q ∧ projectedEvent p = projectedEvent q

def Tangent (p q : SpaceTime) : Prop :=
  det (projectedTangent (W.conormal p)) (projectedTangent (W.conormal q)) = 0

structure GenericEvents (K : Set SpaceTime) : Prop where
  morse (p : SpaceTime) (hp : p ∈ K) : TimeCritical (W.conormal p) → MorsePoint W p
  cusp (p : SpaceTime) (hp : p ∈ K) : projectedTangent (W.conormal p) = 0 → ¬ TimeCritical (W.conormal p) → ReidemeisterI W p
  immersed_at_crossing (p : SpaceTime) (hp : p ∈ K) (q : SpaceTime) (hq : q ∈ K) (d : Coincide p q) :
    projectedTangent (W.conormal p) ≠ 0
  tangency (p : SpaceTime) (hp : p ∈ K) (q : SpaceTime) (hq : q ∈ K) (d : Coincide p q) (t : Tangent W p q) :
    ReidemeisterII W p q
  triple (p : SpaceTime) (hp : p ∈ K) (q : SpaceTime) (hq : q ∈ K) (r : SpaceTime) (hr : r ∈ K)
    (d : Coincide p q) (e : Coincide p r) (n : q ≠ r) : ¬ Tangent W p q ∧ ReidemeisterIII W p q r
  no_quadruple (p : SpaceTime) (hp : p ∈ K) (q : SpaceTime) (hq : q ∈ K) (r : SpaceTime) (hr : r ∈ K)
    (d : Coincide p q) (e : Coincide p r) (n : q ≠ r) (s : SpaceTime) (hs : s ∈ K) (f : Coincide p s) : s = q ∨ s = r

def events (K : Set SpaceTime) : Set Space :=
  projectedEvent '' {p∈K | projectedTangent (W.conormal p) = 0 ∨
    (∃ q ∈ K, Coincide p q ∧ Tangent W p q) ∨
    (∃ q ∈ K, ∃ r ∈ K, Coincide p q ∧ Coincide p r ∧ q ≠ r)}

def Elementary (a b l r : ℝ) : Prop :=
  GenericEvents W (W.rectangle a b l r) ∧ (events W (W.rectangle a b l r)).Subsingleton

variable {W} {K H : Set SpaceTime}

lemma GenericEvents.mono (c : GenericEvents W K) (h : H ⊆ K) : GenericEvents W H where
  morse _ x := c.morse _ (h x)
  cusp _ x := c.cusp _ (h x)
  immersed_at_crossing _ x _ y := c.immersed_at_crossing _ (h x) _ (h y)
  tangency _ x _ y := c.tangency _ (h x) _ (h y)
  triple _ x _ y _ z := c.triple _ (h x) _ (h y) _ (h z)
  no_quadruple _ x _ y _ z d e n _ w := c.no_quadruple _ (h x) _ (h y) _ (h z) d e n _ (h w)

lemma events_mono (h : H ⊆ K) : events W H ⊆ events W K := by
  apply image_mono
  rintro p ⟨m, u⟩; refine ⟨h m, ?_⟩
  rcases u with a|⟨_,j,t⟩|⟨_,j,_,k,t⟩
  · exact .inl a
  · exact .inr (.inl ⟨_, h j, t⟩)
  · exact .inr (.inr ⟨_, h j, _, h k, t⟩)

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Isolating degeneracies of the movie -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

lemma finite_of_isolated {X : Type} [TopologicalSpace X] {B K : Set X}
    (c : IsCompact K) (d : ∀ p ∈ K, ∀ᶠ w in 𝓝 p, w ∈ B → w = p) :
    (B ∩ K).Finite := by
  obtain ⟨t,_,e⟩:=c.elim_nhds_subcover (fun x=>{w|w∈B → w=x}) d
  refine t.finite_toSet.subset fun w h => ?_
  obtain ⟨x, u, b⟩ := mem_iUnion₂.mp (e h.2)
  rw [b h.1];exact u

lemma countable_of_isolated {X : Type} [TopologicalSpace X] [SecondCountableTopology X] {B : Set X}
    (d : ∀ p ∈ B, ∀ᶠ w in 𝓝 p, w ∈ B → w = p) :
    B.Countable := by
  obtain ⟨I,i,k⟩:=countable_cover_nhds (fun x:B=>show Subtype.val ⁻¹' {y | y∈B → y=x.val}∈𝓝 x from
      continuous_subtype_val.continuousAt (d _ x.2))
  refine (i.image Subtype.val).mono fun x m => ?_
  obtain ⟨w, e, z⟩ := mem_iUnion₂.mp (show (⟨x, m⟩ : B) ∈ _ from
    Eq.mpr (congrArg ((⟨x, m⟩ : B)∈·) k) trivial)
  exact ⟨w, e, (z m).symm⟩

lemma isolated_fiber {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {x : E} {f : E→F}
    (c : ContDiffAt ℝ ∞ f x) (d : Injective (fderiv ℝ f x)) :
    ∀ᶠ w in 𝓝 x, f w = f x → w = x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ _
  obtain ⟨g, h⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr d)
  let φ := g.toContinuousLinearMap
  have r := φ.contDiff.comp_contDiffAt _ c
  have e : HasFDerivAt (φ ∘ f) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x := by
    have := φ.hasFDerivAt.comp x (c.differentiableAt (by simp)).hasFDerivAt
    convert this
    ext x
    exact congrArg (fun g : E→ₗ[ℝ]E => g x) h.symm
  let i : OpenPartialHomeomorph E E := r.toOpenPartialHomeomorph _ e (by simp)
  have b : x ∈ i.source := r.mem_toOpenPartialHomeomorph_source e (by simp)
  exact (i.open_source.eventually_mem b).mono fun _ j l => i.injOn j b (congrArg φ l)

lemma contDiffAt_partials {f : TransversePlane→ℝ} {q : TransversePlane} (e : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (partials f) q :=
  (smoothAt_dAlong_single e).prodMk (smoothAt_dAlong_single e)

variable {W : FramedSurface} {p : SpaceTime}

lemma timeCritical_iff_partials (c : GenericProjection.SurfaceChart W) {v : TransversePlane}
    (e : v ∈ c.domain) :
    TimeCritical (W.conormal (c.parametrization v)) ↔ partials c.time v = 0 :=
  by rw [Prod.ext_iff];exact c.timeCritical_iff e

lemma isolated_of_morse {W : FramedSurface} {p : SpaceTime}
    (h : TimeCritical (W.conormal p))
    (m : ∃ (c : GenericProjection.SurfaceChart W) (w : TransversePlane), w ∈ c.domain ∧
        c.parametrization w = p ∧
      Injective (fderiv ℝ (partials c.time) w)) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → TimeCritical (W.conormal q) → q = p := by
  obtain ⟨c, v, e, rfl, i⟩ := m
  apply c.eventually_of_chart e
  exact (isolated_fiber (contDiffAt_partials (c.smooth_time e)) i).mono fun _ k d y =>
    congrArg c.parametrization (k (((timeCritical_iff_partials c d).mp y).trans ((timeCritical_iff_partials c e).mp h).symm))

lemma RegularPoint.eventually_timeRegular (a : RegularPoint W p)
    (h : ¬ TimeCritical (W.conormal p)) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → ¬ TimeCritical (W.conormal q) := by
  obtain ⟨s, d⟩ := exists_timed_projection a.rank h
  obtain ⟨c, e, m, y⟩ := a.exists_chart d
  have u : c.Timed :=
    fun v i => congrArg Prod.fst (show (dt.prod s) (c.parametrization v) =
        v from y ▸ c.left_inv _ i)
  exact m ▸ c.eventually_of_chart (f := fun q => ¬ TimeCritical (W.conormal q)) e
    (Eventually.of_forall
    fun _ g => u.time_regular g)

lemma RegularPoint.exists_smooth_tangent (a : RegularPoint W p) :
    ∃ f : SpaceTime → TransversePlane, SmoothNear f p ∧ ∀ᶠ q in 𝓝 p, q ∈ W.support →
      projectedTangent (W.conormal q) = f q := by
  obtain ⟨g, h, k⟩ := a.localEquation
  refine ⟨fun w => projectedTangent (fderiv ℝ g w), h.mono ?_,
     k.mono fun _ d e => congrArg projectedTangent (d.2 e).symm⟩
  intro q c
  have e : ContDiffAt ℝ ∞ (fun x => sliceFrame (fderiv ℝ g x)) q :=
    (c.fderiv_right le_rfl).clm_comp contDiffAt_const
  refine (vx_contDiff e).prodMk ?_
  dsimp [sliceTangent, tangent, vy, det];fun_prop

lemma RegularPoint.eventually_tangent (a : RegularPoint W p) {F : TransversePlane→Prop}
    (d : ∀ᶠ b in 𝓝 (projectedTangent (W.conormal p)), F b) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → F (projectedTangent (W.conormal q)) := by
  obtain ⟨g, h, k⟩ := a.exists_smooth_tangent
  rw [k.self_of_nhds a.mem] at d
  exact ((h.self_of_nhds.continuousAt.eventually d).and k).mono
    fun _ l j => l.2 j ▸ l.1

lemma SurfaceChart.transverse_of_linear (c : GenericProjection.SurfaceChart W) {L : SurfaceFrame}
    (k : c.coord = L)
    {v : TransversePlane} (i : v ∈ c.domain) : Transverse (W.conormal (c.parametrization v)) L := by
  rw [c.transverse_iff i, fderiv_comp _ L.differentiableAt
     ((c.smooth_parametrization _ i).differentiableAt (by simp)), ←k]
  intro x y h
  exact (c.deriv_left_inv i _).symm.trans (h.trans (c.deriv_left_inv i _))

lemma RegularPoint.eventually_transverse (a : RegularPoint W p) {L : SurfaceFrame}
    (h : Transverse (W.conormal p) L) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → Transverse (W.conormal q) L ∧ Surjective (W.conormal q) := by
  obtain ⟨c, e, y, k⟩ := a.exists_chart h
  exact y ▸ c.eventually_of_chart (f := fun q => Transverse (W.conormal q) L ∧
      Surjective (W.conormal q)) e
    (Eventually.of_forall fun _ i => ⟨c.transverse_of_linear k i, c.rank _ i⟩)

lemma timeCritical_of_zero_tangent {f : SurfaceFrame} (h : Surjective f)
    (k : Transverse f planeProjection)
    (u : projectedTangent f = 0) : TimeCritical f :=
  (timeCritical_iff h).mpr (k _ (tangent_mem_ker (sliceFrame f)) u)

lemma injective_of_det_ne_zero (s : TransversePlane→L[ℝ]TransversePlane)
    (e : det (s (1, 0)) (s (0, 1)) ≠ 0) : Injective s := by
  intro u v h
  rw [map_plane_eq, map_plane_eq _ v] at h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  simp at h₁ h₂
  apply Prod.ext <;> apply mul_right_cancel₀ e <;> unfold det
  · linear_combination (s (0, 1)).2 * h₁ - (s (0, 1)).1 * h₂
  · linear_combination (s (1, 0)).1 * h₂ - (s (1, 0)).2 * h₁

lemma det_antisymm (a b : TransversePlane) : det a b = -det b a := by unfold det;ring

@[simp] lemma det_self (a : TransversePlane) : det a a = 0 := by unfold det;ring

@[simp] lemma det_zero_left (a : TransversePlane) : det 0 a = 0 := by simp [det]

lemma det_smul_left (k : ℝ) (a b : TransversePlane) : det (k•a) b = k*det a b := by simp [det];ring

lemma det_smul_right (k : ℝ) (a b : TransversePlane) : det a (k•b) = k*det a b := by simp [det];ring

lemma smul_of_det_zero {a b : TransversePlane} (h : det a b = 0) (e : b ≠ 0) :
    ∃ k : ℝ, a = k • b := by
  by_cases x : b.1 = 0
  · have v : b.2 ≠ 0 := fun y => e (Prod.ext x y)
    exact ⟨a.2/b.2, Prod.ext (by simpa [x, det, v] using h)
       (div_mul_cancel₀ _ v).symm⟩
  exact ⟨a.1/b.1, Prod.ext (div_mul_cancel₀ _ x).symm
    (by field_simp [smul_eq_mul]; simp [det] at *; field_simp;linear_combination -h)⟩

lemma ReidemeisterI.isolated (s : ReidemeisterI W p) (z : projectedTangent (W.conormal p) = 0) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → projectedTangent (W.conormal q) = 0 → q = p := by
  obtain ⟨c, v, t, i, rfl, e⟩ := s
  have inj := injective_of_det_ne_zero (fderiv ℝ (d₂ c.projection) v)
    (ne_of_eq_of_ne (det_antisymm _ _) (neg_ne_zero.mpr e.2))
  apply c.eventually_of_chart i
  filter_upwards [isolated_fiber (smoothAt_dAlong_single (c.smooth_projection i)) inj] with y d h u
  obtain ⟨_, r, g⟩ := t.projectedTangent_eq_smul h
  obtain ⟨_, r', g'⟩ := t.projectedTangent_eq_smul i
  exact congrArg c.parametrization (d ((smul_eq_zero.mp (g.symm.trans u)|>.resolve_left r).trans
    (smul_eq_zero.mp (g'.symm.trans z)|>.resolve_left r').symm))

variable {K : Set SpaceTime}

lemma GenericEvents.zero_tangent_isolated (c : GenericEvents W K) (hp : p ∈ K)
    (a : RegularPoint W p) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → projectedTangent (W.conormal q) = 0 → q = p := by
  by_cases d : TimeCritical (W.conormal p)
  · have e := c.morse p hp d
    filter_upwards [a.eventually_transverse e.1, isolated_of_morse d e.2] with q h k i v
    exact k i (timeCritical_of_zero_tangent (h i).2 (h i).1 v)
  by_cases b : projectedTangent (W.conormal p) = 0
  · exact (c.cusp p hp b d).isolated b
  exact (a.eventually_tangent (eventually_ne_nhds b)).mono fun _ y u e => (y u e).elim

lemma GenericEvents.finite_zero_tangents (c : GenericEvents W K) (a : ∀p ∈ K, RegularPoint W p)
    (h : IsCompact K) :
    {p∈K | projectedTangent (W.conormal p)=0}.Finite :=
  (finite_of_isolated (B:={p | p∈W.support ∧ projectedTangent (W.conormal p)=0}) h (fun p e=>
      (c.zero_tangent_isolated e (a p e)).mono fun _ j k => j k.1 k.2)).subset fun _ w =>
      ⟨⟨(a _ w.1).mem, w.2⟩, w.1⟩

lemma RegularPoint.locally_injective (a : RegularPoint W p)
    (h : Transverse (W.conormal p) planeProjection ∨ projectedTangent (W.conormal p) ≠ 0) :
    ∀ᶠ q in 𝓝 (p, p), q.1 ∈ W.support→q.2 ∈ W.support→¬Coincide q.1 q.2 := by
  obtain ⟨s, e, t⟩ :
      ∃ s : SurfaceFrame, Transverse (W.conormal p) s ∧ ∀ x y, projectedEvent x =
        projectedEvent y→s x = s y := by
    rcases h with d|g
    · exact ⟨planeProjection, d, fun _ _ h => congrArg Prod.snd h⟩
    by_cases j : (projectedTangent (W.conormal p)).1 = 0
    · exact ⟨timeY, transverse_timeX (m := (.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (.snd ℝ ℝ TransversePlane))) (fun y => g (Prod.ext j y)), fun _ _ h =>
        congrArg (fun z : Space => (z.1, z.2.2)) h⟩
    exact ⟨timeX, transverse_timeX (m := .fst ℝ ℝ TransversePlane) j, fun _ _ h =>
      congrArg (fun z : Space => (z.1, z.2.1)) h⟩
  obtain ⟨c, u, b, r⟩ := a.exists_chart e
  have j := c.eventually_right_inv _ u; rw [b, r] at j
  filter_upwards [continuousAt_fst.eventually j, continuousAt_snd.eventually j] with q k d v w i
  exact i.1 ((k v).symm.trans ((congrArg c.parametrization (t _ _ i.2)).trans (d w)))

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Limits of multiple points -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Metric

variable {W : FramedSurface} (c : GenericProjection.SurfaceChart W) {t : ℝ}
variable {a b : ℝ}

lemma exists_d₂_eq_zero (ab : a < b) {f : TransversePlane→TransversePlane}
    (h : ∀w ∈ Icc a b, ContDiffAt ℝ ∞ f (t, w))
    (L : TransversePlane→L[ℝ]ℝ) (d : L (f (t, a)) = L (f (t, b))) :
    ∃ u ∈ Ioo a b, L (d₂ f (t, u)) = 0 := by
  have e (x) (i : x ∈ Icc a b) :
      HasDerivAt (fun s => L (f (t, s))) (L (d₂ f (t, x))) x :=
    (L.hasFDerivAt.comp x (f := fun s => f (t, s))
      (((h x i).differentiableAt (by simp)).hasFDerivAt.comp x
       (f := fun s => (t, s)) ((hasFDerivAt_const _ x).prodMk (hasFDerivAt_id x)))).hasDerivAt
  exact exists_hasDerivAt_eq_zero ab
    (fun _ i => (e _ i).continuousAt.continuousWithinAt) d (fun _ i => e _ (Ioo_subset_Icc_self i))

structure ConvexCusp (c : GenericProjection.SurfaceChart W) (t : ℝ) (U : Set ℝ) : Prop where
  ordConnected : OrdConnected U
  mem (u : ℝ) (m : u ∈ U) : (t, u) ∈ c.domain
  exists_projection : ∃ L : TransversePlane→L[ℝ]ℝ, ∀ u ∈ U, L (d₂ (d₂ c.projection) (t, u)) ≠ 0
  transverse_derivatives : ∀ i ∈ U, ∀j ∈ U, det (d₂ (d₂ c.projection) (t, i)) (d₂ (d₂ (d₂ c.projection)) (t, j)) ≠ 0

namespace ConvexCusp
variable {c} {U : Set ℝ} (k : ConvexCusp c t U)
include k

lemma smooth_between (u : a ∈ U) (v : b ∈ U) :
    ∀ w ∈ Icc a b, ContDiffAt ℝ ∞ c.projection (t, w) :=
  fun _ h => c.smooth_projection (k.mem _ (k.ordConnected.out u v h))

lemma no_triple {z} (u : a ∈ U) (v : b ∈ U) (w : z ∈ U) (d : a < b) (e : b < z)
    (h : c.projection (t, a) = c.projection (t, b)) (y : c.projection (t, b) =
        c.projection (t, z)) : False := by
  obtain ⟨L, m⟩ := k.exists_projection
  obtain ⟨p, g, r⟩ := exists_d₂_eq_zero d (k.smooth_between u v) L (congrArg L h)
  obtain ⟨q, l, s⟩ := exists_d₂_eq_zero e (k.smooth_between v w) L (congrArg L y)
  have ip := k.ordConnected.out u v (Ioo_subset_Icc_self g)
  have iq := k.ordConnected.out v w (Ioo_subset_Icc_self l)
  obtain ⟨x, i, b⟩ := exists_d₂_eq_zero (g.2.trans l.1)
    (fun _ t => smoothAt_dAlong_single (k.smooth_between ip iq _ t)) L (r.trans s.symm)
  exact m _ (k.ordConnected.out ip iq (Ioo_subset_Icc_self i)) b

lemma no_tangency (u : a ∈ U) (v : b ∈ U) (d : a < b) (h : c.projection (t, a) =
      c.projection (t, b))
    (L : TransversePlane→L[ℝ]ℝ) (n : L ≠ 0) (x : L (d₂ c.projection (t, a)) = 0)
      (y : L (d₂ c.projection (t, b)) = 0) :
    False := by
  obtain ⟨p, g, r⟩ := exists_d₂_eq_zero d (k.smooth_between u v) L (congrArg L h)
  have ip := k.ordConnected.out u v (Ioo_subset_Icc_self g)
  obtain ⟨q, j, s⟩ :=
    exists_d₂_eq_zero g.1 (fun _ t => smoothAt_dAlong_single (k.smooth_between u ip _ t)) L
      (x.trans r.symm)
  obtain ⟨e, o, b⟩ :=
    exists_d₂_eq_zero g.2 (fun _ t => smoothAt_dAlong_single (k.smooth_between ip v _ t)) L
      (r.trans y.symm)
  have iq := k.ordConnected.out u ip (Ioo_subset_Icc_self j)
  have ie := k.ordConnected.out ip v (Ioo_subset_Icc_self o)
  obtain ⟨w, z, m⟩ := exists_d₂_eq_zero (j.2.trans o.1)
    (fun _ t => smoothAt_dAlong_single (smoothAt_dAlong_single (k.smooth_between iq ie _ t))) L (s.trans b.symm)
  have kill : ∀ {a b : TransversePlane}, L a = 0 → L b = 0 → det a b ≠ 0 → False := by
    intro a b i j g
    apply n
    have X := map_plane_eq L a
    have Y := map_plane_eq L b
    rw [i] at X;rw [j] at Y
    have R : L (1, 0) = 0 := by
      apply mul_left_cancel₀ g
      unfold det
      simp at X Y
      linear_combination a.2 * Y - b.2 * X
    have S : L (0, 1) = 0 := by
      apply mul_left_cancel₀ g
      unfold det
      simp at X Y
      linear_combination b.1 * X - a.1 * Y
    ext
    exact R
    exact S
  exact kill s m (k.transverse_derivatives _ iq _ (k.ordConnected.out iq ie
        (Ioo_subset_Icc_self z)))

end ConvexCusp

lemma eventually_convexCusp {p : TransversePlane} (u : p ∈ c.domain) (d : Cusp c.projection p) :
    ∃ A∈𝓝 p.1, ∃B∈𝓝 p.2, ∀t ∈ A, ConvexCusp c t B := by
  obtain ⟨L, h⟩ : ∃L : TransversePlane→L[ℝ]ℝ, L (d₂ (d₂ c.projection) p) ≠ 0 := by
    by_contra! a
    have k : d₂ (d₂ c.projection) p = 0 := Prod.ext (a (.fst ℝ ℝ ℝ)) (a (.snd ℝ ℝ ℝ))
    exact d.2 (k.symm ▸ det_zero_left _)
  have b :=
    ((smoothAt_dAlong_single (q := (0, 1)) (smoothAt_dAlong_single (q := (0, 1))
            (c.smooth_projection u))).continuousAt)
  have l :
      ContinuousAt (fun z : TransversePlane × TransversePlane => det (d₂ (d₂ c.projection) z.1)
          (d₂ (d₂ (d₂ c.projection)) z.2)) (p, p) := by
    have r :
        ContinuousAt (fun z : TransversePlane × TransversePlane => d₂ (d₂ c.projection) z.1)
          (p, p) :=
      b.comp (x := (p, p)) (g := d₂ (d₂ c.projection)) continuousAt_fst
    have s :
        ContinuousAt (fun z : TransversePlane × TransversePlane => d₂ (d₂ (d₂ c.projection)) z.2)
          (p, p) :=
      (smoothAt_dAlong_single (q := (0, 1)) (smoothAt_dAlong_single (q := (0, 1)) (smoothAt_dAlong_single (q := (0, 1)) (c.smooth_projection u)))).continuousAt.comp (x := (p, p)) (g := d₂ (d₂ (d₂ c.projection))) continuousAt_snd
    exact (r.fst.mul s.snd).sub (r.snd.mul s.fst)
  obtain ⟨D, e, E, f, m⟩ := mem_nhds_prod_iff.mp (l.eventually (eventually_ne_nhds d.1))
  obtain ⟨A, a, B, y, k⟩ := mem_nhds_prod_iff.mp (show _∈𝓝 (p.1, p.2) from inter_mem (inter_mem e f)
      (inter_mem (c.isOpen_domain.mem_nhds u)
        ((L.continuous.continuousAt.comp b).eventually (eventually_ne_nhds h))))
  obtain ⟨r, j, n⟩ := Metric.mem_nhds_iff.mp y
  refine ⟨_, a, ball p.2 r, ball_mem_nhds _ j, fun t i => ?_⟩
  have q := fun x (l : x ∈ ball p.2 r) => k (show (t, x) ∈ _ from ⟨i, n l⟩)
  exact ⟨Real.ball_eq_Ioo _ _ ▸ ordConnected_Ioo, fun _ m => (q _ m).2.1,
      ⟨L, fun _ m => (q _ m).2.2⟩, fun _ y _ z =>
      m (show ((t, _), (t, _)) ∈ _ from ⟨(q _ y).1.1, (q _ z).1.2⟩)⟩

def normal (q : TransversePlane) : TransversePlane→L[ℝ]ℝ :=
  q.1 • .snd ℝ ℝ ℝ - q.2 • .fst ℝ ℝ ℝ

lemma normal_ne_zero (p : TransversePlane) (e : p ≠ 0) : normal p ≠ 0 := by
  intro n
  exact e (Prod.ext
    (by simpa [normal] using DFunLike.congr_fun n (0, 1))
    (by simpa [normal] using DFunLike.congr_fun n (1,0)))

variable {p : SpaceTime}

lemma ReidemeisterI.not_tangent (h : ReidemeisterI W p) :
    ∀ᶠ z in 𝓝 (p, p), z.1 ∈ W.support→z.2 ∈ W.support→ projectedTangent (W.conormal z.1) ≠
      0→Coincide z.1 z.2→¬Tangent W z.1 z.2 := by
  obtain ⟨c, w, t, e, rfl, k⟩ := h
  obtain ⟨A, x, B, y, j⟩ := eventually_convexCusp c e k
  have g : Tendsto c.coord (𝓝 (c.parametrization w)) (𝓝 (w.1, w.2)) :=
    (c.smooth_coord _ e).continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds (c.left_inv _ e)))
  have f :
      ∀ᶠ z in 𝓝 (c.parametrization w), z ∈ W.support → ∃ t ∈ A, ∃ u ∈ B, c.parametrization (t, u) =
        z :=
    ((g.eventually (prod_mem_nhds x y)).and (c.eventually_right_inv _ e)).mono
      fun _ l v => ⟨_, l.1.1, _, l.1.2, l.2 v⟩
  filter_upwards [continuousAt_fst.eventually f, continuousAt_snd.eventually f]
  rintro ⟨a, b⟩ u v d h
  obtain ⟨s, i, a, x, rfl⟩ := u d
  obtain ⟨r, l, b, y, rfl⟩ := v h
  intro n g z
  have m := j s i
  have : s = r := (t _ (m.mem _ x)).symm.trans
      ((congrArg Prod.fst g.2).trans (t _ ((j r l).mem _ y)))
  subst r
  have e : c.projection (s, a) = c.projection (s, b) := congrArg Prod.snd g.2
  let L := normal (projectedTangent (W.conormal (c.parametrization (s, a))))
  obtain ⟨α, u, w₁⟩ := t.projectedTangent_eq_smul (m.mem _ x)
  obtain ⟨β, v, w₂⟩ := t.projectedTangent_eq_smul (m.mem _ y)
  have d₁ : L (d₂ c.projection (s, a)) = 0 := by
    have p : L (projectedTangent (W.conormal (c.parametrization (s, a)))) = 0 := det_self _
    rw [w₁, map_smul] at p
    exact smul_eq_zero.mp p|>.resolve_left u
  have d₂ : L (d₂ c.projection (s, b)) = 0 := by
    have p : L (projectedTangent (W.conormal (c.parametrization (s, b)))) = 0 := z
    rw [w₂, map_smul] at p
    exact smul_eq_zero.mp p|>.resolve_left v
  rcases lt_or_gt_of_ne (show a≠b from fun h=>g.1 (congrArg (fun k=>c.parametrization (s,k)) h)) with a|b
  exacts [m.no_tangency x y a e L (normal_ne_zero _ n) d₁ d₂, m.no_tangency y x b e.symm L (normal_ne_zero _ n) d₂ d₁]

lemma ReidemeisterI.not_triple (h : ReidemeisterI W p) :
    ∀ᶠ z in 𝓝 (p, p, p), z.1 ∈ W.support → z.2.1 ∈ W.support → z.2.2 ∈ W.support →
      Coincide z.1 z.2.1 → Coincide z.1 z.2.2 → z.2.1 = z.2.2 := by
  obtain ⟨c, w, t, e, rfl, k⟩ := h
  obtain ⟨A, x, B, y, j⟩ := eventually_convexCusp c e k
  have g : Tendsto c.coord (𝓝 (c.parametrization w)) (𝓝 (w.1, w.2)) :=
    (c.smooth_coord _ e).continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds (c.left_inv _ e)))
  have f :
      ∀ᶠ z in 𝓝 (c.parametrization w), z ∈ W.support → ∃ t ∈ A, ∃ u ∈ B, c.parametrization (t, u) =
        z :=
    ((g.eventually (prod_mem_nhds x y)).and (c.eventually_right_inv _ e)).mono
      fun _ l v => ⟨_, l.1.1, _, l.1.2, l.2 v⟩
  filter_upwards [continuousAt_fst.eventually f, continuousAt_snd.fst.eventually f,
     continuousAt_snd.snd.eventually f]
  rintro ⟨x, y, z⟩ u v w d h k
  obtain ⟨s, i, x, a, rfl⟩ := u d
  obtain ⟨r, l, y, b, rfl⟩ := v h
  obtain ⟨q, o, z, e, rfl⟩ := w k
  intro n g
  have m := j s i
  have : s = r := (t _ (m.mem _ a)).symm.trans
      ((congrArg Prod.fst n.2).trans (t _ ((j r l).mem _ b)))
  have : s = q := (t _ (m.mem _ a)).symm.trans
      ((congrArg Prod.fst g.2).trans (t _ ((j q o).mem _ e)))
  subst r;subst q
  clear * - n g a b e m
  by_contra zne
  have xy : x ≠ y := fun h => n.1 (congrArg (fun k => c.parametrization (s, k)) h)
  have xz : x ≠ z := fun h => g.1 (congrArg (fun k => c.parametrization (s, k)) h)
  have yz : y ≠ z := fun h => zne (congrArg (fun k => c.parametrization (s, k)) h)
  have i : c.projection (s, x) = c.projection (s, y) := congrArg Prod.snd n.2
  have j : c.projection (s, x) = c.projection (s, z) := congrArg Prod.snd g.2
  have k := i.symm.trans j
  rcases lt_or_gt_of_ne yz with d|d
  · rcases lt_or_gt_of_ne xy with u|u
    · exact m.no_triple a b e u d i k
    rcases lt_or_gt_of_ne xz with v|v
    · exact m.no_triple b a e u v i.symm j
    exact m.no_triple b e a d v k j.symm
  rcases lt_or_gt_of_ne xz with u|u
  · exact m.no_triple a e b u d j k.symm
  rcases lt_or_gt_of_ne xy with v|v
  · exact m.no_triple e a b u v j.symm i
  exact m.no_triple e b a d v k.symm i.symm

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
