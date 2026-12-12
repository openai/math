import OAI.Geometry.ExoticSphere.PageFibration.NodeFlow
import OAI.Geometry.ExoticSphere.Western.EssentialClosures
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability

/-!
Opposite angular motions join the two colors of return arcs with controlled total winding.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts
open scoped _root_.Topology ContDiff

private abbrev Cyl := Manifold.Surface.smoothCircle.prod R

private def zone : Set (Circle × ℝ) :=
  univ ×ˢ Icc (-(1/2)) (1/2)

private lemma compact_zone : IsCompact zone := isCompact_univ.prod isCompact_Icc

/-- One-frame extension of the desired angular velocities. -/
private lemma exists_smooth_angularExtension {n} (X V : ℝ → Fin n → ℝ)
    (rack : ∀ s, OrderedLifts (X s)) (ct : ∀ i, Continuous (fun s => X s i))
    (sm : ∀ i, ContDiff ℝ ∞ (fun s => V s i))
    (small : ∀ s ∉ Icc (-(1/2)) (1/2), ∀ i, V s i = 0) :
    ∃ v : Circle × ℝ → ℝ, (∀ p, SmoothAt Cyl R v p) ∧
      (∀ p ∉ zone, v p = 0) ∧ ∀ s i, v (spin (X s i), s) = V s i := by
  let : T2Space Cyl.X := inferInstanceAs (T2Space (Circle × ℝ))
  let : SecondCountableTopology Cyl.X :=
    inferInstanceAs (SecondCountableTopology (Circle × ℝ))
  let cons (p : Circle × ℝ) := {r : ℝ |
     (p ∉ zone → r = 0) ∧ (∀ i, spin (X p.2 i) = p.1 → r = V p.2 i)}
  suffices out : ∃ v : Circle × ℝ → ℝ, (∀ p, SmoothAt Cyl R v p) ∧
      ∀ p ∈ univ, v p ∈ cons p by
    obtain ⟨v, s, h⟩ := out
    exact ⟨v, s, fun p => (h p trivial).1, fun _ i => (h _ trivial).2 i rfl⟩
  apply convex_constraints Cyl (n := 2) (k := 1) (by simp) isClosed_univ cons
  · rintro p _ r hr r' hr' a b _ _ e
    constructor
    · intro z; rw [hr.1 z, hr'.1 z]; simp
    · intro i z; rw [hr.2 i z, hr'.2 i z, ← add_smul, e, one_smul]
  · intro p _
    have near : ∀ᶠ q : Circle × ℝ in 𝓝[univ] p, ∀ i, spin (X q.2 i) = q.1 →
        spin (X p.2 i) = p.1 := by
      rw [nhdsWithin_univ, eventually_all]
      intro i
      by_cases eq : spin (X p.2 i) = p.1
      · exact Eventually.of_forall fun _ _ => eq
      have closed : IsClosed {q : Circle × ℝ | spin (X q.2 i) = q.1} :=
        isClosed_eq (spin_continuous.comp ((ct i).comp continuous_snd)) continuous_fst
      filter_upwards [closed.isOpen_compl.mem_nhds eq] with q away
      exact fun hit => (away hit).elim
    by_cases h : ∃ i, spin (X p.2 i) = p.1
    · obtain ⟨i, eq⟩ := h
      have hsmooth : SmoothAt R R (fun s => V s i) p.2 := smoothAt_of_global (sm i).contMDiff _
      refine ⟨_, (hsmooth.comp smoothAt_snd).smoothGermWithin, ?_⟩
      filter_upwards [near] with q near
      refine ⟨fun z => small q.2 (fun m => z ⟨trivial, m⟩) i, ?_⟩
      intro j hit
      have same : i = j := (rack _).inj (eq.trans (near j hit).symm)
      subst j; rfl
    · refine ⟨_, (smoothAt_const (0 : ℝ) (B := R)).smoothGermWithin, ?_⟩
      filter_upwards [near] with q near
      exact ⟨fun _ => rfl, fun j hit => (h ⟨j, near j hit⟩).elim⟩

private lemma eventually_isotopic_of_compactSupport {n} (A : OpenManifold n) [T2Space A.X]
    (f : ℝ × A.X → A.X) (hsmooth : ∀ p, SmoothAt (R.prod A) A f p)
    (base : ∀ x, f (0, x) = x)
    {K : Set A.X} (cmp : IsCompact K)
    (fixed : ∀ t, ∀ x ∉ K, f (t, x) = x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ r : CompactIsotopy A, r.Within K ∧ ∀ x, r.f 1 x = f (t, x) := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∃ g : Diffeo A A, ∀ x, g x = f (t, x) := by
    rw [← nhdsWithin_univ (0 : ℝ)]
    exact diffeoNearId_open (P := R) (mem_univ _)
      (fun _ => (hsmooth _).smoothGermWithin) base cmp (Eventually.of_forall fixed)
  obtain ⟨ε, hε, u⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  let speed (s : ℝ) := Real.smoothTransition s * t
  have close (s) : dist (speed s) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  choose g hg using fun s => u (close s)
  have supp s : EqOn (g s) id Kᶜ :=
    fun _ hx => (hg s _).trans (fixed _ _ hx)
  have path : ∀ p, SmoothAt (R.prod A) A (fun z => g z.1 z.2) p := by
    intro p
    have eq : (fun z : (R.prod A).X => g z.1 z.2) = f ∘ (fun z => (speed z.1, z.2)) :=
      funext fun _ => hg _ _
    rw [eq]
    have s : SmoothAt R R speed p.1 := smoothAt_of_global
      (Real.smoothTransition.contDiff.mul contDiff_const).contMDiff _
    exact (hsmooth _).comp ((s.comp smoothAt_fst).pair smoothAt_snd)
  have zero : ⇑(g 0) = id := by
    funext x
    rw [hg]; simp [speed, base]
  refine ⟨⟨g, zero, SmoothAt.global path, K, cmp, supp⟩, ⟨K, Subset.rfl, cmp, supp⟩, ?_⟩
  intro x
  change g 1 x = _
  rw [hg]; simp [speed]

/-- Cylinder segment set for through wires. -/
private def framed_isotopy (C : ℝ → Set Circle) : Set (Circle × ℝ) :=
  {p | p.2 ∈ core ∧ p.1 ∈ C p.2}

variable {n : ℕ}

private lemma small_rotation_isotopy (X V : ℝ → Fin n → ℝ)
    (rack : ∀ s, OrderedLifts (X s)) (ct : ∀ i, Continuous (fun s => X s i))
    (sm : ∀ i, ContDiff ℝ ∞ (fun s => V s i))
    (small : ∀ s ∉ Icc (-(1/2)) (1/2), ∀ i, V s i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      IsotopicWithin Cyl zone (framed_isotopy (angleSet ∘ X))
        (framed_isotopy (fun s => angleSet (fun i => X s i + V s i * t))) := by
  obtain ⟨v, hsmooth, off, match_⟩ := exists_smooth_angularExtension X V rack ct sm small
  let : T2Space Cyl.X := inferInstanceAs (T2Space (Circle × ℝ))
  let f (p : ℝ × (Circle × ℝ)) := (p.2.1 * spin (v p.2 * p.1), p.2.2)
  have smooth p : SmoothAt (R.prod Cyl) Cyl f p :=
    (smoothAt_snd.fst.mulCirc (((hsmooth _).comp smoothAt_snd).mul smoothAt_fst).wrap).pair smoothAt_snd.snd
  have base (x) : f (0,x) = x := by simp [f,Checkerboard.spin_zero]
  have fixed (t x) (h : x ∉ zone) : f (t,x) = x := by simp [f,off x h,Checkerboard.spin_zero]
  filter_upwards [eventually_isotopic_of_compactSupport Cyl f smooth base compact_zone fixed] with t
    q
  obtain ⟨r, supp, g⟩ := q
  have maps s i : r.f 1 (spin (X s i), s) = (spin (X s i + V s i * t), s) := by
    rw [g]; simp only [f, match_, Checkerboard.spin_add]
  refine ⟨r, supp, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨θ, s⟩, ⟨hs, i, e⟩, rfl⟩
    change spin (X s i) = θ at e
    subst θ
    rw [maps]
    exact ⟨hs, i, rfl⟩
  · rintro ⟨θ, s⟩ ⟨hs, i, e⟩
    change spin (X s i + V s i * t) = θ at e
    subst θ
    exact ⟨(spin (X s i), s), ⟨hs, i, rfl⟩, maps s i⟩

private lemma cylinder {C C' : ℝ → Set Circle} {X Y}
    (h : SmoothLifts n C X) (k : SmoothLifts n C' Y)
    (same : ∀ s ∉ Icc (-(1/2)) (1/2), X s = Y s) :
    IsotopicWithin Cyl zone (framed_isotopy C) (framed_isotopy C') := by
  let V s i := Y s i - X s i
  have vs i : ContDiff ℝ ∞ (fun s => V s i) := (k.smooth i).sub (h.smooth i)
  let f t s i := X s i + V s i * t
  have f0 : angleSet ∘ f 0 = C := by
    funext s; simpa [f] using h.angleSet_eq s
  have f1 : angleSet ∘ f 1 = C' := by
    funext s; simpa [f, V] using k.angleSet_eq s
  rw [← f0, ← f1]
  refine isPreconnected_Icc.induction₂
    (fun a b => IsotopicWithin Cyl zone (framed_isotopy (angleSet ∘ f a)) (framed_isotopy (angleSet ∘ f b))) ?_
    (fun _ _ _ _ _ _ p q => p.trans q) (fun _ _ _ _ p => p.symm)
    seg_zero seg_one
  intro a ha
  have near := small_rotation_isotopy (f a) V
    (fun s => (h.orderedLifts s).interpolate (k.orderedLifts s) ha)
    (fun i => (h.smooth i).continuous.add ((vs i).continuous.mul continuous_const))
    vs (fun s hs i => by simp [V, same s hs])
  apply mem_nhdsWithin_of_mem_nhds
  have tend : Tendsto (fun b => b-a) (𝓝 a) (𝓝 0) := by
    rw [← sub_self a]
    exact continuousAt_id.sub continuousAt_const
  filter_upwards [tend.eventually near] with b d
  have eq : f b = (fun s i => f a s i + V s i * (b-a)) := by funext s i; dsimp [f]; ring
  rw [eq]; exact d

variable {D : Bool → Set ℂ}

private lemma trace_joinReturns (M : PageCharts) (D C) :
    joinReturns M D C = (M.centralAnnulus '' framed_isotopy C) ∪ sideCurves M D := by
  rw [union_comm, joinReturns]
  apply congrArg (sideCurves M D ∪ ·)
  ext x; constructor
  · rintro ⟨s, hs, y, m, rfl⟩; exact ⟨_, ⟨hs, m⟩, rfl⟩
  · rintro ⟨⟨y, s⟩, ⟨hs, m⟩, rfl⟩; exact ⟨s, hs, y, m, rfl⟩

private lemma zone_core {p : Circle × ℝ} (h : p ∈ zone) : p.2 ∈ core :=
  ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

lemma joinReturns_slide (d : ReturnSystem D) {C C' : ℝ → Set Circle} {X Y}
    (h : SmoothLifts n C X) (k : SmoothLifts n C' Y)
    (same : ∀ s ∉ Icc (-(1/2)) (1/2), X s = Y s) (M : PageCharts) :
    IsotopicWithin ComplexPlane (puncturedPlane 3) (joinReturns M D C) (joinReturns M D C') := by
  let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  let wide : Set (Circle × ℝ) := univ ×ˢ Ioo (-4) 4
  have sub {p : Circle × ℝ} (hs : p.2 ∈ core) : p ∈ wide :=
    ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩
  have through :
      IsotopicWithin ComplexPlane (M.centralAnnulus '' zone) (M.centralAnnulus '' framed_isotopy C)
        (M.centralAnnulus '' framed_isotopy C') :=
    (cylinder h k same).go (v := wide) (isOpen_univ.prod isOpen_Ioo)
      (fun _ hz => sub (zone_core hz))
      (fun _ hp => node_here M _ (Ioo_subset_Icc_self hp.2))
      (fun _ hp _ hq => M.centralAnnulus_inj (Ioo_subset_Icc_self hp.2) (Ioo_subset_Icc_self hq.2))
      (fun _ hr => sub hr.1)
  have sep : sideCurves M D ⊆ (M.centralAnnulus '' zone)ᶜ := by
    intro x hx
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp hx
    rintro ⟨⟨θ, s⟩, w, e⟩
    have side := d.sideCurves_side M hz
    rw [← e, M.centralAnnulus_height _ (core_subset_belt (zone_core w))] at side
    have range : s ∈ Icc (-(1/2)) (1/2) := w.2
    cases b <;> dsimp [edge] at side <;> linarith [range.1, range.2]
  rw [trace_joinReturns, trace_joinReturns M D C']
  refine (through.union sep).mono ?_
  rintro _ ⟨⟨θ, s⟩, hz, rfl⟩
  exact M.centralAnnulus_mem _ (core_subset_belt (zone_core hz))

/-! ## Product data -/

/-- Annular matching with specified angular product motion. -/
structure RotationPath (n : ℕ) (L : Set Circle) (Δ : ℝ) (time : ℝ → ℝ)
    (C : ℝ → Set Circle) : Prop where
  pos : 0 < n
  clock : SmoothRamp time
  fiber (s : ℝ) :
    (C s).ncard = n ∧
    angleProduct (C s) = angleProduct L * spin (Δ * time s) ∧
    ∀ θ ∈ C s, ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧ spin (lift s) = θ ∧
      ∀ᶠ s' in 𝓝 s, spin (lift s') ∈ C s'
  ends (s : ℝ) : time s = 0 ∨ time s = 1 → C s = L

namespace RotationPath

variable {C C' : ℝ → Set Circle} {time : ℝ → ℝ} {Δ : ℝ} {L : Set Circle}
variable (F : RotationPath n L Δ time C)

lemma fixed (clock : SmoothRamp time) (count : L.ncard = n) (pos : 0 < n) :
    RotationPath n L 0 time (fun _ => L) :=
  ⟨pos,clock,fun _ => ⟨count,by rw [zero_mul,Checkerboard.spin_zero,mul_one],fun θ h =>
    let ⟨a, e⟩ := spin_surj θ
    ⟨fun _ => a, contDiff_const, e, Eventually.of_forall fun _ => e ▸ h⟩⟩, fun _ _ => rfl⟩

include F
lemma outside (s) (h : s ≤ -(1/2) ∨ 1/2 ≤ s) : C s = L :=
  F.ends s (h.imp (F.clock.left s) (F.clock.right s))

lemma matchesEnds (feet_eq : ∀ b, Checkerboard.endpoints D b = L) : MatchesEnds D C := by
  intro b s h
  rw [feet_eq]
  cases b
  · exact F.outside s (.inl (by dsimp [edge] at h; linarith))
  · exact F.outside s (.inr (by dsimp [edge] at h; linarith))

private lemma smoothLifts (a : ℝ) (eq : spin a = angleProduct L) :
    ∃ X, SmoothLifts n C X ∧ ∀ s, ∑ i, X s i = a + Δ * time s := by
  obtain ⟨X, sm, h⟩ := orderedLifts_smooth n F.pos C (fun s => a + Δ * time s)
    (fun s => (F.fiber s).1)
    (fun s => by rw [Checkerboard.spin_add, eq]; exact (F.fiber s).2.1)
    (continuous_const.add (continuous_const.mul F.clock.smooth.continuous))
    (fun s θ m => by
      obtain ⟨lift, sm, e, near⟩ := (F.fiber s).2.2 θ m
      exact ⟨_, sm.contDiffAt, e, near⟩)
  exact ⟨X, ⟨fun s => (h s).1, fun s => (h s).2.1, sm⟩, fun s => (h s).2.2⟩

lemma hasSmoothLifts : HasSmoothLifts C :=
  let ⟨_, e⟩ := spin_surj (angleProduct L)
  let ⟨_, h, _⟩ := F.smoothLifts _ e
  ⟨n, _, h⟩

lemma slide (G : RotationPath n L Δ time C') (d : ReturnSystem D) (M : PageCharts) :
    IsotopicWithin ComplexPlane (puncturedPlane 3) (joinReturns M D C) (joinReturns M D C') := by
  obtain ⟨_, e⟩ := spin_surj (angleProduct L)
  obtain ⟨X, h, u⟩ := F.smoothLifts _ e
  obtain ⟨Y, k, v⟩ := G.smoothLifts _ e
  refine joinReturns_slide d h k ?_ M
  intro s hs
  have out : s ≤ -(1/2) ∨ 1/2 ≤ s := by
    by_contra! bad; exact hs ⟨bad.1.le, bad.2.le⟩
  exact (h.orderedLifts s).unique (k.orderedLifts s)
    (by rw [h.angleSet_eq, k.angleSet_eq, F.outside _ out, G.outside _ out])
    (by rw [u, v])

end RotationPath
end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.Checkerboard
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts PageFibration

lemma returns_separate_holes : ReturnsSeparateHoles := by
  intro r _ f hf ret
  obtain ⟨g, c, m⟩ := (dip_of_reed hf ret.toDiskArc).cap_exists
  obtain ⟨a,x⟩ := c.has ret.first
  obtain ⟨b, y⟩ := c.has ret.second
  exact ⟨g, c.continuousOn, fun _ t => mem_boundaryCircle.mp (m t), c.start.symm, c.finish,
    a, b, x, y, c.diff ret x y⟩

lemma smoothRamp_ramp : SmoothRamp ramp :=
  ⟨ramp_smooth, fun _ => ramp_zero, fun _ => ramp_one, fun _ => ramp_deriv⟩

structure ColoredReturns (M : PageCharts) (lab : ClassMultiplicity) where
  arcs : Bool → Set ℂ
  red : Bool → Set ℂ
  blue : Bool → Set ℂ
  endpoints : Set Circle
  bicoloring : Bicoloring arcs red blue
  tips : ∀ b, Checkerboard.endpoints arcs b = endpoints
  red_upright : red true = verticalDiameter (radius true)
  count : endpoints.ncard = minIntersections 3 M.centralClass lab
  large : 4 ≤ endpoints.ncard
  initialLabel : label 3 (joinReturns M arcs (fun _ => endpoints)) = nonperipheralPart 3 lab

variable {M : PageCharts} {lab : ClassMultiplicity}

private lemma clip_glue {γ F} (sub : γ ⊆ puncturedPlane 3) (ax : M.Axial γ core F) :
    joinReturns M (M.cutCurve γ) (fun _ => F) = γ := by
  apply Subset.antisymm
  · rintro x (g | ⟨s,hs,y,h,rfl⟩)
    · obtain ⟨_, z, m, rfl⟩ := mem_iUnion.mp g
      exact m.2
    · exact (ax s hs y).mpr h
  intro x hx
  rcases M.face_or_centralAnnulus (sub hx) with ⟨b,m⟩|⟨s,hs,y,rfl⟩
  · exact .inl (mem_iUnion.mpr ⟨b, by rw [M.cutCurve_image]; exact ⟨m, hx⟩⟩)
  · exact node_into hs ((ax _ hs y).mp hx)

lemma coloredReturns_exists (pos : M.NormalPosition) (input : CompatibleClasses 3 lab)
    (large : 4 ≤ minIntersections 3 M.centralClass lab) :
    Nonempty (ColoredReturns M lab) := by
  obtain ⟨γ, F, c, e, -, count, ax, h, q⟩ := pos input (by omega)
    (verticalDiameter_separatesPoles (radius_one true))
  have d : ReturnSystem (M.cutCurve γ) := ⟨fun b => (h b).1, fun _ _ m => m.1.2⟩
  obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (s := F) (by omega)
  have m : cutCircle false y ∈ M.cutCurve γ false :=
    M.cutCircle_cutCurve.mpr ((ax _ (edge_core false) y).mpr hy)
  let red : Bool → Set ℂ
    | true => verticalDiameter (radius true)
    | false => connectedComponentIn (M.cutCurve γ false) (cutCircle false y)
  obtain ⟨blue, hMark⟩ := d.bicoloring M red (fun b => by
    cases b
    · exact ⟨_, m, rfl⟩
    · exact q)
  refine ⟨M.cutCurve γ, red, blue, F, hMark, fun b => M.cutAngles_cutCurve ax b, rfl,
      count, by omega, ?_⟩
  rw [clip_glue c.sub ax, e]

namespace ColoredReturns
variable (b : ColoredReturns M lab)

def blueCount := b.endpoints.ncard - 2

lemma two_add_blueCount : 2+b.blueCount = b.endpoints.ncard := by
  unfold blueCount; have := b.large; omega

lemma blueCount_pos : 0 < b.blueCount := by unfold blueCount; have := b.large; omega

def close (C : ℝ → Set Circle) := joinReturns M b.arcs C

/-- This is a matching of product motion with slope parameter Δ. -/
abbrev Connects (Δ : ℝ) (C : ℝ → Set Circle) := RotationPath b.endpoints.ncard b.endpoints Δ ramp C

lemma fixed : b.Connects 0 (fun _ => b.endpoints) :=
  RotationPath.fixed smoothRamp_ramp rfl (by have := b.large; omega)

variable {C : ℝ → Set Circle} {Δ : ℝ}

lemma clean_close (h : b.Connects Δ C) : EssentialMulticurve 3 (b.close C) :=
  b.bicoloring.toReturnSystem.clean returns_separate_holes (h.matchesEnds b.tips) h.hasSmoothLifts _

def returnRegion := sideCurves M b.arcs ∪ M.centralAnnulus '' (univ ×ˢ core)

lemma returnRegion_sub : b.returnRegion ⊆ puncturedPlane 3 := by
  apply union_subset (b.bicoloring.toReturnSystem.sideCurves_sub M)
  rintro _ ⟨⟨y, s⟩, m, rfl⟩
  exact M.centralAnnulus_mem _ (core_subset_belt m.2)

lemma returnRegion_compact : IsCompact b.returnRegion :=
  (b.bicoloring.toReturnSystem.sideCurves_compact M).union
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (fun _ m => (node_here M _ (core_subset_belt m.2)).continuous.continuousWithinAt))

lemma joinReturns_sub_returnRegion {D} (sub : sideCurves M D ⊆ sideCurves M b.arcs) (C) :
    joinReturns M D C ⊆ b.returnRegion := by
  apply union_subset_union sub
  rintro _ ⟨s, hs, y, -, rfl⟩
  exact ⟨_, ⟨trivial, hs⟩, rfl⟩

lemma close_sub (C) : b.close C ⊆ b.returnRegion := b.joinReturns_sub_returnRegion Subset.rfl _

end ColoredReturns

structure Braid (b : ColoredReturns M lab) where
  red : AngularMotion 2
  blue : AngularMotion b.blueCount
  pair : Pairing b.endpoints (Checkerboard.endpoints b.red false) (Checkerboard.endpoints b.red true) red blue

namespace Braid

variable {b : ColoredReturns M lab} (p : Braid b)

def SpeedGap (A : ℝ) := ∀ i j, A < p.red.velocity i - p.blue.velocity j

def displacement := p.red.displacement + p.blue.displacement

lemma exists_oppositeMotion (b : ColoredReturns M lab) (A : ℝ) :
    ∃ p : Braid b, p.displacement = 0 ∧ p.SpeedGap A := by
  have sub c : Checkerboard.endpoints b.red c ⊆ b.endpoints := by rw [← b.tips c]; exact b.bicoloring.endpoints_sub c
  obtain ⟨r, u, h, d, f⟩ := exists_pairing b.blueCount_pos _ _ _ (sub false) (sub true)
    b.two_add_blueCount.symm (b.bicoloring.card false) (b.bicoloring.card true) A
  exact ⟨⟨r, u, h⟩, d, f⟩

def redCurves := joinReturns M b.red (p.red.angles ∘ ramp)

def blueCurves := joinReturns M b.blue (p.blue.angles ∘ ramp)

lemma matchesEnds_red : MatchesEnds b.red (p.red.angles ∘ ramp) :=
  p.red.matchesEnds smoothRamp_ramp p.pair.red_start p.pair.red_finish

lemma matchesEnds_blue : MatchesEnds b.blue (p.blue.angles ∘ ramp) := by
  apply p.blue.matchesEnds smoothRamp_ramp
  · rw [p.pair.blue_start, b.bicoloring.endpoints_blue, b.tips]
  · rw [p.pair.blue_finish, b.bicoloring.endpoints_blue, b.tips]

lemma redCurves_clean : EssentialMulticurve 3 p.redCurves :=
  b.bicoloring.red.clean returns_separate_holes p.matchesEnds_red
    (p.red.hasSmoothLifts smoothRamp_ramp) M

lemma blueCurves_clean : EssentialMulticurve 3 p.blueCurves :=
  b.bicoloring.blue.clean returns_separate_holes p.matchesEnds_blue
    (p.blue.hasSmoothLifts smoothRamp_ramp) M

lemma redCurves_sub : p.redCurves ⊆ b.returnRegion :=
  b.joinReturns_sub_returnRegion (by rw [← b.bicoloring.sideCurves_union M]; exact subset_union_left) _

lemma blueCurves_sub : p.blueCurves ⊆ b.returnRegion :=
  b.joinReturns_sub_returnRegion (by rw [← b.bicoloring.sideCurves_union M]; exact subset_union_right) _

lemma redCurves_node {s} (hs : s ∈ core) (y) :
    M.centralAnnulus (y, s) ∈ p.redCurves ↔ y ∈ p.red.angles (ramp s) :=
  b.bicoloring.red.node_iff p.matchesEnds_red _ hs y

lemma blueCurves_node {s} (hs : s ∈ core) (y) :
    M.centralAnnulus (y, s) ∈ p.blueCurves ↔ y ∈ p.blue.angles (ramp s) :=
  b.bicoloring.blue.node_iff p.matchesEnds_blue _ hs y

lemma overlap_core {x} (m : x ∈ p.redCurves ∩ p.blueCurves) :
    M.height x ∈ core := by
  by_contra n
  exact disjoint_left.mp (b.bicoloring.sideCurves_disjoint M)
    ((joinReturns_far n).mp m.1) ((joinReturns_far n).mp m.2)

lemma far_close {x} (n : M.height x ∉ core) (C) :
    x ∈ p.redCurves ∪ p.blueCurves ↔ x ∈ b.close C := by
  rw [redCurves, blueCurves, mem_union, joinReturns_far n, joinReturns_far n, ColoredReturns.close,
      joinReturns_far n,
    ← mem_union, b.bicoloring.sideCurves_union]

lemma connect_of_localSmoothing {ι : Type} [Finite ι] {site : ι → CrossingPoint} {r : ℝ}
    (grid : CrossingBoxes p.red p.blue site r) {lost : ι → Prop} {C}
    (edit : LocalSmoothing p.red p.blue site r ramp lost C)
    (clear : ∀ i, ¬ lost i) : b.Connects p.displacement C :=
  ⟨by have := b.large; omega, smoothRamp_ramp,
    fun s =>
      let ⟨w, h⟩ := edit.preserve grid smoothRamp_ramp p.pair clear s
      ⟨w.trans b.two_add_blueCount, h⟩,
    fun _ => edit.ends grid p.pair⟩

private lemma fixed (b : ColoredReturns M lab) (k : Bool) :
    (· * spin (twist k)) '' Checkerboard.endpoints b.red true =
      Checkerboard.endpoints b.red true := by
  cases k
  case true => simp [twist,spin_one]
  change (· * spin (1/2)) '' _ = _
  rw [spin_half]
  have inv (y : Circle) :
      y * (-1) ∈ Checkerboard.endpoints b.red true ↔ y ∈ Checkerboard.endpoints b.red true := by
    have e : annulusCoords true (y * (-1), edge true) = -annulusCoords true (y, edge true) := by
      simp [annulusCoords]
    simp only [Checkerboard.endpoints, mem_ofPred_eq, b.red_upright, e]
    exact verticalDiameter_neg _
  apply Subset.antisymm
  · rintro _ ⟨y, h, rfl⟩
    exact (inv _).mpr h
  intro y h
  refine ⟨_, (inv y).mpr h, ?_⟩
  simp

def shear (k : Bool) : Braid b :=
  ⟨p.red.shear (twist k), p.blue, p.pair.shear (fixed b k)⟩

lemma shear_speedGap {A} (h : p.SpeedGap A) (k : Bool) : (p.shear k).SpeedGap A := by
  intro i j
  simp only [shear, AngularMotion.shear_velocity]
  have : 0 ≤ twist k := by cases k <;> norm_num [twist]
  linarith [h i j]

lemma shear_displacement (k : Bool) : (p.shear k).displacement = p.displacement + 2 * twist k := by
  simp only [displacement, shear, AngularMotion.shear_displacement]
  push_cast
  ring

end Braid

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3}

private lemma ColoredReturns.turn_sideCurves (S : PageSuspension k W) (b : ColoredReturns S.M lab) :
    S.turn '' sideCurves S.M b.red = sideCurves S.M b.red := by
  rw [sideCurves, image_iUnion]
  apply iUnion_congr
  intro side
  rw [← image_comp]
  have hd := b.bicoloring.red.subset_twicePuncturedDisk side
  have hs : ∀ z ∈ b.red side, ‖z‖ ≤ endpointRadius side :=
    fun _ m => mem_closedBall_zero_iff.mp ((b.bicoloring.red.returns side).sub m)
  cases side
  case false => exact image_congr fun z m => S.turn_P (hd m) (hs z m)
  have eq (z) (m : z ∈ b.red true) :=
    S.turn_Q (hd m) (hs z m)
  let q (z : ℂ) := if k then z else -z
  have maps (z) : q z ∈ b.red true ↔ z ∈ b.red true := by
    rw [b.red_upright]
    unfold q
    split
    · rfl
    · exact verticalDiameter_neg _
  apply Subset.antisymm
  · rintro _ ⟨z, m, rfl⟩
    exact ⟨q z, (maps z).mpr m, (eq z m).symm⟩
  rintro _ ⟨z, m, rfl⟩
  refine ⟨q z, (maps z).mpr m, ?_⟩
  rw [comp_apply, eq _ ((maps z).mpr m)]
  congr 1
  simp [q]
  split <;> simp

lemma Braid.shear_redCurves {S : PageSuspension k W} {b : ColoredReturns S.M lab} (p : Braid b) :
    (p.shear k).redCurves = S.turn '' p.redCurves := by
  simp only [redCurves, shear, joinReturns, image_union, b.turn_sideCurves]
  apply congrArg (sideCurves _ _ ∪ ·)
  have turn (s) (hs : s ∈ core) (y) :
      S.turn (S.M.centralAnnulus (y, s)) =
      S.M.centralAnnulus (y * spin (twist k * ramp s), s) := by
    rw [S.turn_seamChart y (Icc_subset_Icc (by norm_num) (by norm_num) hs), mul_comm]
  simp only [comp_apply, AngularMotion.shear_angles]
  apply Subset.antisymm
  · rintro _ ⟨s, hs, _, ⟨y, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, hs, y, m, rfl⟩, turn _ hs y⟩
  · rintro _ ⟨_, ⟨s, hs, y, m, rfl⟩, rfl⟩
    exact ⟨s, hs, _, ⟨y, m, rfl⟩, (turn _ hs y).symm⟩

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
