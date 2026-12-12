import OAI.Geometry.ExoticSphere.Diagram.LocalExchange
import OAI.Geometry.ExoticSphere.Western.ThroughLinks
import OAI.Geometry.Skein.FramedCurve.Families

/-!
A torus collar models the two through strands and their framings under shear.
-/

/-! Specifies local sets and vector fields in the window, unchanged link outside. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Diagram
variable {c : Bool} {W : Manifold.Collars.OrientedManifold 3}
variable {s : Set NodeCoordinates} {v : NodeCoordinates → ModelSpace node}

def SkeinTriple (v : NodeCoordinates → ModelSpace node) (s : Fin 3 → Set NodeCoordinates) :=
  ∃ w f, ExactFraming nodeOrientation s (fun _ => v) w f ∧ f '' w.prism.block ⊆ slab

namespace ThroughLink
variable (g : ThroughLink c W)

def patch (s : Set NodeCoordinates) : Set W.X :=
  (g.link.s \ g.chart '' slab) ∪ g.chart '' (slab ∩ s)

open Classical in
def install (v : NodeCoordinates → ModelSpace node) (x : W.X) : ModelSpace W.toOpenManifold :=
  if x ∈ g.chart '' slab then
    Skein.FramedCurve.through slab g.chart (fun p => derivAt node W.toOpenManifold g.chart p (v p)) x
  else
    g.link.v x

def Admissible (v : NodeCoordinates → ModelSpace node) (s : Set NodeCoordinates) : Prop :=
  FrameOnSupport W.toOpenManifold (g.patch s) (g.install v)

lemma patch_mem {p} (hp : p ∈ slab) : g.chart p ∈ g.patch s ↔ p ∈ s := by
  refine ⟨?_, fun h => Or.inr ⟨p, ⟨hp, h⟩, rfl⟩⟩
  rintro (h|⟨q,hq,e⟩)
  · exact (h.2 ⟨_, hp, rfl⟩).elim
  exact g.inj hq.1 hp e ▸ hq.2

lemma patch_off {x} (hx : x ∉ g.chart '' slab) :
    x ∈ g.patch s ↔ x ∈ g.link.s :=
  ⟨fun h => (h.resolve_right (fun y => hx (image_mono inter_subset_left y))).1,
    fun h => Or.inl ⟨h, hx⟩⟩

lemma install_eq {p} (hp : p ∈ slab) :
    g.install v (g.chart p) = derivAt node W.toOpenManifold g.chart p (v p) := by
  rw [install, ite_eq_left (mem_image_of_mem _ hp)]
  exact through_eq g.inj _ hp

lemma install_off {x} (hx : x ∉ g.chart '' slab) :
    g.install v x = g.link.v x := ite_eq_right hx

lemma patch_verticalStrands : g.patch (verticalStrands c) = g.link.s := by
  ext x
  by_cases hx : x ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := hx
    exact (g.patch_mem hp).trans (g.through p hp).symm
  exact g.patch_off hx

lemma admissible_verticalStrands : g.Admissible (collarFraming c) (verticalStrands c) := by
  refine (FrameOnSupport.of_framedDiagram g.link).congr g.patch_verticalStrands.symm ?_
  intro x hx
  by_cases h : x ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := h
    rw [g.frame p hp ((g.through p hp).mp hx), g.install_eq hp]
  exact (g.install_off h).symm

lemma precise {s : Fin 3 → Set NodeCoordinates} (h : SkeinTriple v s) :
    RealizesFrame W.orientation (g.patch ∘ s) (fun _ => g.install v) := by
  obtain ⟨w, f, k, m⟩ := h
  refine ⟨_, _, k.place m g.positive g.inj
    (fun _ _ hp => ⟨g.patch_mem hp, fun _ => g.install_eq hp⟩)
    (fun _ _ hx => ⟨(g.patch_off hx).trans (g.patch_off hx).symm, fun _ => rfl⟩)⟩

lemma admissible {s : Fin 3 → Set NodeCoordinates} (h : SkeinTriple v s) {j}
    (d : g.Admissible v (s j)) (i) :
    g.Admissible v (s i) := (g.precise h).frameOnSupport (j := j) d i

lemma admissible_cube {ι : Type*} [Finite ι] [DecidableEq ι] {s : (ι → Fin 3) → Set NodeCoordinates}
    (h : ∀ p j, SkeinTriple v (s ∘ update p j))
    {base} (d : g.Admissible v (s base))
    (p) : g.Admissible v (s p) :=
  frameOnSupport_cube (S := g.patch ∘ s) (Vv := fun _ => g.install v) (base := base)
    (fun _ _ => g.precise (h _ _)) d p

namespace Admissible
variable {g}

def framedLink (h : g.Admissible v s) : Ribbon W.toOpenManifold := FrameOnSupport.framedDiagram h

lemma frame (h : g.Admissible v s) : EqOn h.framedLink.v (g.install v) h.framedLink.s :=
  FrameOnSupport.framedDiagram_v h

lemma frame_eq (h : g.Admissible v s) {p} (hp : p ∈ slab) (hs : p ∈ s) :
    h.framedLink.v (g.chart p) = derivAt node W.toOpenManifold g.chart p (v p) :=
  (h.frame ((g.patch_mem hp).mpr hs)).trans (g.install_eq hp)

lemma frame_off (h : g.Admissible v s) {x} (hx : x ∉ g.chart '' slab) :
    h.framedLink.v x = g.link.v x := by
  by_cases e : x ∈ h.framedLink.s
  · exact (h.frame e).trans (g.install_off hx)
  rw [h.framedLink.zero x e, g.link.zero x (mt (g.patch_off hx).mpr e)]

lemma framedLink_verticalStrands (h : g.Admissible (collarFraming c) s)
    (e : s = verticalStrands c) :
    h.framedLink = g.link := by
  subst s
  refine Ribbon.ext g.patch_verticalStrands ?_
  intro x hx
  by_cases m : x ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := m
    have z := (g.patch_mem hp).mp hx
    exact (h.frame_eq hp z).trans (g.frame p hp z).symm
  exact h.frame_off m

lemma stroke {s : Fin 3 → Set NodeCoordinates} (h : SkeinTriple v s)
    (ds : ∀ i, g.Admissible v (s i)) :
    RealizesTriple W.orientation (fun i => (ds i).framedLink.s) (fun i => (ds i).framedLink.v) :=
  ((g.precise h).realizes_framing ds).stroke

end Admissible
end ThroughLink

structure SplitView (c : Bool) (angle : NodeCoordinates → Circle) (s : Set NodeCoordinates) where
  lowerSide : CappedSide c (-1) yProj
  upperSide : CappedSide c 1 angle
  level : ℝ
  bound : |level| ≤ 1/2
  lower : ∀ p ∈ lowerSide.trace, p.2 < level
  upper : ∀ p ∈ upperSide.trace, level < p.2
  window : ∀ p ∈ slab, p ∈ s ↔ p ∈ lowerSide.trace ∨ p ∈ upperSide.trace

def LowResolutionView (c : Bool) (s : Set NodeCoordinates) :=
  ∃ o : SplitView c yProj s,
    (∀ p ∈ s, xProj p = 1) ∧ o.upperSide.extra = ∅

def InitialSwitchView (c : Bool) (s : Set NodeCoordinates) :=
  ∃ o : SplitView c (orbitAngle c) s, AngularChange (orbitAngle c ∘ o.upperSide.cap.arc)
    (if c then 1/2 else -1/2) ∧ o.upperSide.extra = ∅

def HighResolutionView (c : Bool) (s : Set NodeCoordinates) :=
  ∃ o : SplitView c (orbitAngle c) s, o.level = 1/2 ∧
    (AngularChange (orbitAngle c ∘ o.upperSide.cap.arc) (1/2) ∨
      (AngularChange (orbitAngle c ∘ o.upperSide.cap.arc) (-1/2) ∧ AngularChange
          (xProj ∘ o.upperSide.cap.arc) (-1)
        ∧ o.upperSide.extra = ∅))

/-- Switched framing of H. -/
def upperFraming (c : Bool) (p : NodeCoordinates) :=
  if 1/2 < p.2 then ThroughLinks.vertical c p else collarFraming c p

variable {g : ThroughLink c W} {angle : NodeCoordinates → Circle}

lemma CappedSide.boundary {e} (b : CappedSide c e angle) {p} (hout : p ∉ core) :
    p ∈ b.trace ↔ p ∈ verticalStrands c ∧ p.2 = e := by
  constructor
  · rintro (⟨t,ht,rfl⟩|hx)
    · rcases ht.1.eq_or_lt with rfl|lt
      · rw [b.cap.start]; exact ⟨Or.inl rfl, rfl⟩
      rcases ht.2.eq_or_lt with rfl|gt
      · rw [b.cap.finish]; exact ⟨Or.inr rfl, rfl⟩
      exact (hout (b.cap.inside ⟨lt, gt⟩)).elim
    exact (hout (b.extra_core hx)).elim
  · rintro ⟨h, k⟩
    rcases h with h|h
    · exact Or.inl ⟨0, seg_zero, b.cap.start.trans (Prod.ext h.symm k.symm)⟩
    · exact Or.inl ⟨1, seg_one, b.cap.finish.trans (Prod.ext h.symm k.symm)⟩

namespace SplitView
variable (o : SplitView c angle s)
include o

lemma lowerSide_slab : o.lowerSide.trace ⊆ slab := o.lowerSide.sub_slab (by norm_num)

lemma upperSide_slab : o.upperSide.trace ⊆ slab := o.upperSide.sub_slab (by norm_num)

lemma sub : o.lowerSide.trace ∪ o.upperSide.trace ⊆ s :=
  fun _ hp => (o.window _ (union_subset o.lowerSide_slab o.upperSide_slab hp)).mpr hp

lemma boundary {p} (hp : p ∈ slab \ core) : p ∈ s ↔ p ∈ verticalStrands c := by
  rw [o.window _ hp.1, o.lowerSide.boundary hp.2, o.upperSide.boundary hp.2, ← and_or_left]
  refine and_iff_left ?_
  rcases hp.1.1.eq_or_lt with e|lt
  · exact Or.inl e.symm
  exact Or.inr (hp.1.2.eq_or_lt.resolve_right (fun gt => hp.2 ⟨lt, gt⟩))

def outlet (d : g.Admissible v s) (h : v = collarFraming c ∨ v = upperFraming c) :
    SeparatedResolution g d.framedLink angle where
  lowerSide := o.lowerSide
  upperSide := o.upperSide
  level := o.level
  bound := o.bound
  lower := o.lower
  upper := o.upper
  window p hp := (g.patch_mem hp).trans (o.window p hp)
  lowerFrame p hp := by
    have l := ((o.lower p hp).trans_le (abs_le.mp o.bound).2).le
    have k : v p = axis p := by
      rcases h with rfl|rfl
      · exact collarFraming_low (l.trans (by norm_num))
      rw [upperFraming, ite_eq_right (not_lt.mpr l), collarFraming_low (l.trans (by norm_num))]
    rw [← k]
    exact d.frame_eq (o.lowerSide_slab hp) (o.sub (Or.inl hp))
  outside x hx := by
    by_cases hslab : x ∈ g.chart '' slab
    · obtain ⟨p, hp, rfl⟩ := hslab
      have e : p ∉ core := fun a => hx ⟨p, a, rfl⟩
      have r : p ∈ s ↔ g.chart p ∈ d.framedLink.s := (g.patch_mem hp).symm
      have k : p ∈ s ↔ g.chart p ∈ g.link.s :=
        (o.boundary ⟨hp, e⟩).trans (g.through p hp).symm
      refine ⟨r.symm.trans k, ?_⟩
      by_cases hp' : p ∈ s
      · have a : v p = collarFraming c p := by
          rcases h with rfl|rfl
          · rfl
          unfold upperFraming
          split
          case isTrue h =>
            refine (collarFraming_high ?_).symm
            by_contra! low
            exact e ⟨by linarith, by linarith⟩
          rfl
        rw [d.frame_eq hp hp', g.frame p hp ((g.through p hp).mp (k.mp hp')), a]
      rw [d.framedLink.zero _ (mt r.mpr hp'), g.link.zero _ (mt k.mpr hp')]
    exact ⟨g.patch_off hslab, d.frame_off hslab⟩

end SplitView

lemma LowResolutionView.lowResolution (h : LowResolutionView c s)
    (d : g.Admissible (collarFraming c) s) :
    g.LowResolution d.framedLink :=
  let ⟨o, p, e⟩ := h
  ⟨o.outlet d (Or.inl rfl), fun _ hp => p _ (o.sub hp),
    fun _ hp => d.frame_eq (o.upperSide_slab hp) (o.sub (Or.inr hp)), e⟩

lemma InitialSwitchView.initialSwitch (h : InitialSwitchView c s)
    (d : g.Admissible (collarFraming c) s) :
    g.InitialSwitch d.framedLink :=
  let ⟨o, h⟩ := h
  ⟨o.outlet d (Or.inl rfl), h⟩

lemma HighResolutionView.highResolution (h : HighResolutionView c s)
    (d : g.Admissible (upperFraming c) s) :
    g.HighResolution d.framedLink := by
  obtain ⟨o, k, h⟩ := h
  refine ⟨o.outlet d (Or.inr rfl), fun p hp => ?_, h⟩
  rw [d.frame_eq (o.upperSide_slab hp) (o.sub (Or.inr hp))]
  simp only [upperFraming, ite_eq_left (k ▸ (o.upper p hp) : 1/2 < p.2)]

/-! ## Bending to Q-vertical on the upper H -/

def fiberAngle (c : Bool) (p : NodeCoordinates) := xProj p * yProj p ^ (2*multiplicity c)

lemma smoothAt_fiberAngle (c p) : SmoothAt node smoothCircle (fiberAngle c) p :=
  (smoothAt_x p).mulCirc ((smoothAt_y p).powCirc _)

lemma dx {p} (v : ModelSpace node) : derivAt node smoothCircle xProj p v = v.1.1 := by
  erw [smoothAt_fst.d_comp (show SmoothAt node (smoothCircle.prod smoothCircle) Prod.fst
        p from smoothAt_fst), d_fst, d_fst]
  rfl

lemma dy {p} (v : ModelSpace node) : derivAt node smoothCircle yProj p v = v.1.2 := by
  erw [smoothAt_snd.d_comp (show SmoothAt node (smoothCircle.prod smoothCircle) Prod.fst
        p from smoothAt_fst), d_snd, d_fst]
  rfl

lemma d_fiberAngle (c p v) :
    dθ node (fiberAngle c) p v = angularCoord p.1.1 v.1.1 + ((2*multiplicity c : ℕ) :
        ℝ) • angularCoord p.1.2 v.1.2 := by
  refine (DFunLike.congr_fun ((smoothAt_x p).dθ_mul ((smoothAt_y p).powCirc (2*multiplicity c)))
      v).trans ?_
  rw [add_apply]
  congr 1
  · rw [dθ, ContinuousLinearMap.comp_apply, dx]; rfl
  · refine (DFunLike.congr_fun ((smoothAt_y p).dθ_pow (2*multiplicity c)) v).trans ?_
    rw [smul_apply, dθ, ContinuousLinearMap.comp_apply, dy]
    rfl

lemma d_fiberAngle_axis (c p) : dθ node (fiberAngle c) p (axis p) = 1 := by
  rw [d_fiberAngle]; simp [axis, angularCoord_angularVelocity]

lemma d_fiberAngle_vertical (c p) :
    dθ node (fiberAngle c) p (ThroughLinks.vertical c p) = 3 * multiplicity c := by
  rw [d_fiberAngle]
  simp [ThroughLinks.vertical, angularCoord_angularVelocity]; ring

lemma d_fiberAngle_mix_pos (c p) {r} (hr : r ∈ seg) :
    0 < dθ node (fiberAngle c) p (mix c r p) := by
  rw [mix, map_add, map_smul, map_smul, d_fiberAngle_axis, d_fiberAngle_vertical, smul_eq_mul,
      smul_eq_mul]
  cases c <;> norm_num [multiplicity] <;> linarith [hr.1]

structure SeparatedHighStrands (c : Bool) (s : Set NodeCoordinates) : Prop where
  gap : ∀ p ∈ s, p.2 ≠ 1/2
  upper : ∀ p ∈ s, 1/2 < p.2 → fiberAngle c p = 1

def shoulder : Set NodeCoordinates := {p | p.2 ∈ Icc (1/2) 0.95}

lemma shoulder_core : shoulder ⊆ core := by
  rintro p ⟨l, u⟩
  exact ⟨by linarith, by linarith⟩

lemma shoulder_slab : shoulder ⊆ slab := shoulder_core.trans core_slab

lemma shoulder_compact : IsCompact shoulder :=
  slab_compact.of_isClosed_subset (isClosed_Icc.preimage continuous_snd) shoulder_slab

namespace ThroughLink
variable (g)

lemma shoulder_closed : IsClosed (g.chart '' shoulder) :=
  (shoulder_compact.image_of_continuousOn (g.continuous.mono shoulder_slab)).isClosed

lemma map_patch {p} (hp : p ∈ core) :
    map g.chart (𝓝[s] p) = 𝓝[g.patch s] (g.chart p) := by
  have e : s =ᶠ[𝓝 p] g.chart ⁻¹' g.patch s :=
    eventually_of_mem (core_open.mem_nhds hp) fun _ h =>
      propext (g.patch_mem (core_slab h)).symm
  rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr e, nhdsWithin, map_inf_principal_preimage,
    (g.localDiffeo (core_slab hp)).map]
  rfl

lemma install_raised_off {x} (hx : x ∉ g.chart '' shoulder) :
    g.install (upperFraming c) x = g.install (collarFraming c) x := by
  by_cases h : x ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := h
    rw [g.install_eq hp, g.install_eq hp, upperFraming]
    split
    · rw [collarFraming_high]
      by_contra! low
      exact hx ⟨p, ⟨by linarith, low.le⟩, rfl⟩
    rfl
  rw [g.install_off h, g.install_off h]

lemma upperFraming_shoulder (h : SeparatedHighStrands c s) {p}
    (hp : p ∈ shoulder) (hx : g.chart p ∈ g.patch s) : 1/2 < p.2 :=
  hp.1.lt_of_ne (Ne.symm (h.gap p ((g.patch_mem (shoulder_slab hp)).mp hx)))

lemma along_upperFraming (h : SeparatedHighStrands c s) (k : g.Admissible (collarFraming c) s)
    {x} (hx : x ∈ g.patch s) :
    VelocityAlong W.toOpenManifold W.toOpenManifold id (g.install (upperFraming c))
      (g.patch s) x := by
  by_cases m : x ∈ g.chart '' shoulder
  · obtain ⟨p, hp, rfl⟩ := m
    have gt := g.upperFraming_shoulder h hp hx
    apply along_desc (g.localDiffeo (shoulder_slab hp)).immersionAt
      (g.map_patch (shoulder_core hp)).ge hx
    have ps := (g.patch_mem (shoulder_slab hp)).mp hx
    refine ((ThroughLinks.along_vertical c smoothAt_id.smoothGermWithin ps).post ps
        (g.smoothAt (shoulder_slab hp))).congr
      .rfl (?_ : _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (((isOpen_lt continuous_const continuous_snd).inter core_open).mem_nhds
        ⟨gt, shoulder_core hp⟩)] with q hq
    change NodeCoordinates at q
    have k : 1/2 < q.2 := hq.1
    refine Eq.symm ((g.install_eq (v := upperFraming c) (core_slab hq.2)).trans ?_)
    erw [upperFraming, ite_eq_left k]; rfl
  refine (FrameOnSupport.bare k |>.along x hx).congr .rfl ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (g.shoulder_closed.isOpen_compl.mem_nhds m)]
    with y hy using (g.install_raised_off hy).symm

def bend (g : ThroughLink c W) (z : ℝ × W.X) :=
  (1-z.1) • g.install (collarFraming c) z.2 + z.1 • g.install (upperFraming c) z.2

lemma out_bend (h : SeparatedHighStrands c s) (k : g.Admissible (collarFraming c) s)
    {x} (hx : x ∈ g.patch s) {t : ℝ} (ht : t ∈ seg) :
    g.bend (t, x) ∉ tangent W.toOpenManifold (g.patch s) x := by
  by_cases m : x ∈ g.chart '' shoulder
  · obtain ⟨p, hp, rfl⟩ := m
    have gt := g.upperFraming_shoulder h hp hx
    have ps := shoulder_slab hp
    unfold bend
    dsimp only
    rw [g.install_eq ps, g.install_eq ps, upperFraming, ite_eq_left gt, ← map_smul, ← map_smul,
        ← map_add]
    intro hw
    have hpul :=
      mem_tangent_of_map_mem (g.localDiffeo ps).immersionAt (g.map_patch (shoulder_core hp)).ge hw
    have e : fiberAngle c =ᶠ[𝓝[s] p] fun _ => 1 := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds gt)
        fun _ gt hx => h.upper _ hx gt
    let v := (1-t) • collarFraming c p + t • ThroughLinks.vertical c p
    have eq : dθ node (fiberAngle c) p v = 0 := by
      have d := hpul (smoothAt_fiberAngle c p) (smoothAt_const (B := smoothCircle) (1 : Circle)) e
      unfold v
      rw [dθ, ContinuousLinearMap.comp_apply, d, d_const]
      simp
    unfold v at eq
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, d_fiberAngle_vertical] at eq
    have npos : 0 < dθ node (fiberAngle c) p (collarFraming c p) :=
      d_fiberAngle_mix_pos c p (taper_seg _)
    have mpos : (0:ℝ) < 3 * multiplicity c := by cases c <;> norm_num [multiplicity]
    rcases ht.1.eq_or_lt with he|he
    · rw [← he] at eq
      linarith
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2) npos.le) (mul_pos he mpos)).ne' eq
  unfold bend
  dsimp only
  rw [g.install_raised_off m, ← add_smul, sub_add_cancel, one_smul]
  exact (FrameOnSupport.bare k).out x hx

lemma lift_frame (h : SeparatedHighStrands c s) (k : g.Admissible (collarFraming c) s) :
    ∃ d : g.Admissible (upperFraming c) s, k.framedLink.Isotopic d.framedLink := by
  have mn := FrameOnSupport.bare k
  have bz (x) : g.bend (0,x) = g.install (collarFraming c) x := by simp [bend]
  have bo (x) : g.bend (1,x) = g.install (upperFraming c) x := by simp [bend]
  have d : g.Admissible (upperFraming c) s := ⟨⟨mn.curveSet,
    fun _ => g.along_upperFraming h k, fun _ hx => by rw [← bo]; exact g.out_bend h k hx seg_one⟩,
    FrameOnSupport.mid k⟩
  have mf : RibbonFamily R W.toOpenManifold seg (fun _ => g.patch s) g.bend := by
    refine ⟨compact_seg.prod mn.compact,
      (Ribbon.smoothFamily_const (P := R) compact_seg k.framedLink).localFamilyParametrization, ?_, fun z hz => g.out_bend h k hz.2 hz.1⟩
    intro z hz
    let a := (mn.along z.2 hz.2).pre
      (C := R.prod W.toOpenManifold) smoothAt_snd.smoothGermWithin hz
      (eventually_mem_nhdsWithin.mono fun _ m => m.2)
    let b := (g.along_upperFraming h k hz.2).pre
      (C := R.prod W.toOpenManifold) smoothAt_snd.smoothGermWithin hz
      (eventually_mem_nhdsWithin.mono fun _ m => m.2)
    exact (a.smul ((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst).smoothGermWithin hz).add
      (b.smul smoothAt_fst.smoothGermWithin hz) hz
  exact ⟨d, Ribbon.isotopic mf rfl (fun _ hx => (k.frame hx).trans (bz _).symm)
    rfl (fun _ hx => (d.frame hx).trans (bo _).symm)⟩

end ThroughLink
end Western.ThroughLinks

end

end OAI.Geometry.ExoticSphere

/-! A smooth translation in the x-circle, depending on y,s and lifted to turns, acts in the
slab. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

structure Shear where
  amount : Circle × ℝ → ℝ
  smooth : ∀ p, SmoothAt ThroughLinks.Cylinder R amount p
  zero : ∀ p, 0.8 ≤ |p.2| → amount p = 0

namespace Shear
variable (r : Shear)

def map (t : ℝ) (p : NodeCoordinates) : NodeCoordinates :=
  ((p.1.1 * spin (t * r.amount (p.1.2, p.2)), p.1.2), p.2)

lemma map_start : r.map 0 = id := by
  funext p
  simp [Shear.map, Manifold.PlanarIsotopy.spin_zero]

lemma map_off {p : NodeCoordinates} (hp : 0.8 ≤ |p.2|) (t) : r.map t p = p := by
  rw [Shear.map, r.zero _ hp, mul_zero, Manifold.PlanarIsotopy.spin_zero, mul_one]

lemma map_inv (t p) : r.map (-t) (r.map t p) = p := by
  simp [Shear.map, Manifold.PlanarIsotopy.spin_neg]

lemma smoothAt_family (z) : SmoothAt (R.prod node) node (uncurry r.map) z :=
  ((smoothAt_snd.fst.fst.mulCirc
    (smoothAt_fst.mul ((smoothAt_snd.fst.snd.pair smoothAt_snd.snd).comp_smoothMap (r.smooth _))).wrap).pair
    smoothAt_snd.fst.snd).pair smoothAt_snd.snd

lemma smoothAt (t p) : SmoothAt node node (r.map t) p :=
  (smoothAt_constant_pair t).comp_smoothMap (r.smoothAt_family _)
where
 smoothAt_constant_pair (t : ℝ) : SmoothAt node (R.prod node) (fun q => (t, q)) p :=
   (smoothAt_const (B := R) t).pair smoothAt_id

/-- Velocity along the x-circle. -/
def run (p : NodeCoordinates) (t : ℝ) : NodeCoordinates :=
  ((p.1.1 * spin t, p.1.2), p.2)

lemma run_start (p) : run p 0 = p := by simp [run, Manifold.PlanarIsotopy.spin_zero]

lemma run_smoothAt (p t) : SmoothAt R node (run p) t :=
  (((smoothAt_const _).mulCirc (smoothAt_spin _)).pair (smoothAt_const _)).pair (smoothAt_const _)

lemma d_run (p : NodeCoordinates) : derivAt R node (run p) 0 (1 : ℝ) = axis p := by
  have a := (smoothAt_const (A := R) (B := smoothCircle) p.1.1).mulCirc (smoothAt_spin 0)
  have b := smoothAt_const (A := R) (B := smoothCircle) (x := (0 : ℝ)) p.1.2
  have c := smoothAt_const (A := R) (B := R) (x := (0 : ℝ)) p.2
  erw [(a.pair b).d_pair c, a.d_pair b, d_const, d_const]
  rfl

lemma d_axis (t p) : derivAt node node (r.map t) p (axis p) = axis (r.map t p) := by
  have e : r.map t ∘ run p = run (r.map t p) := by
    funext u
    simp only [run, Shear.map, comp_apply]
    rw [mul_right_comm]
  have k := DFunLike.congr_fun ((r.smoothAt t _).d_comp (run_smoothAt p 0)) (1 : ℝ)
  erw [e, d_run, ContinuousLinearMap.comp_apply, d_run, run_start] at k
  exact k.symm

lemma d_collarFraming (c t) (p : NodeCoordinates) :
    derivAt node node (r.map t) p (collarFraming c p) = collarFraming c (r.map t p) := by
  rcases le_or_gt p.2 0.85 with l|u
  · rw [collarFraming_low l, d_axis, collarFraming_low (p := r.map t p) l]
  have e : r.map t =ᶠ[𝓝 p] id :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds u)
      fun q (h : 0.85 < q.2) => r.map_off (by linarith [le_abs_self q.2]) t
  rw [d_congr e, d_id, e.eq_of_nhds]; rfl

variable {W : Manifold.Collars.OrientedManifold 3} {c : Bool} (g : ThroughLink c W)

/- Ambient translation isotopy supported in slab. -/
open Classical in
def lift (t : ℝ) (x : W.X) : W.X :=
  if h : x ∈ g.chart '' slab then g.chart (r.map t h.choose) else x

lemma lift_eq {p} (hp : p ∈ slab) (t) :
    r.lift g t (g.chart p) = g.chart (r.map t p) := by
  have h : g.chart p ∈ g.chart '' slab := mem_image_of_mem _ hp
  rw [lift, dite_eq_left h, g.inj h.choose_spec.1 hp h.choose_spec.2]

lemma lift_off {x} (hx : x ∉ g.chart '' slab) (t) :
    r.lift g t x = x := dite_eq_right hx

lemma lift_inv (t) : LeftInverse (r.lift g (-t)) (r.lift g t) := by
  intro x
  by_cases hx : x ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [r.lift_eq g hp, r.lift_eq g (p := r.map t p) hp, r.map_inv]
  rw [r.lift_off g hx, r.lift_off g hx]

lemma lift_germ_off {x} (hx : x ∉ g.chart '' core) :
    ∀ᶠ y in 𝓝 x, ∀ t, r.lift g t y = y := by
  let z := {p : NodeCoordinates | |p.2| ≤ 0.8}
  have zs : z ⊆ core := by
    intro p hp
    have h := abs_le.mp (show |p.2| ≤ 0.8 from hp)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have qc : IsCompact z := slab_compact.of_isClosed_subset
    (isClosed_le continuous_snd.abs continuous_const) (zs.trans core_slab)
  have w := qc.image_of_continuousOn (g.continuous.mono (zs.trans core_slab))
  filter_upwards [w.isClosed.isOpen_compl.mem_nhds
    (show x ∉ g.chart '' z from fun h => hx (image_mono zs h))] with y hy
  intro t
  by_cases m : y ∈ g.chart '' slab
  · obtain ⟨p, hp, rfl⟩ := m
    have l : ¬ |p.2| ≤ 0.8 := fun a => hy ⟨p,a,rfl⟩
    rw [r.lift_eq g hp, r.map_off (not_le.mp l).le]
  exact r.lift_off g m t

lemma lift_smoothAt_family (z) :
    SmoothAt (R.prod W.toOpenManifold) W.toOpenManifold (uncurry (r.lift g)) z := by
  obtain ⟨t, x⟩ := z
  by_cases hx : x ∈ g.chart '' core
  · obtain ⟨p, hp, rfl⟩ := hx
    have c := g.localDiffeo (core_slab hp)
    let a (w : ℝ × W.X) := r.map w.1 (c.inv w.2)
    have h : SmoothAt (R.prod W.toOpenManifold) node a (t, g.chart p) :=
      (smoothAt_fst.pair (smoothAt_snd.comp_smoothMap c.localDiffeoAt_inv.smoothAt)).comp_smoothMap (r.smoothAt_family _)
    have m : a (t, g.chart p) ∈ slab := by
      simp only [a, c.at_inv]
      exact core_slab hp
    refine (h.comp_smoothMap (g.smoothAt m)).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually c.right,
      continuous_snd.continuousAt.eventually (c.tendsto_inv (core_open.mem_nhds hp))]
      with q eq mq
    exact (r.lift_eq g (core_slab mq) q.1).symm.trans (congrArg _ eq)
  refine smoothAt_snd.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (r.lift_germ_off g hx)]
    with y hy using (hy y.1).symm

lemma lift_smoothAt (t x) :
    SmoothAt W.toOpenManifold W.toOpenManifold (r.lift g t) x :=
  (r.lift_smoothAt_family g (t, x)).slice

lemma lift_imm (t x) :
    ImmersionAt W.toOpenManifold W.toOpenManifold (r.lift g t) x := by
  have h : ImmersionAt W.toOpenManifold W.toOpenManifold (r.lift g (-t) ∘ r.lift g t) x := by
    rw [show r.lift g (-t) ∘ r.lift g t = id from funext (r.lift_inv g t)]
    exact localDiffeoAt_id.immersionAt
  exact h.of_comp (r.lift_smoothAt g t x) (r.lift_smoothAt g (-t) _)

lemma lift_frame (t x) :
    derivAt W.toOpenManifold W.toOpenManifold (r.lift g t) x (g.install (collarFraming c) x) =
      g.install (collarFraming c) (r.lift g t x) := by
  by_cases hx : x ∈ g.chart '' core
  · obtain ⟨p, hp, rfl⟩ := hx
    have e : r.lift g t ∘ g.chart =ᶠ[𝓝 p] g.chart ∘ r.map t :=
      eventually_of_mem (core_open.mem_nhds hp) fun _ m =>
        r.lift_eq g (core_slab m) t
    have e' :=
      DFunLike.congr_fun (d_congr (A := node) (B := W.toOpenManifold) e) (collarFraming c p)
    have hs := core_slab hp
    have hs' : r.map t p ∈ slab := hs
    erw [(r.lift_smoothAt g t _).d_comp (g.smoothAt hs), (g.smoothAt hs').d_comp
        (r.smoothAt t p)] at e'
    rw [r.lift_eq g hs, g.install_eq hs, g.install_eq hs']
    exact e'.trans (congrArg (derivAt node W.toOpenManifold g.chart (r.map t p))
        (r.d_collarFraming c t p))
  have e : r.lift g t =ᶠ[𝓝 x] id :=
    (r.lift_germ_off g hx).mono fun _ hy => hy t
  rw [d_congr e, d_id, e.eq_of_nhds]; rfl

lemma lift_image (s : Set NodeCoordinates) (t) :
    r.lift g t '' g.patch s = g.patch (r.map t '' s) := by
  apply Subset.antisymm
  · rintro _ ⟨x,(hx|⟨p,hp,rfl⟩),rfl⟩
    · rw [r.lift_off g hx.2]; exact Or.inl hx
    rw [r.lift_eq g hp.1]
    exact Or.inr ⟨r.map t p, ⟨hp.1, mem_image_of_mem _ hp.2⟩, rfl⟩
  · rintro y (hx|⟨q,⟨hq,p,hp,rfl⟩,rfl⟩)
    · exact ⟨_, Or.inl hx, r.lift_off g hx.2 _⟩
    exact ⟨_, Or.inr ⟨p, ⟨hq, hp⟩, rfl⟩, r.lift_eq g (p := p) hq t⟩

lemma map_framedLink_eq {s s' : Set NodeCoordinates} (t) (eq : r.map t '' s = s')
    (h : g.Admissible (collarFraming c) s) (k : g.Admissible (collarFraming c) s') {i j} :
    h.framedLink.map (r.lift g t) i j = k.framedLink := by
  have e : r.lift g t '' h.framedLink.s = k.framedLink.s :=
    (r.lift_image g s t).trans (congrArg _ eq)
  refine Ribbon.ext e ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Ribbon.map_v hx, h.frame hx, k.frame (e ▸ mem_image_of_mem _ hx)]
  exact r.lift_frame g t x

/-- Transport on local drawings. -/
lemma move {s s' : Set NodeCoordinates} (eq : r.map 1 '' s = s')
    (h : g.Admissible (collarFraming c) s) (k : g.Admissible (collarFraming c) s') :
    h.framedLink.Isotopic k.framedLink := by
  have e := Ribbon.isotopic_map h.framedLink
    (fun _ _ _ _ => r.lift_smoothAt_family g _)
    (fun t _ x _ => r.lift_imm g t x)
    (fun t _ => (r.lift_inv g t).injective.injOn)
  erw [r.map_framedLink_eq g 0 (by rw [r.map_start, image_id]) h h,
    r.map_framedLink_eq g 1 eq h k] at e
  exact e

end Shear
end Western.ThroughLinks

end

end OAI.Geometry.ExoticSphere
