import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.ExoticSphere.Holonomy.RoundDisk
import OAI.Geometry.ExoticSphere.MeridianTrace.ProductSheets
import OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

/-!
Describe signed configurations of framed points on a disk and the corresponding families of parallel
wires in its product with the circle.
-/

/-! ## Coordinates on configurations of framed points -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle

abbrev SignedWords := Word .bare

abbrev V := Skein.Euclidean 2

abbrev panel : OpenManifold 2 := TangleCategory.Euclidean 2

abbrev Mat := V →L[ℝ] V

abbrev y (v : V) := v 0

abbrev z (v : V) := v 1

def unitDisk : ProductChart where
  surface := Manifold.Collars.planeDisk
  cylinder := (SeamNormalization.circleProduct Manifold.Collars.planeDisk).withoutBoundary
  chart := ⟨Prod.swap, Manifold.Orientation.positive_swap Manifold.Orientation.circleOrientation Manifold.Collars.planeDisk.orientation, Prod.swap_injective⟩
  surjective := Prod.swap_surjective

lemma unitDisk_down : unitDisk.down = Prod.fst := by
  funext x
  exact congrArg Prod.snd (unitDisk.rev_frame x.swap)

def signOK (f : Mat) (b : Bool) : Prop :=
  f.det ≠ 0 ∧ (0 < f.det ↔ b = true)

structure FramedPoints (w : SignedWords) where
  pos : Fin w.n → V
  f : Fin w.n → Mat
  ok : ∀ i, signOK (f i) (w.sign i)
  small : ∀ i, ‖pos i‖ < 1
  inj : Injective pos

variable {w u : SignedWords}

namespace FramedPoints

variable (a b : FramedConfigurations.FramedPoints w)

lemma ext {a b : FramedConfigurations.FramedPoints w} (h : a.pos = b.pos) (g : a.f = b.f) :
    a = b := by
  cases a; cases b; cases h; cases g; rfl

def pt (i : Fin w.n) : Manifold.Collars.planeDisk.X :=
  ⟨a.pos i, mem_ball_zero_iff.mpr (a.small i)⟩

lemma pt_inj : Injective a.pt :=
  fun _ _ h => a.inj (congrArg Subtype.val h)

def unit (i : Fin w.n) : V ≃L[ℝ] V :=
  (LinearMap.equivOfDetNeZero _ (a.ok i).1).toContinuousLinearEquiv

lemma unit_fn (i : Fin w.n) : (a.unit i).toContinuousLinearMap = a.f i := rfl

def confSpec : TangleCategory.Configuration Manifold.Collars.planeDisk where
  sites := (finite_range a.pt).toFinset
  atSite _ h := a.unit ((Set.Finite.mem_toFinset _).mp h).choose

private opaque chosenConfiguration : {f : FramedConfigurations.FramedPoints w → TangleCategory.Configuration Manifold.Collars.planeDisk // f = confSpec} :=
  ⟨_, rfl⟩

def conf : TangleCategory.Configuration Manifold.Collars.planeDisk := chosenConfiguration.val a

lemma conf_eq : a.conf = a.confSpec :=
  congrFun chosenConfiguration.prop _

lemma conf_shows (x) : x ∈ a.conf.sites ↔ x ∈ range a.pt := by
  rw [conf_eq]
  exact Set.Finite.mem_toFinset _

lemma conf_has (i) : a.pt i ∈ a.conf.sites :=
  (a.conf_shows _).mpr ⟨_, rfl⟩

lemma conf_frame (i) : a.conf.w (a.pt i) = a.f i := by
  have h := a.conf_has i
  rw [conf_eq] at *
  rw [FramedPoints.w, dite_eq_left h]
  refine (congrArg (fun j => (a.unit j).toContinuousLinearMap) ?_).trans (a.unit_fn i)
  exact a.pt_inj ((Set.Finite.mem_toFinset _).mp h).choose_spec

lemma d_val (x : Manifold.Collars.planeDisk.X) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold panel Subtype.val x = .id ℝ V :=
  mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := x)

private lemma holonomyData_wind (x) :
    Manifold.Collars.planeDisk.orientation.field x = standardOrientation 2 := by
  have h := Manifold.Collars.openDisk_pos 2
  have d : AtlasOrientation.derivativeEquiv (h.regular x) = .refl ℝ (Skein.Euclidean 2) :=
    DFunLike.ext _ _ (fun v => DFunLike.congr_fun (d_val x) v)
  have r := h.preserves x
  rw [AtlasOrientation.PreservesAt, d] at r
  exact (map_id _).symm.trans r

lemma frame_sign {c : TangleCategory.Configuration Manifold.Collars.planeDisk}
    {x : Manifold.Collars.planeDisk.X} (hx : x ∈ c.sites) :
    signOK (c.w x) (positiveAt c x) := by
  rw [FramedPoints.w, dite_eq_left hx]
  refine ⟨(c.atSite x hx).toLinearEquiv.isUnit_det'.ne_zero, ?_⟩
  classical
  rw [positiveAt, decide_eq_true_eq, holonomyData_wind]
  have e := Orientation.map_eq_iff_det_pos (standardOrientation 2) (c.atSite x hx).toLinearEquiv
    (by simp [Skein.Euclidean])
  exact ⟨fun h => ⟨hx, e.mpr h⟩, fun ⟨_, h⟩ => e.mp h⟩

lemma signs (i : Fin w.n) :
    positiveAt a.conf (a.pt i) = w.sign i := by
  have h := frame_sign (a.conf_has i)
  rw [a.conf_frame] at h
  exact Bool.eq_iff_iff.mpr (h.2.symm.trans (a.ok i).2)

abbrev bareVacuumSite := nil .bare unitDisk.cylinder

def wire : EnhancedSewing.PhasedTangle bareVacuumSite := meridianWire a.conf

lemma pearls : RealizesWord unitDisk w a.pt a.wire := by
  refine ⟨a.conf, ⟨a.pt_inj, a.conf_shows, a.signs⟩, ?_⟩
  rw [unitDisk_down]
  exact meridianWire_w _

variable {a b}

lemma pt_mem (pt : Manifold.Collars.planeDisk.X) :
    ‖@id V pt.val‖ < 1 := mem_ball_zero_iff.mp pt.property

lemma eq_config {c : TangleCategory.Configuration Manifold.Collars.planeDisk}
    (hits : ∀ x, x ∈ c.sites ↔ x ∈ range a.pt)
    (checked : ∀ i, c.w (a.pt i) = a.f i) : c = a.conf := by
  apply spot_ext
  funext x
  by_cases h : x ∈ range a.pt
  · obtain ⟨i, rfl⟩ := h
    rw [checked, a.conf_frame]
  rw [FramedPoints.w, FramedPoints.w, dite_eq_right ((hits x).not.mpr h),
    dite_eq_right ((a.conf_shows x).not.mpr h)]

lemma haveFramedPoints {p : Fin w.n → Manifold.Collars.planeDisk.X}
    {c : TangleCategory.Configuration Manifold.Collars.planeDisk}
    (h : SignedConfiguration unitDisk w p c) : ∃ a : FramedConfigurations.FramedPoints w,
      a.pt = p ∧ a.conf = c := by
  have ok (i : Fin w.n) : signOK (c.w (p i)) (w.sign i) := by
    rw [← h.sign]
    exact frame_sign ((h.hit _).mpr ⟨_, rfl⟩)
  let a : FramedConfigurations.FramedPoints w :=
    ⟨Subtype.val ∘ p, c.w ∘ p, ok, fun i => pt_mem (p i),
    Subtype.val_injective.comp h.inj⟩
  exact ⟨a, rfl, (eq_config (a := a) (c := c) h.hit (fun _ => rfl)).symm⟩

lemma exists_framedPoints {p : Fin w.n → Manifold.Collars.planeDisk.X}
    {x : EnhancedSewing.PhasedTangle bareVacuumSite}
    (h : RealizesWord unitDisk w p x) : ∃ a : FramedConfigurations.FramedPoints w, a.pt = p ∧
      a.wire = x := by
  obtain ⟨c, hc, hx⟩ := h
  obtain ⟨a, rfl, rfl⟩ := haveFramedPoints hc
  rw [unitDisk_down] at hx
  exact ⟨a, rfl, PhasedTangle.ext hx.symm (x.compatiblePhase.bare_eq_one rfl).symm⟩

abbrev sliceMap (x : Manifold.Collars.planeDisk.X) :
    (meridianSmooth Manifold.Collars.planeDisk).X := (x, 1)

lemma smoothAt_slice (x) :
    SmoothAt Manifold.Collars.planeDisk.toOpenManifold (meridianSmooth Manifold.Collars.planeDisk)
      sliceMap x :=
  smoothAt_id.pair (smoothAt_const _)

lemma wire_slice (a : FramedConfigurations.FramedPoints w) :
    pullFrame Manifold.Collars.planeDisk.toOpenManifold (B :=
        meridianSmooth Manifold.Collars.planeDisk) sliceMap a.wire.tangle.w = a.conf.w := by
  funext x
  exact ((FramedPoints.smoothAt_slice x).pullFrame_comp smoothAt_fst _).trans
    (congrFun (pullFrame_id _) x)

lemma thread_eq {a : FramedConfigurations.FramedPoints u} (e : a.wire = b.wire) :
    a.conf = b.conf := by
  apply spot_ext
  rw [← wire_slice, ← wire_slice, e]

lemma ext_wire (pos : a.pt = b.pt) (e : a.wire = b.wire) : a = b := by
  refine ext (congrArg (Subtype.val ∘ ·) pos) ?_
  funext i
  rw [← conf_frame, pos, thread_eq e, conf_frame]

lemma reorder {a : FramedConfigurations.FramedPoints u} (e : a.wire = b.wire)
    (i : Fin u.n) (j : Fin w.n) (h : a.pt i = b.pt j) : u.sign i = w.sign j := by
  rw [← a.signs, h, thread_eq e, b.signs]

end FramedPoints

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

structure SmoothFrames (P : OpenManifold k) (s : Set P.X)
    (a : P.X → FramedConfigurations.FramedPoints w) :
    Prop where
  pos (i : Fin w.n) (q) : q ∈ s → SmoothGermWithin P panel (fun p => (a p).pos i) s q
  f (i : Fin w.n) (q) : q ∈ s → SmoothGermWithin P (vec Mat) (fun p => (a p).f i) s q

namespace FramedPoints

variable (a : FramedConfigurations.FramedPoints w)

open scoped Classical in
/-- Trivial extension from the chart. -/
def flat : Frame panel :=
  fun x => if h : x ∈ Skein.disk 2 then a.conf.w ⟨x, h⟩ else 0

lemma flat_pos (i) : a.flat (a.pos i) = a.f i := by
  rw [flat, dite_eq_left (show a.pos i ∈ Skein.disk 2 from (a.pt i).property)]; exact a.conf_frame i

lemma flat_shows : EnumeratesSupport a.flat a.pos := by
  refine ⟨Set.ext fun x => ?_, a.inj⟩
  by_cases h : x ∈ Skein.disk 2
  · have e : x ∈ TangleCategory.support a.flat ↔ (⟨x, h⟩ : Manifold.Collars.planeDisk.X) ∈ TangleCategory.support a.conf.w := by
      change a.flat x ≠ 0 ↔ _
      rw [flat, dite_eq_left h]; rfl
    rw [e, spot_support, SetLike.mem_coe, conf_shows]
    exact exists_congr (fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
  refine iff_of_false (fun ⟨i, hi⟩ => h (hi ▸ (a.pt i).property)) ?_
  exact fun n => n (dite_eq_right h)

lemma wire_absent (z : (meridianSmooth Manifold.Collars.planeDisk).X)
    (h : z ∈ TangleCategory.support a.wire.tangle.w) :
    z.1 ∈ TangleCategory.support a.conf.w := by
  intro hz
  apply h
  rw [wire, meridianWire_w, pullFrame_fst, hz]
  rfl

end FramedPoints

namespace SmoothFrames
variable {a : P.X → FramedConfigurations.FramedPoints w}

private lemma chart (p : P.X) (hp : p ∈ s) (x : Manifold.Collars.planeDisk.X) :
    RegularFamilyAt P Manifold.Collars.planeDisk.toOpenManifold s (fun q => (a q).conf.w) (p, x) ↔
      RegularFamilyAt P panel s (fun q => (a q).flat) (p, x.val) := by
  have h : LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold panel Subtype.val x :=
    (Manifold.Collars.openDisk_pos _).regular x
  let f : P.X × Manifold.Collars.planeDisk.X → V := fun z => z.2.val
  have e :
      pullFamily Manifold.Collars.planeDisk.toOpenManifold panel f (fun q => (a q).flat) =
        fun q => (a q).conf.w := by
    funext q y
    rw [pullFamily, pullFrame_eq, FramedPoints.flat, dite_eq_left
        (show y.val ∈ Skein.disk 2 from y.property)]
    dsimp only [f]; rw [FramedPoints.d_val]
    rfl
  have g : FiberwiseDiffeoAt P Manifold.Collars.planeDisk.toOpenManifold panel f s (p, x) :=
    ⟨hp, (h.smoothAt.comp smoothAt_snd).smoothGermWithin, h⟩
  rw [← e]
  exact ⟨g.regularFamily_of_pullback, g.pull⟩

lemma nice (h : SmoothFrames P s a) (p) (hp : p ∈ s) (x : Manifold.Collars.planeDisk.X) :
    RegularFamilyAt P Manifold.Collars.planeDisk.toOpenManifold s (fun q => (a q).conf.w)
      (p, x) := by
  have q : SpotLabels P s (e := panel.atlas.dim) (fun q => (a q).flat) p
      (fun i q => (a q).pos i) :=
    ⟨fun i => h.pos i _ hp, fun i => by
        rw [FramedPoints.flat_pos, ← FramedPoints.unit_fn]
        exact ((a p).unit i).surjective,
      fun i => (h.f i _ hp).congr (.of_forall fun _ => (FramedPoints.flat_pos _ i).symm),
      .of_forall fun q => (a q).flat_shows⟩
  exact (chart p hp x).mpr (q.regularFrameAt hp _)

lemma pt_ct (h : SmoothFrames P s a) (i) : ContinuousOn (fun q => (a q).pt i) s :=
  IsInducing.subtypeVal.continuousOn_iff.mpr fun _ hp => (h.pos i _ hp).continuous hp

lemma conf_compact (h : SmoothFrames P s a) (hc : IsCompact s) :
    ∃ K : Set Manifold.Collars.planeDisk.X, IsCompact K ∧ ∀ p ∈ s, TangleCategory.support (a p).conf.w ⊆ K := by
  refine ⟨_, isCompact_iUnion (fun i => hc.image_of_continuousOn (h.pt_ct i)), ?_⟩
  intro p hp y hy
  rw [spot_support, SetLike.mem_coe, FramedPoints.conf_shows] at hy
  obtain ⟨i, rfl⟩ := hy
  exact mem_iUnion.mpr ⟨i, p, hp, rfl⟩

lemma wide (h : SmoothFrames P s a) (hc : IsCompact s) :
    DecoratedTangleFamilyOn P s (fun p => decoratedTangle (a p).wire) := by
  obtain ⟨K, k, sub⟩ := h.conf_compact hc
  refine ⟨.const _, fun z hz => ⟨?_, fun _ => rfl, by simp⟩, ?_, ?_⟩
  · let f : P.X × (meridianSmooth Manifold.Collars.planeDisk).X → Manifold.Collars.planeDisk.X :=
      fun z => z.2.1
    refine RegularFamilyAt.pull_submersion (A := meridianSmooth Manifold.Collars.planeDisk) (F := f)
      (h.nice z.1 hz z.2.1) hz (smoothAt_snd.fst.smoothGermWithin) ?_
    change Surjective (derivAt (meridianSmooth Manifold.Collars.planeDisk)
        Manifold.Collars.planeDisk.toOpenManifold Prod.fst z.2)
    rw [d_fst]
    exact fun v => ⟨(v, 0), rfl⟩
  · rw [eventually_atInfinity]
    refine ⟨_, k.prod (isCompact_univ (X := Circle)), fun x hx p hp =>
      Fiber.ext (by_contra fun n => hx
        ⟨sub p hp ((a p).wire_absent x n), trivial⟩) rfl⟩
  · exact .of_forall fun x => isEmptyElim (show (OpenManifold.empty 2).X from x.1)

lemma of_wide (h : DecoratedTangleFamilyOn P s (fun p => decoratedTangle (a p).wire))
    (cp : ∀ i, ContinuousOn (fun q => (a q).pt i) s) :
    SmoothFrames P s a := by
  let f : P.X × Manifold.Collars.planeDisk.X → (meridianSmooth Manifold.Collars.planeDisk).X :=
    FramedPoints.sliceMap ∘ Prod.snd
  have e :
      pullFamily Manifold.Collars.planeDisk.toOpenManifold
        (meridianSmooth Manifold.Collars.planeDisk) f (fun p => (a p).wire.tangle.w) =
      fun p => (a p).conf.w :=
    funext fun p => (a p).wire_slice
  have n (i : Fin w.n) (p : P.X) (hp : p ∈ s) :
      RegularFamilyAt P panel s (fun q => (a q).flat) (p, (a p).pos i) := by
    apply (chart p hp ((a p).pt i)).mp
    rw [← e]
    refine RegularFamilyAt.pull (h.compatible _ hp).regularFrame hp
      (((FramedPoints.smoothAt_slice _).comp smoothAt_snd).smoothGermWithin) ?_
    intro _
    rw [e]; dsimp only; rw [FramedPoints.conf_frame, ← FramedPoints.unit_fn]
    exact ((a p).unit i).surjective
  have sp i p (hp : p ∈ s) : SmoothGermWithin P panel (fun q => (a q).pos i) s p := by
    obtain ⟨b, hb⟩ := (n i p hp).track hp ((a p).flat_shows.mem i)
    have cont : ContinuousWithinAt (fun q => (a q).pos i) s p :=
      (IsInducing.subtypeVal.continuousOn_iff.mp (cp i)) p hp
    exact hb.smoothWithin.congr (hb.eq cont rfl (.of_forall fun _ => (FramedPoints.flat_shows _).mem
          _)).symm
  refine ⟨sp, fun i p hp =>
    ((n i p hp).slope hp (sp i p hp) (.of_forall fun _ =>
      (FramedPoints.flat_shows _).mem _)).congr (.of_forall fun _ => FramedPoints.flat_pos _ _)⟩

end SmoothFrames

structure SortedChart {w} (a : FramedConfigurations.FramedPoints w) where
  e : Equiv.Perm (Fin w.n)
  inc : StrictMono (fun i => y (a.pos (e i)))
  vertical (i : Fin w.n) : 0 < y (a.f i vertical) ∧ z (a.f i vertical) = 0

namespace SortedChart

variable {a : FramedConfigurations.FramedPoints w} (s₁ : SortedChart a)

def key : OrderedConfig where
  config := a.conf
  ord := {
    n := w.n
    atIndex := a.pt ∘ s₁.e
    hits := fun x => by rw [a.conf_shows,s₁.e.surjective.range_comp]
    inc := s₁.inc
    positiveFraming := by
      intro x hx
      obtain ⟨i, rfl⟩ := (a.conf_shows x).mp hx
      have k := a.conf_frame i
      rw [FramedPoints.w, dite_eq_left hx] at k
      change 0 < y ((a.conf.atSite _ hx).toContinuousLinearMap Skein.SignedDisk.vertical) ∧
        z ((a.conf.atSite _ hx).toContinuousLinearMap Skein.SignedDisk.vertical) = 0
      rw [k]
      exact s₁.vertical i
  }

lemma sign : s₁.key.sign = w.sign ∘ s₁.e := funext fun _ => a.signs _

end SortedChart

lemma enum_unique {α : Type} (y : α → ℝ) {m n : ℕ}
    {p : Fin m → α} {q : Fin n → α}
    (hp : StrictMono (y ∘ p)) (hq : StrictMono (y ∘ q))
    (h : range p = range q) :
    m = n ∧ HEq p q := by
  have e := congrArg Set.ncard h
  rw [ncard_range_of_injective hp.injective.of_comp,
    ncard_range_of_injective hq.injective.of_comp, Nat.card_fin, Nat.card_fin] at e
  subst n
  refine ⟨rfl, heq_of_eq ?_⟩
  have card : (finite_range (y ∘ q)).toFinset.card = m := by
    rw [← ncard_eq_toFinset_card _ (finite_range _), ncard_range_of_injective hq.injective,
        Nat.card_fin]
  have key : y ∘ p = y ∘ q := (Finset.orderEmbOfFin_unique card
    (fun i => by rw [Finite.mem_toFinset, range_comp, ← h]; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
    hp).trans (Finset.orderEmbOfFin_unique card
      (fun i => (Finite.mem_toFinset _).mpr ⟨i, rfl⟩) hq).symm
  funext i
  obtain ⟨j, e⟩ := h.subset (mem_range_self i)
  have : j = i := hq.injective ((congrArg y e).trans (congrFun key i))
  subst j; exact e.symm

lemma key_ext {p q : OrderedConfig} (e : p.config = q.config) : p = q := by
  rcases p with ⟨_, m, p, h, hp, _⟩
  rcases q with ⟨_, n, q, g, hq, _⟩
  cases e
  obtain ⟨rfl, w⟩ := enum_unique _ hp hq (Set.ext fun x => (h x).symm.trans (g x))
  cases w; rfl

open Skein.CylinderMovie
open scoped ContDiff

lemma SmoothFrames.const (a : FramedConfigurations.FramedPoints w) :
    SmoothFrames P s (fun _ => a) :=
  ⟨fun _ _ _ => (smoothAt_const _).smoothGermWithin,
      fun _ _ _ => (smoothAt_const _).smoothGermWithin⟩

lemma SmoothFrames.change {k'} {Q : OpenManifold k'} {t : Set Q.X} {g : Q.X → P.X}
    {a : P.X → FramedConfigurations.FramedPoints w} (h : SmoothFrames P s a)
    (j : SmoothChangeOn Q P t s g) : SmoothFrames Q t (a ∘ g) := by
  have m (q) : ∀ᶠ x in 𝓝[t] q, g x ∈ s :=
    mem_of_superset self_mem_nhdsWithin fun _ hx => j.maps hx
  exact ⟨fun _ q hq => (h.pos _ _ (j.maps hq)).comp (j.smooth _ hq) hq (m q),
    fun _ q hq => (h.f _ _ (j.maps hq)).comp (j.smooth _ hq) hq (m q)⟩

lemma smoothFrames_germ {a : P.X → FramedConfigurations.FramedPoints w}
    (ext : ∀ p ∈ s, ∃ b : P.X → FramedConfigurations.FramedPoints w, SmoothFrames P s b ∧
        b =ᶠ[𝓝[s] p] a) :
    SmoothFrames P s a := by
  constructor
  · intro i p hp
    obtain ⟨b, h, e⟩ := ext p hp
    exact (h.pos i p hp).congr (by filter_upwards [e] with _ hx; rw [hx])
  · intro i p hp
    obtain ⟨b, h, e⟩ := ext p hp
    exact (h.f i p hp).congr (by filter_upwards [e] with _ hx; rw [hx])

structure FramedPath {w} (a b : FramedConfigurations.FramedPoints w) where
  curve : ℝ → FramedConfigurations.FramedPoints w
  left : curve 0 = a
  right : curve 1 = b
  smoothFrames : SmoothFrames R unitIntervalSet curve

namespace FramedPath

variable {a b c : FramedConfigurations.FramedPoints w} (p : FramedPath a b)

def const (a : FramedConfigurations.FramedPoints w) : FramedPath a a := ⟨_, rfl, rfl, .const a⟩

def reverse : FramedPath b a :=
  ⟨fun t => p.curve (1-t), by simpa using p.right, by simpa using p.left,
    p.smoothFrames.change flip01⟩

def sub {r s : ℝ} (hr : r ∈ unitIntervalSet) (hs : s ∈ unitIntervalSet) :
    FramedPath (p.curve r) (p.curve s) where
  curve t := p.curve (lerp t r s)
  left := by simp [lerp]
  right := by simp [lerp]
  smoothFrames := p.smoothFrames.change (lerp_mem_unitInterval .refl (.const _ hr) (.const _ hs))

lemma ease_mem (x) : CylinderMovie.transition x ∈ unitIntervalSet :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma ease_smoothAt (x) : SmoothAt R R CylinderMovie.transition x :=
  smoothAt_of_global (show ContDiff ℝ _ CylinderMovie.transition from
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff _

private lemma tweens_shiftedTransition (c : ℝ) :
    Tweens R unitIntervalSet (fun t : ℝ => CylinderMovie.transition (2*t-c)) :=
  ⟨fun _ _ => ease_mem _, fun _ _ => ((ease_smoothAt _).comp
    (smoothAt_of_global (A := R) (B := R) (show ContDiff ℝ ∞ (fun t : ℝ => 2*t-c) from by fun_prop).contMDiff _)).smoothGermWithin⟩

variable (q : FramedPath b c)

def cat : FramedPath a c where
  curve t := if t ≤ 1/2 then p.curve (CylinderMovie.transition (2*t-0)) else q.curve (CylinderMovie.transition (2*t-1))
  left := by norm_num [transition_zero,p.left]
  right := by norm_num [transition_one,q.right]
  smoothFrames := by
    apply smoothFrames_germ
    intro (t : ℝ) _
    by_cases ht : t < 2/3
    · refine ⟨_, p.smoothFrames.change (FramedPath.tweens_shiftedTransition 0), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (α := ℝ) ht)] with (x : ℝ) hx
      rw [Function.comp_apply]
      split
      · rfl
      · have l : CylinderMovie.transition (2*x-0) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have r : CylinderMovie.transition (2*x-1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith [show x < 2/3 from hx])
        rw [l, r, p.right, q.left]
    · have k : 1/2 < t := by linarith
      refine ⟨_, q.smoothFrames.change (FramedPath.tweens_shiftedTransition 1), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (α := ℝ) k)] with (x : ℝ) hx
      rw [ite_eq_right (not_le.mpr hx)]
      rfl

lemma cat_left (t) (h : t ∈ unitIntervalSet) :
    (p.cat q).curve (t/2) = p.curve (CylinderMovie.transition t) := by
  dsimp only [cat]
  rw [ite_eq_left (by linarith [h.2]), show 2*(t/2)-0 = t by ring]

lemma cat_right (t) (h : t ∈ unitIntervalSet) :
    (p.cat q).curve ((t+1)/2) = q.curve (CylinderMovie.transition t) := by
  rcases h.1.eq_or_lt with h | h
  · rw [← h, zero_add, cat_left _ _ _ one01, transition_zero, transition_one, p.right, q.left]
  dsimp only [cat]
  rw [ite_eq_right (by linarith), show 2*((t+1)/2)-1 = t by ring]

def Stays (p : FramedPath a b) (Q : FramedConfigurations.FramedPoints w → Prop) : Prop :=
  ∀ t ∈ unitIntervalSet, Q (p.curve t)

variable {p q} {Q : FramedConfigurations.FramedPoints w → Prop}

lemma Stays.left (h : p.Stays Q) : Q a := p.left ▸ h _ zero01

lemma Stays.right (h : p.Stays Q) : Q b := p.right ▸ h _ one01

lemma Stays.cat (h : p.Stays Q) (g : q.Stays Q) : (p.cat q).Stays Q := by
  intro t _
  dsimp only [FramedPath.cat]
  split
  · exact h _ (ease_mem _)
  · exact g _ (ease_mem _)

lemma Stays.reverse (h : p.Stays Q) : p.reverse.Stays Q :=
  fun _ ht => h _ (flip01.maps ht)

end FramedPath

namespace FramedPoints

def VerticallyFramed {w} (a : FramedConfigurations.FramedPoints w) :=
  ∀ i : Fin w.n, 0 < y (a.f i vertical) ∧ z (a.f i vertical) = 0

open ContinuousLinearMap

private lemma frame_spin {b : Bool} {f : Mat} (h : signOK f b) :
    ∃ g : ℝ → Mat, ContDiff ℝ ∞ g ∧ g 0 = f ∧ (∀ t, signOK (g t) b) ∧
      0 < y (g 1 vertical) ∧ z (g 1 vertical) = 0 := by
  have inj : Injective f := (LinearMap.equivOfDetNeZero _ h.1).injective
  let r := complexIsometry.toContinuousLinearEquiv
  let c : ℂ := r.symm (f vertical)
  let m (t : ℝ) := Complex.exp (-(↑c.arg * ↑t * Complex.I))
  have md : ContDiff ℝ ∞ m :=
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).neg.cexp)
  let g (t : ℝ) := r.toContinuousLinearMap.comp
    ((mul ℝ ℂ (m t)).comp (r.symm.toContinuousLinearMap.comp f))
  have app t v : g t v = r (m t * r.symm (f v)) := rfl
  have d : ContDiff ℝ ∞ g :=
    contDiff_const.clm_comp (((mul ℝ ℂ).contDiff.comp md).clm_comp contDiff_const)
  have g0 : g 0 = f := DFunLike.ext _ _ fun v => by simp [app,m]
  have nz (t) : (g t).det ≠ 0 :=
    mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp (not_ne_iff.mpr
      (LinearMap.ker_eq_bot.mpr
        (show Injective (g t) from fun _ _ e => inj (r.symm.injective
          (mul_left_cancel₀ (Complex.exp_ne_zero _) (r.injective e))))))
  have keeps {s t : ℝ} (h : 0 < (g t).det) : 0 < (g s).det := by
    by_contra! k
    obtain ⟨u, _, hu⟩ := isPreconnected_univ.intermediate_value₂
      (mem_univ s) (mem_univ t) (continuous_det.comp d.continuous).continuousOn
      continuousOn_const k h.le
    exact nz u hu
  refine ⟨g, d, g0, fun t => ⟨nz t,
    (show _ ↔ 0 < (g 0).det from ⟨keeps, keeps⟩).trans (g0.symm ▸ h.2)⟩, ?_⟩
  have one : g 1 vertical = r ↑‖c‖ := by
    rw [app]
    change r (m 1 * c) = _
    congr 1
    rw [mul_comm]
    simp only [m, Complex.ofReal_one, mul_one, Complex.exp_neg]
    exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mpr c.norm_mul_exp_arg_mul_I.symm
  have cn : 0 < ‖c‖ := norm_pos_iff.mpr (fun e =>
    (show vertical ≠ 0 from fun h => by simpa [vertical] using congrArg z h)
      ((map_eq_zero_iff f inj).mp ((map_eq_zero_iff r.symm r.symm.injective).mp e)))
  rw [one]
  simpa [r, complexIsometry, y, z] using cn

lemma spin (a : FramedConfigurations.FramedPoints w) :
    ∃ b : FramedConfigurations.FramedPoints w, b.VerticallyFramed ∧ ∃ p : FramedPath a b, ∀ t,
      (p.curve t).pos = a.pos := by
  choose g d zero ok hit using fun i => frame_spin (a.ok i)
  let x t : FramedConfigurations.FramedPoints w := {a with f := (fun i => g i t), ok := fun i => ok i t}
  exact ⟨x 1, hit, ⟨x, ext rfl (funext zero), rfl,
    ⟨fun _ _ _ => (smoothAt_const _).smoothGermWithin,
     fun i _ _ => (smoothAt_of_global (A := R) (B := vec Mat) (d i).contMDiff _).smoothGermWithin⟩⟩,
    fun _ => rfl⟩

end FramedPoints

end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
