import OAI.Geometry.Manifold.SmoothCutoff
import OAI.Geometry.Skein.SeparatingCut.Coend
import OAI.Geometry.Skein.SeparatingCut.Grading
import OAI.Geometry.Skein.SeparatingCut.PhasedGluing
import OAI.Topology.LocalSections.Sphere

/-!
On a homotopy four-sphere one can choose phases near successive cuts. Independence of these choices
lets balanced pairings on phased fillings descend to ordinary relative modules.
-/

/-! ## Actual geometric crossing, with lifts -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

namespace PhasedFilling
variable {m n : Boundary S} {l : PhasedBoundary m} {j : PhasedBoundary n}

structure SuccessiveCuts (F : PhasedFilling α β) (l : PhasedBoundary m) (j : PhasedBoundary n) :
    Prop where
  raw : F.rep.SuccessiveCuts m n
  first : l.ExtendsNear F.u
  second : j.ExtendsNear F.u

namespace SuccessiveCuts

variable {F : PhasedFilling α β} (h : F.SuccessiveCuts l j)

include h
lemma start : F.CanCut l := ⟨h.raw.start,h.first⟩

lemma finish : F.CanCut j := ⟨h.raw.finish, h.second⟩

lemma rise : (F.upper h.start).CanCut j := ⟨h.raw.rise, h.second⟩

lemma fall : (F.lower h.finish).CanCut l := ⟨h.raw.fall,h.first⟩

def upperEnd := F.upper h.finish

def lowerEnd := F.lower h.start

def cylinder := (F.upper h.start).lower h.rise

lemma rise_upper : (F.upper h.start).upper h.rise = h.upperEnd :=
  PhasedFilling.ext h.raw.rise_upper rfl

lemma fall_lower : (F.lower h.finish).lower h.fall = h.lowerEnd :=
  PhasedFilling.ext h.raw.fall_lower rfl

lemma fall_upper : (F.lower h.finish).upper h.fall = h.cylinder :=
  PhasedFilling.ext h.raw.fall_upper rfl

lemma upper_action : (F.upper h.start).cls =
    (F.rep.upper h.raw.start).cutSign n.time • gluePhased h.upperEnd.cls h.cylinder.cls := by
  rw [(F.upper h.start).cls_cut h.rise, h.rise_upper]; rfl

lemma lower_action : (F.lower h.finish).cls =
    (F.rep.lower h.raw.finish).cutSign m.time • gluePhased h.cylinder.cls h.lowerEnd.cls := by
  rw [(F.lower h.finish).cls_cut h.fall, h.fall_upper, h.fall_lower]; rfl

end SuccessiveCuts
end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

namespace Phases
variable {S : Ambient} {t a b : ℝ}

structure Collapse (a b t : ℝ) where
  d : ℝ → ℝ
  continuous : Continuous d
  fixed : d =ᶠ[𝓝 t] fun _ => t
  stays : MapsTo d (Ioo a b) (Ioo a b)
  unchanged (v) : v ∉ Ioo a b → d =ᶠ[𝓝 v] id

theorem collapsible (i : t ∈ Ioo a b) : Nonempty (Collapse a b t) := by
  obtain ⟨f, h, g, w, v⟩ := Manifold.exists_smooth_cutoff 𝓘(ℝ, ℝ)
    isOpen_Ioo.isClosed_compl isClosed_singleton
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr i))
  let d := fun x => x + f x * (t - x)
  refine ⟨⟨d, ?_, ?_, ?_, ?_⟩⟩
  · exact continuous_id.add (h.continuous.mul (continuous_const.sub continuous_id))
  · filter_upwards [v t (mem_singleton t)] with y e
    simp [d, e]
  · intro y hy
    have z := g y
    unfold d
    change _ ∧ _ at z i hy
    by_cases j : t ≤ y
    · constructor <;> nlinarith
    push Not at j
    constructor <;> nlinarith
  · intro y hy
    filter_upwards [w y hy] with x e
    simp [d, e]

variable (S) (c : Collapse a b t)

open Classical in
def collapseCollar (x : S.X) : S.X :=
  if x ∈ S.collar.target then
    S.collar (c.d (S.height x), coreY S.collar x)
  else x

lemma collapseCollar_at {x} (e : x ∈ S.collar.target) :
    collapseCollar S c x = S.collar (c.d (S.height x), coreY S.collar x) := by
  classical
  unfold collapseCollar; rw [ite_eq_left e]

lemma collapseCollar_still {x} (e : x ∉ S.gap a b) :
    collapseCollar S c =ᶠ[𝓝 x] id := by
  filter_upwards [S.height_cont.continuousAt.eventually (c.unchanged _ e)] with y g
  by_cases q : y ∈ S.collar.target
  · rw [collapseCollar_at _ _ q, g, id_eq, ← S.height_symm q]
    exact S.collar.apply_symm_apply q
  classical unfold collapseCollar; exact ite_eq_right q

variable (k : Ioo a b ⊆ collarInterval) {x : S.X}

include k

lemma collapseCollar_near {s : ℝ} (j : s ∈ Ioo a b) (y : S.Y) :
    (s, y) ∈ S.collar.source := by
  rw [S.collar_source]; exact k j

lemma collapseCollar_change (e : x ∈ S.gap a b) :
    collapseCollar S c x = S.collar (c.d (S.height x), coreY S.collar x) :=
  collapseCollar_at S c (by rw [S.collar_target]; exact k e)

lemma collapseCollar_inside :
    MapsTo (collapseCollar S c) (S.gap a b) (S.gap a b) := by
  intro y e
  show S.height _ ∈ Ioo a b
  rw [collapseCollar_change _ _ k e, S.collar_height _ (collapseCollar_near _ k (c.stays e) _)]
  exact c.stays e

lemma collapseCollar_same : coreY S.collar ∘ collapseCollar S c = coreY S.collar := by
  funext y
  by_cases e : y ∈ S.gap a b
  · rw [comp_apply, collapseCollar_change _ _ k e]
    exact core_take _ (collapseCollar_near _ k (c.stays e) _)
  rw [comp_apply, (collapseCollar_still _ c e).self_of_nhds]; rfl

lemma collapseCollar_cont : Continuous (collapseCollar S c) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases e : y ∈ S.gap a b
  · have g := S.collar.continuousAt (collapseCollar_near S k (c.stays e) (coreY S.collar y))
    have t : y ∈ S.collar.target := by rw [S.collar_target]; exact k e
    let d := fun z => (c.d (S.height z), coreY S.collar z)
    have i : ContinuousAt d y :=
      (c.continuous.comp S.height_cont).continuousAt.prodMk_nhds (S.collar.symm.continuousAt t).snd
    refine (g.comp (f := d) i).congr ?_
    filter_upwards [S.gap_open.mem_nhds e] with x₁ e₁
    exact (collapseCollar_change S c k e₁).symm
  exact continuousAt_id.congr (collapseCollar_still _ c e).symm

lemma collapseCollar_maps {R} (w : S.gap a b ⊆ R) : MapsTo (collapseCollar S c) R R := by
  intro y g
  by_cases e : y ∈ S.gap a b
  · exact w (collapseCollar_inside S c k e)
  rwa [(collapseCollar_still S c e).self_of_nhds]

lemma collapseCollar_phase {B : FramedSubmanifold (Euclidean 3) S.Y 1} {p R u}
    (w : S.gap a b ⊆ R)
    (z : ∀ y ∈ S.gap a b, ProductAt S.collar p B y)
    (h : PhaseOn p R u) : PhaseOn p R (u ∘ collapseCollar S c) := by
  intro y j
  by_cases e : y ∈ S.gap a b
  · have g := collapseCollar_inside _ c k e
    apply (h (w g)).vary j ((collapseCollar_cont _ c k).continuousAt.continuousWithinAt)
      (collapseCollar_maps _ _ k w) (z _ e).pullsBackFrame (z _ g).pullsBackFrame
    rw [collapseCollar_same _ c k]
  exact (h j).congr j (((collapseCollar_still S c e).filter_mono nhdsWithin_le_nhds).fun_comp u)

lemma collapseCollar_const {x} (i : t ∈ Ioo a b) (e : S.height x = t) :
    collapseCollar S c =ᶠ[𝓝 x] slice S.collar t ∘ coreY S.collar := by
  have g : Tendsto S.height (𝓝 x) (𝓝 t) := e ▸ S.height_cont.continuousAt.tendsto
  filter_upwards [g.eventually c.fixed,
    S.gap_open.mem_nhds (show S.height x ∈ Ioo a b by rwa [e])] with y f g
  rw [collapseCollar_change _ _ k g, (show c.d (S.height y) = t from f)]; rfl

end Phases

namespace RelativeFilling
variable {S : Ambient} {a b : Boundary S} {F : RelativeFilling a b} {m : Cut S}

theorem CanCut.normalise
    (h : F.CanCut m.face) {u} (j : F.Phase u)
    {A : Set ℝ} (a₀ : A ∈ 𝓝 m.time) :
    ∃ v, F.Phase v ∧ (h.inducedPhase j).ExtendsNear v ∧
      ∀ x, S.height x ∉ A → v =ᶠ[𝓝 x] u := by
  obtain ⟨p, q, t, hq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem a₀ (inter_mem (isOpen_Ioo.mem_nhds m.wide) h.product_eventually))
  have k : Ioo p q ⊆ collarInterval := fun _ g => (hq g).2.1
  have d : ∀ x ∈ S.gap p q, x ∈ F.puncturedSlab ∧ ProductAt S.collar F.sheet m.link.sheet x :=
    fun _ g => (hq g).2.2 _ rfl
  obtain ⟨c⟩ := collapsible t
  refine ⟨_, collapseCollar_phase S c k (fun _ g => (d _ g).1) (B := m.link.sheet)
    (fun _ g => (d _ g).2) j,
    fun _ e => (collapseCollar_const S c k t e).fun_comp u,
    fun _ r => (collapseCollar_still S c (fun g => r (hq g).1)).fun_comp u⟩

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Lift existence from topological assumption -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

structure PhaseLiftability (S : Ambient) : Prop where
  splits (F : ClosedFilling S) : Phases.CircleCocyclesSplit F.puncturedSlab
  logs (F : ClosedFilling S) : Phases.HasCircleLogs F.puncturedSlab

variable {S : Ambient}

abbrev PhasedClosedFilling (S : Ambient) :=
  PhasedFilling (PhasedBoundary.low S) (PhasedBoundary.high S)

def RelativeFilling.withPhase (F : ClosedFilling S) {u} (h : F.Phase u) : PhasedClosedFilling S :=
  ⟨F, u, h, PhasedBoundary.extendsNear_low u, PhasedBoundary.extendsNear_high u⟩

namespace PhaseLiftability
variable (p : PhaseLiftability S) (F : ClosedFilling S)
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}
include p

theorem exists_phase : ∃ u, F.Phase u :=
  phase_of_split (p.splits F) F.valid.bounded.isClosed

theorem phaseAtCut (h : F.CanCut m.face) :
    ∃ u, F.Phase u ∧ ∃ t : PhasedBoundary m.face, t.ExtendsNear u := by
  obtain ⟨a, k⟩ := p.exists_phase F
  obtain ⟨v, f, j, _⟩ := h.normalise k univ_mem
  exact ⟨v, f, _, j⟩

theorem phaseAtBoth (q : F.CanCut m.face) (r : F.CanCut n.face)
    (h : m.time < n.time) :
    ∃ u, F.Phase u ∧ (∃ t : PhasedBoundary m.face, t.ExtendsNear u) ∧
      (∃ s : PhasedBoundary n.face, s.ExtendsNear u) := by
  obtain ⟨v, e, t, j⟩ := p.phaseAtCut F q
  obtain ⟨u, k, g, z⟩ := r.normalise e (Ioi_mem_nhds h)
  exact ⟨u, k, ⟨_, j.change fun x y => (z x (notMem_Ioi.mpr y.le)).symm⟩, _, g⟩

variable (Z : RelativeFilling m.face S.hi) (K : RelativeFilling S.lo m.face)

theorem pair :
    ∃ (t : PhasedBoundary m.face) (z : PhasedFilling t (PhasedBoundary.high S))
      (k : PhasedFilling (PhasedBoundary.low S) t),
        z.rep = Z ∧ k.rep = K := by
  obtain ⟨u, e, t, j⟩ := p.phaseAtCut _ (Z.glue_ready K)
  exact ⟨t, ⟨Z, u, RelativeFilling.phaseLeft e, j, PhasedBoundary.extendsNear_high u⟩,
    ⟨K, u, RelativeFilling.phaseRight e, PhasedBoundary.extendsNear_low u, j⟩, rfl, rfl⟩

theorem triple
    (Z : RelativeFilling n.face S.hi) (C : RelativeFilling m.face n.face)
    (K : RelativeFilling S.lo m.face) :
    ∃ (t : PhasedBoundary m.face) (s : PhasedBoundary n.face)
      (z : PhasedFilling s (PhasedBoundary.high S)) (c : PhasedFilling t s)
      (k : PhasedFilling (PhasedBoundary.low S) t),
        z.rep = Z ∧ c.rep = C ∧ k.rep = K := by
  obtain ⟨u, e, ⟨t, j⟩, s, g⟩ :=
    p.phaseAtBoth _ ((Z.glue C).glue_ready K)
      ((Z.glue_assoc C K).symm ▸ Z.glue_ready (C.glue K) : RelativeFilling.CanCut _ n.face)
      C.valid.lt
  have w := RelativeFilling.phaseLeft e
  exact ⟨t, s, ⟨Z, u, RelativeFilling.phaseLeft w, g, PhasedBoundary.extendsNear_high u⟩,
    ⟨C, u, RelativeFilling.phaseRight w, j, g⟩,
    ⟨K, u, RelativeFilling.phaseRight e, PhasedBoundary.extendsNear_low u, j⟩, rfl, rfl, rfl⟩

end PhaseLiftability

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Topological specialization -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped _root_.Topology ContinuousMap
open Function Set Filter
noncomputable section

variable {S : Ambient}

namespace PhaseLiftability
variable {G : Type} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]

theorem trivial_of_homotopyEquiv (e : S.X ≃ₕ FourSphere) (g : Topology.LocalSections.AllTrivial
      (unitSphere 5) G) :
    Topology.LocalSections.AllTrivial (univ : Set S.X) G := by
  classical
  intro F
  let h := fun x => (e x : Euclidean 5)
  have c : ContinuousOn h univ := (continuous_subtype_val.comp e.continuous).continuousOn
  let p := (fun x => if w : x ∈ unitSphere 5 then e.symm ⟨x, w⟩ else
    e.symm (Classical.arbitrary FourSphere))
  have j (x : FourSphere) : p (x : Euclidean 5) = e.symm x :=
    dite_eq_left x.2
  have v : ContinuousOn p (unitSphere 5) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact e.symm.continuous.congr (fun x => (j x).symm)
  have w := (g (F.pull v (mapsTo_univ p _))).pull.comp c (fun x _ => (e x).2)
  let ⟨k⟩ := e.left_inv
  let m := fun z : S.X × ℝ => k.extend z.2 z.1
  have y : Continuous m := by unfold m; fun_prop
  have a : F.TrivialAlong (fun x => m (x, 0)) univ :=
    w.congr (fun _ _ => by simp [m, h, j])
  have b := F.along_homotopy y.continuousOn (mapsTo_univ m _) isCompact_univ (s := 1) a
  exact F.trivialAlong_id.mp (b.congr (fun _ _ => by simp [m]))

theorem trivial_puncturedSlab (e : S.X ≃ₕ FourSphere)
    (p : Topology.LocalSections.AllTrivial (unitSphere 5) G) (q : Topology.LocalSections.AllTrivial
        (unitSphere 4) G)
    (F : ClosedFilling S) : Topology.LocalSections.AllTrivial F.puncturedSlab G := by
  rw [RelativeFilling.puncturedSlab, exterior, S.lo_time, S.hi_time, S.slab_all,
      show univ \ holes F.slots = (holes F.slots)ᶜ from inter_eq_right.mpr (subset_univ _)]
  exact (trivial_of_homotopyEquiv e p).punctured q _ F.valid.apart

end PhaseLiftability
open OAI.Topology.LocalSections

theorem PhaseLiftability.of_homotopySphere (h : Nonempty (S.X ≃ₕ FourSphere)) :
    PhaseLiftability S where
  splits F := (PhaseLiftability.trivial_puncturedSlab h.some
    (sphere_circle (by simp [Euclidean]))
    (sphere_circle (by simp [Euclidean])) F).splits
  logs F := (PhaseLiftability.trivial_puncturedSlab h.some
    (sphere_expKernel (by simp [Euclidean]))
    (sphere_expKernel (by simp [Euclidean])) F).logs

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## One-step changes and factorization for log motion -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

variable {S : Ambient}
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}

lemma RelativeFilling.CanCut.puncturedSlab_mem {a b : Boundary S} {F : RelativeFilling a b}
    (h : F.CanCut m.face) {x} (e : S.height x = m.time) :
    F.puncturedSlab ∈ 𝓝 x := by
  filter_upwards [S.gap_open.mem_nhds (show x ∈ S.gap a.time b.time from by
      rw [S.mem_gap, e];exact ⟨h.lt, h.gt⟩),
    (bodies_closed _).isOpen_compl.mem_nhds
      (show x ∈ (bodies F.slots)ᶜ from fun g => h.free x g e)]
    with z g i using ⟨S.gap_subset_slab g, fun j => i (holes_subset _ j)⟩

namespace PhasedFilling.PhaseChange
section
variable {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {F G : PhasedFilling α β}
  (h : PhaseChange F G) (p : F.CanCut l) (e : ZeroNearBoundary m.face h.θ)
include p e

lemma ready : G.CanCut l where
  raw := h.same ▸ p.raw
  seen := p.seen.change (fun _ j => by
    filter_upwards [e _ j, p.raw.puncturedSlab_mem j] with y t g
    have k := h.eq g
    rw [Pi.mul_apply, comp_apply, t, Pi.zero_apply, Circle.exp_zero, one_mul] at k
    exact k)

def upper (q : G.CanCut l) (e : ZeroNearBoundary m.face h.θ) :
    PhaseChange (F.upper p) (G.upper q) where
  same := RelativeFilling.ext (congrArg (fun y : RelativeFilling a b => y.slots.filter (up m.time)) h.same)
    (congrArg (fun y : RelativeFilling a b => y.sheet) h.same)
  θ := h.θ
  regular := h.regular.mono (RelativeFilling.puncturedSlab_upper p.raw)
  low := e
  high := h.high
  eq := h.eq.mono (RelativeFilling.puncturedSlab_upper p.raw)

def lower (q : G.CanCut l) (e : ZeroNearBoundary m.face h.θ) :
    PhaseChange (F.lower p) (G.lower q) where
  same := RelativeFilling.ext (congrArg (fun y : RelativeFilling a b => y.slots.filter (down m.time)) h.same)
    (congrArg (fun y : RelativeFilling a b => y.sheet) h.same)
  θ := h.θ
  regular := h.regular.mono (RelativeFilling.puncturedSlab_lower p.raw)
  low := h.low
  high := e
  eq := h.eq.mono (RelativeFilling.puncturedSlab_lower p.raw)

end

variable {F G : PhasedClosedFilling S}

lemma on_closed (p : PhaseLiftability S) (e : F.rep = G.rep) : Nonempty (PhaseChange F G) := by
  have j := G.phase
  rw [← e] at j
  obtain ⟨θ, r, g⟩ := compare_of_logs (p.logs F.rep) F.phase j
  exact ⟨⟨e, θ, r, quiet_lo θ, quiet_hi θ, g⟩⟩

lemma bisect (h : PhaseChange F G) (g : m.time < n.time) :
    ∃ (P : PhasedClosedFilling S) (a : PhaseChange F P) (b : PhaseChange G P),
      ZeroNearBoundary n.face a.θ ∧ ZeroNearBoundary m.face b.θ := by
  obtain ⟨f, r, _, d, s⟩ := Manifold.exists_smooth_cutoff 𝓘(ℝ, ℝ)
    (s := {n.time}) (t := {m.time}) isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr g.ne')
  let i := (f ∘ S.height)*h.θ
  have ci : ContinuousOn i F.rep.puncturedSlab :=
    (r.continuous.comp S.height_cont).continuousOn.mul h.regular
  have t := F.phase.twist (Circle.exp.continuous.comp_continuousOn ci)
  let P := F.rep.withPhase t
  have ii : ContinuousOn (i - h.θ) G.rep.puncturedSlab :=
    h.same ▸ ci.sub h.regular
  have w : EqOn ((Circle.exp ∘ (i - h.θ))*G.u) P.u G.rep.puncturedSlab := by
    rw [← h.same]
    intro x e
    rw [Pi.mul_apply, ← h.eq e]
    simp [Circle.exp_sub, P, RelativeFilling.withPhase, ← mul_assoc]
  refine ⟨P, ⟨rfl, i, ci, quiet_lo _, quiet_hi _, fun _ _ => rfl⟩,
    ⟨h.same.symm, i-h.θ, ii, quiet_lo _, quiet_hi _, w⟩, ?_, ?_⟩
  · show ZeroNearBoundary n.face i
    intro x e
    have z : Tendsto S.height (𝓝 x) (𝓝 n.face.time) := e ▸ S.height_cont.continuousAt.tendsto
    filter_upwards [z.eventually (d n.time rfl)] with y hy
    simp [i, hy]
  · show ZeroNearBoundary m.face (i-h.θ)
    intro x e
    have z : Tendsto S.height (𝓝 x) (𝓝 m.face.time) := e ▸ S.height_cont.continuousAt.tendsto
    filter_upwards [z.eventually (s m.time rfl)] with y hy
    simp [i, hy]

end PhasedFilling.PhaseChange

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## Lift dependence canceled at length zero

In this piece we only need the equation on classes from length one. We work with general
balanced families.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

structure PhasedPairing (S : Ambient) (W : Type*) [AddCommGroup W] [Module ℂ W] where
  pair {m : Cut S} (l : PhasedBoundary m.face) :
    PhasedModule l (PhasedBoundary.high S) →ₗ[ℂ] PhasedModule (PhasedBoundary.low S) l →ₗ[ℂ] W
  balanced {m n : Cut S} (l : PhasedBoundary m.face) (i : PhasedBoundary n.face) z c k :
    pair l (gluePhased z c) k = pair i z (gluePhased c k)

namespace PhasedPairing
variable {S : Ambient}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable (d : PhasedPairing S W)
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}
variable {F G : PhasedClosedFilling S}

def cutValue (h : F.CanCut l) :=
  F.rep.cutSign m.time • d.pair l (F.upper h).cls (F.lower h).cls

lemma cutValue_eq_between_cuts (h : F.SuccessiveCuts l i) :
    d.cutValue h.start = d.cutValue h.finish := by
  rw [cutValue, h.upper_action, cutValue, h.lower_action, map_smul,
    LinearMap.smul_apply, map_smul, smul_smul, smul_smul,
    d.balanced l i]
  exact congrArg (fun s => s • d.pair i h.upperEnd.cls (gluePhased h.cylinder.cls h.lowerEnd.cls))
    h.raw.sign_finish

lemma cutValue_eq_of_phaseChange (a : F.PhaseChange G)
    (e : PhasedFilling.ZeroNearBoundary m.face a.θ)
    (h : F.CanCut l) (k : G.CanCut l) : d.cutValue h = d.cutValue k := by
  rw [cutValue, cutValue, PhasedFilling.cls_phaseChange (a.upper h k e),
      PhasedFilling.cls_phaseChange (a.lower h k e), a.same]

variable {j : PhasedBoundary m.face}

/-- Same slice. Compare to another phase via an auxiliary slice. -/
theorem cutValue_phase_independent (p : PhaseLiftability S) (h : F.CanCut l) (k : G.CanCut j)
    (t : F.rep = G.rep) :
    d.cutValue h = d.cutValue k := by
  obtain ⟨n, g, u, ⟨b, s⟩, _⟩ := h.raw.next h.seen h.seen
  have c : F.SuccessiveCuts l b := ⟨⟨h.raw, u, g⟩, h.seen, s⟩
  obtain ⟨w⟩ := PhasedFilling.PhaseChange.on_closed p t
  obtain ⟨P, r₁, r₂, q₁, q₂⟩ := w.bisect g
  have h₁ := r₁.ready c.finish q₁
  have h₂ := r₂.ready k q₂
  have c' : P.SuccessiveCuts j b := ⟨⟨h₂.raw, h₁.raw, g⟩, h₂.seen, h₁.seen⟩
  exact (d.cutValue_eq_between_cuts c).trans
    ((d.cutValue_eq_of_phaseChange r₁ q₁ c.finish c'.finish).trans
      ((d.cutValue_eq_between_cuts c').symm.trans (d.cutValue_eq_of_phaseChange r₂ q₂ k c'.start).symm))

variable (z : PhasedFilling l (PhasedBoundary.high S)) (k : PhasedFilling (PhasedBoundary.low S) l)

lemma cutValue_glue :
    d.cutValue (z.glue_ready k) = d.pair l z.cls k.cls := by
  rw [cutValue, PhasedFilling.glue_rep, ← Cut.face_time, z.rep.glue_cutSign k.rep, one_smul,
    PhasedFilling.cls_glue_upper, PhasedFilling.cls_glue_lower]

lemma pair_phase_independent (p : PhaseLiftability S)
    (z' : PhasedFilling j (PhasedBoundary.high S)) (k' : PhasedFilling (PhasedBoundary.low S) j)
    (a : z.rep = z'.rep) (b : k.rep = k'.rep) :
    d.pair l z.cls k.cls = d.pair j z'.cls k'.cls :=
  (d.cutValue_glue z k).symm.trans
    ((d.cutValue_phase_independent p (z.glue_ready k) (z'.glue_ready k')
      (by rw [PhasedFilling.glue_rep,PhasedFilling.glue_rep,a,b])).trans (d.cutValue_glue z' k'))

variable (p : PhaseLiftability S)

include p in
private lemma exists_pairFilling (A : RelativeFilling m.face S.hi)
    (B : RelativeFilling S.lo m.face) :
    ∃ w, ∃ (t : PhasedBoundary m.face) (z : PhasedFilling t (PhasedBoundary.high S))
      (k : PhasedFilling (PhasedBoundary.low S) t),
      z.rep = A ∧ k.rep = B ∧ w = d.pair t z.cls k.cls :=
  let ⟨_, _, _, e, f⟩ := p.pair A B
  ⟨_, _, _, _, e, f, rfl⟩

def pairFilling (A : RelativeFilling m.face S.hi) (B : RelativeFilling S.lo m.face) : W :=
  (d.exists_pairFilling p A B).choose

lemma pairFilling_eq_pair : d.pairFilling p z.rep k.rep = d.pair l z.cls k.cls := by
  obtain ⟨t, z', k', e, f, w⟩ := (d.exists_pairFilling p z.rep k.rep).choose_spec
  exact w.trans (d.pair_phase_independent z' k' p z k e f)

end PhasedPairing

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Balanced lifted pairing is already defined on ordinary coend -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
namespace PhasedPairing
variable {S : Ambient}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable (d : PhasedPairing S W)
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}
variable (p : PhaseLiftability S)

lemma respectsLeft (K : RelativeFilling S.lo m.face) :
    RelativeFilling.Respects (fun Z => d.pairFilling p Z K) := by
  let J := (t : PhasedBoundary m.face) × {k : PhasedFilling (PhasedBoundary.low S) t // k.rep = K}
  refine PhasedFilling.lifts_respect (fun j : J => j.1) (fun _ => PhasedBoundary.high S) _
    (fun j => (d.pair j.1).flip j.2.val.cls) ?_ ?_
  · rintro ⟨t, k, g⟩ z
    change d.pairFilling p z.rep K = d.pair t z.cls k.cls
    exact (congrArg (d.pairFilling p z.rep) g.symm).trans (d.pairFilling_eq_pair ..)
  intro Z
  obtain ⟨t, z, k, h, g⟩ := p.pair Z K
  exact ⟨⟨t, k, g⟩, z, h⟩

lemma respectsRight (Z : RelativeFilling m.face S.hi) :
    RelativeFilling.Respects (d.pairFilling p Z) := by
  let J := (t : PhasedBoundary m.face) × {z : PhasedFilling t (PhasedBoundary.high S) // z.rep = Z}
  refine PhasedFilling.lifts_respect (fun _ => PhasedBoundary.low S) (fun j : J => j.1) _
    (fun j => d.pair j.1 j.2.val.cls) ?_ ?_
  · rintro ⟨t, z, h⟩ k
    change d.pairFilling p Z k.rep = d.pair t z.cls k.cls
    exact (congrArg (fun q => d.pairFilling p q k.rep) h.symm).trans (d.pairFilling_eq_pair ..)
  intro K
  obtain ⟨t, z, k, h, g⟩ := p.pair Z K
  exact ⟨⟨t, z, h⟩, k, g⟩

def pairRelative (m : Cut S) :=
  RelativeModule.lift₂ (@pairFilling S _ _ _ d m p) (d.respectsLeft p) (d.respectsRight p)

@[simp] lemma pairRelative_class (Z : RelativeFilling m.face S.hi)
    (K : RelativeFilling S.lo m.face) :
    d.pairRelative p m Z.cls K.cls = d.pairFilling p Z K := RelativeModule.lift₂_cls ..

lemma pairFilling_balance
    (Z : RelativeFilling n.face S.hi) (C : RelativeFilling m.face n.face)
      (K : RelativeFilling S.lo m.face) :
    d.pairFilling p (Z.glue C) K = d.pairFilling p Z (C.glue K) := by
  obtain ⟨t, s, z, c, k, rfl, rfl, rfl⟩ := p.triple Z C K
  rw [← PhasedFilling.glue_rep, ← PhasedFilling.glue_rep, d.pairFilling_eq_pair,
      d.pairFilling_eq_pair,
    ← gluePhased_cls, ← gluePhased_cls, d.balanced]

open BarStart in
lemma pairRelative_balance (z : UpperModule n) (c : Cylinder m n) (k : LowerModule m) :
    d.pairRelative p m (glueRelative z c) k = d.pairRelative p n z (glueRelative c k) := by
  induction z using RelativeModule.induction with
  | z => simp
  | add _ _ g h => simp [g,h]
  | smul _ _ g => simp [g]
  | gen =>
    induction c using RelativeModule.induction with
    | z => simp
    | add _ _ g h => simp [g,h]
    | smul _ _ g => simp [g]
    | gen =>
      induction k using RelativeModule.induction with
      | z => simp
      | add _ _ g h => simp [g,h,-glueRelative_class]
      | smul _ _ g => simp [g,-glueRelative_class]
      | gen => simp only [glueRelative_class,pairRelative_class]; exact d.pairFilling_balance ..

def toOrdinary : Balanced S W where
  pair := d.pairRelative p
  balance := d.pairRelative_balance p

lemma pair_balance (z : PhasedFilling l (PhasedBoundary.high S))
    (k : PhasedFilling (PhasedBoundary.low S) l) :
    (d.toOrdinary p).pair m z.rep.cls k.rep.cls =
      d.pair l z.cls k.cls :=
  (d.pairRelative_class p _ _).trans (d.pairFilling_eq_pair z k p)

end PhasedPairing

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## Substitution, liftability and the closed zero Thom sector

We use the signed separating cut's model of a phase.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped _root_.Topology ContDiff _root_.Manifold
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace PuncturedDisk
variable {S : Ambient} {G : Type} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]

open Phases OAI.Topology.LocalSections

section
variable (B : EmbeddedBall S.orientation) {A : Set S.X}

private def ballRetraction (i : A ∩ B.body = B.boundary) : Retraction A B.body where
  r y := B.chart (NormedSpace.normalize (B.chart.symm y))
  fixes := by
    rw [i]
    rintro _ ⟨x, a, rfl⟩
    have t := mem_sphere_zero_iff_norm.mp a
    simp only [id,
      B.chart.symm_apply_apply (B.disk_subset_source (Metric.sphere_subset_closedBall a)),
      NormedSpace.normalize_eq_self_of_norm_eq_one t]
  near := by
    rw [i]
    let N := NormedSpace.normalize (V := AmbientSpace) ∘ B.chart.symm
    let U := B.chart.target ∩ B.chart.symm ⁻¹' ({0} : Set AmbientSpace)ᶜ
    have o : IsOpen U :=
      (B.chart.symm.continuousOn).isOpen_inter_preimage B.chart.open_target
        isClosed_singleton.isOpen_compl
    have j : B.boundary ⊆ U := by
      rintro _ ⟨x, a, rfl⟩
      have d := B.disk_subset_source (Metric.sphere_subset_closedBall a)
      exact ⟨B.chart.mem_target d, by simpa [d] using
        (@ne_zero_of_mem_unit_sphere AmbientSpace _ ⟨x, a⟩)⟩
    have n : MapsTo N U (unitSphere 4) := fun y d =>
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize d.2)
    have m : MapsTo (B.chart ∘ N) U B.boundary := fun y d =>
      mem_image_of_mem _ (n d)
    have w : ContinuousOn (fun y => B.chart.symm y) U :=
      B.chart.symm.continuousOn.mono inter_subset_left
    have c : ContinuousOn (B.chart ∘ N) U :=
      B.chart.continuousOn.comp
        ((w.norm.inv₀ fun _ b => norm_ne_zero_iff.mpr b.2).smul w)
        (n.mono_right (Metric.sphere_subset_closedBall.trans B.disk_subset_source))
    intro x h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (j h))] with y k
    exact ⟨m k, ((c _ k).tendsto_nhdsWithin m).mono_left (by
      rw [o.nhdsWithin_eq k]
      exact nhdsWithin_le_nhds)⟩

private lemma trivial_of_attach_ball (i : A ∩ B.body = B.boundary) (h : IsClosed A)
    (g : AllTrivial (A ∪ B.body) G) (j : AllTrivial (unitSphere 4) G) :
    AllTrivial A G := by
  refine g.remove h B.body_closed (PuncturedDisk.ballRetraction B i) ?_
  rw [i]
  have e := Metric.sphere_subset_closedBall.trans B.disk_subset_source
  refine j.of_retract (B.chart.continuousOn.mono e) (fun x d => mem_image_of_mem _ d)
    (B.chart.symm.continuousOn.mono (B.boundary_sub.trans B.body_sub_target)) ?_ ?_
  · rintro _ ⟨x, d, rfl⟩
    rwa [B.chart.symm_apply_apply (e d)]
  exact fun _ b => B.chart.apply_symm_apply (B.body_sub_target (B.boundary_sub b))

end

lemma closed_disk_allTrivial : AllTrivial (closedDisk 4) G := by
  let H := fun p : AmbientSpace × ℝ => (max 0 (min 1 p.2)) • p.1
  have i (x : AmbientSpace) : H (x,0) = 0 := by simp [H]
  have j (x : AmbientSpace) : H (x,1) = x := by simp [H]
  have m : MapsTo H (closedDisk 4 ×ˢ univ) (closedDisk 4) := by
    rintro ⟨x, t⟩ ⟨e, -⟩
    let a := max (0 : ℝ) (min 1 t)
    apply mem_closedBall_zero_iff.mpr
    change ‖a • x‖ ≤ _
    have hz : 0 ≤ a := le_max_left ..
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (min_le_left ..)))
      (mem_closedBall_zero_iff.mp e)
  intro F
  have q : F.TrivialAlong (fun x => H (x, 0)) (closedDisk 4) :=
    (F.trivialAlong_const 0).congr fun x _ => (i x).symm
  have k : Continuous H := by unfold H; fun_prop
  exact F.trivialAlong_id.mp ((F.along_homotopy k.continuousOn m (isCompact_closedBall ..)
        (s := 1) q).congr fun _ _ => j _)

omit [IsTopologicalGroup G] in
lemma port_retract (B : EmbeddedBall S.orientation) (K : Set AmbientSpace) (c : K ⊆ closedDisk 4)
    (h : AllTrivial K G) :
    AllTrivial (B.chart '' K) G := by
  have e := c.trans B.disk_subset_source
  have w : B.chart '' K ⊆ B.chart.target := image_subset_iff.mpr fun _ a => B.chart.mem_target (e a)
  apply h.of_retract (B.chart.continuousOn.mono e) (fun x d => mem_image_of_mem _ d)
    (B.chart.symm.continuousOn.mono w) _ (fun _ b => B.chart.apply_symm_apply (w b))
  rintro _ ⟨x, d, rfl⟩
  rwa [B.chart.symm_apply_apply (e d)]

lemma cut_logs (B : EmbeddedBall S.orientation) : HasCircleLogs B.boundary :=
  (port_retract B (unitSphere 4)
  Metric.sphere_subset_closedBall (sphere_expKernel (by simp))).logs

lemma cut_extension (B : EmbeddedBall S.orientation) : Extends B.boundary Circle :=
  extends_circle (cut_logs B) ((isCompact_sphere ..).image_of_continuousOn
    (B.chart.continuousOn.mono (Metric.sphere_subset_closedBall.trans B.disk_subset_source))).isClosed

lemma punctured_allTrivial {A : Set S.X} (hc : IsClosed A) (hs : AllTrivial A Circle)
    {l : List (Slot S)} (h : l.Pairwise Slot.Apart)
    (j : ∀ s ∈ l, s.port.body ⊆ A) : AllTrivial (A \ holes l) Circle := by
  classical
  induction l with
  | nil => simpa
  | cons t l ih =>
    obtain ⟨d, e⟩ := List.pairwise_cons.mp h
    have r := ih e (fun s w => j s (by simp [w]))
    have a : t.port.body ⊆ A \ holes l := by
      intro x b; refine ⟨j t (by simp) b, fun k => ?_⟩
      obtain ⟨s, g, u⟩ := (mem_holes l).mp k
      exact Set.disjoint_left.mp (d s g) b (s.port.inside_sub u)
    refine PuncturedDisk.trivial_of_attach_ball t.port ?_ (hc.sdiff (holes_open _)) ?_
      (sphere_circle (by simp [Euclidean]))
    · ext x
      rw [holes_cons]; constructor
      · intro k
        have s := k.2; rw [t.port.body_eq] at s; exact s.resolve_left (fun u => k.1.2 (Or.inl u))
      intro z
      have u := t.port.boundary_sub z
      exact ⟨⟨(a u).1, fun k => (a u).2 (k.resolve_left fun p =>
        Set.disjoint_left.mp t.port.inside_disj_boundary p z)⟩, u⟩
    rw [holes_cons, show A \ (t.port.inside ∪ holes l) ∪ t.port.body = _ from ?_]; exact r
    exact Subset.antisymm (union_subset (sdiff_subset_sdiff Subset.rfl subset_union_right) a)
      (fun x y =>
      if z : x ∈ t.port.inside then Or.inr (t.port.inside_sub z) else Or.inl ⟨y.1, fun k => y.2 (k.resolve_left z)⟩)

end PuncturedDisk

end

end OAI.Geometry.Skein.SeparatingCut
