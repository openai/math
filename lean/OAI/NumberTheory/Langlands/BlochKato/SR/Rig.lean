module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Field
public import OAI.NumberTheory.Langlands.BlochKato.SR.Watch
import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds

/-!
# Observation rigs

SR. Lightweight notations for working on ultrafilters, both at fixed
venues (assays) and over a sky. A rig specifies an index into words and a venue at
each stage (anchor).
Extend with a solar watch (`Lantern`), for observing a specified phase at
each stage. Basic validity means we have
good venues and solar laws; calibration is an additional condition.
Alternatively, we can make random observations at the axes, legs,
or rays, using the measures specified by `Field`. Localization to
a spot gives again a lantern.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {I : Type}

/-- Observation rig -/
structure Rig (T : Screen B S) (U : UFrame I) where
  i : I → T.I
  A : I → Venue T

namespace Rig

variable {U : UFrame I} (p : Rig T U)

abbrev X (j) := (T.E (p.i j)).X
abbrev view (o : Bool) (j) := T.view o (p.i j)
abbrev reg (a : T.R) (j) := (T.reg (p.i j) a).lab
abbrev k (j) := T.k (p.i j)
abbrev Gr (j) := T.Gr (p.i j)
abbrev Letter (j) := B.D.W (p.k j)
abbrev Label (j) := T.Label (p.i j)

structure Good : Prop where
  tends : Tendsto p.i U.f T.U.f
  venue (j) : (p.A j).Good

theorem Good.run {p : Rig T U} (h : p.Good) : T.Running :=
  (h.venue (Classical.choice U.nonempty)).toRunning

abbrev axisLaw (j) := (p.A j).axisLaw (p.i j)
abbrev rayLaw (f : T.Camera) (j) := (p.A j).rayLaw f (p.i j)
abbrev light (j) := (p.A j).light (p.i j)
abbrev legLaw (j) := TimeGroup.kappa (p.Gr j)
abbrev pose (r : Ribbon T.music) (j) := (p.A j).pose r (p.i j)
abbrev blur (j) := T.blur (p.i j)
abbrev record (j) := T.record (p.i j)
abbrev mark (j) := T.mark (p.i j) (p := (p.A j).p)

abbrev ArmSpot := U.Spot p.axisLaw
abbrev FaceSpot (f) := U.Spot (p.rayLaw f)
abbrev LegSpot := U.Spot p.legLaw

/-- Position of a relative spot (when finite pitch). -/
def Pitch (w : p.LegSpot) (z : T.music.Time) : Prop :=
  Tendsto (fun h => p.blur h.1 h.2) w.f (𝓝 z)

variable {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ j, Measure (Ω j)}

abbrev over (w : U.Spot μ) : Rig T w.u where
  i h := p.i h.1
  A h := p.A h.1

theorem Good.over {p : Rig T U} (h : p.Good) (w : U.Spot μ) : (p.over w).Good :=
  ⟨h.tends.comp w.fst, fun _ => h.venue _⟩

end Rig

/-- A watch on a rig -/
structure Lantern (T : Screen B S) (U : UFrame I) extends Rig T U where
  w : Watch U toRig.X

variable {U : UFrame I}

structure Lantern.Valid (l : Lantern T U) : Prop extends l.toRig.Good where
  watch : l.w.Valid

namespace Rig

variable (p : Rig T U)

/-- Solar observations over spots -/
abbrev axis (o b : Bool) (u : p.ArmSpot) : Lantern T u.u where
  toRig := p.over u
  w := {
    Ω := fun h => (p.light h.1).Arm
    e := fun h => (p.view o h.1).axis b (p.A h.1).p
    atPhase := fun h => h.2
  }

abbrev ray (o : Bool) (s : ℝ) {f} (u : p.FaceSpot f) : Lantern T u.u where
  toRig := p.over u
  w := {
    Ω := fun h => (p.light h.1).Face
    e := fun h => (p.view o h.1).ray (p.A h.1).p s
    atPhase := fun h => h.2
  }

abbrev leg (o : Bool) (u : p.LegSpot) : Lantern T u.u where
  toRig := p.over u
  w := {
    Ω := fun h => TimeGroup (p.Gr h.1)
    e := fun h => (p.view o h.1).rel
    atPhase := fun h => h.2
  }

variable {p} (h : p.Good)
include h

theorem Good.axis (o b u) : (p.axis o b u).Valid := by
  refine ⟨h.over _, ⟨?_⟩⟩
  intro x
  obtain ⟨law,pr⟩ := h.run.axis o (p.i x.1) b _ (h.venue x.1).good
  exact ⟨(h.run.sound o _).cone, ⟨_,_,law⟩,pr⟩

theorem Good.ray (o) {s} (hs : 0 < s) {f} (u : p.FaceSpot f) :
    (p.ray o s u).Valid := by
  refine ⟨h.over _, ⟨?_⟩⟩
  intro x
  obtain ⟨law,pr⟩ := h.run.ray o (p.i x.1) _ _ (h.venue x.1).good hs
  exact ⟨(h.run.sound o _).cone, ⟨_,_,law⟩,pr⟩

theorem Good.leg (o u) : (p.leg o u).Valid := by
  refine ⟨h.over _, ⟨?_⟩⟩
  intro x
  obtain ⟨law,pr⟩ := h.run.rel o (p.i x.1)
  exact ⟨(h.run.sound o _).cone, ⟨_,_,law⟩,pr⟩

end Rig

namespace Venue

/-- Rig of a fixed venue. -/
abbrev stage (A : Venue T) : Rig T T.U := ⟨id, fun _ => A⟩

theorem Good.stage {A : Venue T} (h : A.Good) : A.stage.Good :=
  ⟨tendsto_id, fun _ => h⟩

end Venue

namespace Sky

/-- Rig of a sky. -/
abbrev stage (Y : Sky T) : Rig T Y.V :=
  ⟨Prod.snd, fun h => (Y.A h.1).toVenue⟩

theorem Stable.stage {Y : Sky T} (h : Y.Stable) : Y.stage.Good := by
  refine ⟨?_,fun _ => (h.arena _).toGood⟩
  exact (Y.U.prodSnd T.U).tendsto

end Sky

/-- Representation of a passive system at a rig. -/
structure Forest (p : Rig T U) (G : Grove (Blocks n T.top)) where
  pt (j : I) {a : T.R} : G.X a → T.W (p.i j) a

namespace Forest

variable {p : Rig T U} {G : Grove (Blocks n T.top)} (F : Forest p G)

abbrev frame (a) : Scape p.X (p.reg a) (G.X a) :=
  ⟨G.o a,fun i => F.pt i⟩

structure Valid : Prop where
  law : G.Law
  slots : G.n = (n:ℝ)^2
  metric (a : T.R) : (F.frame a).Good U
  ins {a b c : T.R} (k : Join a b c) (x P) :
    (F.frame c).Close U (G.ins k x P) (fun j => T.ins (p.i j) k (F.pt j x) P)

variable {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ j, Measure (Ω j)}

abbrev over (w : U.Spot μ) : Forest (p.over w) G :=
  ⟨fun h => F.pt h.1⟩

theorem Valid.over {F : Forest p G} (h : F.Valid) (w : U.Spot μ) :
    (F.over w).Valid where
  law := h.law
  slots := h.slots
  metric a := ⟨fun x y => ((h.metric a).metric x y).comp w.fst⟩
  ins k x P := (h.ins k x P).comp w.fst

end Forest

namespace Arena

abbrev forest (A : Arena T) : Forest A.toVenue.stage A.g :=
  ⟨A.rep⟩

theorem Stable.forest {A : Arena T} (h : A.Stable) : A.forest.Valid :=
  ⟨h.law,h.slots,fun _ => ⟨h.dist_rep⟩,fun k x P =>
    (h.ins k x P).congr (fun _ => dist_comm ..)⟩

end Arena

theorem tendsto_twin {J : Type} {V : UFrame J} {E : Type*} [TopologicalSpace E]
    {x : I × J → E} {y : I → E} {z : E} (l : Tendsto y U.f (𝓝 z))
    (m : ∀ᶠ i in U.f, Tendsto (fun j => x (i,j)) V.f (𝓝 (y i))) :
    Tendsto x (U.prod V).f (𝓝 z) := by
  intro s hs
  apply (U.eventually_prod).mpr
  filter_upwards [l.eventually (eventually_eventually_nhds.mpr hs), m] with i h t
  exact t.eventually h

namespace Sky

abbrev forest (Y : Sky T) : Forest Y.stage Y.g :=
  ⟨fun h _ => Y.rep h⟩

namespace Stable
variable {Y : Sky T} (z : Y.Stable)
include z

theorem close {x : Y.g.X a} {u v} (e : Y.Z.Sees u x)
    (w : ∀ p, (Y.A p).Sees (u p) (fun i => v (p,i))) :
    (Y.forest.frame a).Close Y.V x v := by
  have d := Crown.Sees.dist_tends (Y.Z.sees_rep x) e
  rw [dist_self] at d
  refine tendsto_twin d (Eventually.of_forall fun p => ?_)
  have l := (z.arena p).dist_rep (Y.Z.rep _ x p) (u p)
  refine l.congr_dist ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [Real.dist_eq,abs_sub_comm,dist_comm, dist_comm _ ((Y.A p).rep i (u p))]
    exact abs_dist_sub_le ..) (w p)

theorem forest : Y.forest.Valid where
  law := z.crown.ready.toLaw
  slots := by
    obtain ⟨p,e⟩ := z.crown.n_eq.exists
    exact e.symm.trans (z.arena p).slots
  metric a := ⟨fun x y => tendsto_twin (Y.Z.tends a x y)
    (Eventually.of_forall fun p => (z.arena p).dist_rep ..)⟩
  ins k x P := z.close (z.crown.ins k P (Y.Z.sees_rep x)) (fun p => (z.arena p).ins ..)

end Stable
end Sky

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Spot transport of rig phases
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Rig

variable {I : Type} {U : UFrame I} (p : Rig T U)

def Fits (f : T.Camera) : Prop := ∀ᶠ j in U.f, (p.A j).fits f

theorem fits_front : p.Fits none := Eventually.of_forall fun _ => trivial

abbrev ArmIx := Σ j, (p.light j).Arm
abbrev FaceIx := Σ j, (p.light j).Face
abbrev LegIx := Σ j, TimeGroup (p.Gr j)

/-- Mirror ray spot. -/
def flip (f) (w : p.FaceSpot f) : p.FaceSpot (negative f) := by
  have h : U.Slide (p.rayLaw f) (p.rayLaw (negative f)) (fun _ => Prod.swap) := by
    cases f
    · exact Stills.swap_front U p.light
    · exact Stills.swap_window U p.light _
  exact h.spot w

abbrev twist (j : p.FaceIx) : p.FaceIx := ⟨j.1,j.2.swap⟩

abbrev wing (b : Bool) (j : p.FaceIx) : p.ArmIx := ⟨j.1,(p.light j.1).coord b j.2⟩

abbrev focus (r : Ribbon T.music) (j : p.FaceIx) : p.LegIx := ⟨j.1,p.pose r j.1 j.2⟩

theorem flip_tends (f) (w : p.FaceSpot f) : Tendsto p.twist w.f (p.flip f w).f :=
  le_rfl

/-- A face spot (on a ribbon) pointing to a relative spot -/
abbrev Focus (r : Ribbon T.music) (w : p.FaceSpot (some r)) (v : p.LegSpot) :=
  Tendsto (p.focus r) w.f v.f

def Near (r : Ribbon T.music) (w : p.FaceSpot (some r)) (z : T.music.Time) : Prop :=
  Tendsto (fun h => p.blur h.1 (p.pose r h.1 h.2)) w.f (𝓝 z)

theorem Pitch.focus {p : Rig T U} {r v w z} (h : p.Pitch v z) (e : p.Focus r w v) :
    p.Near r w z := by
  have d := Tendsto.comp h e
  exact d

theorem near (r) (w : p.FaceSpot (some r)) :
    ∃ z, p.Near r w z ∧ z.1.toAdd ∈ Set.Icc r.lo r.hi := by
  obtain ⟨z,a,b⟩ := Stills.window_pitch U p.light r w
  exact ⟨z,b,a⟩

theorem Near.mem {p : Rig T U} {r w z} (h : p.Near r w z) :
    z.1.toAdd ∈ Set.Icc r.lo r.hi := by
  obtain ⟨z',a,b⟩ := p.near _ w
  rwa [tendsto_nhds_unique h a]

theorem hit (r) (w : p.FaceSpot (some r)) :
    ∀ᶠ j in w.f, j.2 ∈ (p.A j.1).mount r (p.i j.1) :=
  Stills.window_hit U p.light r w

theorem at_pose (r) (w : p.FaceSpot (some r)) :
    ∀ᶠ j in w.f, p.blur j.1 (p.pose r j.1 j.2) ∈ r.band :=
  (p.hit r w).mono fun _ => (p.A _).pose_mem _ _

namespace Fits
variable {p} {f : T.Camera}

theorem flip (h : p.Fits f) : p.Fits (negative f) :=
  h.mono fun j => (p.A j).fits_neg

theorem spot (h : p.Fits f) : Nonempty (p.FaceSpot f) := by
  by_contra a
  have l : (∀ᶠ _ in U.tail (p.rayLaw f), False) :=
    UFrame.tail_iff_spot.mpr fun w => (a ⟨w⟩).elim
  have l' : Tendsto (fun j => p.rayLaw f j Set.univ) U.f (𝓝 0) :=
    by simpa using UFrame.eventually_tail.mp l
  apply (ENNReal.ofReal_pos.mpr (area_pos f)).ne'
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds l'
    (h.mono fun j u => ((p.A j).fold u (p.i j)).symm)

variable {r : Ribbon T.music}

theorem fits (h : p.Fits (some r)) :
    ∀ᶠ j in U.f, r.Fits (p.light j) := h.mono fun _ u => u _

theorem arm (h : p.Fits f) (b) (w : p.FaceSpot f) :
    ∃ v : p.ArmSpot, Tendsto (p.wing b) w.f v.f := by
  have s : U.Slide (p.rayLaw f) p.axisLaw (fun j => (p.light j).coord b) := by
    cases f
    · exact Stills.wing_front U p.light b
    · exact Stills.wing_window U p.light _ h.fits b
  exact ⟨s.spot w,le_rfl⟩

theorem relative (h : p.Fits (some r)) (w : p.FaceSpot (some r)) :
    ∃ v, p.Focus r w v :=
  ⟨(Stills.view_window U p.light _ h.fits).spot w,le_rfl⟩

theorem lift (h : p.Fits (some r)) {z v} (hz : p.Pitch v z) (band : z ∈ r.band) :
    ∃ w, p.Focus r w v :=
  Stills.lift_window U p.light r h.fits v band hz

theorem leg (h : p.Fits (some r)) (w : p.FaceSpot (some r)) :
    ∃ q, ∀ᶠ j in w.f, p.pose r j.1 j.2 = T.leg (p.i j.1) q j.2 :=
  Stills.window_leg U p.light r h.fits w

end Fits
end Rig

theorem Venue.stage_fits {A : Venue T} {f} (h : A.fits f) : A.stage.Fits f :=
  Eventually.of_forall fun _ => h

theorem Sky.Stable.stage_fits {Y : Sky T} (h : Y.Stable) (f) : Y.stage.Fits f :=
  (Y.U.prodFst T.U).tendsto.eventually (Y.fits h f)

end OAI.NumberTheory.Langlands.BlochKato.SR
