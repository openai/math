module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField CapsuleExposure PacketTravel MemoryGeometry Set Metric
open ResponseSwitch (Phase)

variable [Scale] [Width]

class Locator where
  pick (p : Phase) (k : Crew) : Ultra (Idx k) → AsymptoticVector3
  ni (p k) : NearlyInternal (pick p k)
  cube (p k j) : pick p k j ∈ Icc 0 1

variable [Params] [Roster]

def OnRoster (p : Phase) (k : Crew) (f : Ultra (Idx k) → AsymptoticVector3) :=
  ∀ r : Crew.carries p k, ∃ read : AsymptoticVector3 → AsymptoticVector3,
    Regular read ∧
    MapsTo read (closedBall 0 1) (abroad (house p k)) ∧
    (∀ c ∈ closedBall (0 : AsymptoticVector3) 1, JetBound (closedBall 0 1) read c toll) ∧
    (∀ j, read (f j) = site r j)

class LocatorLaw [Locator] : Prop where
  books (p k) : OnRoster p k (Locator.pick p k)

private theorem choose_pick [Census] [Roster.Sound] (p k) :
    ∃ f : Ultra (Idx k) → AsymptoticVector3, NearlyInternal f ∧
      (∀ j, f j ∈ Icc 0 1) ∧ OnRoster p k f := by
  by_cases r : Crew.carries p k
  · obtain ⟨read, w, hread, hmap, hjet, h⟩ := Census.cube (house p k)
    have hloc (j : Ultra (Idx k)) :
        ∃ c ∈ Icc (0 : AsymptoticVector3) 1, read c = site r j ∧
          VRep (fun i => w i (Raw.site r (reprSeq j i))) c := by
      obtain ⟨hc, c, -, hw, hs⟩ := h _ (Raw.ok_site r (reprSeq j))
      refine ⟨c, ⟨fun k => ?_, fun k => ?_⟩, hs.eq (site_represents r (represents_reprSeq j)), hw⟩
      · exact Represents.zero.le (hw k) (hc.mono fun _ hi => (hi k).1)
      · exact (hw k).le Represents.one (hc.mono fun _ hi => (hi k).2)
    choose f hf he hw using hloc
    refine ⟨f, ⟨fun i j => (w i (Raw.site r j)).ofLp, ?_⟩, hf,
      fun _ => ⟨read, hread, hmap, hjet, he⟩⟩
    intro J j _ hj
    exact (hw j).congr ((Ultra.ev_eq (represents_reprSeq j) hj).mono fun i e => by simp only [e])
  · exact ⟨fun _ => 0, .const _, fun _ => left_mem_Icc.mpr zero_le_one,
      fun h => (r h).elim⟩

end StableCascade.CascadeTransport

namespace StableCascade.CascadeTransport

theorem locator : WStep (PacketTravel.Census MemoryGeometry.Roster.Sound) (Locator : LocatorLaw) := by
  filter_upwards
  intros
  choose f hni hf hl using choose_pick
  let loc : Locator := ⟨f, hni, hf⟩
  exact ⟨loc, ⟨hl⟩⟩

end StableCascade.CascadeTransport

/-!
## Histories from an entry

For through-leg formulas, in particular reception in cabins,
we can keep a single history of all the pod coefficients.
This too is nearly internal as a function of the booking site.

* `PodCad.models`: representatives.
* `PodCad.history`: existence of a field in the history space.
* `PodCad.rider`: representatives for Atlas lookups.
-/

namespace StableCascade.CascadeTransport.PodCad
open Set Filter Analysis.AsymptoticField PacketTravel
open scoped FastVector FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

abbrev Kit := (AsymptoticVector3 × AsymptoticMatrix3 × AsymptoticMatrix3) ×
    (AsymptoticVector3 × AsymptoticMatrix3)

def kit (e : Entry) (h : House) (t : Hyper ℝ) (s : AsymptoticVector3) : Kit :=
  ((e.pos t s, e.arm h t s, (e.arm h t s)⁻¹), e.vel t s, e.speed h t s)

/-- Pod readings at an active time. -/
structure Models (q : RepresentativeSequence Pod)
    (T : RepresentativeSequence ℝ) (K : Kit) : Prop where
  pos : VRep (fun i => (q i).center (T i)) K.1.1
  arm : MRep (fun i => (q i).arm (T i)) K.1.2.1
  inv : MRep (fun i => ((q i).arm (T i)).inverse) K.1.2.2
  vel : VRep (fun i => (q i).velocity (T i)) K.2.1
  speed : MRep (fun i => (q i).speed (T i)) K.2.2

variable {e : Entry} {l : Leg} {h : House} {T : RepresentativeSequence ℝ} {t : Hyper ℝ}

lemma det (he : e.Ok l h) {s} (hs : s ∈ abroad h) (ht : t ∈ l.full) :
    (e.arm h t s).det ≠ 0 := (he.det_pos ht hs).ne'

theorem models (he : e.Ok l h) {s} (hs : s ∈ abroad h) {S} (hS : VRep S s)
    (ht : t ∈ l.active) (hT : Represents T t) :
    Models (fun i => e.pod i h (S i)) T (kit e h t s) := by
  have ha := Ico_subset_Icc_self ht
  have hm := he.represents_arm hT ha hS hs
  exact ⟨he.represents_center hT ha hS hs, hm, hm.inverse (det he hs ha),
    he.represents_velocity hT ht hS hs, he.represents_speed hT ht hS hs⟩

/-! ### Building the history

First without the inverse; then add that field by postcomposition,
using that the determinant on a leg is a fixed unit.
-/

private abbrev Page := AsymptoticVector3 × AsymptoticMatrix3
private abbrev Page₀ := (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ

private def page (q : Pod) (t : ℝ) : Page₀ × Page₀ :=
  (((q.center t).ofLp, matEquiv.symm (q.arm t)),
   (q.velocity t).ofLp, matEquiv.symm (q.speed t))

omit [Scale] [Params] in
private theorem cad {q : Pod} (h : q.Runs) : IsCad (page q) := by
  have hq : Continuous (fun A : Mat 3 3 => matEquiv.symm A) :=
    (matEquiv (m := 3) (n := 3) (𝕜 := ℝ)).symm.toContinuousLinearEquiv.continuous
  have hg : Continuous (fun z : R3 => z.ofLp) := by fun_prop
  exact ((h.center_cad.map hg).prod (h.arm_cad.map hq)).prod
    ((h.velocity_cad.map hg).prod (h.speed_cad.map hq))

private def read (he : e.Ok l h) (i : ℕ) (s : Fin 3 → ℝ) : Cad (Page₀ × Page₀) :=
  Cad.segment l.start l.stop ⟨_, cad (he.carries i (WithLp.toLp 2 s))⟩

private def pair (e : Entry) (l : Leg) (h : House) (s : AsymptoticVector3)
    (t : Hyper ℝ) : Page × Page :=
  if t ∈ l.active then ((e.pos t s, e.arm h t s), e.vel t s, e.speed h t s)
  else 0

private lemma read_at (he : e.Ok l h) {s} (hs : s ∈ abroad h) {S} (hS : Represents S s)
    (T : RepresentativeSequence ℝ) :
    Represents (fun i => read he i (S i) (T i)) (pair e l h s (Hyper.mk T)) := by
  have iff : Hyper.mk T ∈ l.active ↔ (Ev i, T i ∈ Ico l.start l.stop) :=
    l.mk_active _
  simp only [pair]
  split
  · rename_i ht
    have hq := models he hs (S := fun i => WithLp.toLp 2 (S i)) hS ht (T := T) rfl
    let q i := e.pod i h (WithLp.toLp 2 (S i))
    refine Represents.congr (x := fun i => page (q i) (T i))
      ⟨⟨hq.pos, hq.arm⟩, hq.vel, hq.speed⟩ ?_
    filter_upwards [iff.mp ht] with i ht
    erw [read, Cad.segment_apply, ite_eq_left ht]
    rfl
  · rename_i ht
    refine Represents.zero.congr ?_
    filter_upwards [holds_not.mpr (iff.not.mp ht)] with i ht
    erw [read, Cad.segment_apply, ite_eq_right ht]

theorem history (he : e.Ok l h) :
    ∃ F : AsymptoticVector3 → MCad Kit, NearlyInternalOn F (abroad h) ∧ ∀ s ∈ abroad h, ∀ t,
      F s t = if t ∈ l.active then kit e h t s else 0 := by
  let p (s : AsymptoticVector3) : MCad (Page × Page) := MCad.lift (fun i => read he i (reprSeq s i))
  have hp s (hs : s ∈ abroad h) (t) : p s t = pair e l h s t :=
    MCad.lift_apply _ (read_at he hs (represents_reprSeq _)) _
  have np : NearlyInternalOn p (abroad h) := by
    refine ⟨read he, fun S s hs hS => MCad.represents_iff.mpr fun T => ?_⟩
    rw [hp s hs]
    exact read_at he hs hS T
  let g (z : Page × Page) : Kit :=
    ((z.1.1, z.1.2, ((pitch * magnify l) ^ 3)⁻¹ • z.1.2.adjugate), z.2)
  have ng : NearlyInternal g := by unfold g; fun_prop
  let a := Hyper.std l.start
  let b := Hyper.std l.stop
  refine ⟨fun s => MCad.segment a b (MCad.post g (p s)), ?_, fun s hs t => ?_⟩
  · exact NearlyInternalOn.segment ((MCad.ni_post ng).after np) (.const a) (.const b)
  · rw [MCad.segment_apply, MCad.post_apply ng, hp s hs]
    change (if t ∈ l.active then _ else _) = _
    split
    · rename_i ht
      simp only [kit, pair, ht, ite_true, g, Matrix.inv_def, Ring.inverse_eq_inv,
        he.arm_det (Ico_subset_Icc_self ht) hs]
    · rfl

open CapsuleExposure MemoryGeometry

theorem rider [Width] [Roster] [Census] [Roster.Sound]
    {a : Atlas l} (ha : a.Ok) {k} (r : rides l k)
    {J j} (hJ : Represents J j) (ht : t ∈ l.active) (hT : Represents T t) :
    let d := house (route l) k
    Models (fun i => a.pod i (port r (J i))) T (kit (a.entry d) d t (site r j)) := by
  simp only [Atlas.pod_port]
  exact models (ha _ (opens ..)) (site_abroad ..) (site_represents r hJ) ht hT

end StableCascade.CascadeTransport.PodCad

end

end OAI.MathematicalPhysics.NavierStokes
