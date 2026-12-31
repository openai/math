module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.HelmVoyage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Literal berth clearance

Bookings give clearance, at the level of **centers**.

* Issue trip runs alongside Main. Far from the D seal even with a buffer;
  high E at issue endpoint.
* Two concurrent midday trips. Centers separated across routes.

We need not compare paths here; after small pose and within cradle,
clearance in use follows by triangle inequalities.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Airspace

open StableCascade Analysis.AsymptoticField Set Metric PacketTravel PhysicalCascade Guard
open MemoryGeometry CascadeTransport Helm
open scoped FastCol FastVector

section

variable [Scale] [p : Params]

omit [Params] in
lemma wakes_issue (i : ℕ) : span .issue ⊆ wakes i :=
  Icc_subset_Icc time13.ge (Age.R.good i).one_lt_last.le

/-- Buffer around an issue-trip center. Wider before reset. -/
def Near (i : ℕ) (t : ℝ) (x y : R3) : Prop :=
  ‖y - x‖ ≤ scalePower (-p.B 267) i ∨ t ≤ 0.30 ∧ ‖y - x‖ ≤ 1

def High [Almanac] (i : ℕ) (t : ℝ) (y : R3) : Prop :=
  PhysicalCascade.D i t y < 0.001 ∧ (t = 1 → 0.999 ≤ PhysicalCascade.E i t y)

abbrev splitCost (i : ℕ) := scalePower (-p.B 395) i

section

open StableCascade.Helm.Voyage (pod)

variable [Width] [Roster] [PacketTravel.Direct] [Reservation] [Almanac]

class Buoy (i : ℕ) : Prop where
  issued {t} (ht : t ∈ span .issue) (j : Port .issue i) {y}
      (hy : Near i t ((Voyage.pod j).center t) y) : High i t y
  apart {l l'} (h : Raw.opposite l l') {t} (ht : t ∈ span l)
      (j : Port l i) (k : Port l' i) :
    splitCost i ≤ ‖(Voyage.pod j).center t - (Voyage.pod k).center t‖

end

omit [Params] [Scale] in
private lemma full {l : Leg} {T : RepresentativeSequence ℝ} (ht : Ev i, T i ∈ span l) :
    Hyper.mk T ∈ l.full :=
  ⟨(holds_and.mp ht).1, (holds_and.mp ht).2⟩

private lemma center [Census] {e : Entry} {l h} (he : e.Ok l h)
    {X : RepresentativeSequence R3} (hx : Ev i, (Root.system i).Site h (X i))
    {T} (ht : Hyper.mk T ∈ l.full) :
    ∃ x ∈ abroad h,
      VRep (fun i => (e.pod i h (X i)).center (T i)) (e.pos (Hyper.mk T) x) := by
  obtain ⟨x, far, rep⟩ := Census.site _ _ hx
  exact ⟨x, far, he.represents_center rfl ht rep far⟩

omit [Params] in
private lemma target {x : 𝓡} (hx : ‖x - 1‖ < 1) : 0.999 < x := by
  have h : 1 - x < 1000⁻¹ :=
    col_lt (by norm_num) (by rwa [norm_sub_rev, norm_inv, norm_ofNat_col, inv_one])
  linear_combination h

private lemma near {t : 𝓡} {x} {T X Y} (time : Represents T t) (pos : VRep X x)
    (hy : Ev i, Near i (T i) (X i) (Y i)) :
    ∃ y, VRep Y y ∧
      (y ∈ closedBall x (micro 267) ∨ t ≤ TwoRegionControl.tReset ∧ y ∈ closedBall x 1) := by
  have mark (a : ℝ) (h : Ev i, ‖Y i - X i‖ ≤ scalePower a i) :
      ∃ y, VRep Y y ∧ y ∈ closedBall x (Real.exp a) := by
    have g := Growth.of_le_scalePower h
    obtain ⟨z, rep⟩ := VRep.of_poly g.polyGrowth
    refine ⟨z + x, (rep.add pos).congr (holds_of_all fun _ => sub_add_cancel ..), ?_⟩
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    exact rep.norm_le_exp_iff.mpr g
  rcases holds_or.mp hy with h | h
  · obtain ⟨y, rep, m⟩ := mark _ h
    exact ⟨y, rep, .inl m⟩
  · obtain ⟨ht, hu⟩ := holds_and.mp h
    obtain ⟨y, rep, m⟩ := mark 0 (by rw [scalePower_zero]; exact hu)
    rw [Real.exp_zero] at m
    exact ⟨y, rep, .inr ⟨time.le (Represents.ofScientific ..) ht, m⟩⟩

open Reservation

variable [PacketTravel.Direct] [Reservation] [Secure] [Census]

private lemma issued [Almanac] [Rooms] [Echo] [Permit] :
    Ev i, ∀ j X, (Root.system i).Site (some j) X → ∀ t ∈ span .issue, ∀ Y,
      Near i t (((tickets.side .issue j).pod i (some j) X).center t) Y →
      High i t Y := by
  refine holds_all_fin.mpr fun j =>
    holds_all.mpr fun X => holds_imp.mpr fun hX =>
    holds_all.mpr fun T => holds_imp.mpr fun hT =>
    holds_all.mpr fun Y => holds_imp.mpr fun close => ?_
  have date := full hT
  obtain ⟨x, far, rep⟩ := center (Secure.ok.ok .issue j (by decide)) hX date
  have clear := Permit.released.clear j far date
  have time : Represents T (Hyper.mk T).col :=
    Hyper.projectsTo_mk.mp ((Hyper.moderate_std _).of_mem_uIcc (Hyper.moderate_std _)
      (Icc_subset_uIcc date)).represents
  obtain ⟨y, pos, place⟩ := near time rep close
  refine holds_and.mpr ⟨?_, holds_imp.mpr fun ht => ?_⟩
  · have low := Echo.d time pos (hT.mono fun i h => wakes_issue i h)
    have d : Ev i, 0.130 ≤ T i ∧ T i ≤ 1 := hT
    have span : (Hyper.mk T).col ∈ dSpan :=
      ⟨(Represents.ofScientific ..).le time (holds_and.mp d).1,
        (time.le Represents.one (holds_and.mp d).2).trans Slot.one_lt_last.le⟩
    rw [(place.elim (fun h => clear.mobile h) (fun k => clear.extra k.1 k.2)).2 span] at low
    exact low.lt (Represents.ofScientific ..) (by norm_num)
  · have endpt : Ev i, T i ∈ pockets i := by
      filter_upwards [ht] with i h
      rw [h]
      exact ⟨le_rfl, (Age.R.good i).one_lt_last.le⟩
    have sig := Echo.e time pos endpt
    have e : Hyper.mk T = 1 := Hyper.mk_eq.mpr ht
    rw [e, Hyper.col_one] at sig place
    have hi := target (Permit.released.endpt j far
      (place.resolve_right
        (fun k => (show ¬ 1 ≤ TwoRegionControl.tReset by norm_num [TwoRegionControl.tReset]) k.1)))
    exact ((Represents.ofScientific ..).lt sig hi).mono fun _ h => h.le

private lemma apart [DirectOk] [Separated p] :
    Ev i, ∀ j x y, (Root.system i).Site (some j) x → (Root.system i).Site none y →
      ∀ t ∈ span .sail, splitCost i ≤
        ‖((tickets.side .sail j).pod i (some j) x).center t -
          (Direct.ticket.pod i none y).center t‖ := by
  refine holds_all_fin.mpr fun j => ?_
  simp only [holds_all, holds_imp]
  intro X Y hX hY T hT
  obtain ⟨x, hx, rx⟩ := center (Secure.ok.ok .sail j (by decide)) hX (full hT)
  obtain ⟨y, hy, ry⟩ := center DirectOk.ok hY (full hT)
  by_contra! h
  have small := (rx.sub ry).norm_le_exp_iff.mpr
    (Growth.of_le_scalePower (h.mono fun _ h => h.le))
  exact (show Real.exp (-p.B 395) < PacketTravel.toll⁻¹ by tfast).not_ge
    ((Secure.ok.apart j _ (full hT) _ hx _ hy).trans small)

end

open StableCascade.Helm.Voyage (pod)

variable [p : Params] [Separated p]
wvariable DirectOk Secure Census Permit Echo Roster.Sound

theorem berths : Ev i, Airspace.Buoy i := by
  filter_upwards [issued, apart, Roster.Sound.booked] with i ha hb hs
  refine ⟨?_, ?_⟩
  · intro t ht j
    simp only [Voyage.pod, Atlas.pod, Atlas.late_eq (opens_box ..)]
    exact ha _ _ (hs.site _ j) _ ht _
  · have split : ∀ t ∈ span .sail, ∀ (j : Port .sail i) (k : Port .toMain i),
        splitCost i ≤ ‖(Voyage.pod j).center t - (Voyage.pod k).center t‖ := by
      intro t ht j k
      simp only [Voyage.pod, Atlas.pod, Atlas.late_eq (opens_box ..)]
      exact hb _ _ _ (hs.site _ j) (hs.site _ k) _ ht
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro t ht j k
      rw [norm_sub_rev]
      exact split t ht k j
    · exact split _

end StableCascade.Airspace

end

end OAI.MathematicalPhysics.NavierStokes
