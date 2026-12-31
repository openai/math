module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Portion.Keep

/-! # Aggregate in terms of smaller sites only -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}


variable {D : Console R i} {H : D.Playback} {p : Recipe P i}

namespace Portion

variable (v : Portion H p) {a : P.Table} {A : Row L.cat}

abbrev Sections (A) := ∀ e : p.Sample, v.slice.site e A

open scoped Classical

def signal (x : P.Data i a) (e : p.Sample) (r : Tick) :=
  v.slice.f (seed e r) (A := a r.2)
    (if h : (p.small _).has (x (seed e r)) then ⟨_, h⟩ else 0)

/-- Strong reception of an array at the rebased tight limits
for the smaller sites. -/
def Receives (ha : R.Rep a A) (x : P.Data i a) (u : v.Sections A) : Prop :=
  ∀ e, ((v.slice.lim e).row (H.receiver.row_rep ha)).Strong (v.signal x e) (u e)

/-- All requested input families. -/
def Input (u : v.Sections A) : Prop :=
  ∃ (a : P.Table) (ha : R.Rep a A) (x : P.Data i a), p.Cooked x ∧ v.Receives ha x u

theorem receives_iff (ha : R.Rep a A) {x : P.Data i a} (hc : p.Cooked x)
    (u : v.Sections A) :
    v.Receives ha x u ↔ H.receiver.Rx ha x (fun e => v.slice.inc e (u e)) := by
  let y (e : p.Sample) (r : Tick) : (p.small (seed e r)).system (a r.2) :=
    if h : (p.small _).has (x (seed e r)) then ⟨_, h⟩ else 0
  have h (e : p.Sample) : ∀ᶠ r in P.V.f,
      H.receiver.f _ ((p.small _).incl (y e r)) = H.receiver.signals x e r := by
    filter_upwards [(seed_tendsto e).eventually hc.small] with r hr
    unfold y
    erw [dite_eq_left hr]
    rfl
  have g (e) := v.slice.strong e (H.receiver.row_rep ha) (y e) (v.slice.inc e (u e))
  constructor
  · exact fun hu e => ((g e).mpr ⟨_,hu e,rfl⟩).congr (h e)
  · intro hx e
    obtain ⟨z,hz,he⟩ := (g e).mp ((hx e).congr ((h e).mono (fun _ h => h.symm)))
    rw [← ((v.slice.inc e).isometry A).injective he]
    exact hz


theorem receives_tame (ha : R.Rep a A) (x : P.Data i a) :
    (∃ u, v.Receives ha x u) ↔ ∀ e, BT.Tame P.V.ultra (v.signal x e) := by
  refine ⟨fun h e => ?_, fun h => ?_⟩
  · obtain ⟨_,hu⟩ := h
    exact (hu e).tame
  · choose u hu using fun e =>
      (((v.slice.lim e).row (H.receiver.row_rep ha)).rep_iff _).mpr (h e).bounded
    exact ⟨u,fun e => ⟨hu e,h e⟩⟩

theorem seen_iff (u : v.Sections A) :
    p.Seen H.receiver (fun e => v.slice.inc e (u e)) ↔ v.Input u := by
  constructor
  · rintro ⟨_,ha,_,hc,h⟩
    exact ⟨_,ha,_,hc,(v.receives_iff ha hc u).mpr h⟩
  · rintro ⟨_,ha,_,hc,h⟩
    exact ⟨_,ha,_,hc,(v.receives_iff ha hc u).mp h⟩

variable {v}

theorem Input.meas {u w : v.Sections A} (hu : v.Input u) (hw : v.Input w) :
    Measurable (fun e => dist (u e) (w e)) := by
  have h := ((v.seen_iff _).mpr hu).meas ((v.seen_iff _).mpr hw)
  simp only [Embedding.dist_map] at h
  exact h

theorem Input.represents {u : v.Sections A} (hu : v.Input u) : v.d.Represents u :=
  v.represents ((v.seen_iff _).mpr hu)


variable (v)

theorem generates :
    (p.letter D).system.Generates (fun z => ∃ u, v.Input u ∧ v.d.Rel z u) := by
  intro sub h
  refine span_generates (p.pick D) sub ?_
  rintro A z ⟨a,ha,x,hc,hl⟩
  obtain ⟨_,hr,_⟩ := H.link_iff.mp hl
  obtain ⟨_,u,he,hu,hz⟩ := v.on_rx hc hr hl
  rw [← ((p.letter D).incl.isometry A).injective he]
  apply h ⟨u, (v.seen_iff u).mp ?_, hz⟩
  rw [funext hu]
  exact ⟨_,ha,_,hc,hr⟩

end Portion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
