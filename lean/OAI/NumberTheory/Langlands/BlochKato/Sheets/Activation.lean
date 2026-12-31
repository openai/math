module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Atlas
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Current
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Finance
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Exhibit
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tale.Compile

/-!
# Activating X6 from projection laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology _root_.Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

section
open Fam

variable [F.Sound] [BasicAPI] (a : F.AdmFacts)
include a

private lemma tame (d : Nib B) : (F.line d.val).Tame := by
  have v : (twist d.val (F.line 0)).Tame := .twist a (.free a) d.compact
  rwa [F.basic.twist_line,add_zero] at v

variable [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [SecondCountableTopology G] {c : Corners F}
  (jet : R.JetLaws) (proj : ProjectionLaws R) (cal : R.Calibrated c)
include jet proj cal

private lemma reaches (hp : p ∈ B.good) {d u : Nib B} (l : d ≤ u) :
    ∀ᵐ z ∂legMeasure G p, Reach (R.j p z) z d u := by
  have cap : Cap (u.val - d.val) :=
    ⟨sub_nonneg.mpr l,(Nib.compact (u-d))⟩
  have tw : twist (u.val-d.val) (F.line d.val) = F.line u.val := by
    rw [F.basic.twist_line, sub_add_cancel]
  have back : twist (-(u.val-d.val)) (F.line u.val) = F.line d.val := by
    rw [F.basic.twist_line, neg_sub, sub_add_cancel]
  have move := (Hop.scalar a cap (tame a d)).toMove
  have inc := cal.incr_twist a hp (tame a d) cap
  rw [tw] at move inc
  have ct := jet.contact_all (tame a u).adm cap hp
  rw [back] at ct
  filter_upwards [ct, inc, proj.below hp move,
    (proj.upper hp move F.rr.regular_top).top] with z ct' ci lo hi
  have e (s) : B.foot z s (u.val-d.val) = u.foot z s - d.foot z s :=
    Nib.sub u d z s
  refine ⟨l, ?_, ?_⟩
  · intro s hs t
    rw [← e]
    exact ct' hs t
  · intro s hs
    have nn := sub_nonneg.mpr (Nib.mono z hs.le l)
    rw [← e, ← ci] at nn ⊢
    exact (lo hs).trail hs nn (fun _ ht => hi hs ht)

theorem atlas (hp : p ∈ B.good) (hm : M.Admissible) :
    Atlas R M p where
  good := hp
  adm := hm
  jet := jet
  film z := jet.film_model hp z hm
  clear g z := {
    base d := jet.film_model hp z (tame a d).adm
    tip d w := by
      have h := jet.film_tip hp z (tame a d).adm (g.regular w)
      rw [Model.tip, g.rep, g.rank] at h
      exact h
  }
  reach l := reaches a jet proj cal hp l

end

variable [SecondCountableTopology G]
namespace Tilt

private theorem Active.finance {A} (e : Active M p m A) (w : Atlas R M p) :
    Finance R (some e) := by
  obtain ⟨L,v⟩ := e.built.runs
  obtain ⟨b,o⟩ := e.off
  have bound : ∀ᶠ u in atTop, ∀ s i, (L.post s).d.val i + b ≤ u :=
    eventually_all.mpr (fun s => eventually_all.mpr (fun i => eventually_ge_atTop _))
  obtain ⟨u,top,hi⟩ := (o.top.and bound).exists
  intro Y h x
  filter_upwards [v.tickets w o.hi x] with n paid
  filter_upwards [paid] with c paid
  obtain ⟨k,a⟩ := paid
  refine ⟨k,a.soft,?_⟩
  filter_upwards [a.bill,h u top,e.ae,
    eventually_all.mpr (fun s => eventually_all.mpr (fun i => w.reach (hi s i)))]
    with z bill t ae r hz
  have ha := ae hz
  refine ⟨a.rect z,a.le z,fun s => ?_,?_⟩
  · have near := (t hz s).2
    rw [← v.color _ ha] at near
    exact (Thin.zero ((L.post s).land s (r s) (o.absent z ha s)
      (a.post z s (Set.mem_univ _)) (a.le z))).trans s.pos (near.shift _)
  · have k' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bill ha)
    rw [ENNReal.toReal_ofReal (Stage.charge_nonneg ..)] at k'
    exact (mul_le_mul_of_nonneg_left
      (k'.trans (v.bill z ha _).le) (by norm_num : (0:ℝ) ≤ 2)).trans
        (by dsimp [rate]; exact le_of_eq (by ring))

open Fam

variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

theorem laws (w : Atlas R M p) : Laws R M p where
  flag := w.flag
  active := Active.data
  integrable t := t.light.integrable
  realizes t := represents t (fun i => by
    cases t.piece i with
    | none => exact blank w
    | some e => exact e.exhibit w)
  tilt {m t Y} h := funded w h (fun i => by
    cases t.piece i with
    | none => exact finance_blank w
    | some e => exact e.finance w)

end Tilt

end OAI.NumberTheory.Langlands.BlochKato.Sheets
