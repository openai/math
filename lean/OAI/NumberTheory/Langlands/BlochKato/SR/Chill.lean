module

public import OAI.NumberTheory.Langlands.BlochKato.SR.RatesPaid
import OAI.NumberTheory.Langlands.BlochKato.SR.Financed
import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.Log

/-!
# Billing pure cooling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Frost

variable {i : T.I} (F : Frost T a i) {r : Render a} (h : r.A.Good)
  (v : r.q.Valid) (hl : T.Leased)
include h v hl

private theorem cell (k) {c : ℝ} (s : Script (T.surface i).D F.A)
    (rel : ∀ z, (r.pad i).rel.rel z = Tone.pull (F.cut r) (Tone.product 0 (s.rel z)))
    (axis : ∀ b z,
      r.axis i b ((r.plan i).key b k) (T.mark i z) =
        Tone.pull (F.cut r)
          ((F.starter r b ((r.plan i).key b k) (T.mark i z)).product (s.axis b r.A.p z)))
    (away : ∀ b p, p ≠ r.A.p → ∀ z, s.axis b p z = 0)
    (fee : let r₀ := (F.plan r).cell k
           (r.E i).pay ⟨r₀.s.product s, (r.E i).remote.tens r₀.rig 0⟩ =
              (r.E i).pay r₀ + c) :
    c ≤ (r.E i).pay ((r.plan i).cell k) := by
  have sponsor := F.sponsor h hl
  have w := sponsor.valid
  have p := Render.valid h v i
  rw [pay_push sponsor.pay _ (p.cell k) (F.cut r)
    (((F.plan r).cell k).s.product s) _ _ (F.cut_rig r)]
  · exact (le_add_of_nonneg_left (sponsor.nonneg rfl k)).trans_eq fee.symm
  · refine by_read (fun z => ?_) (fun b q z => ?_)
    · rw [p.cell_rel, Script.rel_pull, Script.rel_product, w.cell_rel, plan_rel]
      exact rel z
    · rw [p.cell_axis, Script.axis_pull, Script.axis_product, w.cell_axis]
      change ((r.pad i).axis b _).axis b q z = _
      by_cases eq : q = r.A.p
      · subst q
        rw [Render.pad_axis _ h.good, starter_axis _ _ h.good]
        exact axis b z
      · rw [Render.pad_away _ _ _ _ eq, starter_away _ _ _ _ eq, away b q eq]
        exact zero_square _

theorem bill_rel (quiet : IsEmpty r.q.Id) (ha : r.q.axis = 0) (holds : F.Holds r.q.rel) :
    F.rate * T.music.cost r.q.age ≤ r.price i := by
  let f := T.pull i r.q.age
  let d := (T.surface i).rel f
  let t := Tone.full F.A F.c
  let s := Script.single d t
  have nonneg : 0 ≤ r.q.age := v.nonneg none
  have w := F.plan_valid r h
  have hr (z) : s.rel z = Tone.full F.A (f z * F.c) := by
    rw [← Script.see_readRel]; unfold s d
    rw [Script.see_single, Surface.readRel_apply, Surface.age_rel]
    funext x y; simp [t,Tone.full]
  have hz (b p z) : s.axis b p z = 0 := by
    rw [← Script.see_readAxis]; unfold s d
    rw [Script.see_single, Surface.readAxis_apply]
    simp
  have face : (r.E i).face f F.A = (T.E i).X.rate F.A * T.music.cost r.q.age := by
    rw [mul_comm]
    unfold Engine.face
    congr 1
    unfold Spectrum.cost
    congr 1
    exact (B.C.compatible S _).I _ _
  refine pay_floor fun k => F.cell h v hl k s (fun z => ?_) (fun b z => ?_)
    (fun b p _ => hz b p) ?_
  · rw [hr]; exact F.whistle r holds quiet nonneg z
  · rw [hz]; exact F.still r h _ _ _ (fun _ _ => ha)
  · unfold rate
    rw [mul_assoc,← face]
    exact (hl.pay ..).fresh (w.cell k) F.A (T.pull_pos i nonneg)
      (T.pull_short i (v.short none)) (fun z _ => by rw [w.cell_rel,plan_rel]) _

theorem bill_axis (quiet : IsEmpty r.q.Id) (hf : r.q.age = 0) (holds : F.Holds r.q.axis) :
    0 ≤ r.price i := by
  have w := F.plan_valid r h
  have hz (z) : (r.pad i).rel.rel z = 0 := by
    rw [Render.pad_solo _ _ quiet,hf]
    change (0 : ℝ) • _ = _
    rw [zero_smul]
  refine pay_floor fun k => ?_
  by_cases hk : (r.plan i).key false k = .inr true
  · let d := (T.surface i).axis false ((T.surface i).prime r.A.p (Mask.const 1))
    let t := Tone.full F.A F.c
    refine F.cell h v hl k (Script.single d t) (fun z => ?_) (fun b z => ?_)
      (fun b p hp z => ?_) ?_
    · rw [hz, ← Script.see_readRel, Script.see_single, Surface.readRel_apply]
      simpa [d] using zero_square (F.cut r)
    · rw [← Script.see_readAxis, Script.see_single, Surface.readAxis_apply]
      cases b
      · rw [hk]
        simpa [d] using F.hiss r holds (T.mark i z)
      · simpa [d] using F.still r h true ((r.plan i).key true k) (T.mark i z) (by simp)
    · rw [← Script.see_readAxis, Script.see_single, Surface.readAxis_apply]
      cases b <;> simp [d,hp]
    · dsimp only; rw [add_zero]
      refine (hl.axis ..).fresh (w.cell k) F.A false h.good (fun _ => zero_le_one)
        (fun z => ?_) _
      rw [w.cell_axis, starter_axis _ _ h.good]
      have : (F.plan r).key false k = .inr true := hk
      rw [this]; rfl
  · refine F.cell h v hl k 0 (fun z => ?_) (fun b z => ?_) (fun b p _ z => ?_) ?_
    · rw [hz, ← Script.see_readRel, Script.see_zero]; exact zero_square _
    · rw [← Script.see_readAxis, Script.see_zero]
      refine F.still r h _ _ _ ?_
      rintro rfl eq; exact (hk eq).elim
    · rw [← Script.see_readAxis, Script.see_zero]
    · dsimp only; rw [add_zero]
      exact (hl.pay ..).pad (w.cell k) _

end Frost

theorem Render.register {r : Render a} (h : r.A.Good) (hl : T.Leased) (i) :
    r.Registered i where
  warm hq := Render.transfer h hl hq i
  axis q v hf F := F.bill_axis h v hl q hf
  rel q v ha F := F.bill_rel h v hl q ha

theorem Venue.Good.prices {A : Venue T} (h : A.Good) (hl : T.Leased) : A.Prices :=
  h.prices_of hl (fun _ hr => Render.register hr hl)

theorem Venue.Good.guarantees {A : Venue T} (h : A.Good) (hl : T.Leased) (o) (a : T.R) :
    A.Guarantees o (0 : Edit T a) 0 := fun N pad i =>
  (Render.transfer (r := A.render o (0 : Edit T a) N pad) h hl Edit.safe_zero i).free
    h.toRunning (inferInstanceAs (IsEmpty Empty)) rfl

end OAI.NumberTheory.Langlands.BlochKato.SR
