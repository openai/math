module

import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.DockActors
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.UltralimitEmbedding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMapActor
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.EGap

/-!
# The swap in a huge limit

We compare the desired output grid `splice` in the ranked limit
and the Room grid in the huge limit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock

noncomputable section
open Script Twist
open scoped Ac
open Filter

variable {P J μ : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J]
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {A : Anch} {b : Piers P} {k : Beacon P A}
  (d : Dock C b k J μ)
  (n : k.I)

/-- Ranked limit of bow grids. -/
theorem ok (p) : (k.u.ranked (fun _ => C)).ok (fun n => (d.bowGrid n).obj p) :=
  ⟨_, .of_forall fun n => (d.len_bowGrid n p).le⟩

variable [Serre.Available.{0}]

@[instance_reducible] def splice :
    Grid (k.u.ranked (fun _ => C)).cat (Form P J μ) :=
  Grid.ul _ d.bowGrid d.ok

theorem meet_splice : d.splice.Meet :=
  Grid.ul_meet _ _ _ d.meet_bowGrid

theorem len_splice (p) :
    len _ (d.splice.obj p) = len C (d.W.obj p.1) * bandVol p.2 :=
  tendsto_nhds_unique (k.u.ranked_transfers _ _)
    (tendsto_const_nhds.congr' (.of_forall fun n => (d.len_bowGrid n p).symm))

def word : d.W.Actor →+* d.splice.Actor :=
  Grid.ulHom _ _ _ d.bowWord (by
    rintro a ⟨p, I⟩
    obtain ⟨q, h⟩ := a.exists_sends p
    exact ⟨(q, I), .of_forall fun n => d.bowWord_sends n h I⟩)

theorem word_sends {a : d.W.Actor} {p q} (h : a.Sends p q) (I) :
    (d.word a).Sends (p, I) (q, I) := by
  rw [word, Grid.ulHom_apply]
  exact Grid.ulActor_sends _ _ _ _ (.of_forall fun n => d.bowWord_sends n h I)

/-- Rim (output restricted to pins). -/
@[instance_reducible] def rim :=
  d.splice.reindex _ (mono_edge b)

local notation "L" => k.u.ranked (fun _ => C)
local notation "H" => k.u.huge (ULPlan.weight (k.u.ranked (fun _ => C)))

/-- Huge room. -/
@[instance_reducible] def hall : Grid (H).cat (k.I → Cell J μ) :=
  Grid.ulSeq d.room H (fun _ => trivial)

private theorem range_inc {p q} (h : p ≤ q) :
    (d.hall.inc h).range =
      (H).sub _ (fun n => (d.room n).inlet (h n)) :=
  ((H).sub_range (d.hall.obj p) (d.hall.obj q) (fun n => (d.room n).inc (h n))).symm

private theorem compare {p q z : k.I → Cell J μ} (i : p ≤ z) (j : q ≤ z)
    (t : Tendsto (fun n => gap ((d.room n).inlet (i n)) ((d.room n).inlet (j n))) k.u.f (nhds 0)) :
    d.hall.wire p ≤ d.hall.wire q := by
  have e : (d.hall.inc i).range ≤ (d.hall.inc j).range := by
    rw [d.range_inc, d.range_inc, ULPlan.sub_le_iff]
    have r := ENNReal.tendsto_ofReal t
    rw [ENNReal.ofReal_zero] at r
    exact r.congr' (.of_forall fun n => (Length.en_eGap (len C) _ _).symm)
  rintro x hx
  obtain ⟨y, rfl⟩ := d.hall.wire_mono i hx
  exact (d.hall.incl_mem_iff j y).mpr (e ((d.hall.incl_mem_iff i y).mp hx))

theorem swap (p : Rim J μ) :
    d.hall.wire (fun n => left k n p) = d.hall.wire (fun n => right k n p) := by
  have i : (fun n => left k n p) ≤ (fun n => center k n p) := fun n => left_le ..
  have j : (fun n => right k n p) ≤ (fun n => center k n p) := fun n => right_le ..
  exact (d.compare i j (d.gap_lr p)).antisymm (d.compare j i (d.gap_rl p))

/-- Rim cell comparison, at the left corner. -/
def frame (p : Rim J μ) :
    IsoA ((L).up (d.rim.obj p)) (d.hall.obj (fun n => left k n p)) :=
  let f := (H).map ((L).up (d.rim.obj p)) (d.hall.obj (fun n => left k n p))
    (fun n => (d.mask n).proj (left k n p))
  have hf : f.IsIso := (H).map_isIso _ _ (d.left_iso p)
  hf.iso

theorem carries {p q : Rim J μ}
    (f : ∀ n, Mor ((d.bowGrid n).obj (edge b p)) ((d.bowGrid n).obj (edge b q)))
    (g : ∀ n, Mor ((d.room n).obj (left k n p)) ((d.room n).obj (left k n q)))
    (e : ∀ n, (d.mask n).proj (left k n p) ≫ₐ g n =
              f n ≫ₐ (d.mask n).proj (left k n q)) :
    (L).up.Carries (d.frame p) (d.frame q) ((L).map _ _ f) ((H).map _ _ g) := by
  rw [AF.Carries, ULPlan.up_map]
  have id (p : Rim J μ) : (d.frame p).hom =
      (H).map _ _ (fun n => (d.mask n).proj (left k n p)) := rfl
  erw [id, id, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact (H).map_congr _ _ (fun n => (e n).symm)

def look : d.rim.View d.hall (fun p n => left k n p) (L).up where
  mono _ _ h n := mono_left k n h
  exactF := ULPlan.up_exact _
  frame := d.frame
  natural h := d.carries
    (fun n => (d.bowGrid n).inc (mono_edge b h))
    (fun n => (d.room n).inc (mono_left k n h))
    (fun n => (d.mask n).natural (mono_left k n h))

def display : (∀ n, (d.room n).Actor) →+* d.hall.Actor :=
  Grid.ulSeqActor _ _ _

/-- Lift the whole product ring into hall actors. -/
def paint : (∀ n, Twist.bounded (d.M n)) →+* d.hall.Actor :=
  d.display.comp (RingHom.pi (fun n => (d.color n).comp (Pi.evalRingHom _ n)))

theorem paint_sends (x : ∀ n, Twist.bounded (d.M n)) {s : Base μ}
    (h : ∀ n, Shift (x n : Twist.bounded (d.M n)).val s) (p : Rim J μ) :
    (d.paint x).Sends (fun n => left k n p) (fun n => left k n (p + dye s)) := by
  rw [Grid.Actor.Sends, d.swap, d.swap]
  exact Grid.ulSeqActor_sends _ _ _ (fun n => d.color n (x n))
    (fun n => d.color_right n _ (h n) p)

/-- Pin-shifting words are seen in the hall, commuting with paint. -/
theorem saw {a : d.W.Actor} {s : Pin × J}
    (h : a.Shifts (atPin b s)) (onRim) :
    ∃ z : d.hall.Actor,
      d.look.Seen (d.splice.onActor _ (mono_edge b) ⟨d.word a, onRim⟩) z ∧
      ∀ x, Commute z (d.paint x) := by
  choose r c pl using fun n => d.old_color n h
  refine ⟨d.display r, ?_, fun x => ?_⟩
  · intro p
    let q : Rim J μ := (p.1+s, p.2)
    choose f g e hf hg using fun n => pl n p
    refine ⟨q, (L).map _ _ f, (H).map _ _ g, d.carries f g e, ?_, ?_⟩
    · refine d.splice.onActor_plays _ _ _ ?_
      change (d.word a).Plays _
      rw [word, Grid.ulHom_apply]
      exact Grid.ulActor_plays _ _ _ _ f (.of_forall hf)
    · exact Grid.ulSeqActor_plays _ _ _ _ g hg
  · have hr : Commute r (fun n => d.color n (x n)) :=
      funext fun n => (c n (x n)).eq
    exact hr.map d.display

/-- First pull markers to the rim. -/
private theorem rimColor {S : Type} [Ring S] (f : S →+* ∀ n, Twist.bounded (d.M n))
    (bounded : ∀ x, ∃ s, ∀ n, Shift (f x n).val s) :
    ∃ b' : S →+* d.rim.Actor,
      (∀ x s, (∀ n, Shift (f x n).val s) → (b' x).Shifts (dye s)) ∧
      ∀ (a : d.W.Actor) (r), a.Shifts (atPin b r) → ∀ h x,
        Commute (d.splice.onActor _ (mono_edge b) ⟨d.word a, h⟩) (b' x) := by
  refine ⟨d.look.pullHom (L).up_full (L).up_faithful (d.paint.comp f) (by
    intro x p
    obtain ⟨s, h⟩ := bounded x
    exact ⟨_, d.paint_sends (f x) h p⟩), ?_, ?_⟩
  · intro x s hs p
    exact d.look.pullHom_sends _ _ _ _ (d.paint_sends (f x) hs p)
  · intro a r h onRim x
    obtain ⟨z, hz, c⟩ := d.saw h onRim
    exact hz.commute (d.look.seen_pullHom _ _ _ _ x) (L).up_faithful (c _)

theorem word_shifts {a : d.W.Actor} {s} (h : a.Shifts s) :
    (d.word a).Shifts (s, 0) := by
  rintro ⟨p, I⟩
  change (d.word a).Sends _ (p+s, I+0)
  rw [add_zero]
  exact d.word_sends (h p) I

omit [Serre.Available] in
private theorem translate (p : P × J) :
    ∃ (t : (d.W.bounded)ˣ) (q : Pin × J),
      (t.val.val).Shifts (atPin b q - p) ∧
      ((t⁻¹).val.val).Shifts (p - atPin b q) := by
  let g := b.mass p.1 • Pin.H
  obtain ⟨a, c, ac, ca, ha, hc⟩ := d.move (b.pin g - p.1) (by
    simp [g, b.mass_pin])
  let t : (d.W.bounded)ˣ :=
    ⟨⟨a, _, ha⟩, ⟨c, _, hc⟩, Subtype.ext ac, Subtype.ext ca⟩
  refine ⟨t, (g, p.2), ?_⟩
  rw [← neg_sub _ p, show atPin b (g, p.2) - p = (b.pin g - p.1, 0) from
    Prod.ext rfl (sub_self _)]
  exact ⟨ha, hc⟩

/-- Marker actor lift after Room swap. -/
theorem lift {S : Type} [Ring S] (f : ∀ n, S →+* (d.M n).Actor)
    (bounded : ∀ x, ∃ s, ∀ n, Shift (f n x) s) :
    ∃ mark : S →+* d.splice.Actor,
      (∀ x s, (∀ n, Shift (f n x) s) → (mark x).Shifts ((b.pin s.1, 0), s.2)) ∧
      ∀ x (a : d.W.Actor) r, a.Shifts r → Commute (mark x) (d.word a) := by
  obtain ⟨c, sh, co⟩ := d.rimColor
    (RingHom.pi fun n => (f n).codRestrict (Twist.bounded _) (fun x => by
      obtain ⟨s, h⟩ := bounded x
      exact ⟨s, h n⟩)) bounded
  let s : Spread d.splice _ (mono_edge b)
      (d.word.comp d.W.bounded.subtype) c := {
    jadd := map_add _
    moves a p := a.val.Shifts p.1 ∧ 0 ≤ p.2
    total := by
      rintro ⟨a, r, h⟩
      exact ⟨(r, 0), h, le_rfl⟩
    mul h k := ⟨h.1.mul k.1, add_nonneg h.2 k.2⟩
    mono h k := ⟨h.1.mono k.1, h.2.trans k.2⟩
    shifts h := (d.word_shifts h.1).mono ⟨le_rfl, h.2⟩
    translate p := by
      obtain ⟨t, q, h, k⟩ := d.translate p.1
      exact ⟨t, (q, p.2), ⟨h, (sub_self _).ge⟩, k, (sub_self _).ge⟩
    commute {a p} h := co a.val p.1 h.1
  }
  obtain ⟨mark, m, com⟩ := s.extend fun x => by
    obtain ⟨r, h⟩ := bounded x
    exact ⟨_, sh x r h⟩
  exact ⟨mark, fun x r h => m x (dye r) (sh x r h), fun x a r h => com x ⟨a, r, h⟩⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock
