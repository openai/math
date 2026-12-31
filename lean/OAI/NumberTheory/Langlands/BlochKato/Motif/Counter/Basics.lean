module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Blend
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Venue

/-!
# At a desk: support, age bounds and slot mixture
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
variable {T : Stage G J S} {k : J}
  {M : Motif G (Cut S)} {s : Set Wire} {Q : Chart G J} {H : Cut S}
  {D : T.slots.Divisor}
local notation "A" => T.slots
variable {p : Pack}

structure Valid (M : Motif G (Cut S)) (f : Age G) : Prop where
  pos : 0 ≤ f
  le : f ≤ M.cap
  compact : f.Compact

abbrev entry (B : Slots G J S) (k : J) (Q : Chart G J) (f : Age G) : Cut S :=
  B.slot Q (.single k f.toProfile)

namespace Desk

variable (h : Desk T k M s Q H D)
include h

lemma cap : Valid M M.cap := by
  have c (u : Finset M.ι) : (∑ l ∈ u, (M.lane l).cap).Compact := by
    classical
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Age.Compact.zero
    | @insert l u hl ih =>
      rw [Finset.sum_insert hl]
      exact (h.req.fits.lanes l).compact.add ih
  exact ⟨Finset.sum_nonneg (fun l _ => (h.req.fits.lanes l).nonneg), le_rfl, c _⟩

lemma valid {f : Age G} (hf : 0 ≤ f) (g : f ≤ M.cap) : Valid M f :=
  ⟨hf, g, h.cap.compact.of_le hf g⟩

lemma lane_cap (l) : Valid M (M.lane l).cap :=
  h.valid (h.req.fits.lanes l).nonneg
    (Finset.single_le_sum (fun l _ => (h.req.fits.lanes l).nonneg) (Finset.mem_univ l))

lemma lane (l j) : Valid M ((M.lane l).f j) :=
  h.valid ((h.req.fits.lanes l).age_nonneg j)
    (((h.req.fits.lanes l).age_le j).trans (h.lane_cap l).le)

lemma narrow {f} (g : Valid M f) : f.H < Q.width :=
  ((Age.H_mono g.le).trans (le_add_of_nonneg_left D.nonneg)).trans_lt h.enc.fits

lemma sep (l) {x} (d : Supports {Q.wire} x) : Separate (M.lane l) x :=
  fun j => ⟨_, _, h.req.local_, .singleton _, h.req.based l j, d,
    Set.disjoint_singleton_right.mpr h.enc.apart⟩

lemma sep₂ (hp : Located s Q p) (l) {x} (d : Within p Q x) : Separate (M.lane l) x :=
  fun j => ⟨_, _, h.req.local_, (Local.singleton _).insert _, h.req.based l j, d,
    Set.disjoint_insert_right.mpr ⟨hp.miss, Set.disjoint_singleton_right.mpr h.enc.apart⟩⟩

lemma margin (hp : Located s Q p) : Apart H p.wire :=
  apart_wire.mpr ⟨_, h.req.local_.insert _, h.enc.support, fun w => w.elim hp.ne hp.miss⟩

lemma sep_entry (l) (f) : Separate (M.lane l) (entry A k Q f) :=
  h.sep l (h.scene.mobile.supports_slot Q _)

lemma sep_edge (hp : Located s Q p) (l) (f) : Separate (M.lane l) (edge A Q p f) :=
  h.sep₂ hp l (within_edge h.scene.mobile Q p f)

end Desk

omit [LinearOrder J] in
private lemma eval_sup {base x : Cut S} (tape : Age G → Cut S) (le : base ≤ x) :
    M.eval base tape ⊔ x =
      x ⊔ Finset.univ.sup (fun l => mix (M.lane l) (fun j => tape ((M.lane l).f j))) := by
  unfold Motif.eval Lane.eval mix
  rw [sup_comm _ x, ← sup_assoc, sup_eq_left.mpr le]
  apply le_antisymm
  · exact sup_le le_sup_left (Finset.sup_le fun l hl =>
      sup_le (le.trans le_sup_left) (le_sup_of_le_right (Finset.le_sup_of_le hl le_rfl)))
  · exact sup_le_sup le_rfl (Finset.sup_mono_fun fun _ _ => le_sup_right)

namespace Desk

variable (h : Desk T k M s Q H D)
include h

lemma slot :
    M.slot A k Q ⊔ H =
      H ⊔ Finset.univ.sup (fun l =>
        mix (M.lane l) (fun j => entry A k Q ((M.lane l).f j))) :=
  eval_sup _ h.enc.has.1

lemma base (p) : (box A Q p).lo ≤ row p H := by
  rw [← row_lo h.scene.mds]
  exact row_mono p h.enc.has.1

lemma square (p : Pack) :
    M.square A p.chart Q H =
      row p H ⊔ Finset.univ.sup (fun l =>
        mix (M.lane l) (fun j => edge A Q p ((M.lane l).f j))) :=
  eval_sup _ (h.base p)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
