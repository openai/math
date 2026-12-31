module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Basics
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPrice
import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Roster
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Expansion and active fee drop

`Desk.expansion` via:

* slot rank: sum lanes, independent as seen by enlarging each lane to its cap;
* fee finite (submodularity, flat markers and finite scalar prices);
* rank the square by P1 MatchPricing; cut as infinite-penalty limit.

Then `Cutoff.tender`: two such expansions subtracted, to price the kernel
seen on the crop. For this we use that adding the crop gives another desk:
the enclosing divisor extends, remaining clear, by distributivity in
the *divisor* lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
variable {T : Stage G J S} {k : J}
  {M : Motif G (Cut S)} {s : Set Wire} {Q : Chart G J} {H : Cut S}
  {D : T.slots.Divisor}
local notation "A" => T.slots

namespace Desk

variable (h : Desk T k M s Q H D)
include h

lemma entry_size {f} (g : Valid M f) :
    ((A).obj Q).size (entry A k Q f) = f.H := by
  have e := Age.mass_toProfile g.compact g.pos
  exact (crop_size A Q h.scene.mds k (e.le.trans (h.narrow g).le)).trans e

lemma cap_total :
    ((A).obj Q).size
      (D Q ⊔ Finset.univ.sup (fun l => entry A k Q (M.lane l).cap)) ≥
    ((A).obj Q).size (D Q) + ∑ l, ((A).obj Q).size (entry A k Q (M.lane l).cap) := by
  let z := ∑ l, (M.lane l).cap.toProfile
  let y := crop A Q k z
  have m : z.mass = M.cap.H := by
    rw [Motif.cap, map_sum, Profile.mass_sum]
    exact Finset.sum_congr rfl fun l _ =>
      Age.mass_toProfile (h.lane_cap l).compact (h.lane_cap l).pos
  have s : ((A).obj Q).size y = M.cap.H :=
    (crop_size A Q h.scene.mds k (m.le.trans (h.narrow h.cap).le)).trans m
  have d : D Q ⊓ y = ((A).obj Q).lo := h.enc.cap_clear Q z (by rw [m]; exact h.enc.fits)
  have b := ((A).obj Q).size_sup_add_size_inf (D Q) y
  rw [s, d, Ivl.size_lo, add_zero] at b
  simp_rw [h.entry_size (h.lane_cap _)]
  rw [Motif.cap, map_sum] at b
  rw [← b]
  apply Ivl.size_mono
  refine sup_le le_sup_left ?_
  let X := D Q ⊔ Finset.univ.sup (fun l => entry A k Q (M.lane l).cap)
  refine roster_collect k (fun W => (A).slot Q W ≤ X) ?_ ?_ (caps_split h.req.fits) ?_
  · rw [Slots.slot_zero]
    exact (D.has Q).1.trans le_sup_left
  · intro _ _ hx hy
    rw [h.scene.mds.slot_sup]
    exact sup_le hx hy
  · intro l
    exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ l) le_rfl)

lemma rank_slot :
    ((A).obj Q).size (M.slot A k Q ⊔ H) = M.mean.H + ((A).obj Q).size H := by
  rw [h.slot, full_size _ h.enc.has.1 _ h.enc.below _ h.cap_total]
  · rw [add_comm, Motif.mean, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mix_size (h.req.partition l) _ (fun _ => h.sep_entry l _), Lane.mean, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.entry_size (h.lane l j), map_smul, smul_eq_mul]
  · intro l
    refine le_mix (h.req.partition l)
      (h.sep l (h.scene.mobile.supports_obj Q).loK) ?_
    exact fun _ => (h.scene.mds.has_slot _ _).1
  · intro l
    refine mix_le (h.req.partition l) fun j => h.scene.mds.slot_mono Q ?_
    have r := Age.toProfile_mono (h.lane l j).compact (h.lane_cap l).compact
      ((h.req.fits.lanes l).age_le j)
    intro t
    by_cases e : t = k
    · subst t
      simpa using r
    · simp [e]

lemma finite :
    (T.gauge k).cut (M.slot A k Q ⊔ H) < ⊤ := by
  have pair {x y} (hx : (T.gauge k).cut x < ⊤) (hy : (T.gauge k).cut y < ⊤) :
      (T.gauge k).cut (x ⊔ y) < ⊤ :=
    ((T.gauge k).cut_sup_le x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
  have fin {ι : Type} (u : Finset ι) {x : ι → Cut S}
      (hx : ∀ j, (T.gauge k).cut (x j) < ⊤) :
      (T.gauge k).cut (u.sup x) < ⊤ := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => rw [Finset.sup_insert]; exact pair (hx i) ih
  rw [h.slot]
  refine pair (by rw [h.enc.null]; simp) (fin _ fun l => fin _ fun j => ?_)
  have e := (T.gauge k).tensor_le_of_flat
    (h.sep_entry l ((M.lane l).f j) j).symm (h.req.clear l j)
  apply e.trans_lt
  have g := h.lane l j
  obtain ⟨_, hg⟩ := h.scalar _ g.pos g.compact
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg Q h.enc.fresh (h.narrow g)).1

lemma matches_at {p} (hp : Located s Q p) :
    T.Matches k p 1 (M.slot A k Q ⊔ H) (M.square A p.chart Q H) := by
  have fin {ι : Type} (u : Finset ι) {x y : ι → Cut S}
      (m : ∀ j, T.Matches k p 1 (x j) (y j)) :
      T.Matches k p 1 (u.sup x) (u.sup y) := by
    classical
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.sup_empty]
      have d : Apart p.wire (⊥ : Cut S) :=
        (apart_wire.mpr ⟨_, Local.empty, .botK, Set.notMem_empty _⟩).symm
      simpa using Stage.Matches.flat (z := 1) (T := T) (j := k)
        (p := p) (T.gauge k).flat_bot d
    | @insert i u hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact (m i).sup ih
  rw [h.slot, h.square]
  refine .sup (.flat h.enc.null (h.margin hp).symm) (fin _ fun l => fin _ fun j => ?_)
  have d {w} (hw : w ∉ s) : Apart w ((M.lane l).mark j) :=
    (apart_wire.mpr ⟨_, h.req.local_, h.req.based l j, hw⟩).symm
  have e := Stage.Matches.tri (T := T) (z := 1) (p := p) h.enc.fresh hp.ne
    ((M.lane l).f j).jordan_toProfile (h.req.clear l j) (d hp.miss) (d h.enc.apart)
  rw [inv_one, Profile.right_one] at e
  exact e

lemma expansion [MatchPricing] [T2Space G] [SecondCountableTopology G] [NoMinOrder J] :
    M.Expansion T k s Q H := by
  let : Nonempty J := ⟨k⟩
  refine ⟨h.rank_slot, h.finite, ?_⟩
  have t := (T.gauge k).tendsto_bid_sub (M.slot A k Q ⊔ H)
  refine ((ENNReal.tendsto_toReal h.finite.ne).comp (t.comp (growth s Q))).congr' ?_
  filter_upwards [locations s Q] with p hp
  have m := MatchPricing.bid_eq h.scene.toGenerated (h.matches_at hp)
  rw [TimeGroup.scale_one, mul_one, one_mul] at m
  have e : ((A).box p.chart Q).lo.rk = p.size * ((A).obj Q).lo.rk := by
    rw [← show _ = ((A).box p.chart Q).lo from row_lo h.scene.mds Q p]
    exact row_rank (wire_gap (h.scene.mobile.supports_obj Q).loK hp.ne)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ((T.gauge k).rank_le_bid p.size_pos.le _)),
    m, ← h.rank_slot, Ivl.size_def, Ivl.size_def, e]
  ring

end Desk

namespace Cutoff

variable {i : J} {z : Profile G} (h : Cutoff T k M s Q H D i z)
include h
local notation "X" => crop A Q i z

lemma margin_room : D.deg + z.mass < Q.width := by
  linarith [h.room, Age.H_nonneg h.cap.pos]

lemma margin_z : z.mass < Q.width :=
  lt_of_le_of_lt (le_add_of_nonneg_left D.nonneg) h.margin_room

lemma add_crop :
    ((A).obj Q).size (H ⊔ X) = ((A).obj Q).size H + z.mass := by
  have e : H ⊓ X = ((A).obj Q).lo := by
    apply le_antisymm
    · rw [← h.clear Q z h.margin_room]
      exact inf_le_inf h.enc.below le_rfl
    · exact le_inf h.enc.has.1 (h.scene.mds.has_slot _ _).1
  have r := ((A).obj Q).size_sup_add_size_inf H X
  rw [e, Ivl.size_lo, add_zero, crop_size _ _ h.scene.mds _ h.margin_z.le] at r
  exact r

lemma joined [T.slots.DivisorLaws] [Infinite J] :
    ∃ E, Desk T k M s Q (H ⊔ X) E := by
  obtain ⟨E, deg, val, cl⟩ := enlarge h.scene h.clear z
  refine ⟨E, h.toHall, h.req, h.enc.fresh, h.enc.apart,
    h.enc.has.sup (h.scene.mds.has_slot _ _), ?_, cl k h.early.ne h.enc.cap_clear,
    ?_, ?_, ?_⟩
  · rw [val Q]
    exact sup_le_sup h.enc.below le_rfl
  · linarith [h.room]
  · exact h.enc.support.supK ((h.scene.mobile.supports_slot Q _).mono (by simp))
  · exact RawPP.Height.Flat.sup h.enc.null ((T.period k).flat_slot h.enc.fresh
      (Finsupp.fresh_single h.early _))

lemma tender [MatchPricing] [T.slots.DivisorLaws] [T2Space G] [SecondCountableTopology G]
    [NoMinOrder J] :
    Tendsto (fun p => (box A Q p).size (kern A Q i z p (M.square A p.chart Q H)))
      (wide s Q) (𝓝 (M.fee T k Q H - M.fee T k Q (H ⊔ X))) := by
  let : Nonempty J := ⟨k⟩
  obtain ⟨_, h'⟩ := h.joined
  refine (h.expansion.tendsto.sub h'.expansion.tendsto).congr' ?_
  filter_upwards [locations s Q] with p hp
  have d : Apart X p.wire := wire_gap (h.scene.mobile.supports_slot Q _) hp.ne
  have e : M.square A p.chart Q H ⊔ row p X = M.square A p.chart Q (H ⊔ X) := by
    rw [h.square, h'.square, row_sup (h.margin hp) d, sup_right_comm]
  have r := (box A Q p).size_sup_add_size_inf (M.square A p.chart Q H) (row p X)
  rw [e, row_size h.scene.toGenerated hp.ne d,
    crop_size _ _ h.scene.mds _ h.margin_z.le] at r
  rw [h.add_crop, kern]
  linarith

end Cutoff

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
