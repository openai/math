module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardContact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W U : WX C} {ps qs : List (Cut W.T)} {g : Glass C.R}

theorem restr_pull {β : Type} (r : β → W.α) {b : Budget β} (le : (W.b.comp r).LinLe b)
    (h : W.station.Restr ps qs) :
    (W.pull r b).station.Restr (ps.map (W.pullStep r b le).tm.cut)
      (qs.map (W.pullStep r b le).tm.cut) := by
  have tm : (W.pullStep r b le).tm = LegTwist.reindexMap r le := by
    apply TMap.ext
    intro d
    exact LegTwist.inflate_refl (W.pull r b).ref ((LegTwist.reindexMap r le) d)
  rw [tm]
  intro t
  simp only [Sonde.cuts, List.map_map]
  exact h (r t.1, t.2)

/-- To test zero between represented objects, may test one spot
at a time. -/
lemma spot_zero {A B : Obj (W.vpG g)} (a : (reps _).essImage A) (b : (reps _).essImage B)
    {f : A ⟶ B} (h : ∀ i, ((W.spotStep i).obsG g).map f = 0) : f = 0 := by
  obtain ⟨x, ⟨u⟩⟩ := RepBy.exists_repBy a
  obtain ⟨y, ⟨v⟩⟩ := RepBy.exists_repBy b
  refine (u.send_inj v).mp ?_
  rw [RepBy.send_zero]
  apply VP.Hom.ext
  intro i
  suffices hz : ((W.spotStep i).pullG g).map (u.send v f) = 0 from
    congrArg (fun k => k.raw ()) hz
  rw [← RepBy.change_send, h, RepBy.send_zero]

open QSlot

lemma Step.zero_inc (s : W.Step U) {X : W.Tray} {Y : U.Tray}
    (a : X.BlankG g) (b : Y.BlankG g) (m : s.MatchTray X Y)
    {p : Cut W.T} (h : Killed (Y.slotG g) (s.tm.cut p)) (d : W.T) :
    (s.obsG g).map (inc (Γ (X.slotG g)) p d) = 0 := by
  have e : s.tm (d - p.val) = s.tm d - (s.tm.cut p).val := s.tm.sub ..
  have k : Killed (Γ (Y.slotG g)) (s.tm.cut p) := (b.pm.toIsSheaf.killed_iff _).mp h
  have z (w : s.tm (d - p.val) ≤ s.tm d) :
      (Γ (Y.slotG g)).map (homOfLE w) = 0 := by
    revert w; rw [e]; intro; exact k _
  unfold inc
  rw [← cancel_mono (((s.slotTxnG a b m).app d).hom), Txn.naturality, z]
  simp

/-- Restriction on a forest slot from the sensor restriction.
We may only have regularity after changing Glass
(e.g. after rationalization). But by high recovery
can reduce to single spots; there have integral regularity. -/
theorem Forest.restrG {w} (f : W.Forest true qs) (r : W.station.Restr ps qs)
    (b : (⟨w, qs⟩ : W.Tray).BlankG g) :
    Restr (W.XG g w) ps qs := by
  intro p hp
  apply b.pm.toIsSheaf.killed_of_high
  filter_upwards [b.pm.repr_high,
    (W.rays.high_shift (-p.val)).eventually b.pm.repr_high] with d hy hx
  apply spot_zero (by rw [sub_eq_add_neg]; exact hx) hy
  intro i
  let s := W.spotStep i
  let : Finite (W.spot i).α := by change Finite Unit; infer_instance
  have o := ((f.step s).holster (W.spot i).b.bounded_finite).orderly
  have t : (W.spot i).station.Restr (ps.map s.tm.cut) (qs.map s.tm.cut) :=
    restr_pull _ _ r
  have u := s.valid b.valid
  have k := o.restrG t u g (s.tm.cut p) (List.mem_map_of_mem hp)
  exact s.zero_inc b (o.blank u g) ⟨rfl, .refl _⟩ k d

end BSD.P4.WX
namespace BSD.P4.WX

open P2 SharedCat LegTwist QSlot

variable {C : Context} {W : WX C} {g : Glass C.R}
variable {w : W.α → Wrd W.I}
variable (hg : W.Loose g) (hw : W.Valid w)
variable {i j : W.I} (hne : i ≠ j)

include hg hw hne

/-- Thin contact: destination leg vanishes after source leg and an edge. -/
theorem Loose.impl_thin (e : Cut W.S) (he : edge e.val) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = m • Leg.band c d ∧
      Leg.Thin (e.val k) a b c d) :
    Killed (QSlot (W.XG g w) [legCut i l, edgeCut i j e]) (legCut j r) := by
  have f : W.Forest true [legCut i l, edgeCut i j e] := by
    rw [← edgeCut_rev]
    refine Rooted.forest (Rooted.cons_mark (Rooted.edge hne.symm (.seam _ ?_))
      (.leg _ rfl) (by simp [hne]))
    exact Ctrl.Capped.of_edge (Seam.Short.rev he)
  exact f.restrG (W.restr_thin hne e l r h) (hg.blankG hw f) _ (List.mem_singleton_self _)

/-- Thick contact: seam vanishes on the pair of legs. -/
theorem Loose.impl_thick (e : Cut W.S) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m n : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = n • Leg.band c d ∧
      Leg.Thick (e.val k) a b c d m n) :
    Killed (QSlot (W.XG g w) [legCut i l, legCut j r]) (edgeCut i j e) := by
  have f : W.Forest true [legCut i l, legCut j r] :=
    Rooted.forest (Rooted.cons_mark (Rooted.mark (.leg _ rfl)) (.leg _ rfl) (by simp [hne]))
  exact f.restrG (W.restr_thick hne e l r h) (hg.blankG hw f) _ (List.mem_singleton_self _)

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
