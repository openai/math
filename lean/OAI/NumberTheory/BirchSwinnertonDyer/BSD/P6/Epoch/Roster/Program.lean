module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pearl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PaintTrip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Afterglow

/-!
# The finite-pole formula on degree one

Read a static or analytic switch as a program of slot operations
on the negative twists: raw switch, phase, descend the cutoff.
Composition on degree one gives the analytically prescribed cut.
Any valid payments and intermediate twists work.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Dawn P6 BSD.Bound Log

namespace P6.Epoch.Roster
variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
  {I : Type} {b : Bgt I} {k : I → Docking}
  {X Y Z : e.Roster hs b k}
  {d t d' t' d'' : Rise b.u}

/-- The cap payment, with no overrides. -/
abbrev LowPays (X Y : e.Roster hs b k) (d d' : Rise b.u) :=
  X.Pays Y d d ∅ d' d' ∅

private lemma Funded.blend (h : X.Funded Y d'' t d' t')
    (h₀ : X.LowPays Y d d') : X.Funded Y d t d' t' := by
  intro m i v
  have lo := h₀ i v
  have hi := h m i v
  rw [cap_apply, cap_apply, square_apply, square_apply] at lo hi ⊢
  by_cases p : v = e.station.p
  · subst v
    rw [e.station.pole_p, e.station.pole_p] at lo hi ⊢
    simp only [Finset.notMem_empty, _root_.ite_false] at lo
    split
    · rwa [ite_eq_left ‹_›, ite_eq_left ‹_›] at hi
    · exact lo
  by_cases q : v = e.station.q
  · subst v
    rw [e.station.pole_q, e.station.pole_q] at lo hi ⊢
    simp only [Finset.notMem_empty, _root_.ite_false] at lo
    split
    · rwa [ite_eq_left ‹_›, ite_eq_left ‹_›] at hi
    · exact lo
  rw [e.station.pole_ne _ _ _ p q, e.station.pole_ne _ _ _ p q] at lo ⊢
  exact lo

/-- Any low payment extends to a payment on a gate,
given a uniform lower bound on connecting spoke delay. -/
lemma LowPays.extend {a : ℝ} (hp : X.LowPays Y d d')
    (leads : X.Leads Y a) (hd : X.head ≤ d) (hd' : Y.head ≤ d') :
    ∃ t t', X.Gate d t ∧ Y.Gate d' t' ∧ X.Funded Y d t d' t' := by
  obtain ⟨d₀,h⟩ := leads.adequate d'
  obtain ⟨t',ht⟩ := h (X.override d)
  exact ⟨_,_,X.gate hd le_rfl, Y.gate hd' le_sup_left,
    (ht d₀ _ le_rfl le_sup_right).blend hp⟩

namespace Move

variable (M : X.Move Y)

abbrev exactArrow (d d' : Rise b.u) : X.exactPool d ⟶ Y.exactPool d' :=
  M.shade (hs.ink b.u) d d d' d' ∅

abbrev softArrow (p : Spend b) (d d' : Rise b.u) : X.softPool p d ⟶ Y.softPool p d' :=
  M.shade (p.rail.paint hs) d d d' d' ∅

variable [Nonempty I] {p : Spend b} {a : ℝ}

/-- The static negative corner formula: the paid integral operation
(pushed to exact Arch slot) realizes, on degree one, the actual prefix cut
of the (static) propagator. Also `Respects`: the omitted deeper inputs
do not contribute. -/
theorem exact_arrow (pay : X.LowPays Y d d') (leads : X.Leads Y a)
    (hd : X.head ≤ d) (hd' : Y.head ≤ d') :
    M.raw.floor.Respects d.level d' ∧
      (X.pearl hd).Rel (Y.pearl hd') (firstH.map (M.exactArrow d d')) (M.raw.cut d d') := by
  obtain ⟨t,t',g,g',h⟩ := pay.extend leads hd hd'
  refine ⟨M.respects g g' h, (exactBevel hs b k).pearl_rel g g' ?_⟩
  exact (exactBevel hs b k).compare g g' _ (fun mn => M.brush_shade _ h mn)
    (M.spell g g' h).square

theorem soft_arrow (pay : X.LowPays Y d d') (leads : X.Leads Y a)
    (hd : X.head ≤ d) (hd' : Y.head ≤ d')
    (ok : (p.atZone e s).Ok M.raw) :
    Carries p hd hd' (M.softArrow p d d') M.raw := by
  obtain ⟨t,t',g,g',h⟩ := pay.extend leads hd hd'
  have s := M.stencil g g' h ok
  apply s.carries_of_map
  exact shine_map _ (fun mn => M.brush_shade _ h mn) s.spell rfl

end Move

abbrev flux (X Y : e.Roster hs b k) (f : Flight b X.q X.A Y.A) : X.y ⟶ Y.y :=
  X.good.flux Y.good hs f

lemma Move.flight (M : X.Move Y) : Flight b X.q X.A Y.A :=
  .via Y.good.cut M.le (fun i => (M.adm i).can) (fun i => (M.adm i).delay)

open Time P6.Phase

variable {p : Spend b} {F : Flavor I} {x : ℝ} {hx : x ∈ X.leaves} {w : (hs.wx b.u).Depth}

lemma basin_room (hr : X.root = Y.root) (l : d' ≤ d) {z}
    (hz : z ≤ X.arch (X.room d d')) :
    X.basin d + z ≤ Y.basin d' := by
  rw [basin, basin, X.hat_empty d d d']
  exact room_paid hr l hz le_rfl ∅

/-- Slot multiplier leg. -/
abbrev lowNote (tune : X.Tuned hx p w F) (fee : w ≤ X.room d d') :
    X.softPool p d ⟶ X.softPool p d' :=
  (note tune).app _ _ (basin_room rfl
    (room_nonneg.mp (tune.nonneg.trans fee)) (arch_mono fee))

lemma Reprise.carries {f} (h : X.Reprise hx F f)
    (tune : X.Tuned hx p w F) (fee : w ≤ X.room d d')
    (hd : X.head ≤ d) (hd' : X.head ≤ d') :
    Carries p hd hd' (lowNote tune fee) f :=
  (h.echo p tune (X.gate hd le_sup_left) (X.gate hd' le_sup_right) le_rfl fee).carries
    (room_paid rfl (room_nonneg.mp (tune.nonneg.trans fee)) (arch_mono fee) le_rfl)

/-- An operation between negative twists that applies the phase on
the indicated spoke. When that is the root, just pass to lower depth. -/
inductive Sun (X : e.Roster hs b k) (p : Spend b) (x : ℝ) (d d' : Rise b.u) :
    (X.softPool p d ⟶ X.softPool p d') → Prop
  | root (hx : x = X.root) (l : d' ≤ d) : X.Sun p x d d' (X.softFlow p l)
  | leaf (hx : x ∈ X.leaves) {w}
      (h : X.Tuned hx p w (X.solar x)) (fee : w ≤ X.room d d') :
      X.Sun p x d d' (lowNote h fee)

/-- A raw move followed by its switch phase, with intermediate depth d₀. -/
def Day (p : Spend b) (M : X.Move Y) (d d' : Rise b.u)
    (f : X.softPool p d ⟶ Y.softPool p d') : Prop :=
  ∃ d₀, Y.head ≤ d₀ ∧ X.LowPays Y d d₀ ∧
    ∃ j, Y.Sun p X.root d₀ d' j ∧ f = M.softArrow p d d₀ ≫ j

theorem Day.carries [Nonempty I] {M : X.Move Y} {f}
    (h : Day p M d d' f) (leads : X.Leads Y M.a)
    (pos : p.bi = false → 0 ≤ M.a)
    (hd : X.head ≤ d) (hd' : Y.head ≤ d') :
    Carries p hd hd' f (X.flux Y M.flight) := by
  obtain ⟨d₀,hd₀,pay,j,sun,rfl⟩ := h
  have c := M.soft_arrow (p := p) pay leads hd hd₀ (fun h => M.del (pos h))
  cases sun with
  | root r l =>
    have eq : X.flux Y M.flight = M.raw ≫ 𝟙 _ := by
      rw [Category.comp_id]
      exact PCat.point_ext fun i =>
        e.pointMap_eq_pointRaw hs (k i) (M.adm i) (shared_root r i)
    rw [eq]
    exact c.comp (Y.carries_flow p hd' l)
  | leaf hx tune fee =>
    have bar : Y.Barrier X.root M.a :=
      leads.move (Finset.mem_erase.mp hx).1
    obtain ⟨g,hg⟩ := bar.solar_exists hx
    have eq : X.flux Y M.flight = M.raw ≫ g := by
      refine PCat.point_ext fun i => ?_
      rw [Functor.map_comp,hg.point,← X.vertex i]
      exact e.pointMap_adm hs (k i) (M.adm i)
    rw [eq]
    exact c.comp (hg.carries tune fee hd₀ hd')

namespace Lift
variable (l : Y.Lift)

abbrev op (p : Spend b) :=
  (p.rail.paint hs).push l.move.go

/-- Reverse a cutoff increase on the soft slot, using any
fee and Sat inverse that the negative twists can pay. -/
def Descent (p : Spend b) (d d' : Rise b.u)
    (f : l.tgt.softPool p d ⟶ Y.softPool p d') : Prop :=
  d' ≤ d ∧ ∃ z, ∃ (o : l.tgt.Op Y p z) (pay : l.tgt.basin d + z ≤ Y.basin d'),
    (l.op p).InvertedBy o ∧ f = o.app _ _ pay

lemma paid (d t m) : Y.hat d t m + Y.charge l.tgt ≤ l.tgt.hat d t m := by
  rw [l.free, add_zero]
  exact (Y.hat_same rfl d t m).le

abbrev up (p : Spend b) (d : Rise b.u) : Y.softPool p d ⟶ l.tgt.softPool p d :=
  (l.op p).app _ _ (l.paid d d ∅)

lemma returnFlight : Flight b l.tgt.q l.tgt.A Y.A :=
  .refl l.bound

variable [Nonempty I]

lemma carries_up (p : Spend b) (hy : Y.head ≤ d) (hz : l.tgt.head ≤ d) :
    Carries p hy hz (l.up p d) (Y.flux l.tgt l.move.flight) := by
  have eq : Y.flux l.tgt l.move.flight = l.move.raw :=
    PCat.point_ext fun i => e.pointMap_eq_pointRaw hs (k i) (l.move.adm i) rfl
  rw [eq]
  exact (l.move.stencil_same (Y.gate hy le_sup_left) (l.tgt.gate hz le_sup_right)
    rfl le_rfl le_rfl p).carries (l.paid d _)

theorem Descent.carries {l : Y.Lift} {f} (h : l.Descent p d d' f)
    (hd : l.tgt.head ≤ d) (hd' : Y.head ≤ d') :
    Carries p hd hd' f (l.tgt.flux Y l.returnFlight) := by
  obtain ⟨le,z,o,pay,inv,rfl⟩ := h
  refine (l.carries_up p (hd'.trans le) hd).reverse _ ?_ ?_ le ?_
  · exact fun _ => Good.flux_del _ _ _ _ (fun _ => same_delay rfl)
  · exact (Good.flux_comp _ _ _ _ _ _ l.returnFlight).trans (Good.flux_id ..)
  · exact inv.left_app (l.paid d d ∅) pay

end Lift

/-- A program on negative-twist slots. Conditions are physical (including
short phase and fee conditions on the slot side), plus depth conditions.
The program condition does not presuppose any correspondence with
the prefix PCat map. -/
def Program (p : Spend b) (l : Y.Lift) (M : X.Move l.tgt) (d d' : Rise b.u)
    (f : X.softPool p d ⟶ Y.softPool p d') : Prop :=
  ∃ mid, l.tgt.head ≤ mid ∧ ∃ i j, Day p M d mid i ∧ l.Descent p mid d' j ∧ f = i ≫ j

/-- **Finite poles compute the analytic stellar arrows.**
A program realizes, on degree one, the corresponding cut of
the stellar arrow (including stable compatibility in depth).
Works whenever the intermediate negative twists pay,
in the bilateral precision; also in the positive precision
for nonnegative delay, as specified. -/
theorem Program.carries [Nonempty I] {l : Y.Lift} {M : X.Move l.tgt} {f}
    (program : Program p l M d d' f)
    (leads : X.Leads l.tgt M.a)
    (pos : p.bi = false → 0 ≤ M.a)
    (hd : X.head ≤ d) (hd' : Y.head ≤ d') :
    Carries p hd hd' f (X.flux Y M.flight) := by
  obtain ⟨_,mid,_,_,day,descent,rfl⟩ := program
  have eq : X.flux Y M.flight =
      X.flux l.tgt M.flight ≫ l.tgt.flux Y l.returnFlight :=
    (Good.flux_comp ..).symm
  rw [eq]
  exact (day.carries leads pos hd mid).comp (descent.carries mid hd')

end P6.Epoch.Roster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
