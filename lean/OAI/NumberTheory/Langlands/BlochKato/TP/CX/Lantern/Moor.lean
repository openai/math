module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Ignite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Anchor

/-!
# Seeding an edge

Here x is the leaf, x' the root. To produce the pair at the shared
(cellar) depth, start with X at its basin in x'. Go deeper: pull back
through a payment operator and acquire some reserve. Apply a relay
and movement to x. We can now get a seed on both sides, using up the
reserve (see `Ignite`). Finally apply the payment operator to reach
the shared depth. This last payment is not needed locally on the
leaf side—it is important for the root, for regeneration.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K L : Set (HD I G)} {d d' e fee : HD I G}
variable {S : Finset (Place ℚ)}

variable [Fintype ι] {l : Lantern U P X D ι} {m : l.Bill fee}
variable {w : Wind ι} {wt : Wind Unit}
variable {s : Fuse I G x y z} {t : Fuse I G x' y z}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

abbrev vX [DecidableEq D] (l : Lantern U P X D ι) := l.gX.v.right D
abbrev vP [DecidableEq D] (l : Lantern U P X D ι) := l.gP.v.right D

abbrev debitX (l : Lantern U P X D ι) (m : l.Bill fee) (K) :=
  (wire m.x K d1).pow (Band D ι)

variable [Fintype D] [DecidableEq D] [DecidableEq ι]
variable {α : Head X.F (Band D ι) S}

omit [Fintype ι] [Fintype D] [DecidableEq D] [DecidableEq ι] in
theorem single_lock (h : SinglePort X.spin α x) :
    Locks (l.spot X ∅ d1) (α x) :=
  locks_coeff rfl fun i => (X.lock_iff _).mpr (h i)

variable {card : Seam G}

/-- Seed now, common payment later. -/
def Primed (l : Lantern U P X D ι) (s : Fuse I G x y z)
    (m : l.Bill fee) (d : HD I G) (paid : l.V K e d1) : Prop :=
  ∃ v : l.V K d d1, l.Seed s v ∧ Lands (l.bill m K d1) v paid

variable {base : HD I G}

/-- base: deep in root; d, d': leaf before and after consuming
reserve; e: after payment. -/
theorem Ready.moor (r : l.Ready S w wt) (ok : m.OK S)
    (ignite : l.Ignites s K d d')
    (hx' : SinglePort X.spin α x')
    (j : RideOne l.vX α x x' (turn card))
    (eq : K = edge x' x card)
    {f : X.F.Op X.F K (fare S x' - haul S x)}
    (relay : f.Relay (fare S x'))
    (mon : X.F.Monic K (haul S x))
    (mailOK : (mail S x' x card).Ok (I := I) (Envoy S))
    (back : (mail S x x' (turn card)).Ok (I := I) (Envoy S))
    (deep : OnLocks (l.spot X ∅ d1) (l.spot X ∅ d1) (l.debitX m ∅) base (basin S x'))
    (base_le : base + ((fare S x' - haul S x) + toll S x) ≤ d)
    (basin : basin S x' + ((fare S x' - haul S x) + toll S x) ≤ e)
    (due : d' + fee ≤ e)
    (leaf : e ≤ bay S x)
    (root : e + toll S x' ≤ bay S x') :
    ∃ paid : l.V K e d1, l.Primed s m d' paid ∧
      BothEnds l.vX (spray S α) x' x card paid.2 := by
  obtain ⟨w0, lock0, deb0⟩ := deep.lift (single_lock hx')
  have deb : Lands (l.debitX m K) (inc K w0) (inc K (α x')) := inc_wire K m.x deb0
  have lock : Locks (l.spot X K d1) (inc K w0) :=
    lock0.forward (inc_lands K w0) rfl (pow_pair (wire_cut ..).symm _)
  obtain ⟨u, trail⟩ := ((mail S x x' (turn card)).trail l.vX f d1).land base_le (inc K w0)
  have board := mail_board X.F S (eq.trans (edge_turn ..))
  have rate : fare S x' ≤ fare S x' - haul S x + (haul S x : HD I G) :=
    (sub_add_cancel ..).ge
  have start : Locks (l.spot X K d1) u :=
    Trip.trail_locked relay mon rate ((r.x.calm_bead.calm_v.silent back).right D) board lock trail
  obtain ⟨v, seed, add⟩ := ignite u start
  obtain ⟨paid, h⟩ := (l.bill m K d1).land due v
  have walk := trail.seq add
  rw [seq_unit] at walk
  refine ⟨paid, ⟨v,seed,h⟩, ?_⟩
  apply j.both eq relay (r.x.glides_v.right D) mailOK back leaf root
  exact Trip.trail_restore relay mon rate ((ok.calmX.calm_v.silent back).right D)
    board walk deb h.snd basin

variable {u : l.V K d d1} {v : l.V K d' d1}

private theorem upgrade (r : l.Ready S w wt)
    {a f : Trip I G x' x}
    (p : a.Ok (Envoy S)) (q : f.Ok (Envoy S))
    (line : f.line = a.line) (cheap : a.fee ≤ f.fee) (mem : a.flag ∈ K)
    (le : d+f.fee ≤ d') (h : Lands (l.roll a K d1) u v) :
    Lands (l.roll f K d1) u v := by
  obtain ⟨e, ne, rfl⟩ : ∃ e, 0 ≤ e ∧ f = a.plus e := by
    refine ⟨_, sub_nonneg.mpr cheap, ?_⟩
    cases f with | mk l d =>
      change l = a.line at line
      change (⟨l,d⟩ : Trip I G x' x) = ⟨a.line, a.fee + (d - a.fee)⟩
      rw [line, add_sub_cancel]
  have hp := h.fst.of_le (Trip.ride_plus (r.p.glides_v.right D) p q
    (Trip.board_of_mem mem) ne d1) le
  have hx := h.snd.of_le (Trip.ride_plus (r.x.glides_v.right D) p q
    (Trip.board_of_mem mem) ne d1) le
  exact hp.zip hx rfl

theorem Primed.mutate (h : l.Primed s m base u)
    (r : l.Ready S w wt) (ok : m.OK S)
    {a f : Trip I G x' x}
    (p : a.Ok (Envoy S))
    (line : f.line = a.line) (cheap : a.fee ≤ f.fee + f.fee)
    (c : l.Step S s t f K) (b : l.Here K)
    (le : d+(f.fee + f.fee) ≤ d') (post : Lands (l.roll a K d1) u v) :
    l.Primed t m (d'-fee) v := by
  have mem : a.flag ∈ K := by unfold Trip.flag; rw [← line]; exact c.mem
  have land := upgrade r p c.budget.plus line cheap mem le post
  obtain ⟨u', seed, along⟩ := h
  have k := along.seq land
  rw [← ok.roll_bill c.budget.plus c.mem] at k
  obtain ⟨v', path, h'⟩ := k.splitBefore (sub_add_cancel d' fee)
  exact ⟨v', seed.mutate r c b path, h'⟩

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
theorem Primed.seed (h : l.Primed s m base u)
    (c : l.Fit S s K) (b : l.Here K)
    (ok : m.OK S) (still : m.Still) :
    l.Seed s u :=
  let ⟨_, seed, along⟩ := h
  seed.bill c b ok still along

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
