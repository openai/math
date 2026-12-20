module
public import OAI.NumberTheory.BSD.C04.Packet.Ultra
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.RF.UI
import OAI.NumberTheory.BSD.Central.Arith.TransportSector
import OAI.NumberTheory.BSD.C07.Pair.Mean.Vertical
import OAI.NumberTheory.BSD.C04.D.Finish.Cost
import OAI.NumberTheory.BSD.C03.Transport.Place
import OAI.NumberTheory.BSD.C14.Dual.Sat

/-!
# Ultralimit closure of packet systems

The transport is before trimming. The main quantitative issue (besides
the separate arguments for restriction families) is ensuring that the
vertical packets remain rational. Use the consequence for a single packet
of the grid bound (which is imposed at activity width). Other widths
are then automatic by radix.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.PacketSys

variable [RFClosed] {ι : Type} [Finite ι] {J : Type} {u : Ultrafilter J}
    {S : J → ArithSys} {T : ArithSys} {E : Geo}
    {P : AC.Transport u (fun j => (S j).A) T.A}
    {h : P.RFProps (fun j => (S j).goodEnv E) (T.goodEnv E)}
    {X : ∀ j, PacketSys (S j) E ι}
    {x : PacketSys T E ι}
    {m : PktMode} {c K : ℝ}

namespace ULink

variable (l : ULink h X x) (hx : ∀ᶠ j in u, (X j).Valid m c K)
    {A : Herm ι ℚ} {v : Col ι}

private theorem y (A B w v g d) :
    (l.slot A B w).fiber.relDCut
      (fun j => (X j).Y A B w v g d) (x.Y A B w v g d) := l.pkt ..

private theorem rad_src {s : ArithSys} {z : PacketSys s E ι}
    (hz : z.Base m c) (hA : m.PD A) (hv : m.Column v) (B p)
    {a b} (hab : a ≤ b) (g d) :
    ((z.R A).srad B p hab).fiber.map (ofDual (z.Y A B a v g d)) =
      ofDual (z.Y A B b v g d) := by
  apply eq_of_len_eq ((hz.packet hA hv).rad B p hab g d)
  rw [Hom.len_map_of_injective ((z.pre A).sharp B p hab).bijective.injective]
  have hw (w) :
      len (ofDual (z.Y A B w v g d)) = (z.slot A B w).rank - len (z.Y A B w v g d) :=
    (sub_sub_cancel (z.slot A B w).rank _).symm
  rw [hw, hw, hz.len_Y hv, hz.len_Y hv, hz.rank, hz.rank]

include l hx

private theorem rad (hA : m.PD A) (hv : m.Column v) (B p)
    {a b} (hab : a ≤ b) (g d) :
    ((x.R A).srad B p hab).fiber.map (ofDual (x.Y A B a v g d)) =
      ofDual (x.Y A B b v g d) :=
  P.limit.eq (((l.dlink A).rel_srad B p hab).fiber.map (l.pkt ..)) (l.pkt ..)
    (hx.mono fun _ hj => rad_src hj.toBase hA hv B p hab g d)

private theorem good [SlotAPI] [Shortening] (hA : m.PD A) (hv : m.Column v) (B w g d) :
    (x.slot A B w).Good (ofDual (x.Y A B w v g d)) := by
  obtain ⟨p⟩ := (T.goodEnv E).exists_prime
  have eq {a b} (hab : a ≤ b) :
      (x.slot A B b).Good (ofDual (x.Y A B b v g d)) ↔
      (x.slot A B a).Good (ofDual (x.Y A B a v g d)) := by
    rw [← l.rad hx hA hv B p hab]
    exact AC.Bundle.Hom.good_map_iff _ ((x.pre A).sharp B p hab).bijective.injective
  suffices (x.slot A B B.m).Good (ofDual (x.Y A B B.m v g d)) from
    (le_total w B.m).elim (fun h => (eq h).mp this) (fun h => (eq h).mpr this)
  obtain ⟨n,hn⟩ := g.exists_mem_grid
  exact ((l.slot A B B.m).fee_le_of_le (l.y ..) ((l.slot A B B.m).tendsto_rank.mul_const _)
    (hx.mono fun _ hj =>
      ⟨hj.good .., C07.Mean.individual hj hA hv B n ((Dyad.grid_iff_smul ..).mp hn) d⟩)).1

private theorem grid {α : Type} [Fintype α] [Nonempty α] {v : α → Col ι}
    (hv : m.Frame A v) (B : Box) :
    PacketGrid K B (x.slot A B B.m) (fun i => (A.span ((v i).vec ℚ) : ℝ))
      (fun i => x.Y A B B.m (v i)) := by
  intro n hn g hg
  let a i := (A.span ((v i).vec ℚ) : ℝ)
  have hr : (l.slot A B B.m).fiber.relDCut
      (fun j => pktCell a (fun i => (X j).Y A B B.m (v i)) n g)
      (pktCell a (fun i => x.Y A B B.m (v i)) n g) :=
    .iInf (fun _ => l.y ..)
  exact ((l.slot A B B.m).fee_le_of_le hr
    (((l.slot A B B.m).tendsto_dual_len hr).mul_const _)
    (hx.mono fun _ hj => ⟨AC.Bundle.dgood_iInf _ fun _ => hj.good .., hj.grid hv B hn g hg⟩)).2

private theorem wallOK : m.WallOK x.D c where
  vol A := tendsto_nhds_unique_of_eventuallyEq
    (h.limit.tendsto_vol (l.link A)) tendsto_const_nhds
    (hx.mono fun _ hj => (one_mul _).trans (hj.vol A))
  cover ha hab A := l.rel_wall.coverAt h.limit (hx.mono fun _ hj => hj.wall.cover ha hab A)

omit [RFClosed] l hx in
private theorem rel_tens {Z R : ∀ j, (S j).A.G.Obj} {z r : T.A.G.Obj}
    {l : P.G.Link Z z} {k : P.G.Link R r} {U V a b}
    (hu : l.relDCut U a) (hv : k.relDCut V b) :
    (l.tens k).relDCut (fun j => U j ⊗ᵈ V j) (a ⊗ᵈ b) :=
  (((l.rel_incl hu.undual).tens (k.rel_incl k.rel_top)).range.sup
    (((l.rel_incl l.rel_top).tens (k.rel_incl hv.undual)).range)).dual

omit hx in
private theorem age (A B w a) :
    (l.slot A B w).fiber.relDCut
      (fun j => ageCut B (((X j).R A).slotCut B w) a)
      (ageCut B ((x.R A).slotCut B w) a) := by
  have hslot C :
      (l.slot A B w).fiber.relDCut
        (fun j => ((X j).R A).slotCut B w C)
        ((x.R A).slotCut B w C) := by
    by_cases hc : C ≤ B
    · simp only [BDiag.slotCut, dite_eq_left hc]
      exact ((l.dlink A).rel_res hc w).fiber.ker.dual
    · simp only [BDiag.slotCut, dite_eq_right hc]
      exact (l.slot ..).fiber.rel_dbot
  by_cases ha : 0 < a
  · simp only [ageCut, dite_eq_left ha]; exact hslot _
  · simp only [ageCut, dite_eq_right ha]; exact (l.slot ..).fiber.rel_dbot

omit [RFClosed] l hx in
private theorem localLe {Z} {z} {k : P.T.Link Z z} {V W a b}
    (ha : k.relCut V a) (hb : k.relCut W b) (hle : ∀ᶠ j in u, V j ≤ W j) :
    a ≤ b := ha.eq.ge.trans ((P.T_cut_mono k hle).trans hb.eq.le)

omit [RFClosed] l hx in
private theorem localBot {Z} {z} {k : P.T.Link Z z} {V a}
    (ha : k.relCut V a) (he : ∀ᶠ j in u, V j = ⊥) :
    a = ⊥ := bot_unique (localLe ha k.rel_bot (he.mono fun _ => Eq.le))

variable (hp : ∀ p, P.PlaceLink (fun j => ((S j).goodEnv E).place p) ((T.goodEnv E).place p))
include hp

private theorem complement (hA : m.PD A) (hv : m.Column v) (B w) :
    x.Complement A B w v := by
  intro s hs i g C hc
  have hc' := hx.mono fun _ hj => hj.complement hA hv B w s hs i g C hc
  constructor
  · exact P.limit.eq ((l.pkt ..).inf (l.wall_slot ..).fiber.range) (l.slot ..).fiber.rel_bot
      (hc'.mono fun _ hj => hj.1)
  · intro p t ht
    exact localBot (((hp p).spec t _ (l.pkt ..)).inf
      ((l.wall_slot ..).red (hp p).bare t).range) (hc'.mono fun _ hj => hj.2 p ht)

private theorem law [SlotAPI] [Shortening] (hA : m.PD A) (hv : m.Column v) (B w) :
    LocalPanel (T.goodEnv E) (x.slot A B w) (A.span (v.vec ℚ)) (x.Y A B w v) where
  pos := by obtain ⟨j,hj⟩ := hx.exists; exact (hj.law hA hv B w).pos
  mono g _ _ hle := P.limit.dle (l.y ..) (l.y ..)
    (hx.mono fun _ hj => hj.toBase.mono _ _ _ _ g hle)
  good := l.good hx hA hv B w
  law s d := tendsto_nhds_unique_of_eventuallyEq
    ((l.slot ..).tendsto_dual_len (.finset_sup fun _ _ => l.y ..))
    ((l.slot ..).tendsto_rank.mul_const _)
    (hx.mono fun _ hj => (hj.law hA hv B w).law s d)
  spread p t ht s d h := ofDual.injective <| localBot
    (Transport.Link.relDCut.undual (.finset_sup fun _ _ => ((hp p).spec t _ (l.pkt ..)).dual))
    (hx.mono fun _ hj => (hj.law hA hv B w).spread p ht s d h)

omit hp in
private theorem diagonal (hA : m.PD A) (hv : m.Column v) (B w) (C : ℚ) (hC : 0 < C)
    (k : P.Link (fun j => Horiz.Z (S j).coord C) (Horiz.Z T.coord C))
    (hk : ∀ (g : Dyad) d, k.fiber.relDCut
      (fun j => Horiz.pkt (S j).coord E C g d) (Horiz.pkt T.coord E C g d)) :
    Diagonal.Bound B (A.span (v.vec ℚ)) C (ageCut B ((x.R A).slotCut B w))
      (x.Y A B w v) (fun g => Horiz.pkt T.coord E C g) := by
  intro t a ha α s q hq
  have hcut (r : Diagonal.Tile Dyad) : ((l.slot A B w).fiber.tens k.fiber).relDCut
      (fun j => r.cut (ageCut B (((X j).R A).slotCut B w)) ((X j).Y A B w v)
        (fun g => Horiz.pkt (S j).coord E C g))
      (r.cut (ageCut B ((x.R A).slotCut B w)) (x.Y A B w v)
        (fun g => Horiz.pkt T.coord E C g)) :=
    rel_tens ((l.age ..).inf (l.y ..)) (hk ..)
  have ht := P.limit.tendsto_dual_gap
    (.finset_sup (s := s) fun i _ => hcut (q i))
    (rel_tens (l.age A B w a) k.fiber.rel_dtop)
  simp only [Pi.one_apply, one_mul] at ht
  exact le_of_tendsto_of_tendsto ht (((l.slot ..).tendsto_rank.mul k.tendsto_rank).mul_const _)
    (hx.mono fun _ hj => hj.diagonal hA hv B w C hC t ha s q hq)

private theorem packet [SlotAPI] [Shortening] (e : ArithSys.TransportData S T P)
    (hA : m.PD A) (hv : m.Column v) :
    PacketLawOne (T.goodEnv E) (T.relabel E) (x.R A) (A.span (v.vec ℚ))
      (fun B w => x.Y A B w v) where
  law := l.law hx hp hA hv
  res hc w g d :=
    P.limit.le (((l.dlink A).rel_res hc w).fiber.map (l.pkt ..)) (l.pkt ..)
      (hx.mono fun _ hj => (hj.packet hA hv).res hc w g d)
  rad B p _ _ hle g d := (l.rad hx hA hv B p hle g d).le
  cross p i t ht B C hc w u g f hgf d := by
    obtain ⟨F, _, _, b, rfl, hb⟩ := hgf
    have hsel := (hp p).bare.sel_red (e.spot b).bare
      (.of_forall fun _ => ArithSys.branch _ b) (T.branch b) t (l.slot A C w)
    have hcr := (l.dlink A).rel_cross (hp p).bare (x.pre A)
      (fun j => ((X j).pre A).hasCross p hc.spec) w
    exact localLe ((hsel.comp hcr).map ((hp p).spec t _ (l.pkt ..)))
      ((hp p).spec t _ (l.pkt ..)) (hx.mono fun j hj =>
        (hj.packet hA hv).cross p ht hc w ((S j).frobTest_spot hb) d)

open Horiz RankCircuits

private theorem valid_aux [SlotAPI] [Shortening] [PktAPI]
    (e : ArithSys.TransportData S T P) : x.Valid m c K where
  wall := l.wallOK hx
  triangle hm := l.rel_wall.triangle h.limit (hx.mono fun _ hj => hj.triangle hm)
  respects p A C := l.respects (l.wall p A C) (hx.mono fun _ hj => hj.respects p A C)
  off hv A B w g d := P.limit.deq (l.y ..) (l.slot ..).fiber.rel_dbot
    (hx.mono fun _ hj => hj.off hv A B w g d)
  neg A B w v g d := P.limit.deq (l.y ..) (l.y ..)
    (hx.mono fun _ hj => hj.neg A B w v g d)
  packets hv := {
    one i := l.packet hx hp e hv.pd (hv.column i)
    pair B w _ _ hne g f d d' := le_of_tendsto_of_tendsto
      (((l.slot ..).tendsto_rank.mul_const _).mul_const _)
      ((l.slot ..).tendsto_dual_len ((l.y ..).inf (l.y ..)))
      (hx.mono fun _ hj => (hj.packets hv).pair B w hne g f d d')
  }
  complement ha _ hv := l.complement hx hp ha hv
  mix hm _ ha hd B w _ _ hne g f _ _ h₁ h₂ := P.limit.dle ((l.y ..).inf (l.y ..)) (l.y ..)
    (hx.mono fun _ hj => hj.mix hm ha hd B w hne g f h₁ h₂)
  nonneg := by obtain ⟨_,hj⟩ := hx.exists; exact hj.nonneg
  degree A B w := le_of_tendsto_of_tendsto
    (l.slot ..).tendsto_mass ((l.dlink ..).tendsto_rho.mul_const _)
    (hx.mono fun _ hj => hj.degree A B w)
  grid hv := l.grid hx hv
  diagonal ha _ hv B w C hC := by
    refine l.diagonal hx ha hv B w C hC (e.coord _) fun g d => ?_
    -- As for extensions (`ArithSys.Ext.relCut_pkt`), use the jet description.
    obtain ⟨F, _, hg⟩ := exists_defined (g.horiz_algebraic E)
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    simp_rw [pkt_eq _ hC hg p]
    exact (e.rel_map (jet_good hC hg p d)).ker.dual

end ULink
end OAI.NumberTheory.BSD.PacketSys

namespace OAI.NumberTheory.BSD.PacketSys

public theorem ulAPI [SlotAPI] [Shortening] [Horiz.PktAPI] : ULAPI where
  valid l e hx := l.valid_aux hx (fun _ => e.rat _) e

end OAI.NumberTheory.BSD.PacketSys
