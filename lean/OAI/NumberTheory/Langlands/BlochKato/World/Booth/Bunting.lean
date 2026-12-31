module

public import OAI.NumberTheory.Langlands.BlochKato.World.Pennant
import OAI.NumberTheory.Langlands.BlochKato.Square.Button

/-!
# Nominal actions on the hull pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Analysis.Langlands Combinatorics.Langlands

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

section
omit [LMS.CompletionTheory.{0}]

omit [HaveMarker] in
private theorem dye_sym (g : Sym) (P : Pack) (f u) :
    g • W.dye P f u = W.dye (g • P) f (g • u) := by
  unfold World.dye
  rw [RankAction.inf]
  congr 1
  · rw [← RankAction.iso_apply, OrderIso.map_iSup]
    simp only [RankAction.iso_apply, W.stage.slot_smul]

variable (m : b.Twitch i)
include m

private theorem sym_pennon (g : Sym) (P f u) :
    g • b.pennon i P f u = b.pennon i (g • P) f (g • u) := by
  unfold pennon
  rw [← m.triangle, ← m.bar]
  simp only [smul_eq_ren, map_sup]

private theorem pennant_sym (g : Sym) {x u} (hx : b.Pennant i x u) :
    b.Pennant i (g • x) (g • u) := by
  cases hx with
  | ext u =>
    rw [m.bar]
    simpa using Pennant.ext (b := b) (i := i) (g • u)
  | test P f u hp hn hw d =>
    rw [sym_pennon m, dye_sym]
    exact .test _ _ _ hp hn (by simpa using hw) (d.smul g)

private theorem gate_triangle (c : Circuit) (P f) :
    c • b.viewer.triangle i P f = b.viewer.triangle i P f := by
  have h : Supports {P.wire} (b.viewer.triangle i P f) :=
    fun g hg => by rw [m.triangle, P.supports g hg]
  exact Gates.local_gate (Local.singleton _) h c (P.moves c)

omit m

private theorem apart_gate (P : Pack) (c : Circuit)
    (u : W.fresh.space.pred Mat.one) (d : Apart P u) :
    Apart P (c • u) := by
  have k : Apart P c := by
    obtain ⟨s,l,h⟩ := c.exists_moves
    exact ⟨_,_, Local.singleton _, (Local.of_finite l).inter_left _, P.supports,
      (moves_meet h (P.moves c)).supports, Set.disjoint_left.mpr fun _ a h => h.2 a⟩
  exact (k.prod d).map (fun p => p.1 • p.2) (fun g => (smul_circuit_smul g c u).symm)

private theorem gate_bar (c : Circuit) (u) :
    c • b.viewer.bar u = b.viewer.bar (c • u) := by
  have h1 : c • b.F.free.val = b.F.free.val := circuit_scalar ..
  have h2 : c • b.viewer.ext.inc (OrderDual.toDual u) =
      b.viewer.ext.inc (OrderDual.toDual (c • u)) :=
    (b.studio.compatible.ext c _).symm
  unfold Viewer.bar
  conv_rhs => rw [← h1, ← h2]
  simp only [smul_eq_gate, map_inf]

private theorem slot_series_gate (c : Circuit) (P : Pack) (f : Age (C.G k)) :
    c • (⨆ n : ℕ, W.stage.slot P (.single 0 (f.trunc n).toProfile)) =
      (⨆ n : ℕ, W.stage.slot P (.single 0 (f.trunc n).toProfile)) := by
  rw [← RankAction.iso_apply, OrderIso.map_iSup]
  congr 1
  funext n
  exact Gated.local_gate (Local.singleton P.wire)
    (fun g hg => by rw [← W.stage.slot_smul, P.supports g hg]) c (P.moves c)

private theorem dye_gate (c : Circuit) (P f u) :
    c • W.dye P f u = W.dye P f (c • u) := by
  unfold World.dye
  rw [RankAction.inf, slot_series_gate, W.fresh_emb_circuit]

include m

private theorem gate_pennon (c : Circuit) (P f u) :
    c • b.pennon i P f u = b.pennon i P f (c • u) := by
  unfold pennon
  conv_rhs => rw [← gate_triangle m c, ← gate_bar]
  simp only [smul_eq_gate, map_sup]

private theorem pennant_gate (c : Circuit) {x u} (hx : b.Pennant i x u) :
    b.Pennant i (c • x) (c • u) := by
  cases hx with
  | ext =>
    rw [gate_bar, ← W.fresh_emb_circuit]
    exact .ext _
  | test P f u hp hn hw d =>
    rw [gate_pennon m, dye_gate]
    exact .test _ _ _ hp hn hw (apart_gate P c u d)

end

/-- Cruise with equivariance of graph on Horn. -/
structure Fleets (b : W.Booth T) (i) (p) (h) (R) : Prop extends Cruise b i p h R where
  moored_sym (g : Sym) {x z} : Moored R x z → Moored R (g • x) (g • z)
  moored_circuit (g : Circuit) {x z} : Moored R x z → Moored R (g • x) (g • z)

theorem Cruise.fleets [Cart.WindowAPI] [Fam.BasicAPI]
    (c : Cruise b i p h R) (m : b.Twitch i) : Fleets b i p h R where
  toCruise := c
  moored_sym g :=
    c.move (g • ·) (g • ·) (g • ·) (g • ·)
      (isometry_iff_dist_eq.mpr ((b.F.farScope i p).liftAction_dist Sym g))
      (isometry_iff_dist_eq.mpr (Yard.dist_smul g))
      (c.sym_note g) (sym_vapor g) (fun _ _ => pennant_sym m g)
  moored_circuit g :=
    c.move (g • ·) (g • ·) (g • ·) (g • ·)
      (isometry_iff_dist_eq.mpr ((b.F.farScope i p).liftAction_dist Circuit g))
      (isometry_iff_dist_eq.mpr (Yard.dist_circuit g))
      (c.circuit_note g) (circuit_vapor g) (fun _ _ => pennant_gate m g)

namespace Fleets

variable (c : Fleets b i p h R)
include c

theorem supports_iff {x z} (k : Moored R x z) {s} :
    Supports s x ↔ Supports s z := by
  constructor
  · intro h g hg
    exact (c.sim.eq_iff (c.moored_sym g k).2 k.2).mpr (h g hg)
  · intro h g hg
    exact (c.sim.eq_iff (c.moored_sym g k).2 k.2).mp (h g hg)

theorem horn_sym (g : Sym) {x} (hx : x ∈ b.horn i p) :
    g • x ∈ b.horn i p := by
  obtain ⟨_,h⟩ := c.paired hx
  exact (c.moored_sym g ⟨hx,h⟩).1

theorem horn_circuit (g : Circuit) {x} (hx : x ∈ b.horn i p) :
    g • x ∈ b.horn i p := by
  obtain ⟨_,h⟩ := c.paired hx
  exact (c.moored_circuit g ⟨hx,h⟩).1

theorem pond_sym (g : Sym) {z} (hz : z ∈ b.Pond i p R) :
    g • z ∈ b.Pond i p R := by
  obtain ⟨x,hx,hz⟩ := hz
  exact ⟨g • x, c.moored_sym g ⟨hx,hz⟩⟩

theorem pond_circuit (g : Circuit) {z} (hz : z ∈ b.Pond i p R) :
    g • z ∈ b.Pond i p R := by
  obtain ⟨x,hx,hz⟩ := hz
  exact ⟨g • x, c.moored_circuit g ⟨hx,hz⟩⟩

end Fleets

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
