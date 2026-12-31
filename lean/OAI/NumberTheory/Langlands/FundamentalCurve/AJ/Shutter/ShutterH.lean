module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SurfaceH
public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Shutter

import OAI.NumberTheory.Langlands.ShutterProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR.CutRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Good.CutLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-! # The shutter formula for H⁰ -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Shutter

open ArithmeticIntersections Arith Tower Vertical
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level} [Serre.Available.{0}]
    {A : T.Atlas} [A.Valid] {S : Scene y L .loss}
    {X : B.R.N}

attribute [local instance_reducible] NNReal.toReal

/-- The H⁰ readout in wire coordinates (use positive widths). -/
@[expose] public def sections (S : Scene y L .loss) (c : A.Cohom S.seat) : Looking A S :=
  fun w d => if hw : 0 < (w : ℝ) then S.see (S.seat.cut (c.wireCut hw d)) else ⊥

variable {c : A.Cohom S.seat} {w : NNReal}

/-- An isomorphism of tape presentations in the horizontal category. -/
private def tauIso (S : Scene y L .loss) (W X) :
    IsoA (S.seat.wire W ⊗ₒ S.seat.wire X) (S.seat.wire (X ⊗ₒ W)) :=
  (S.seat.wire.mul W X).trans (S.seat.wire.iso (tBraid ..))

omit [Serre.Available.{0}] in
private theorem tau_nat {W Z : B.R.N} (f : Mor W Z) :
    (tauIso S W X).hom ≫ₐ S.seat.wire.map (X ◁ₐ f) =
      (S.seat.wire.map f ▷ₐ _) ≫ₐ (tauIso S Z X).hom := by
  change ((S.seat.wire.mul W X).hom ≫ₐ S.seat.wire.map (tBraid ..).hom) ≫ₐ _ =
      _ ≫ₐ (S.seat.wire.mul Z X).hom ≫ₐ S.seat.wire.map (tBraid ..).hom
  rw [Mor.seq_assoc, ← AF.map_seq, ← tBraid_nat, AF.map_seq, ← Mor.seq_assoc,
    ← S.seat.wire.mul_nat, AF.map_aid, Mor.seq_assoc]

private theorem seq (hw : 0 < (w:ℝ)) (d : Sb (S.bundle X).obj) :
    sections S c w d =
      S.see (S.seat.cut ((tauIso S _ X).hom.push
        (c.cut hw ((S.seat.ciso X).inv.push d)))) := by
  rw [sections, dite_eq_left hw, Cohom.wireCut, Cohom.wireCutLeft, ← Mor.seq_push]
  rfl

variable {p q : Nat.Primes} (g : c.Geometry p q)
include g

private theorem meet (hw : 0 < (w:ℝ)) (d e : Sb (S.bundle X).obj) :
    sections S c w (d ⊓ e) = sections S c w d ⊓ sections S c w e := by
  let := g.complete
  rw [seq hw, seq hw, seq hw, (S.seat.ciso X).inv_monic.push_inf, g.good.cut_inf,
    (tauIso S _ X).hom_monic.push_inf, ← S.inf_seen]
  unfold Seat.cut
  rw [g.seat.scales.exact.sub_inf, (S.seat.giso _).hom_monic.push_inf]

private theorem capacity [S.R.Coherent] (hw : 0 < (w:ℝ)) (d : Sb (S.bundle X).obj) :
    rk (sections S c w d) = S.R.capacity w d.obj := by
  let := g.complete
  rw [seq hw, S.rk_seen, g.seat.rk_cut]
  refine ((len S.seat.H).sb_push_monic (tauIso S _ X).hom_monic _).trans ?_
  rw [g.rr.len_cut g.good]
  exact S.R.capacity_iso _ ((Sb.incl_monic _).iso
      (d.incl_monic.seq (S.seat.ciso X).inv_monic) (by simp [Mor.range_seq]))

omit g [Serre.Available.{0}] in
private theorem push (h : S.seat.Good) {Y} (f : Mor X Y) (x : Sb (S.seat.wire X)) :
    S.see (S.seat.cut ((S.seat.wire.map f).push x)) =
      (T.prod ι).map f (S.see (S.seat.cut x)) := by
  rw [h.cut_push]
  exact S.emb.app_map f _

private theorem carry {v : NNReal} (hw : 0 < (w:ℝ)) (hu : w < v) (r) (d : Sb (S.bundle X).obj) :
    (T.prod ι).map (X ◁ₐ A.rad r w.property v.property) (sections S c w d) ≤ sections S c v d := by
  let := g.complete
  have hv := NNReal.coe_le_coe.mpr hu.le
  rw [seq hw, seq (hw.trans_le hv), ← push g.seat, S.le_seen, g.seat.cut_le,
      ← Mor.seq_push, tau_nat, Mor.seq_push]
  exact Mor.push_mono _ (Mor.sends_iff_push.mp (g.good.rad_cut _ (Set.mem_univ r) hw hv))

omit g
set_option backward.isDefEq.respectTransparency.types false in
/-- Shutter hypotheses hold for actual sections. -/
public theorem receives (hs : S.Good) (hc : S.Claims c) :
    Receives A S (sections S c) := by
  let := hs.coherent
  let a : Nat.Primes := ⟨2, Nat.prime_two⟩
  let b : Nat.Primes := ⟨3, Nat.prime_three⟩
  have g := hc.correct.geometry (show a ≠ b by decide +revert)
  exact {
    mono := fun hw _ _ _ h => inf_eq_left.mp (by rw [← meet g hw, inf_eq_left.mpr h])
    meet := fun hw _ _ _ => meet g hw _ _
    rank := fun hw _ _ => capacity g hw _
    radix := fun hw hu p _ d => carry g hw hu p d
    sections := fun hw _ _ hx => by rw [sections, dite_eq_left hw, hc.correct.sections _ _ hx]
    loss := fun hw p X => by
      rw [sections, dite_eq_left hw, Cohom.wireCut, push g.seat, hc.atoms]
      rfl }

/-- Slice certificate. -/
public theorem certified
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [A.Unit] [HaveDiagLength]
    (hs : S.Good) (hc : S.Claims c) :
    Slice A S (sections S c) :=
  slice hs (receives hs hc)

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Shutter
