module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast
import OAI.NumberTheory.Langlands.ThroughTransverse
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-!
# Negative mail versus raw gauge

Work at a single podium. Negative variance (spectator orientation):
`p` a message X → Y. Turn positive by taking the coefficient at the
given width, giving raw Y⁻ → X⁻ (objects along the ambient inclusion).
Cut operation: unwind; the range cut becomes the kernel cut.

Main lemma `wind_read`: suppose the positive mail reads via a positive
spree (through-width specialization). To get the kernel of the read
arrow, take the unwind of the **graph** cut of the negative mail,
specialize it, then pull back along the positive second injection.

Indeed, the sign («pair») always specializes with exact range/kernel
in positive variance since even after reading it's a split epi.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications
open scoped Ac

namespace Icarus.Peg

open Place

variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]

open Depths

variable (d : Podium B) (w : {x : ℝ // 0 < x}) {X Y : B.N.op}

abbrev Msg (d : Podium B) (X Y : B.N.op) :=
  d.armor.B.Arr (d.wire X) (d.wire Y)

abbrev pos (p : Msg d X Y) : Mor (d.A.W.eval w (d.emb Y.unop)) (d.A.W.eval w (d.emb X.unop)) :=
  (d.A.op.W.coeff (X := d.emb.op X) (Y := d.emb.op Y) p w).unop

abbrev rev (p : d.A.W.Mat (d.emb Y.unop) (d.emb X.unop)) : Msg d X Y :=
  d.A.W.mop p

theorem pos_rev (p : d.A.W.Mat (d.emb Y.unop) (d.emb X.unop)) :
    pos d w (rev d (X := X) (Y := Y) p) = d.A.W.coeff p w := by
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem pos_congr {p q : Msg d X Y}
    (h : (d.armor.eye w).map p = (d.armor.eye w).map q) :
    pos d w p = pos d w q :=
  congrArg (fun f => (Aperture.incl.map f).unop) h

abbrev wind (r : (RX.shields d w).pred X) : Sb (d.A.W.eval w (d.emb X.unop)) :=
  RX.unwind d w r

theorem wind_le (p q : (RX.shields d w).pred X) :
    wind d w p ≤ wind d w q ↔ q ≤ p :=
  letI := d.minusQ
  Sb.unop_le_unop.trans ((d.A.op.armorCompare w).sb_le_sb (X := d.emb.op X))

private theorem wind_eq (p : (RX.shields d w).pred X) :
    wind d w p = (Aperture.incl.sub
      (p : Sb ((d.armor.eye w).eval (d.wire X)))).unop :=
  letI := d.minusQ
  congrArg Sb.unop (d.A.op.armorCompare_sb w (X := d.emb.op X) p)

theorem wind_inf (p q : (RX.shields d w).pred X) :
    wind d w (p ⊓ q) = wind d w p ⊔ wind d w q := by
  rw [wind_eq, wind_eq, wind_eq]
  erw [(Aperture.exact d.A.op.C w).sub_inf, Sb.unop_inf]
  rfl

theorem wind_range (p : Msg d X Y) :
    wind d w (X := Y) ((d.armor.eye w).map p).range = (pos d w p).ker := by
  rw [wind_eq]
  erw [(Aperture.exact d.A.op.C w).sub_range, Sb.unop_range]
  rfl

theorem wind_supports (p : (RX.shields d w).pred X)
    (h : (d.armor.ctrl w).Supports (X := d.wire X) d.seed p) :
    d.A.R.SupportsSb d.seed (wind d w p) := by
  let := d.minusQ
  have g : d.A.op.R.SupportsSb (X := d.emb.op X) d.seed (wind d w p).op := by
    erw [wind, RX.unwind, Sb.op_unop]
    exact (d.A.op.armorCompare_supports w (X := d.emb.op X) p d.seed).mpr h
  intro m n a
  apply Sb.op_inj.mp
  rw [← d.A.R.moveSb_op, ← d.A.R.moveSb_op]
  exact g a

theorem rev_bank (p : d.A.W.Mat (d.emb Y.unop) (d.emb X.unop))
    (h : d.A.R.stored.Supports d.seed p) :
    d.armor.B.s.Supports d.seed (rev d (X := X) (Y := Y) p) := by
  change d.A.op.R.stored.Supports d.seed (d.A.W.mop p)
  intro m n a
  apply d.A.op.W.coeff_ext
  intro t
  erw [d.A.op.R.coeff_move, d.A.op.R.coeff_move]
  exact congrArg Mor.op ((d.A.R.coeff_move m p t).symm.trans
    ((congrArg (d.A.W.coeff · t) (h a)).trans (d.A.R.coeff_move n p t)))

/-- Pair of identity and mail. -/
abbrev sign (p : Msg d X Y) : Msg d X (bip X Y) :=
  aid _ ≫ₐ d.armor.B.F.map (d.wire.map bip.inl) +
    p ≫ₐ d.armor.B.F.map (d.wire.map bip.inr)

/-- Graph cut of a mail. -/
abbrev flag (p : Msg d X Y) : (RX.shields d w).pred (bip X Y) :=
  ((d.armor.eye w).map (sign d p)).range

section

omit [Wires.ExtensionKit]

variable {K C : Ac} {X Y : K.op} (G : AF K C)

private abbrev wing (q : Mor (G Y.unop) (G X.unop)) :
    Mor (G (bip X Y).unop) (G X.unop) :=
  G.map bip.inl.unop + G.map bip.inr.unop ≫ₐ q

private theorem wing_snd (q : Mor (G Y.unop) (G X.unop)) :
    G.map bip.snd.unop ≫ₐ wing G q = q := by
  rw [wing, Mor.seq_add, ← Mor.seq_assoc, ← G.map_seq, ← G.map_seq,
    ← Mor.unop_seq, ← Mor.unop_seq, bip.inl_snd, bip.inr_snd,
    Mor.unop_zero, Mor.unop_aid, G.map_zero, G.map_aid, zero_add, Mor.aid_seq]

private theorem wing_fst (q : Mor (G Y.unop) (G X.unop)) :
    G.map bip.fst.unop ≫ₐ wing G q = aid _ := by
  rw [wing, Mor.seq_add, ← Mor.seq_assoc, ← G.map_seq, ← G.map_seq,
    ← Mor.unop_seq, ← Mor.unop_seq, bip.inl_fst, bip.inr_fst,
    Mor.unop_zero, Mor.unop_aid, G.map_zero, G.map_aid, Mor.zero_seq, add_zero]

end

private theorem pos_sign (p : Msg d X Y) :
    pos d w (sign d p) = wing (d.emb.toAF.seq (d.A.W.eval w)) (X := X) (Y := Y)
      (pos d w p) := by
  rw [sign, Mor.aid_seq]
  rfl

/-- Pulling the specialized sign-kernel back by the second injection
gives the kernel of the read arrow. -/
theorem wind_read {A : Cloud} {F} (s : d.A.Spree A F)
    (p : Msg d X Y) {q} (h : s.Rel w (pos d w p) q) :
    ((A.W.eval w).map (F.map (d.emb.map bip.snd.unop))).pull
      (s.sp (wind d w (flag d w p))) = q.ker := by
  let G := d.emb.toAF.seq (F.seq (A.W.eval w))
  have ht : s.Rel w (pos d w (sign d p)) (wing G (X := X) (Y := Y) q) := by
    rw [pos_sign]
    exact (s.rel_map w (d.emb.map bip.inl.unop)).add
      ((s.rel_map w (d.emb.map bip.inr.unop)).seq h)
  have hc : s.Covers w (pos d w (sign d p)) := by
    rw [ht.covers_iff_range]
    apply le_antisymm ht.range_le
    refine le_top.trans ?_
    erw [← Mor.range_aid, ← wing_fst G (X := X) (Y := Y) q]
    exact Mor.range_seq_le ..
  rw [flag, wind_range, ← ht.covers_iff_ker.mp hc, ← Mor.ker_seq]
  exact congrArg Mor.ker (wing_snd G q)

end Icarus.Peg

end OAI.NumberTheory.Langlands.ArithmeticShtukas
