module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Crossing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Clear
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Unpack the hamper

Assembly of the qualitative packet system axioms. The construction of
packet cuts does not depend on the axes: this ensures identity padding
is respected.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper
open Sheet FA

variable {W : Coh} [W.Zonal] {Ps : GoodSet} [W.RRegular Ps] {E : Curve}
    {s : Finset ℕ} {C : ℝ} {A : HMat ℕ} {v : QRow ℕ}

lemma probe : PacketRow s v → Probe s v
  | .axis hi => probe_unitRow hi
  | .pair hi hj ne hn => probe_pair hi hj ne hn

/-- Packet restriction system. -/
def recover (H : Hamper W Ps E) : PacketRF W Ps E where
  toWallRep := H.toWallRep
  cut A B w v := (H.deck A).bloom Ps v B w

lemma cut_le (H : Hamper W Ps E) (A B w v g d) :
    H.recover.cut A B w v g d ≤ (H.recover.gS A B w).full :=
  Deck.petal_le

lemma recover_shift (H : Hamper W Ps E) (A : HMat ℕ) :
    (H.shift A).recover = H.recover.shift A := rfl

namespace Valid
variable {H : Hamper W Ps E} (h : H.Valid s C)
include h

lemma rho (valid : (WallDom.rat s).Valid A) :
    (H.deck A).fam.ρ = (A.restr s).detP :=
  (W.rho_rf _).trans ((h.wall.rk valid).trans (one_mul _))

lemma ordinary (valid : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (row : PacketRow s v) :
    (H.deck A).Ordinary Ps C v (A.span s v) :=
  (h.basis valid pd).ordinary (probe row)

private lemma cut_zero (valid : (WallDom.rat s).Valid A) (npd : ¬ A.PosDefOn s)
    (B w v g d) : H.recover.cut A B w v g d = ⊥ := by
  apply le_bot_iff.mp
  apply (H.cut_le ..).trans
  apply le_of_eq
  symm
  apply OAI.NumberTheory.HeckeWeil.AR.eq_of_len bot_le
  rw [Cut.len_bot]
  apply le_of_eq
  calc
    _ = (H.deck A).fam.ρ * B.mass := (W.isRF _).rank_S ..
    _ = 0 := by
      rw [h.rho valid, HMat.detP_of_not_posDef (npd ∘ HMat.posDef_restr_iff.mp), zero_mul]

private lemma rho_wall (valid : (WallDom.rat s).Valid A) (pd : A.PosDefOn s)
    (row : PacketRow s v) {t} (r : RatReal t) (n : 0 ≤ t) (le : t ≤ A.span s v) :
    (H.deck (A - (⟨v, 0, t⟩ : Wall ℤ).wt)).fam.ρ =
      (H.deck A).fam.ρ * ((A.span s v - t) / A.span s v) := by
  rw [h.rho (valid.back (row.step 0 r n)), h.rho valid, Wall.wt_mk, pd.detP_restr_sub]
  have pos := row.span_pos pd
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one pos).mpr le)), sub_div, div_self pos.ne']

lemma core : H.recover.Core s 1 where
  wall := h.wall
  le _ _ _ _ _ _ := H.cut_le ..
  packet ok pd row := (h.ordinary ok pd row).bloom_packet (fun _ => h.good)
  map_wall {A v p} ok step row B w g d := by
    by_cases pd : A.PosDefOn s
    · have pd' : (A + p.wt).PosDefOn s := pd.of_le
        (le_add_of_nonneg_right (smul_nonneg step.nonneg p.v.sq_nonneg))
      have hom := (W.rack Ps).isHom_raw_of_on (h.wall.laws.on ok step)
      exact (h.ordinary ok pd row).petal_along
        (h.ordinary (ok.step step) pd' row) hom (h.along ok pd (probe row) step)
        (E.dyadic_labels g.property) d B w
    · rw [h.cut_zero ok pd, Arr.map_bot]
      exact bot_le
  inf ok pd row r n le B w g := by
    have hom := (W.rack Ps).isHom_raw_of_on
      (h.wall.laws.into (WallDom.rat_closed s) ok (row.step 0 r n))
    exact (h.ordinary ok pd row).petal_clear (W.isRF _) hom n le
      (h.clear ok pd (probe row) r) (h.rho_wall ok pd row r n le)
      (E.dyadic_labels g.property) B w
  inf_spec ok pd row r n le _ _ hp hz B w g := by
    have hom := (W.rack Ps).isHom_raw_of_on
      (h.wall.laws.into (WallDom.rat_closed s) ok (row.step 0 r n))
    exact (h.ordinary ok pd row).tint_clear hp hz (W.isRF _) hom n le
      (h.clear ok pd (probe row) r) (h.rho_wall ok pd row r n le)
      (E.dyadic_labels g.property) B w

lemma basic : H.recover.Basic s 1 where
  toCore := h.core
  fam {A} ok pd diag B w := by
    have eq {i} (hi : i ∈ s) : A.span s (QMat.unitRow i) = A.diagonal i :=
      pd.span_unitRow (fun _ ne => diag ne) hi
    refine ⟨bot_le, ?_, ?_⟩
    · intro i hi
      rw [← eq hi]
      exact (h.core.packet ok pd (.axis hi)).fan B w
    · intro i j hi hj ne g d
      rw [← eq hi]
      exact (h.ordinary ok pd (.axis hi)).petal_stable_other
        (h.ordinary ok pd (.axis hj)) ((h.basis ok pd).pair diag hi hj ne)
        (fun g => E.dyadic_labels g.property) Subtype.val_injective
        (E.dyadic_labels g.property) d B w
  pair ok pd diag hi hj ne hn B w g g' _ _ hd hd' :=
    ((h.basis ok pd).pair diag hi hj ne).petal_add
      (h.ordinary ok pd (.axis hi)) (h.ordinary ok pd (.axis hj))
      (E.dyadic_labels g.property) (E.dyadic_labels g'.property) hd hd' hn
      (h.ordinary ok pd (.pair hi hj ne hn)) B w
  reg {A} _ ok row B w g d _ := by
    by_cases pd : A.PosDefOn s
    · exact (h.ordinary ok pd row).petal_reg (E.dyadic_labels g.property) d B w
    · rw [PacketRF.packet, h.cut_zero ok pd]
      exact (H.recover.bundle_S ..).reg_bot

end Valid
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper
