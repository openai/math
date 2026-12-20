module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Crossing
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Joint
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

/-!
# Recover the diagonal bound

Bridge from Deck API to diagonal criterion.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Diagonal FA Sheet

variable {W : Coh} [W.Coords] {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {C a : ℝ}

private abbrev broad (D : Deck W E) (Ps : GoodSet) (v : QRow ℕ) : ExtendedPacket W E :=
  fun B w P d => D.petal Ps v P d B w

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (good : ∀ p ∈ Ps, E.Good p)
include h

include good in
private lemma laws (B : Box) (w : ℝ) :
    (kites D.fam (D.broad Ps v) w B).Laws Ps B a where
  apos := h.pos
  good := good _
  bundle := h.rf.bundle_S ..
  reg_age _ := h.pref_reg ..
  anti_age _ _ _ ht hs := h.pref_anti hs ht.2 w
  age_zero := h.pref_zero ..
  age_end := h.pref_end ..
  reg hP d := h.petal_reg hP d B w
  anti hP _ _ le := h.petal_anti hP le B w
  size hP d u hu := by
    rw [unitCut, min_comm]
    exact h.pref_pair_codim hu.2 hP d w
  triple hP hQ hR pq pr qr _ _ _ hx hy hz total :=
    h.triple hP hQ hR pq pr qr hx hy hz total B w
  exact_age hp hu hP hz d := h.exact_pref hp hz.le (good _ hp) hu.2 hP d w
  contact hp _ σ _ _ _ _ _ _ _ _ _ hP hQ rP rQ cl hl hδ ze hs su ub hd cmp :=
    h.contact hp (good _ hp) σ hP hQ rP rQ cl hl hδ ze hs su ub hd cmp w
  price k d hd hd' := by
    refine ⟨D.rank B * clip01 (d/a) * (boxRate C k B w + B.avgNu * (C*a)), ?_⟩
    intro P hP
    apply (h.petal_price k hP hd hd' B w).2.trans
    change _ ≤ (D.slot B w).codim (D.petal Ps v P d B w) * _ + _
    rw [h.petal_codim ⟨k,hP⟩, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.rank_nonneg B) (clip01_nonneg _))
    unfold unaryRate
    linear_combination mul_le_mul_of_nonneg_right B.avgNu_lt_nuHi.le
      (mul_nonneg h.pos.le (E.height_nonneg P))

private lemma kite_rank (B : Box) (w : ℝ) :
    (kites D.fam (D.broad Ps v) w B).rank = D.rank B := h.len_slot ..

private lemma uniform (B : Box) (w : ℝ) :
    (kites D.fam (D.broad Ps v) w B).Uniform B := by
  intro u hu
  rw [h.kite_rank]
  change (D.slot B w).codim (D.pref B u w) * _ = _
  rw [h.pref_codim hu.2, rank, rank, Box.mass, Box.mass, Band.h_box_of_nonneg _ hu.1,
    Band.band_box]
  ring

include good

private lemma series (w : ℝ) :
    Series (kites D.fam (D.broad Ps v) w) Ps a where
  laws B := h.laws good B w
  resize B u hu := ⟨D.fam.res B _ w, h.rf.valid.res ..,
    fun _ hP d => h.pref_retract hu.2 hP d w⟩
  split B _ _ A part := by
    refine ⟨?_, fun i => D.fam.res B (A i) w, fun i => h.rf.valid.res .., ?_,
      fun i _ hP d => h.petal_res hP d B (A i) w⟩
    · simp only [h.kite_rank, rank, ← Finset.mul_sum, part.sum_mass]
    · intro X hi le
      exact le_bot_iff.mp (((h.rf.valid.ker_arr_jointRes_iff W.η B A w X).mpr ⟨hi,le⟩).trans_eq
        (h.rf.iso_jointRes part w).mono.ker)

lemma db [Criterion] (B : Box) (w : ℝ) {c} (hc : 0 < c) :
    D.fam.PacketDB a (D.bloom Ps v) B w c :=
  Criterion.diagonal (h.series good w) (h.uniform B w) hc

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
