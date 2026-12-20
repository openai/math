module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Paired
import OAI.NumberTheory.BSD.RADCOM.C04.First.FeeBasic

/-!
# Eliminating a boundary sliver
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

def Rig.flake (R : Rig a) (P : Label E k) (e : ℝ) : Motif E k :=
  { R.piece P with
    test := fun u y => R.hit u y ∧ ¬ y ≤ e
    down := fun le => And.imp ((R.piece P).down le) id }

namespace Stage

variable [JetRowThm] (G : Stage C D a c w) (R : Rig a) (hw : R.B.mass ≤ w) (P : Label E k)
include hw

private lemma flake_sup {e} (hed : e ≤ R.d) :
    ∀ᶠ n in G.U, G.cut w (R.piece P) n = G.cut w (brim R.B P e) n ⊔ G.cut w (R.flake P e) n := by
  filter_upwards [G.base] with n ⟨_,h⟩
  refine Eq.trans ?_ (h.page.event_union hw _ (named h.sub P)
    ((brim R.B P e).desc _) ((R.flake P e).desc _))
  apply h.page.event_eq
  intro u hu y _
  change R.hit u (y G.i) ↔ y G.i ≤ e ∨ R.hit u (y G.i) ∧ ¬ y G.i ≤ e
  have : y G.i ≤ e → R.hit u (y G.i) := fun he => R.hit_inside hu.2 (he.trans hed)
  tauto


private lemma flake_len {e} (hed : e ≤ R.d) :
    len (G.run (R.piece P)) =
      len (G.run (brim R.B P e)) + len (G.run (R.flake P e)) := by
  have he : G.run (brim R.B P e) ⊓ G.run (R.flake P e) = ⊥ := by
    rw [run, run, ← G.X.cone.lim_inf, ← G.X.cone.lim_bot]
    apply G.X.cone.congr
    filter_upwards [G.base] with n ⟨_,h⟩
    refine Eq.trans (h.page.event_inter hw _ (named h.sub P)
      ((brim R.B P e).desc _) ((R.flake P e).desc _)).symm ?_
    convert (G.p n).event_empty' hw _ _ using 2
    exact eq_empty_iff_forall_notMem.mpr fun _ h => h.2.2 h.1
  have he' : G.run (R.piece P) = G.run (brim R.B P e) ⊔ G.run (R.flake P e) :=
    (G.X.cone.congr (G.flake_sup R hw P hed)).trans (G.X.cone.lim_sup ..)
  rw [he', ← sub_eq_iff_eq_add, ← gap_eq_sup, gap_eq, he, len_bot, sub_zero]

variable [GeometryAPI]

lemma piece_len_upper (hf : R.d + R.B.h / R.β ≤ a) :
    len (G.run (R.piece P)) ≤ G.scale * R.B.mass * ((R.d + R.B.h / R.β)/a) := by
  have hf0 : 0 ≤ R.d + R.B.h / R.β :=
    add_nonneg R.pos.le (div_nonneg R.B.h_nonneg R.slope.le)
  rw [← G.len_brim P hw ⟨hf0,hf⟩]
  exact len_mono (G.run_le _ _ rfl le_rfl hw fun _ hu _ => R.hit_limit hu.1)


variable [AngleAPI.{1,0}]

lemma flake (hf : R.d + R.B.h / R.β ≤ a) {e} (he : 0 ≤ e) (hed : e ≤ R.d) :
    G.amt w (R.piece P) - len (G.run (R.piece P)) * deal R.B w ≤
      G.amt w (brim R.B P e) +
      G.scale * R.B.mass *
        (((R.d + R.B.h / R.β - e) / a) * std D a R.B P R.B.mass - e / a * deal R.B w) := by
  have hsub : G.amt w (R.piece P) ≤ G.amt w (brim R.B P e) + G.amt w (R.flake P e) := by
    unfold amt
    have h1 := G.bill_finite (brim R.B P e) hw hw
    have h2 := G.bill_finite (R.flake P e) hw hw
    rw [← ENNReal.toReal_add h1 h2]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1,h2⟩)
    exact (fee_congr (G.flake_sup R hw P hed)).le.trans (fee_sup_le ..)
  have heq := G.flake_len R hw P hed
  rw [G.len_brim P hw ⟨he,hed.trans R.lt.le⟩] at heq
  have hle : len (G.run (R.flake P e)) ≤ G.scale * R.B.mass * ((R.d + R.B.h / R.β - e) / a) := by
    rw [sub_div, mul_sub, le_sub_iff_add_le', ← heq]
    exact G.piece_len_upper R hw P hf

  have hstd : G.amt w (R.flake P e) ≤ len (G.run (R.flake P e)) * std D a R.B P w :=
    G.std_bound _ hw hw
  rw [show std D a R.B P w = deal R.B w + std D a R.B P R.B.mass by
    unfold std deal boxRate; ring] at hstd
  rw [heq]
  linarith only [hsub, hstd, mul_le_mul_of_nonneg_right hle
    (std_nonneg G.ceil G.pos.le R.B P R.B.mass_nonneg)]

variable {κ : Type} [Fintype κ]

lemma allocate (f : κ → Label E k) (card : Fintype.card κ * R.d = a)
    (hf : R.d + R.B.h / R.β ≤ a)
    {s} (hs : 0 ≤ s) (hs' : ∀ j, Jet.rate E a (f j) R.d ≤ s) :
    (∑ j, (G.amt w (R.piece (f j)) - len (G.run (R.piece (f j))) * deal R.B w)) ≤
    G.amt (w+s) (bare R.B) +
      G.scale * R.B.mass *
        ((R.B.h / R.β / a) * ∑ j, std D a R.B (f j) R.B.mass - deal R.B w) := by

  have hcard : 0 < (Fintype.card κ : ℝ) := pos_of_mul_pos_left (card.symm ▸ G.pos) R.pos.le
  let u e := G.amt (w+s) (bare R.B) +
    G.scale * R.B.mass *
      (((R.d + R.B.h / R.β - e) / a) * ∑ j, std D a R.B (f j) R.B.mass -
        Fintype.card κ * (e / a * deal R.B w))
  have hu : Continuous u := by unfold u; fun_prop
  refine le_trans (ge_of_tendsto (hu.continuousWithinAt (s := Iio R.d) (x := R.d)) ?_) ?_
  · filter_upwards [Ioo_mem_nhdsLT R.pos] with e he
    have ht := (mul_lt_mul_of_pos_left he.2 hcard).trans_eq card
    have hpay := G.harvest R.B hw f hs hs' he.1.le he.2.le R.lt.le ht
    refine (Finset.sum_le_sum (fun j _ => G.flake R hw (f j) hf he.1.le he.2.le)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add hpay le_rfl
  · unfold u
    rw [add_sub_cancel_left, ← mul_assoc _ _ (deal R.B w), ← mul_div_assoc _ R.d,
      card, div_self G.pos.ne', one_mul]


variable [Koszul] [RowSplitThm] [Curve.PacketFields]

omit hw in
lemma invoice (f : κ → Label E k) (card : Fintype.card κ * R.d = a)
    (hf : R.d + R.B.h / R.β ≤ a)
    {s} (hs : 0 ≤ s) (hs' : ∀ j, Jet.rate E a (f j) R.d ≤ s)
    {m} (hm : R.B.avgNu * s +
      (R.B.h / R.β / a) * ∑ j, std D a R.B (f j) R.B.mass < m) :
    ∀ᶠ w in atTop, ∀ (G : Stage C D a c w),
    (∑ j, (G.flaw R (f j) - len (G.run (R.piece (f j))) * deal R.B w)) ≤
      G.amt w (bare R.B) - len (G.run (bare R.B)) * deal R.B w +
        len (G.run (bare R.B)) * m := by
  let slack := m - (R.B.avgNu * s +
    (R.B.h / R.β / a) * ∑ j, std D a R.B (f j) R.B.mass)
  let ε := R.B.mass * slack / (Fintype.card κ + 1)
  have hb : 0 < R.B.mass := mul_pos R.thick R.B.ell_pos
  have hsla : 0 < slack := sub_pos.mpr hm
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_ge_atTop R.B.mass,
    increment (C := C) (D := D) (c := c) (a := a) (bare R.B) hs hε,
    eventually_all.mpr (fun j => paired (C := C) (D := D) (c := c) R (f j) hε)]
      with w hw hi hp G

  have ecost : (ε * (Fintype.card κ + 1)) * G.scale = R.B.mass * slack * G.scale := by
    unfold ε; rw [div_mul_cancel₀ _ (by positivity)]
  unfold slack at ecost
  have pay := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j G)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at pay
  have alloc := G.allocate R hw f card hf hs hs'
  have inc : G.amt (w+s) (bare R.B) - G.amt w (bare R.B) ≤
      len (G.run (bare R.B)) * (R.B.avgNu * s) + ε * G.scale := (hi G w le_rfl).2
  rw [G.len_bare hw] at inc ⊢
  rw [Finset.sum_sub_distrib] at alloc ⊢
  linarith only [alloc, inc, ecost, pay]

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
