module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Reduction
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Cut
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Active periods on first tapes
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR

lemma tapeWeight_pos {K : NF} (v : FinPlace K) : 0 < tapeWeight K v :=
  inv_pos.mpr (OAI.NumberTheory.HeckeWeil.absDeg_pos _)

variable (T : First) [AngleAPI.{1,0}] [BetaData T]
variable (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
variable {w h s t : ℝ} {A B : Box}
include hp

lemma red_slot_period_top {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period v.1 h X) (hw : h * logPrime v.1 = w) (t) :
    (⨆ j : ι × T.Color,
      (T.arith d w).red v t (T.slot d w (X j.1) j.2)) = ⊤ := by
  obtain ⟨x,hx⟩ := hX.exists_part
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hX.nonneg (logPrime_pos _).le
  rw [iSup_prod, ← T.beta_period d v hp hw0 hx]
  refine iSup_congr fun i => iSup_congr fun g => ?_
  have he : w / lg v.1 = (X i).h :=
    (div_eq_iff (lg_pos _).ne').mpr (by rw [hX.thick]; exact hw.symm)
  rw [he, Box.box_h]
  exact T.red_slot d v hp (by rw [hX.thick]; exact hw.le) g t

lemma slot_period_top {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period v.1 h X) (hw : h * logPrime v.1 = w) :
    (⨆ i, ⨆ g, T.slot d w (X i) g) = ⊤ := by
  apply eq_of_len le_top
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 1 from zero_lt_one)
  rw [← Arith.len_red _ v ⊤ zero_le_one, ← Arith.len_red _ v _ zero_le_one,
    Arith.red_top, ← T.red_slot_period_top d v hp hX hw 1]
  exact len_mono (iSup_le fun j =>
    (T.arith d w).red_mono v 1 (le_iSup₂_of_le j.1 j.2 le_rfl))

lemma red_slot_cross
    (hw : B.h * logPrime v.1 ≤ w) {k : ℤ}
    (hb : A.band.translate (k * logPrime v.1) = B.band)
    (hh : A.h ≤ B.h)
    (ht : t ≤ logPrime v.1 * min A.nuLo B.nuLo * (B.h - A.h)) (g) :
    (T.arith d w).red v t (T.slot d w A g) ≤
      (T.arith d w).red v t (T.slot d w B (T.frob v ^ (-k) * g)) := by
  apply Arith.red_le_endpoint
  intro s hs hst
  have hs' := hst.trans_le ht
  have hh' : A.h < B.h := by
    apply hh.lt_of_ne
    intro he
    rw [he, sub_self, mul_zero] at hs'
    exact hs'.not_gt hs
  have hp0 := (logPrime_pos v.1).le
  have hwa : A.h * logPrime v.1 ≤ w := (mul_le_mul_of_nonneg_right hh hp0).trans hw
  have hw0 := (mul_nonneg B.h_nonneg hp0).trans hw
  rw [T.red_slot d v hp hwa, T.red_slot d v hp hw]
  apply T.beta_cross d v hp hw0 (-k) _ hh'
  · have hn : B.nuLo = A.nuLo / (v.1.val : ℝ) ^ (-k) := by
      have hv : 0 < (v.1.val : ℝ) := by exact_mod_cast v.1.prop.pos
      rw [← hb, Band.nuLo_translate, logPrime, ← Real.log_zpow, Real.exp_log (by positivity),
        zpow_neg, div_inv_eq_mul]
    rw [← hn, mul_assoc, mul_comm (B.h - A.h)]
    exact hs'
  · rw [Int.cast_neg, neg_neg]
    exact hb.le

lemma red_slot_le_pcut [Act T]
    (hw : B.h * logPrime v.1 ≤ w) (hs : 0 ≤ s)
    (ht : t ≤ (s - B.h * logPrime v.1) * B.nuLo) (g) :
    (T.arith d w).red v t (T.slot d w B g) ≤
      (T.arith d w).red v t (T.pcut d v.1 s w) := by
  rcases le_total w s with h|h
  · rw [T.pcut_top d v.1 h, Arith.red_top]; exact le_top
  rw [T.pcut_kernel d v.1 (sub_nonneg.mpr h) (sub_add_cancel ..),
    Arrow.red_ker _ _ (tapeWeight_pos _), ← Pull.map_eq_bot_iff]
  exact T.red_slot_kill d v hp hw (sub_nonneg.mpr h) hs (sub_add_cancel w s).le g ht

variable [Slots T]

omit [AngleAPI.{1,0}] [BetaData T] hp in
lemma indep_slot_period {ι : Type} [Finite ι] {p : Nat.Primes} {X : ι → Box}
    (hX : Box.Period p h X) (hw : h * logPrime p ≤ w) :
    iSupIndep (fun j : ι × T.Color => T.slot d w (X j.1) j.2) := by
  cases nonempty_fintype ι
  exact T.indep_slot_prod d X hX.disj (hX.sum_mass.le.trans hw)

private lemma red_exact {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period v.1 h X) (hw : h * logPrime v.1 = w) (t) :
    iSupIndep (fun j : ι × T.Color =>
      (T.arith d w).red v t (T.slot d w (X j.1) j.2)) := by
  cases nonempty_fintype ι
  rw [iSupIndep_iff_len, T.red_slot_period_top d v hp hX hw, ← Arith.red_top]
  simp only [Arith.len_red', ← Finset.mul_sum]
  rw [← (T.indep_slot_period d hX hw.le).len_iSup, iSup_prod,
    T.slot_period_top d v hp hX hw]

lemma indep_red_slot_period {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period v.1 h X) (hw : h * logPrime v.1 ≤ w) (t) :
    iSupIndep (fun j : ι × T.Color =>
      (T.arith d w).red v t (T.slot d w (X j.1) j.2)) := by
  have hw0 := (mul_nonneg hX.nonneg (logPrime_pos _).le).trans hw
  have h' : h ≤ w / logPrime v.1 := (le_div_iff₀ (logPrime_pos _)).mpr hw
  have hX' := hX.resize (hX.nonneg.trans h')
  refine (red_exact T d v hp hX' (div_mul_cancel₀ _ (logPrime_pos _).ne') t).mono fun j => ?_
  have hb : X j.1 ≤ (X j.1).band.box (w / logPrime v.1) :=
    ⟨le_rfl, (hX.thick j.1).le.trans (h'.trans (hX'.thick j.1).ge)⟩
  exact (T.arith d w).red_mono v t (T.slot_mono d hw0 hb j.2)

lemma indep_red_slot (hw : B.h * logPrime v.1 ≤ w) (t) :
    iSupIndep (fun g => (T.arith d w).red v t (T.slot d w B g)) := by
  obtain ⟨ι,_,X,hX,i,hi⟩ := B.exists_period_mem v.1
  simpa only [hi] using (T.indep_red_slot_period d v hp hX hw t).prod_right i

lemma red_iSup_slot (hw : B.h * logPrime v.1 ≤ w) (t) :
    (T.arith d w).red v t (⨆ g, T.slot d w B g) =
      ⨆ g, (T.arith d w).red v t (T.slot d w B g) :=
  (T.arith d w).red_iSup v (T.indep_red_slot d v hp hw t)

lemma indep_beta (hw : B.h * logPrime v.1 ≤ w) (t) :
    iSupIndep (fun g => T.beta d w B g v t) := by
  simp_rw [← T.red_slot d v hp hw]
  exact T.indep_red_slot d v hp hw t

lemma indep_red_slot_bare {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period v.1 h X) (hw : h * logPrime v.1 ≤ w) (t) :
    iSupIndep (fun i => (T.arith d w).red v t (⨆ g, T.slot d w (X i) g)) := by
  refine (T.indep_red_slot_period d v hp hX hw t).prod_left.mono fun i => ?_
  exact (T.red_iSup_slot d v hp (by rw [hX.thick]; exact hw) t).le

lemma red_slot_bare_le_pcut [Act T]
    (hw : B.h * logPrime v.1 ≤ w) (hs : 0 ≤ s)
    (ht : t ≤ (s - B.h * logPrime v.1) * B.nuLo) :
    (T.arith d w).red v t (⨆ g, T.slot d w B g) ≤
      (T.arith d w).red v t (T.pcut d v.1 s w) := by
  rw [T.red_iSup_slot d v hp hw]
  exact iSup_le (T.red_slot_le_pcut d v hp hw hs ht)

lemma red_slot_bare_cross
    (hw : B.h * logPrime v.1 ≤ w) {k : ℤ}
    (hb : A.band.translate (k * logPrime v.1) = B.band)
    (hh : A.h ≤ B.h)
    (ht : t ≤ logPrime v.1 * min A.nuLo B.nuLo * (B.h - A.h)) :
    (T.arith d w).red v t (⨆ g, T.slot d w A g) ≤
      (T.arith d w).red v t (⨆ g, T.slot d w B g) := by
  rw [T.red_iSup_slot d v hp
    ((mul_le_mul_of_nonneg_right hh (logPrime_pos _).le).trans hw)]
  exact iSup_le fun g => (T.red_slot_cross d v hp hw hb hh ht g).trans
    ((T.arith d w).red_mono v t (le_iSup _ _))

end OAI.NumberTheory.BSD.RADCOM.First
