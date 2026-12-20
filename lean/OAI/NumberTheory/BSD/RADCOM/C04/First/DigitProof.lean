module
import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Stages
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
import OAI.NumberTheory.BSD.RADCOM.C04.First.Charge
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Generation

/-!
# First digit flags

Digit flags versus period flags, equality on specialization.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR Filter OAI.NumberTheory.RankCircuits
open scoped Topology

variable [CutAPI.{1}]

section
variable {X : Type 1} [Flags X]

structure Uniform (x : X) (c : ℝ → Obj X) : Prop where
  cap : InCap 0 1 x
  cut_eq (t) : cut x t = if t ≤ 0 then ⊤ else if t ≤ 1 then c t else ⊥
  len_eq (t) : len (cut x t) = total (Obj X) * min 1 (max (1-t) 0)

omit [CutAPI.{1}] in
lemma Uniform.cut_at {x : X} {c} (h : Uniform x c) {t} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    cut x t = c t := by rw [h.cut_eq, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]

def make (c : ℝ → Obj X) : X :=
  assemble X fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then c t else ⊥

lemma uniform_make (c : ℝ → Obj X) (hc : AntitoneOn c (Set.Ioc 0 1))
    (hl : ∀ t ∈ Set.Ioc 0 1, len (c t) = total (Obj X) * (1-t)) :
    Uniform (make c) c := by
  let f (t : ℝ) := if t ≤ 0 then ⊤ else if t ≤ 1 then c t else ⊥
  have L (t) : len (f t) = total (Obj X) * min 1 (max (1-t) 0) := by
    unfold f
    split_ifs with h h'
    · rw [min_eq_left (le_max_of_le_left (by linarith)), len_top, mul_one]
    · rw [hl t ⟨not_le.mp h, h'⟩, max_eq_left (by linarith), min_eq_right (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right zero_le_one, mul_zero, len_bot]
  have top (t) (ht : t ≤ 0) : f t = ⊤ := by simp [f,ht]
  have bot (t) (ht : 1 < t) : f t = ⊥ := by
    simp [f,ht.not_ge,(zero_lt_one.trans ht).not_ge]
  have anti : Antitone f := by
    intro s t h
    rcases le_or_gt s 0 with hs | hs
    · rw [top s hs]; exact le_top
    rcases lt_or_ge 1 t with ht | ht
    · rw [bot t ht]; exact bot_le
    have ht' := hs.trans_le h
    have hs' := h.trans ht
    simpa [f,hs.not_ge,ht'.not_ge,ht,hs'] using hc (a := s) (b := t) ⟨hs, hs'⟩ ⟨ht', ht⟩ h
  have cont (t) : ContinuousWithinAt f (Set.Iic t) t := by
    have h : Tendsto (fun s => len (f s)) (𝓝[≤] t) (𝓝 (len (f t))) := by
      simp only [L]
      exact (show Continuous (fun s : ℝ => total (Obj X) * min 1 (max (1-s) 0)) by
        fun_prop).continuousWithinAt
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h' := h.sub_const (len (f t))
    rw [sub_self] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dist_eq_d1, d1, gap_of_ge (anti hs), gap_eq_zero.mpr (anti hs), add_zero]
  have hx (t) : cut (make c) t = f t :=
    congrFun (cut_assemble (isFil_bounded f anti cont 0 1 top bot)) t
  exact ⟨⟨anchor_le_iff.mpr ((hx _).trans (top _ le_rfl)),
    le_anchor_iff.mpr fun t ht => (hx t).trans (bot _ ht)⟩, hx, by simpa only [hx]⟩

end

omit [CutAPI.{1}] in
lemma Uniform.equal [AngleAPI.{1,0}] {ι : Type} {ν : ι → ℝ}
    (A : Arith.{1} ν) (v : ι) {x y : A.X} {c e}
    (hx : Uniform x c) (hy : Uniform y e)
    {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ b ∈ Set.Ioc (0 : ℝ) 1, a < b →
      A.red v ((b-a)*m) (c b) ≤ A.red v ((b-a)*m) (e a)) :
    A.R v (dil m x) = A.R v (dil m y) := by
  have hl : len x = len y := by
    rw [len_capped zero_le_one hx.cap, len_capped zero_le_one hy.cap]
    simp only [hx.len_eq, hy.len_eq]
  have l := (A.arith.solar v).len
  have cx : InCap 0 m (dil m x) := by simpa using hx.cap.dil hm
  have cy : InCap 0 m (dil m y) := by simpa using hy.cap.dil hm
  have sp := A.isSpec v
  have mono := A.arith.mono v
  refine (specialize_cap mono sp hm cx).capped.tight.eq_of_len
    (specialize_cap mono sp hm cy).capped.tight
    (Jet.specialize_le mono sp l hm cx cy ?_) (by rw [l,l,len_dil hm,len_dil hm,hl])
  intro a b ha hab hb
  have mp := (ha.trans hab).trans_le hb
  have ai : a/m ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos ha mp, (div_le_one mp).mpr (hab.le.trans hb)⟩
  have bi : b/m ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (ha.trans hab) mp, (div_le_one mp).mpr hb⟩
  rw [cut_dil mp, cut_dil mp, hx.cut_at bi, hy.cut_at ai,
    show b-a = (b/m - a/m)*m by rw [← sub_div, div_mul_cancel₀ _ mp.ne']]
  exact h _ ai _ bi ((div_lt_div_iff_of_pos_right mp).mpr hab)

section
variable (T : First) [T.Seed] [T.Drawing]

lemma uniform_digit (d : Dim T.M) (p : Nat.Primes) {w} (hw : 0 ≤ w) :
    Uniform (T.digit d p w) (fun t => T.pcut d p ((1-t)*w) w) := by
  refine uniform_make _ ?_ ?_
  · intro s _ t ht h
    exact T.pcut_mono d p w (mul_nonneg (by linarith [ht.2]) hw)
      (mul_le_mul_of_nonneg_right (by linarith) hw)
  · intro t ht
    rw [T.len_pcut d p (mul_nonneg (sub_nonneg.mpr ht.2) hw) hw, T.total_L_of_nonneg d hw,
      min_eq_left (mul_le_of_le_one_left hw (by linarith [ht.1]))]
    ring

variable [T.Slots]

omit [CutAPI.{1}] [T.Drawing] [T.Seed] in
lemma len_period (d : Dim T.M) {p : Nat.Primes} {h w : ℝ}
    {ι : Type} [Finite ι] {X : ι → Box}
    (hX : Box.Period p h X) (hw : h * logPrime p ≤ w) :
    len (⨆ i, ⨆ g, T.slot d w (X i) g) = T.factor d * (h * logPrime p) := by
  cases nonempty_fintype ι
  rw [(T.indep_slot_period d hX hw).prod_left.len_iSup, ← hX.sum_mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => T.len_iSup_slot d
    (((X i).mass_le_period p).trans (by rw [hX.thick]; exact hw))

variable [AngleAPI.{1,0}]

lemma witness (d : Dim T.M) (p : Nat.Primes) (hp : Unram T.K p)
    {w} (hw : 0 ≤ w) (I : Band) :
    ∃ f : (T.arith d w).X, InCap 0 1 f ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ g, T.slot d w (I.box ((1-t)*(w/lg p))) g ≤ cut f t) ∧
      ∀ v : FinEmb T.big p,
        (T.arith d w).R ⟨p,v⟩ (dil (w * I.nuLo) (T.digit d p w)) =
        (T.arith d w).R ⟨p,v⟩ (dil (w * I.nuLo) f) := by
  obtain ⟨ι,_,X,hX,⟨i₀,hi₀⟩,hx⟩ := (I.box 0).exists_period_start p
  have hP := logPrime_pos p
  have h0 := div_nonneg hw hP.le
  let h (t : ℝ) := (1-t) * (w/logPrime p)
  let Y (t) (i : ι) := (X i).band.box (h t)
  have per (t) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : Box.Period p (h t) (Y t) :=
    hX.resize (mul_nonneg (sub_nonneg.mpr ht.2) h0)
  have height (t) : h t * logPrime p = (1-t) * w := by
    unfold h; rw [mul_assoc, div_mul_cancel₀ _ hP.ne']
  have height_le (t) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : h t * logPrime p ≤ w := by
    rw [height]; exact mul_le_of_le_one_left hw (by linarith [ht.1])
  let c (t) := ⨆ i, ⨆ g, T.slot d w (Y t i) g
  have hf : Uniform (make c) c := by
    apply uniform_make
    · intro s _ t _ h
      refine iSup₂_mono fun i g => T.slot_mono d hw (Box.box_le_box le_rfl ?_) g
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    · intro t ht
      rw [T.total_L_of_nonneg d hw]
      exact (T.len_period d (per t ht) (height_le t ht)).trans (by rw [height]; ring)
  refine ⟨_, hf.cap, ?_, fun v => ?_⟩
  · intro t ht g
    rw [hf.cut_at ht]
    exact le_iSup₂_of_le i₀ g (by unfold Y; rw [hi₀]; exact le_rfl)
  · symm
    let place : T.Place := ⟨p,v⟩
    refine Uniform.equal (T.arith d w) place hf (T.uniform_digit d p hw)
      (mul_nonneg hw I.nuLo_pos.le) ?_
    intro a ha b hb hab
    unfold c
    rw [Arith.red_iSup _ _
      (T.indep_red_slot_bare d place hp (per b hb) (height_le b hb) _)]
    refine iSup_le fun i => T.red_slot_bare_le_pcut d place hp ?_
      (mul_nonneg (sub_nonneg.mpr ha.2) hw) ?_
    · rw [(per b hb).thick]
      exact height_le b hb
    · change _ ≤ (_ - (Y b i).h * logPrime p) * _
      rw [(per b hb).thick, height,
        show (1-a) * w - (1-b) * w = (b-a) * w by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hx i))
        (mul_nonneg (sub_nonneg.mpr hab.le) hw)

lemma all_radices : T.Radices := by
  have := T.pcIndependent_of_fill Seed.pcut_fill
  have := T.radixLaws
  refine ⟨?_, ?_, ?_, ?_, T.witness⟩
  · exact fun d p _ hw => (T.uniform_digit d p hw).cut_eq
  · intro d p w hw t
    rw [(T.uniform_digit d p hw).len_eq, T.total_L_of_nonneg d hw]
  · intro d p w hw t
    rw [(T.uniform_digit d p hw).cut_eq]
    split_ifs with ht ht'
    · exact isComplemented_top
    · exact T.complemented_pcut d p (mul_nonneg (sub_nonneg.mpr ht') hw) hw
    · exact isComplemented_bot
  · intro d p w hw
    have hu := T.uniform_digit d p hw
    refine le_antisymm ?_ ((T.arith d w).arith.nonneg _)
    simpa using Jet.height_le (T.arith d w) zero_le_one hu.cap 0 fun t ht ht' =>
      (by rw [hu.cut_at ⟨ht,ht'⟩, T.ht_pcut, mul_zero, WithTop.coe_zero])
end

public theorem digitStage [AngleAPI.{1,0}] : DigitStage where
  digit T _ _ _ := T.all_radices

end OAI.NumberTheory.BSD.RADCOM.First
