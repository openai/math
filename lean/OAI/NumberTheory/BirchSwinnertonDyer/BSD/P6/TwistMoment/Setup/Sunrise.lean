module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Horizon
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Exact first moment: assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

namespace Setup

open scoped Classical ComplexOrder

variable (s : Setup) (Φ : Weight)

def tray (H : ℝ) : Finset ℕ+ :=
  (Finset.Iic ⟨⌈rexp H⌉₊, by positivity⟩).filter fun a => a.Coprime s.M0 ∧ ht a ≤ H

lemma mem_tray (H : ℝ) (a : ℕ+) :
    a ∈ s.tray H ↔ a.Coprime s.M0 ∧ ht a ≤ H := by
  rw [tray,Finset.mem_filter,Finset.mem_Iic,and_iff_right_iff_imp]
  intro h
  have b := Real.exp_le_exp.mpr h.2
  rw [exp_ht] at b
  exact Nat.cast_le.mp (b.trans (Nat.le_ceil _))

private lemma square_sieve (d : ℕ+) (I : Finset ℕ+) (hI : ∀ a, a^2 ∣ d → a ∈ I) :
    ∑ a ∈ I with a^2 ∣ d, mob a = if Squarefree d.val then 1 else 0 := by
  obtain ⟨b,f,rfl⟩ := core_exists d
  have e : Squarefree (b^2*f.1).val ↔ b = 1 :=
    ⟨fun h => (core_unique (x := b) (y := 1) (D := f) (E := ⟨_,h⟩)
      (by rw [one_pow,one_mul])).1, fun h => by simpa [h] using f.2⟩
  let : Fintype (Factor b) := Fintype.ofFinite _
  rw [if_congr e rfl rfl, ← (mob_factor b).tsum_eq, tsum_fintype]
  symm
  refine Finset.sum_bij (fun i _ => i.d) ?_ (fun _ _ _ _ => Factor.ext) ?_ (fun _ _ => rfl)
  · intro i _
    have hd := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dv i.eq) 2) f.val
    exact Finset.mem_filter.mpr ⟨hI _ hd,hd⟩
  · intro a ha
    obtain ⟨x,hx⟩ := drop_sq (Finset.mem_filter.mp ha).2
    exact ⟨⟨a,x,hx.symm⟩,Finset.mem_univ _,rfl⟩


lemma sieve (X : ℝ) :
    s.dawnMoment Φ X = ∑ a ∈ s.tray (X+1), mob a * s.dawnSlice Φ X a := by
  have q (a : ℕ+) : s.mass X a = (s.mass X 1).filter (fun d => a^2 ∣ d) := by
    ext; simp [s.mem_mass]; tauto
  symm
  simp only [dawnSlice, dawnMoment,← mul_assoc, ← Finset.sum_mul]
  congr 1
  have form (a : ℕ+) :
      mob a * (∑ d ∈ s.mass X a, s.first d * Φ.f (rexp (ht d-X))) = ∑ d ∈ s.mass X 1,
        if a^2 ∣ d then mob a * (s.first d * Φ.f (rexp (ht d-X))) else 0 := by
    rw [q a,Finset.mul_sum, Finset.sum_filter]
  simp_rw [form]
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨-,split,-,high⟩ := (s.mem_mass ..).mp hd
  rw [← Finset.sum_filter, ← Finset.sum_mul, square_sieve]
  · split <;> simp
  · intro a ha
    have dvd : a ∣ d := dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) ha
    exact (s.mem_tray ..).mpr ⟨(cp_split s.pm split).coprime_dvd_left dvd, (ht_le dvd).trans high⟩

private def slice (X : ℝ) :=
  ∑ a ∈ s.tray (X/12), mob a * s.dawnSlice Φ X a

private def zeroPart (X : ℝ) :=
  ∑ a ∈ s.tray (X/12), mob a * s.zeroSlice Φ X a

private lemma cut_tail (tail : s.Tail) {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ X, 0 ≤ X →
      Tab (s.dawnMoment Φ X - s.slice Φ X) (C + (-1/12+ε)*X) := by
  obtain ⟨C,c⟩ := tail ε he
  obtain ⟨P,p⟩ := Φ.cost
  refine ⟨P+C,fun X hX => ?_⟩
  have sub : s.tray (X/12) ⊆ s.tray (X+1) := by
    intro a h
    rw [s.mem_tray] at h ⊢
    exact ⟨h.1,h.2.trans (by linarith)⟩
  rw [s.sieve,slice, ← Finset.sum_sdiff_eq_sub sub]
  simp only [dawnSlice,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_sigma']
  let I := (s.tray (X+1) \ s.tray (X/12)).sigma (s.mass X)
  have bound : ∑ i ∈ I, ‖s.first i.2‖ ≤ rexp (C+(11/12+ε)*X) := by
    have h := c X hX (I.image fun i => (i.1,i.2))
    rw [Finset.sum_image] at h
    · apply h
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨ht,hd⟩ := Finset.mem_sigma.mp hj
      obtain ⟨hi,hb⟩ := Finset.mem_sdiff.mp ht
      rw [s.mem_tray] at hi hb
      obtain ⟨dvd,split,low⟩ := (s.mem_mass ..).mp hd
      exact ⟨dvd,split_eq split,lt_of_not_ge (fun h => hb ⟨hi.1,h⟩),low⟩
    · rintro ⟨a,b⟩ - ⟨c,d⟩ - h; cases h; rfl
  rw [Tab, show P+C+(-1/12+ε)*X = (C+(11/12+ε)*X) + (P-X) by ring, Real.exp_add]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right bound (Real.exp_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (s.first _),mul_left_comm,norm_mul]
  exact mul_le_mul_of_nonneg_left ((((tab_mob _).mul ((p _).mul (tab_exp _)))).mono
    (by rw [Complex.neg_re,Complex.ofReal_re]; linarith)).le (norm_nonneg _)

private lemma small_slices (side : s.Side) {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ X, 0 ≤ X →
      Tab (s.slice Φ X - s.zeroPart Φ X) (C + (-1/4+ε)*X) := by
  obtain ⟨C,c⟩ := side Φ ε he
  refine ⟨C,fun X hX => ?_⟩
  have terms : ∀ a ∈ s.tray (X/12), ‖mob a * s.dawnSlice Φ X a - mob a * s.zeroSlice Φ X a‖ ≤
      rexp (C + (-1/3+ε)*X) := by
    intro a ha
    obtain ⟨cp,h⟩ := (s.mem_tray ..).mp ha
    rw [← mul_sub]
    exact (((tab_mob _).mul (c X hX a cp h)).mono (by linarith)).le
  rw [slice,zeroPart,← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ terms).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,
    show C+(-1/4+ε)*X = X/12+(C+(-1/3+ε)*X) by ring, Real.exp_add (X/12)]
  exact mul_le_mul_of_nonneg_right (card_region _ id (Function.injective_id.injOn)
    (fun a ha => ((s.mem_tray ..).mp ha).2)) (Real.exp_nonneg _)

private lemma restore_zero {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ X, 0 ≤ X →
      Tab (s.zeroPart Φ X - s.zeroTotal Φ X) (C + (-1/12+ε)*X) := by
  let δ := min (ε/2) (1/2)
  have dpos : 0 < δ := by unfold δ; positivity
  obtain ⟨C,c⟩ := s.zero_cost Φ dpos
  refine ⟨fee (fun a => (-1-δ)*ht a) + C, fun X hX => ?_⟩
  let f (a : ℕ+) := mob a * s.zeroSlice Φ X a
  have left : HasSum (fun a => if a ∈ s.tray (X/12) then f a else 0) (s.zeroPart Φ X) := by
    have := hasSum_sum_of_ne_finset_zero (s:=s.tray (X/12))
      (f:=fun a => if a ∈ s.tray (X/12) then f a else 0)
      (L:=.unconditional _) (fun a ha => _root_.ite_eq_right ha)
    simpa using! this
  have k (a) : Tab (f a) (C+δ*X + -2*ht a) :=
    ((tab_mob _).mul (c X a)).mono (by linarith)
  have right : HasSum (mask s.M0 f) (s.zeroTotal Φ X) :=
    mask_hard.mpr ((((pays_ht (-2) (by norm_num)).const_add _).summable k).subtype _).hasSum
  rw [← (left.sub right).tsum_eq,add_assoc]
  refine (pays_ht (-1-δ) (by linarith)).total _ fun a => ?_
  simp only [mask,s.mem_tray]
  split_ifs with h p p
  · rw [sub_self]; exact tab_zero _
  · exact (p h.1).elim
  · have ha : X/12 < ht a := lt_of_not_ge fun g => h ⟨p,g⟩
    rw [zero_sub]
    refine (k a).neg.mono ?_
    have l : δ ≤ 1/2 := min_le_right ..
    have r : δ ≤ ε/2 := min_le_left ..
    linarith [mul_le_mul_of_nonneg_left ha.le (show 0 ≤ 1-δ by linarith),
      mul_le_mul_of_nonneg_right r hX,mul_nonneg he.le hX]
  · rw [sub_self]; exact tab_zero _

private lemma chain {u v : ℝ} {f g k : ℝ → ℂ}
    (h : ∃ C, ∀ X, 0 ≤ X → Tab (f X - g X) (C + u*X))
    (i : ∃ C, ∀ X, 0 ≤ X → Tab (g X - k X) (C + v*X))
    (hvu : v ≤ u) :
    ∃ C, ∀ X, 0 ≤ X → Tab (f X - k X) (C + u*X) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,i⟩ := i
  refine ⟨Real.log 2 + max C D,fun X hX => ?_⟩
  rw [← sub_add_sub_cancel (f X) (g X) (k X),add_assoc]
  exact ((h X hX).mono (by gcongr;simp)).add ((i X hX).mono (by gcongr;simp))

variable {s} (O : s.Ocean)

lemma Ocean.breaks (tail : s.Tail) (side : s.Side) {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ X : ℝ, 0 ≤ X →
      Tab (s.dawnMoment Φ X - (O.light Φ 0 * (X : ℂ)^s.j + O.secondaryTerm Φ))
        (C + (-1/12+ε)*X) := by
  have a := chain (s.cut_tail Φ tail he) (s.small_slices Φ side he) (by linarith)
  have b := chain a (s.restore_zero Φ he) le_rfl
  obtain ⟨C,c⟩ := O.zero_asymptotic Φ
  exact chain b ⟨C,fun X hX => (c X).mono (by nlinarith)⟩ le_rfl

private lemma positive (tail : s.Tail) (side : s.Side) (O : s.Ocean) :
    ∀ᶠ X in atTop, 0 < (s.dawnMoment Φ X).re := by
  obtain ⟨C,h⟩ := O.breaks Φ tail side (show (0:ℝ)<1/24 by norm_num)
  let p := (O.light Φ 0).re
  have hp : 0 < p := (O.light_pos Φ).1
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_gt_atTop (24*(C-Real.log p)),
    eventually_ge_atTop ((p - (O.secondaryTerm Φ).re)/p)] with X hX h1 h2
  have low : p ≤ (O.light Φ 0 * (X : ℂ)^s.j + O.secondaryTerm Φ).re := by
    rcases s.cases_j with hj|hj
    · simp [Ocean.secondaryTerm,hj,p]
    · rw [hj,pow_one,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      change p ≤ p*X - _ + _
      linarith [(div_le_iff₀ hp).mp h2]
  have hi := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (h X hX).le
  rw [Complex.sub_re] at hi
  linarith [show rexp (C+(-1/12+1/24)*X) < p from (Real.lt_log_iff_exp_lt hp).mp (by linarith)]

private theorem weight : Nonempty Weight := by
  let f : ContDiffBump (1.5:ℝ) := ⟨0.1,0.25,by norm_num,by norm_num⟩
  refine ⟨⟨f,f.contDiff,f.nonneg',?_,f.integral_pos⟩⟩
  intro x hx
  have q : x ∈ Function.support f := hx
  rw [f.support_eq,Metric.mem_ball,Real.dist_eq, abs_lt] at q
  change -(0.25:ℝ) < _ ∧ _ < 0.25 at q
  constructor <;> linarith [q.1,q.2, Real.add_one_le_exp 1]


lemma hits (tail : s.Tail) (side : s.Side) (O : s.Ocean) :
    {D : Core | (D.1 : ZMod s.M0) = s.κ ∧ s.first D.1 ≠ 0}.Infinite := by
  obtain ⟨w⟩ := weight
  intro hf
  obtain ⟨b,hb⟩ := (hf.image (fun d => ht d.1)).bddAbove
  obtain ⟨X,hm,hX⟩ := ((positive w tail side O).and (eventually_gt_atTop b)).exists
  have zero : s.dawnMoment w X = 0 := by
    rw [dawnMoment]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun d hd => ?_) _
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨-,split,low,-⟩ := (s.mem_mass ..).mp hd
    by_cases h : s.first d = 0
    · rw [h,zero_mul]
    exact (hX.not_ge (low.trans (hb ⟨⟨d,hs⟩,⟨split,h⟩,rfl⟩))).elim
  rw [zero,Complex.zero_re] at hm
  exact lt_irrefl _ hm

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
