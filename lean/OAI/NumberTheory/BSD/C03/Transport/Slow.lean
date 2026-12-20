module

public import OAI.NumberTheory.BSD.C03.Transport.Control
public import OAI.NumberTheory.BSD.C03.Slope.HN
public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.UltrafilterSum
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.Prob.Law.Tail

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC
namespace Bundle

variable {A : AC} (B : A.Bundle) {s t : ℝ}

abbrev high (s : ℝ) : A.Bundle := B.sub _ (B.good_strict s)
abbrev low (s : ℝ) : A.Bundle := B.quot _ (B.good_strict s)

theorem law_high_add_low (s : ℝ) : (B.high s).law + (B.low s).law = B.law := by
  rw [B.law_sub, B.law_quot]
  exact (B.closed_D.law_eq_add (B.opt_strict s)).symm

theorem law_high (s : ℝ) : (B.high s).law = B.law.restrict (Set.Ioi s) := by
  rw [B.law_sub]
  exact B.closed_D.lawOn_strict s

theorem law_low (s : ℝ) : (B.low s).law = B.law.restrict (Set.Iic s) := by
  rw [B.law_quot]
  exact B.closed_D.lawBetween_strict_right s

theorem law_high_le (s : ℝ) : (B.high s).law ≤ B.law := by
  rw [B.law_high]
  exact Law.restrict_le _ _

theorem law_low_le (s : ℝ) : (B.low s).law ≤ B.law := by
  rw [B.law_low]
  exact Law.restrict_le _ _

theorem rank_high_add_low (s : ℝ) :
    (B.high s).rank + (B.low s).rank = B.rank := by
  simpa only [Law.mass_add, mass_law] using congrArg Law.mass (B.law_high_add_low s)

theorem rank_high_le (s : ℝ) : (B.high s).rank ≤ B.rank :=
  le_trans (le_add_of_nonneg_right ((B.low s).rank_nonneg)) (B.rank_high_add_low s).le

theorem rank_low_le (s : ℝ) : (B.low s).rank ≤ B.rank :=
  le_trans (le_add_of_nonneg_left ((B.high s).rank_nonneg)) (B.rank_high_add_low s).le

theorem mass_high_add_low (s : ℝ) :
    (B.high s).mass + (B.low s).mass = B.mass := by
  simpa only [Law.mean_add, mean_law] using congrArg Law.mean (B.law_high_add_low s)

theorem call_high_add_low (s t : ℝ) :
    (B.high s).call t + (B.low s).call t = B.call t := by
  simpa only [Law.call_add, call_law] using congrArg (fun m : Law => m.call t) (B.law_high_add_low s)

theorem call_high_le (s t : ℝ) : (B.high s).call t ≤ B.call t :=
  le_trans (le_add_of_nonneg_right ((B.low s).call_nonneg t)) (B.call_high_add_low s t).le

theorem call_low_le (s t : ℝ) : (B.low s).call t ≤ B.call t :=
  le_trans (le_add_of_nonneg_left ((B.high s).call_nonneg t)) (B.call_high_add_low s t).le

theorem put_high_add_low (s t : ℝ) :
    (B.high s).put t + (B.low s).put t = B.put t := by
  simpa only [Law.put_add, put_law] using congrArg (fun m : Law => m.put t) (B.law_high_add_low s)

theorem put_high_le (s t : ℝ) : (B.high s).put t ≤ B.put t :=
  le_trans (le_add_of_nonneg_right ((B.low s).put_nonneg t)) (B.put_high_add_low s t).le

theorem put_low_le (s t : ℝ) : (B.low s).put t ≤ B.put t :=
  le_trans (le_add_of_nonneg_left ((B.high s).put_nonneg t)) (B.put_high_add_low s t).le

theorem slopesGE_high (s : ℝ) : (B.high s).SlopesGE s := by
  rw [← lower_law, law_high]
  exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono (fun _ h => le_of_lt h)

theorem slopesLE_low (s : ℝ) : (B.low s).SlopesLE s := by
  rw [← upper_law, law_low]
  exact MeasureTheory.ae_restrict_mem measurableSet_Iic

theorem call_high (h : s ≤ t) : (B.high s).call t = B.call t := by
  rw [← B.call_high_add_low s t, ((B.slopesLE_low s).mono h).call_eq, add_zero]

theorem put_low (h : t ≤ s) : (B.low s).put t = B.put t := by
  rw [← B.put_high_add_low s t, ((B.slopesGE_high s).mono h).put_eq, zero_add]

theorem mass_high (s : ℝ) : (B.high s).mass = B.call s + s * (B.high s).rank := by
  linarith only [B.call_high (le_refl s), (B.high s).put_eq s,
    (B.slopesGE_high s).put_eq]

theorem mass_high_nonneg (h : 0 ≤ s) : 0 ≤ (B.high s).mass := by
  rw [mass_high]
  exact add_nonneg (B.call_nonneg _) (mul_nonneg h (B.high s).rank_nonneg)

theorem mass_high_mono {C : A.Bundle} (f : B ⟶ᵦ C) (hf : Function.Injective f.fiber)
    (h : 0 ≤ s) : (B.high s).mass ≤ (C.high s).mass := by
  rw [mass_high, mass_high]
  refine add_le_add (f.call_le hf _) (mul_le_mul_of_nonneg_left ?_ h)
  rw [rank_sub, rank_sub]
  exact f.integral.len_strict_le hf s

theorem mul_rank_high (s : ℝ) : s * (B.high s).rank ≤ B.call 0 := by
  linarith only [B.mass_high s, B.call_nonneg s, (B.high s).put_nonneg 0,
    (B.high s).put_eq 0, B.call_high_le s 0]

theorem mul_rank_low (s : ℝ) : s * (B.low (-s)).rank ≤ B.put 0 := by
  linarith only [(B.slopesLE_low (-s)).mass_le, (B.low (-s)).call_nonneg 0,
    (B.low (-s)).put_eq 0, B.put_low_le (-s) 0]

theorem antitone_cutCall : Antitone B.call := B.D.antitone_call

theorem monotone_cutPut : Monotone B.put := B.D.monotone_put

theorem call_low_le_sub (h : s ≤ t) : (B.low t).call s ≤ B.call s - B.call t := by
  rw [← B.call_high_add_low t s, ← B.call_high (le_refl t)]
  linarith only [(B.high t).antitone_cutCall h]

theorem put_high_le_sub (h : s ≤ t) : (B.high s).put t ≤ B.put t - B.put s := by
  rw [← B.put_high_add_low s t, ← B.put_low (le_refl s)]
  linarith only [(B.low s).monotone_cutPut h]

def tails (s : ℝ) : ℝ := B.call s + B.put (-s)

theorem tails_nonneg (s : ℝ) : 0 ≤ B.tails s :=
  add_nonneg (B.call_nonneg _) (B.put_nonneg _)

theorem tails_middle (h₀ : 0 ≤ t) (h : s ≤ t) :
    ((B.high (-t)).low t).tails s ≤ B.tails s - B.tails t := by
  unfold tails
  rw [add_sub_add_comm]
  apply add_le_add
  · have k := (B.high (-t)).call_low_le_sub h
    rw [B.call_high ((neg_nonpos_of_nonneg h₀).trans h₀)] at k
    exact k.trans (sub_le_sub (B.call_high_le _ _) le_rfl)
  · exact ((B.high (-t)).put_low_le _ _).trans (B.put_high_le_sub (neg_le_neg h))

end Bundle

variable {ι : Type*} {A : ι → AC} {u : Ultrafilter ι} {X : ∀ i, (A i).Bundle}

namespace UI

structure MomentBound (u : Ultrafilter ι) (X : ∀ i, (A i).Bundle) : Prop where
  rank : ∃ R, ∀ᶠ i in (u : Filter ι), (X i).rank ≤ R
  call : ∃ C, ∀ᶠ i in (u : Filter ι), (X i).call 0 ≤ C
  put : ∃ C, ∀ᶠ i in (u : Filter ι), (X i).put 0 ≤ C

namespace MomentBound

theorem tails (h : MomentBound u X) : ∃ C, ∀ᶠ i in (u : Filter ι), (X i).tails 0 ≤ C := by
  obtain ⟨c, hc⟩ := h.call
  obtain ⟨d, hd⟩ := h.put
  refine ⟨c+d, ?_⟩
  filter_upwards [hc, hd] with i hc hd
  simpa only [Bundle.tails, neg_zero] using add_le_add hc hd

theorem high (h : MomentBound u X) (s : ι → ℝ) :
    MomentBound u (fun i => (X i).high (s i)) where
  rank := h.rank.imp fun _ he => he.mono fun i hi => ((X i).rank_high_le _).trans hi
  call := h.call.imp fun _ he => he.mono fun i hi => ((X i).call_high_le _ _).trans hi
  put := h.put.imp fun _ he => he.mono fun i hi => ((X i).put_high_le _ _).trans hi

theorem low (h : MomentBound u X) (s : ι → ℝ) :
    MomentBound u (fun i => (X i).low (s i)) where
  rank := h.rank.imp fun _ he => he.mono fun i hi => ((X i).rank_low_le _).trans hi
  call := h.call.imp fun _ he => he.mono fun i hi => ((X i).call_low_le _ _).trans hi
  put := h.put.imp fun _ he => he.mono fun i hi => ((X i).put_low_le _ _).trans hi

variable {κ : Type*} {v : Ultrafilter κ} {s : ι → ℝ}

theorem comp (h : MomentBound u X) {g : κ → ι} (hg : Tendsto g v u) :
    MomentBound v (fun i => X (g i)) where
  rank := h.rank.imp fun _ => hg.eventually
  call := h.call.imp fun _ => hg.eventually
  put := h.put.imp fun _ => hg.eventually

private theorem decay (hs : Tendsto s u atTop)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∃ C, ∀ᶠ i in (u : Filter ι), s i * f i ≤ C) :
    Tendsto f u (𝓝 0) := by
  obtain ⟨C, hc⟩ := hf'
  apply squeeze_zero' (Eventually.of_forall hf) _ (tendsto_const_nhds.div_atTop hs (a := C))
  filter_upwards [hc, hs.eventually (eventually_gt_atTop 0)] with i hi hpos
  exact (le_div_iff₀' hpos).mpr hi

theorem rank_high (h : MomentBound u X) (hs : Tendsto s u atTop) :
    Tendsto (fun i => ((X i).high (s i)).rank) u (𝓝 0) :=
  decay hs (fun _ => Bundle.rank_nonneg _) (h.call.imp fun _ he =>
    he.mono fun i hi => ((X i).mul_rank_high _).trans hi)

theorem rank_low (h : MomentBound u X) (hs : Tendsto s u atTop) :
    Tendsto (fun i => ((X i).low (-(s i))).rank) u (𝓝 0) :=
  decay hs (fun _ => Bundle.rank_nonneg _) (h.put.imp fun _ he =>
    he.mono fun i hi => ((X i).mul_rank_low _).trans hi)

private theorem exists_escape (h : MomentBound u X) :
    ∃ E : ℝ,
      (∀ T : ℝ, ∀ a < E, ∀ᶠ i in (u : Filter ι), a ≤ (X i).tails T) ∧
      (∀ b : ℝ, E < b → ∃ T : ℝ, ∀ᶠ i in (u : Filter ι), (X i).tails T ≤ b) := by
  let S := {b : ℝ | ∃ T, ∀ᶠ i in (u : Filter ι), (X i).tails T ≤ b}
  have hS : S.Nonempty := h.tails.imp fun _ hC => ⟨0, hC⟩
  have hb : BddBelow S := by
    use 0
    rintro _ ⟨T, hT⟩
    obtain ⟨i, hi⟩ := hT.exists
    exact ((X i).tails_nonneg _).trans hi
  refine ⟨sInf S, ?_, ?_⟩
  · intro T a ha
    have : ¬ (∀ᶠ i in (u : Filter ι), (X i).tails T ≤ a) :=
      fun hh => (csInf_le hb ⟨T, hh⟩).not_gt ha
    have hh : ∀ᶠ i in (u : Filter ι), ¬((X i).tails T ≤ a) :=
      Ultrafilter.compl_mem_iff_notMem.mpr this
    exact hh.mono fun i hi => le_of_not_ge hi
  · intro b hb
    obtain ⟨a, ⟨T, hT⟩, hab⟩ := exists_lt_of_csInf_lt hS hb
    exact ⟨T, hT.mono fun i hi => hi.trans hab.le⟩

end MomentBound

/-- Cutoff slow enough for positive- and negative-tail escape. -/
structure Slow (u : Ultrafilter ι) (X : ∀ i, (A i).Bundle) (s : ι → ℝ) : Prop
    extends MomentBound u X where
  tendsto : Tendsto s u atTop
  slow (ε : ℝ) (h : 0 < ε) :
    ∃ T, ∀ᶠ i in (u : Filter ι), (X i).tails T - (X i).tails (s i) ≤ ε

theorem MomentBound.exists_slow [UFree u] (h : MomentBound u X) :
    ∃ s, (∀ i, 0 < s i) ∧ Slow u X s := by
  obtain ⟨E, hlo, hhi⟩ := h.exists_escape
  obtain ⟨d, hd, hlow⟩ := UFree.diagonal
    (fun n => hlo (n+1) (E - 1/((n:ℝ)+1)) (sub_lt_self _ (by positivity)))
  refine ⟨fun i => d i + (1:ℝ), fun _ => by positivity,
    h, tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hd), ?_⟩
  intro ε hε
  obtain ⟨T, hT⟩ := hhi (E+ε/2) (lt_add_of_pos_right _ (half_pos hε))
  refine ⟨T, ?_⟩
  filter_upwards [hT, hlow, (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd).eventually
    (gt_mem_nhds (half_pos hε))] with i hi hi' he
  change 1 / ((d i:ℝ) + 1) < ε/2 at he
  linarith only [hi, hi', he]

theorem tendsto_sum_snd {κ : Type*} (v : Ultrafilter κ) (u : Ultrafilter ι) :
    Tendsto (fun i : Σ _ : κ, ι => i.2) (uSum v (fun _ => u)) u :=
  fun _ h => eventually_uSum.mpr (Eventually.of_forall (fun _ => h))

theorem MomentBound.slow_sum (h : MomentBound u X) {κ : Type*} {v : Ultrafilter κ}
    {t : κ → ℝ} (ht : Tendsto t v atTop) :
    Slow (uSum v (fun _ => u)) (fun i => X i.2) (fun i => t i.1) where
  toMomentBound := h.comp (tendsto_sum_snd v u)
  tendsto := ht.comp tendsto_uSum_fst
  slow ε hε := by
    obtain ⟨E, hlo, hhi⟩ := h.exists_escape
    obtain ⟨T, hT⟩ := hhi (E+ε/2) (lt_add_of_pos_right _ (half_pos hε))
    refine ⟨T, eventually_uSum.mpr (Eventually.of_forall fun j => ?_)⟩
    filter_upwards [hT, hlo (t j) (E-ε/2) (sub_lt_self _ (half_pos hε))] with i hi hi'
    linarith only [hi, hi']

theorem iff_tails :
    UI u X ↔ (∃ R, ∀ᶠ i in (u : Filter ι), (X i).rank ≤ R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T, ∀ᶠ i in (u : Filter ι), (X i).tails T ≤ ε := by
  simp only [UI, Law.UI, Bundle.mass_law, Bundle.call_law, Bundle.put_law, Bundle.tails]

namespace Slow

variable {s : ι → ℝ}

theorem ui_middle (h : Slow u X s) : UI u (fun i => ((X i).high (-(s i))).low (s i)) := by
  rw [iff_tails]
  refine ⟨((h.toMomentBound.high _).low _).rank, ?_⟩
  intro ε hε
  obtain ⟨T, hT⟩ := h.slow ε hε
  refine ⟨T, ?_⟩
  filter_upwards [hT, h.tendsto.eventually (eventually_ge_atTop (max 0 T))] with i hi hs
  exact ((X i).tails_middle (max_le_iff.mp hs).1 (max_le_iff.mp hs).2).trans hi

private theorem small_put (h : Slow u X s) {t : ℝ} (hp : Tendsto (fun i => (X i).put t) u (𝓝 0)) :
    Tendsto (fun i => (X i).put (-(s i))) u (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun i => (X i).put_nonneg _)) _ hp
  filter_upwards [h.tendsto.eventually (eventually_ge_atTop (-t))] with i hi
  exact (X i).monotone_cutPut (neg_le.mpr hi)

private theorem small_less_call (h : Slow u X s)
    (hp : ∃ t : ℝ, Tendsto (fun i => (X i).put t) u (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ᶠ i in (u : Filter ι), (X i).tails T - (X i).call (s i) ≤ ε := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨T, hT⟩ := h.slow _ (half_pos hε)
  refine ⟨T, ?_⟩
  filter_upwards [hT, (h.small_put ht).eventually (ge_mem_nhds (half_pos hε))] with i hi hi'
  change (X i).put (-(s i)) ≤ ε/2 at hi'
  unfold Bundle.tails at *
  linarith only [hi, hi']

theorem ui_low (h : Slow u X s) (hp : ∃ t : ℝ, Tendsto (fun i => (X i).put t) u (𝓝 0)) :
    UI u (fun i => (X i).low (s i)) := by
  rw [iff_tails]
  refine ⟨(h.toMomentBound.low _).rank, ?_⟩
  intro ε hε
  obtain ⟨T, hT⟩ := h.small_less_call hp ε hε
  refine ⟨T, ?_⟩
  filter_upwards [hT, h.tendsto.eventually (eventually_ge_atTop T)] with i hi hs
  unfold Bundle.tails at *
  linarith only [hi, (X i).call_low_le_sub hs, (X i).put_low_le (s i) (-T)]

theorem ui (h : Slow u X s) (hp : ∃ t : ℝ, Tendsto (fun i => (X i).put t) u (𝓝 0))
    (he : Tendsto (fun i => ((X i).high (s i)).mass) u (𝓝 0)) : UI u X := by
  rw [iff_tails]
  refine ⟨h.rank, ?_⟩
  intro ε hε
  obtain ⟨T, hT⟩ := h.small_less_call hp _ (half_pos hε)
  refine ⟨T, ?_⟩
  filter_upwards [hT, he.eventually (ge_mem_nhds (half_pos hε)),
    h.tendsto.eventually (eventually_ge_atTop 0)] with i hi hi' hs
  change ((X i).high (s i)).mass ≤ ε/2 at hi'
  rw [Bundle.mass_high] at hi'
  linarith only [hi, hi', mul_nonneg hs (((X i).high (s i)).rank_nonneg)]

end Slow

/-- Truncate at both tails, discarding vanishing rank.
`B.high t` and `B.low t` are the subbundle and quotient at the cut `B.strict t`.
Both laws are submeasures of that of `B` (`law_high_le`, `law_low_le`);
both calls, puts and ranks are ≤ the original as well. -/
theorem exists_middle [UFree u]
    (hr : ∃ R, ∀ᶠ i in (u : Filter ι), (X i).rank ≤ R)
    (hc : ∃ C, ∀ᶠ i in (u : Filter ι), (X i).call 0 ≤ C)
    (hp : ∃ C, ∀ᶠ i in (u : Filter ι), (X i).put 0 ≤ C) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ Tendsto s u atTop ∧
      UI u (fun i => ((X i).high (-(s i))).low (s i)) ∧
      Tendsto (fun i => ((X i).low (-(s i))).rank) u (𝓝 0) ∧
      Tendsto (fun i => (((X i).high (-(s i))).high (s i)).rank) u (𝓝 0) := by
  have h : MomentBound u X := ⟨hr, hc, hp⟩
  obtain ⟨s, hs, hslow⟩ := h.exists_slow
  exact ⟨s, hs, hslow.tendsto, hslow.ui_middle, h.rank_low hslow.tendsto,
    (h.high _).rank_high hslow.tendsto⟩

end UI

end OAI.NumberTheory.BSD.AC
