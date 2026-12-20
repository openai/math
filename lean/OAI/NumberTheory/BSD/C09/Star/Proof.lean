module

public import OAI.NumberTheory.BSD.C09.Star.API
public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Scale.API
import OAI.NumberTheory.BSD.C09.Star.Display
import OAI.NumberTheory.BSD.C09.Star.Squeeze
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C08.Diag.Exhaust

/-!
# Comparison proof

* Add up the losses across finitely many arms.
* Apply the rectangular frame estimates: `lower`, `upper`.
* Exhaust profiles and apply the squeeze lemma.
* Deduce unmasked comparison (late/clear), deletion via
  masked comparison at inverse early times, and
  the uniform lemma from `lower` with one fixed probe.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Star

open Filter Topology HeckeWeil.AR AC ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {G : PhaseGroup}
  {T : Kernel A G} {ι : Type} {B : A.Bundle}
  {s : Spokes T B ι} {w : ℝ} {L : (T.tape w).Cut}
  {M : B.Cut} {p q : ι → Profile G}

def sec (s : Spokes T B ι) (L : (T.tape w).Cut) (p : ι → Profile G) (M : B.Cut) :
    (B ⊗ᵦ T.tape w).Cut :=
  (M ⊗ₛ L) ⊓ ⨅ i, s.diag w i (p i)

theorem sec_eq : sec s L p M = s.sec w p M ⊓ (⊤ ⊗ₛ L) := by
  unfold Spokes.sec sec
  rw [Cut.tens_eq_inf, inf_right_comm]

theorem len_zero (h : len L = 0) : len (sec s L p M) = 0 :=
  le_antisymm ((len_mono (show sec s L p M ≤ _ from inf_le_left)).trans_eq
    (((B.rect _).len_box ..).trans (by rw [h,mul_zero]))) (len_nonneg _)

theorem capture (hqp : ∀ i, (q i).Inside (p i))
    {z : Z G} {F : Profile G} (ht : ∀ i, F.Thin z (hqp i).threshold) :
    sec s L p M ≤ (s.opp z q M).cross (T.K w F) := by
  rw [Spokes.opp, Cut.inf_cross, Cut.iInf_cross]
  refine le_inf (inf_le_left.trans (Cut.tens_le_cross_left ..)) (le_iInf fun i =>
    inf_le_right.trans (iInf_le_of_le i ?_))
  exact iInf_le_of_le F (iInf_le_of_le _ (iInf_le _ ((hqp i).threshold_rect (ht i))))

theorem displays (hs : s.Good) : Nonempty (∀ i, Display s i) := by
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨v,Q,e,X,hx,h⟩ := hs i
  exact ⟨⟨v,Q,e,X,hx,h⟩⟩

theorem clears (hs : s.Clear) : ∃ d : ∀ i, Display s i, ∀ i, (d i).Clear :=
  Classical.axiomOfChoice (fun i => show ∃ d : Display s i, d.Clear from by
    obtain ⟨v,Q,e,X,hx,h⟩ := hs i
    exact ⟨⟨v,Q,e,X,hx.good,h⟩,hx⟩)

lemma tendsto_meet {U : Type*} [RankLat U] [Fintype ι] {f : ι → ℕ → U} {x : ι → U}
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (x i))) :
    Tendsto (fun n => ⨅ i, f i n) atTop (𝓝 (⨅ i, x i)) := by
  classical
  simp_rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp_rw [Finset.inf_empty]
    exact tendsto_const_nhds
  | @insert i s _ ih =>
    simp_rw [Finset.inf_insert]
    exact (h i).inf_nhds ih

lemma on_iInf {U : Type*} [CompleteLattice U] [Finite ι]
    {P : U → Prop} (top : P ⊤) (inf : ∀ a b, P a → P b → P (a ⊓ b))
    {f : ι → U} (h : ∀ i, P (f i)) : P (⨅ i, f i) := by
  let := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction top (fun a ha b => inf a b ha) fun i _ => h i

theorem good_opp [T.Sound] [A.Ambient] [DiagTheory] [Finite ι]
    (d : ∀ i, Display s i)
    (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i)) (z : Z G) :
    B.Good (s.opp z p M) :=
  hM.inf (on_iInf B.good_top (fun _ _ => Bundle.Good.inf)
    (fun i => (d i).good_arm ((cost_good T).regular_tr (hp i) z)))

section Comparison

variable [Fintype ι] (d : ∀ i, Display s i)

def bill (M : B.Cut) (L : (T.tape w).Cut) : ℝ :=
  fee B.D (T.tape w).D (B ⊗ᵦ T.tape w).D M L (∑ i, (d i).toll)

def totalBill (M : B.Cut) (L : (T.tape w).Cut) (p : ι → Profile G) : ℝ :=
  bill d M L + |(B ⊗ᵦ T.tape w).price (sec s L p M)|

variable [T.Sound] [A.Ambient]

theorem bill_top (hd : ∀ i, (d i).Clear) (hn : B.Neutral) (w : ℝ) :
    bill d M (⊤ : (T.tape w).Cut) = - ((T.tape w).rank * B.price M) := by
  have d0 := B.neutral_D.mpr hn
  have e0 := (T.tape w).neutral_D.mpr (T.neutral w)
  have f0 := (B ⊗ᵦ T.tape w).neutral_D.mpr (hn.tens (T.neutral w))
  rw [bill, fee, f0.call_zero, d0.call_zero, e0.top,
    abs_of_nonpos (d0.nonpos M),
    Finset.sum_eq_zero (fun i _ => (d i).toll_zero (hd i)),
    zero_add, zero_add, add_zero, abs_zero, mul_zero, zero_add, mul_neg]
  rfl

variable [DiagTheory]

theorem totalBill_zero (hd : ∀ i, (d i).Clear) (hM : B.Clear M) (w : ℝ) :
    totalBill d M (⊤ : (T.tape w).Cut) p = 0 := by
  have box := hM.tens (T.neutral w).clear_top
  have clear : (B ⊗ᵦ T.tape w).Clear (sec s ⊤ p M) :=
    box.inf (on_iInf box.neutral.clear_top (fun _ _ => Bundle.Clear.inf)
      (fun i => (d i).clear_diag (hd i) _ _))
  rw [totalBill, bill_top d hd hM.neutral, hM.price_zero, clear.price_zero,
    mul_zero, neg_zero, abs_zero, add_zero]

variable (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i))
  {z : Z G} {F : Profile G} {m δ : ℝ}

include hM hp

theorem lower (hqp : ∀ i, (q i).Inside (p i))
    (hf : T.cost.Regular F) (ht : ∀ i, F.Thin z (hqp i).threshold)
    (focus : Focus (T.tape w).D L (T.K w F) m z.freq F.comass δ) :
    m * B.D.callOn (s.opp z p M) (-(len L * z.freq)) ≤
      m * z.freq * (len (sec s L q M) + δ * len M) + bill d M L := by
  have hs (i) :
      Paid (B ⊗ᵦ T.tape w).D ((s.opp z p M).cross (T.K w F)) (s.diag w i (q i))
        (-F.comass) ((T.tape w).rank * (d i).toll) :=
    ((d i).paid_diag w (hp i) (hqp i) hf (ht i)).restr
      (Cut.cross_mono (inf_le_right.trans (iInf_le _ i)) le_rfl)
  have pay := Paid.iInf hs
  rw [← Finset.mul_sum] at pay
  exact (frame B _).lower focus hM inf_le_left inf_le_left
    (fun _ hb hc => (pay hc).trans <| add_le_add
      ((B ⊗ᵦ T.tape w).D.callOn_mono (inf_le_inf hb le_rfl) _) le_rfl)

variable [KernelCrossAPI] [ScaleAPI]

theorem upper (hq : ∀ i, T.cost.Regular (q i)) (hqp : ∀ i, (q i).Inside (p i))
    (ht : ∀ i, F.Thin z (hqp i).threshold)
    (focus : Focus (T.tape w).D L (T.K w F) m z.freq F.comass δ) :
    m * z.freq * len (sec s L p M) ≤
      m * B.D.callOn (s.opp z p M) (-(len L * z.freq)) +
        m * z.freq * ((∑ i, (d i).restoreErr (p i) (q i) (len L)) + δ * len M)
        + totalBill d M L p := by
  have hs (i) :
      Paid B.D (s.opp z q M) (s.arm i ((p i).tr z)) (-(len L * z.freq))
        (z.freq * (d i).restoreErr (p i) (q i) (len L) + (d i).toll) :=
    ((d i).paid_arm (hp i) (hq i) (hqp i).le z _).restr
      (inf_le_right.trans (iInf_le _ i))
  have pay := Paid.iInf hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at pay
  have good : (B ⊗ᵦ T.tape w).Good (sec s L p M) :=
    (hM.tens focus.reg).inf (on_iInf (B ⊗ᵦ T.tape w).good_top
      (fun _ _ => Bundle.Good.inf) (fun i => (d i).good_diag _ _))
  exact (frame B _).upper focus (good_opp d hM hq z) inf_le_left good inf_le_left
    (capture hqp ht) (Finset.sum_nonneg fun i _ => (d i).toll_nonneg)
    ((pay le_rfl).trans (add_le_add (B.D.callOn_mono (inf_le_inf inf_le_left le_rfl) _) le_rfl))

theorem comparison {l : Filter (Z G)}
    (ha : Available T L l)
    (hf : Tendsto (fun z => totalBill d M L p / z.freq) l (𝓝 0)) :
    Tendsto (fun z => B.D.callOn (s.opp z p M) (-(len L * z.freq)) / z.freq)
      l (𝓝 (len (sec s L p M))) := by
  choose q hq hi hm ht using fun i => (cost_good T).exhaust (hp i).lsc
  refine tendsto_of_star_comparison
    (q := fun n => len (sec s L (fun i => q i n) M))
    (err := fun n => ∑ i, (d i).restoreErr (p i) (q i n) (len L))
    Z.freq_pos (len_nonneg M) ?_ ?_ hf ?_
  · exact (continuous_len.tendsto _).comp <| tendsto_const_nhds.inf_nhds <|
      tendsto_meet (fun i => (d i).tendsto_diag w (fun n => (hq i n).lsc) (hm i) (ht i))
  · simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ =>
        (d i).tendsto_restore (hp i) (fun n => (hi i n).le) (ht i) (len L))
  · intro n δ hδ
    obtain ⟨m,hm,h⟩ := ha _ (fun i => (hi i n).threshold_pos) hδ
    refine ⟨m,hm,?_⟩
    filter_upwards [h] with z hz
    obtain ⟨F,hF,hthin,focus⟩ := hz
    constructor
    · exact (lower d hM hp (fun i => hi i n) hF hthin focus).trans
        (add_le_add le_rfl (le_add_of_nonneg_right (abs_nonneg _)))
    · exact upper d hM hp (fun i => hq i n) (fun i => hi i n) hthin focus

end Comparison

omit [A.Tensor] in
theorem low {D : A.Bundle} (X : D.Cut) {t : ℝ} (ht : t ≤ 0) :
    D.D.callOn X (-t) ≤ D.D.call 0 :=
  (D.D.callOn_le_call X _).trans (D.D.antitone_call (neg_nonneg.mpr ht))

variable [T.Sound]

theorem width_top : len (⊤ : (T.tape w).Cut) = max w 0 := T.rank w

theorem low_sec (hw : w ≤ 0) : len (s.sec w p M) = 0 :=
  len_zero (width_top.trans (max_eq_right hw))

section Exported

variable [A.Ambient] [Finite ι]
  [DiagTheory] [Kernel.FocusAPI] [KernelCrossAPI] [ScaleAPI]

theorem late (w : ℝ) (hs : s.Good) (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i)) :
    Tendsto (fun z => B.D.callOn (s.opp z p M) (-(w * z.freq)) / z.freq)
      (comap Z.freq atTop) (𝓝 (len (s.sec w p M))) := by
  rcases le_or_gt w 0 with hw|hw
  · rw [low_sec hw]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_comap)
      (fun z => div_nonneg (B.D.callOn_nonneg ..) z.freq_pos.le)
      (fun z => div_le_div_of_nonneg_right
        (low _ (mul_nonpos_of_nonpos_of_nonneg hw z.freq_pos.le)) z.freq_pos.le)
  let := Fintype.ofFinite ι
  obtain ⟨d⟩ := displays hs
  have h := comparison d hM hp (available_top T hw (comap Z.freq atTop))
    (tendsto_const_nhds.div_atTop tendsto_comap)
  rw [width_top, max_eq_left hw.le] at h
  exact h

theorem clear (w : ℝ) (hs : s.Clear) (hM : B.Clear M) (hp : ∀ i, T.cost.Regular (p i))
    (z : Z G) :
    B.D.callOn (s.opp z p M) (-(w * z.freq)) / z.freq = len (s.sec w p M) := by
  rcases le_or_gt w 0 with hw|hw
  · have h := low (s.opp z p M) (mul_nonpos_of_nonpos_of_nonneg hw z.freq_pos.le)
    rw [(B.neutral_D.mpr hM.neutral).call_zero] at h
    rw [low_sec hw, h.antisymm (B.D.callOn_nonneg ..), zero_div]
  let := Fintype.ofFinite ι
  obtain ⟨d,hd⟩ := clears hs
  have h := comparison d hM.good hp (available_top T hw (pure z))
    (by simp only [totalBill_zero d hd hM, zero_div]; exact tendsto_const_nhds)
  rw [width_top, max_eq_left hw.le] at h
  refine tendsto_nhds_unique ?_ h
  rw [Tendsto, map_pure]
  exact pure_le_nhds _

theorem delete (w : ℝ) (hs : s.Good) (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i))
    {P : Profile G} (hP : T.cost.Regular P) :
    len (s.sec w p M ⊓ ((⊤ : B.Cut) ⊗ₛ T.K w P)) = len (s.sec (w - P.mass) p M) := by
  rw [← sec_eq]
  rcases le_or_gt w P.mass with hw|hw
  · have hw' := sub_nonpos.mpr hw
    exact (len_zero ((T.rank_K ..).trans (max_eq_right hw'))).trans (low_sec hw').symm
  let := Fintype.ofFinite ι
  obtain ⟨d⟩ := displays hs
  have h := comparison d hM hp (available_mask hP hw)
    (tendsto_const_nhds.div_atTop (tendsto_comap.mono_left maskLate_le))
  rw [T.rank_K, max_eq_left (sub_nonneg.mpr hw.le)] at h
  exact tendsto_nhds_unique h ((late _ hs hM hp).mono_left maskLate_le)

theorem uniform (w : ℝ) (hp : ∀ i, T.cost.Regular (p i))
    (hqp : ∀ i, (q i).Inside (p i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {B : A.Bundle} (s : Spokes T B ι) {M : B.Cut},
      B.Neutral → s.Clear → B.Good M →
      B.D.callOn (s.opp 1 p M) (-w) ≤ len (s.sec w q M) + ε * len M - C * B.price M := by
  rcases le_or_gt w 0 with hw|hw
  · refine ⟨0, le_rfl, fun {B} s {M} hn _ _ => (low _ hw).trans ?_⟩
    rw [(B.neutral_D.mpr hn).call_zero, zero_mul, sub_zero]
    exact add_nonneg (len_nonneg _) (mul_nonneg hε.le (len_nonneg _))
  let := Fintype.ofFinite ι
  obtain ⟨m,hm,h⟩ := available_top T hw (pure 1) _ (fun i => (hqp i).threshold_pos) hε
  obtain ⟨F,hF,hthin,focus⟩ := eventually_pure.mp h
  refine ⟨w / m, div_nonneg hw.le hm.le, fun {B} s {M} hn hs hM => ?_⟩
  obtain ⟨d,hd⟩ := clears hs
  have cmp := lower d hM hp hqp hF hthin focus
  rw [bill_top d hd hn, width_top, T.rank, max_eq_left hw.le,
    Z.freq_one, mul_one, mul_one] at cmp
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sub, ← mul_assoc m (w / m), mul_div_cancel₀ _ hm.ne']
  exact cmp

end Exported

end OAI.NumberTheory.BSD.C09.Star

namespace OAI.NumberTheory.BSD.C09

public theorem spokesAPI [DiagTheory] [Kernel.FocusAPI] [KernelCrossAPI] [ScaleAPI] :
    SpokesAPI where
  pressure_late s := Star.late (s := s)
  pressure_clear s := Star.clear (s := s)
  deletion s := Star.delete (s := s)
  uniform w _ _ hp _ hqp := Star.uniform w hp hqp
  good_opp _ _ _ hs hM hp z :=
    (Star.displays hs).elim fun d => Star.good_opp d hM hp z
  good_whisker := Star.good_whisker
  clear_whisker := Star.clear_whisker
  good_last := Star.good_last
  clear_last := Star.clear_last

end OAI.NumberTheory.BSD.C09
