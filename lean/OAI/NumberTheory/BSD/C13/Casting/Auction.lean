module

public import OAI.NumberTheory.BSD.C13.Casting.Raw
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Spec
import OAI.NumberTheory.BSD.C13.Casting.Stock
import OAI.NumberTheory.BSD.C04.Herm.Det

/-!
# Acquisition of cheap raw thresholds

We prove `Auction` at a fixed arena satisfying `Trading`.
At each fixed box and slope, all `GoodGate` requirements are a countable
intersection of a.e. conditions. Draw one witness at a time from the mean
bounds, using this full-measure set; there is **no** need for one witness
uniform in all spectator data or across multiple boxes or slot widths.

The use of countability is on criteria at raw marker widths. The transfer
to arena costs does not change threshold or any spectator data.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open RankCircuits.EC (Geo)
open C07 Set Filter MeasureTheory

section numeric
variable {B : Box} {d : ℕ}

private def limit (B : Box) (a c : ℚ) : ℝ := min (B.band.lower * a) c / 8

private lemma limit_pos {a c : ℚ} (ha : 0 < a) (hc : 0 < c) :
    0 < limit B a c :=
  div_pos (lt_min (mul_pos B.band.lower_pos (Rat.cast_pos.mpr ha)) (Rat.cast_pos.mpr hc))
    (by norm_num)

private lemma gain_limit {a c a' c' : ℚ}
    (gain : Gain d B.band.lower a c a' c') :
    limit B a c ≤ limit B a' c' := by
  unfold limit
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [le_min_iff]
  refine ⟨?_, (min_le_right ..).trans (Rat.cast_le.mpr gain.2.1)⟩
  have h := mul_le_mul_of_nonneg_left gain.1 B.band.lower_pos.le
  rwa [mul_min_of_nonneg _ _ B.band.lower_pos.le, mul_div_cancel₀ _ B.band.lower_pos.ne'] at h

/-- Transfer a raw fee bound with the supplied multiplier margin. -/
private lemma sold {r s c f g B k C : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hn : 0 ≤ r * k * B)
    (hle : 2 * k ≤ C)
    (hf : f ≤ r * k * B)
    (ht : g / s ≤ 2 * (f / r) + c) :
    g ≤ s * (c + C * B) := by
  rw [mul_assoc] at hf
  rw [← div_le_iff₀' hs, add_comm]
  refine ht.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀' hr).mpr hf)
    (show 0 ≤ (2 : ℝ) by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle ((mul_nonneg_iff_of_pos_left (mul_pos hr hk)).mp hn)

end numeric

section
variable [RFClosed] {S : ArithSys} {E : Geo} {d : ℕ}
  (X : PacketSys S E (Fin d)) (B : Box)

private lemma crit (a c : Fin d → ℚ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (i : Fin d) :
    limit B (a i) (c i) ≤ (rawBoard X B a c).crit (.axis i) i / 4 := by
  rw [Board.crit, raw_span X B a c ha, limit, show (8:ℝ) = 2*4 by norm_num, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    (min_half_le_harm (mul_pos B.band.lower_pos (Rat.cast_pos.mpr (ha i)))
      (Rat.cast_pos.mpr (hc i))) (by norm_num)

variable {X} {m : PktMode} {r K : ℝ}

private lemma fee {a c : ℚ} (ha : 0 < a) (D F : ℝ) :
    let T := rawBoard X B (fun _ => a) (fun _ => c)
    coneFee T.B (fun i => T.span (.axis i)) (fun i => T.c i) D F =
      powerFee B d a c D F := by
  simp only [raw_span X B _ _ (fun _ => ha)]
  simpa only [Fintype.card_fin] using! coneFee_const (ι := Fin d) B a c D F

variable (h : X.Valid m r K)
include h

section
variable {a c : Fin d → ℚ}

private lemma rank [BoardAPI] (hr : 0 < r) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    0 < (rawBoard X B a c).obj.rank := by
  have pos : m.PD (rawBoard X B a c).a := (frame_diag ha m).pd
  rw [(rawBoard X B a c).rank h.toBase hc, pos.delta]
  exact mul_pos (mul_pos (mul_pos hr (Rat.cast_pos.mpr pos.pd.det_pos)) B.m_pos)
    (Finset.prod_pos (fun i _ => Rat.cast_pos.mpr (hc i)))

private lemma board (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (rawBoard X B a c).ForMean m K :=
  ⟨⟨_, h⟩, (frame_diag ha m).pd, hc, rfl⟩

end

variable [MeanAPI] [Nonempty (Fin d)] {l : ℝ} (hl : B.band.upper ≤ l)
include hl

private def Ok (X : PacketSys S E (Fin d)) (B : Box) (l e : ℝ) : Prop :=
  ∀ (a c : Fin d → ℚ), (∀ i, 0 < a i) → (∀ i, 0 < c i) →
    ∀ σ : Label d, 0 < e → (∀ i, e < limit B (a i) (c i)) →
      (rawBoard X B a c).obj.DGood ((rawBoard X B a c).cone Col.axis id σ l e)

private lemma ok : ∀ᵐ e ∂volume, Ok X B l e := by
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun ha => ae_all_iff.mpr fun hc =>
    ae_all_iff.mpr fun σ => ?_
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => limit B (a i) (c i)
  have lo := limit_pos (B := B) (ha i) (hc i)
  have mean := (board B h ha hc).cone (frame_diag ha m) Function.injective_id σ
    hl lo le_rfl (fun j => (hi j).trans (crit X B a c ha hc j))
  refine ((ae_restrict_iff' measurableSet_Ioo).mp mean.ae_dgood).mono ?_
  intro e good pos small
  exact good ⟨by rwa [sub_self], small i⟩

variable [BoardAPI] (hr : 0 < r)
include hr

private lemma pick {a c : ℚ} {x D F : ℝ}
    (hle : D ≤ x) (hx : x ≤ limit B a c)
    {Z : S.A.Bundle} {z : ℝ → Z.DCut} (mean : MeanBound Z z x D (meanMul E K) F) :
    ∃ g : Gate B, g.l = l ∧ g.e ∈ Ioo (x - D) x ∧ g.Fits a c ∧ GoodGate X g ∧
      Z.cost (z g.e) ≤ (Z.rank * meanMul E K * F : ℝ) := by
  obtain ⟨e, he, ok, bd⟩ := mean.exists_good (ae_restrict_of_ae (ok B h hl))
  obtain ⟨g, rfl, rfl, fits⟩ := Gate.exists_fit hl
    ((sub_nonneg.mpr hle).trans_lt he.1) (he.2.trans_le hx)
  refine ⟨g, rfl, he, fits, ?_, bd⟩
  intro a c above
  refine ⟨rank B h hr above.v_pos above.h_pos, fun σ => ?_⟩
  rw [raw_cut]
  exact ok a c above.v_pos above.h_pos σ g.pos above.eighth

omit hl
variable {pr : Set Nat.Primes} {G : Arena S.A pr d}
  {ε C : ℝ} {a c : ℚ} (ha : 0 < a) (hc : 0 < c)
  (ht : Trading X G a c ε) (hC : 2 * meanMul E K ≤ C)
include ha hc ht hC

private lemma single (hd : d = 1) : G.Single a c ε C := by
  intro B σ l D x hl hD hle hx
  let a₀ := fun _ : Fin d => a
  let c₀ := fun _ : Fin d => c
  let T := rawBoard X B a₀ c₀
  have ha₀ : ∀ i, 0 < a₀ i := fun _ => ha
  have hc₀ : ∀ i, 0 < c₀ i := fun _ => hc
  have mean := (board B h ha₀ hc₀).cone (frame_diag ha₀ m) Function.injective_id σ hl
    hD hle (fun i => hx.trans (crit X B a₀ c₀ ha₀ hc₀ i))
  have ef : (∑ i, (T.c (id i) : ℝ)) = c := by
    change (∑ _i : Fin d, (c : ℝ)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, one_smul]
  have one : powerFee B d a c D c = singleFee B a c D := by rw [hd, powerFee_one]
  rw [ef, fee B ha, one] at mean
  obtain ⟨g, rfl, he, fits, ok, bd⟩ := pick B h hl hr hle hx mean
  have tr := ht B g fits ok a c (Gain.refl ha hc)
  rw [← raw_cut] at bd
  change (raw X B a₀ c₀ g).obj.cost _ ≤ _ at bd
  rw [(tr.src.good σ).cost_eq, WithTop.coe_le_coe] at bd
  exact ⟨g.e, he, tr.tgt.good σ,
    sold tr.src.rank_pos tr.tgt.rank_pos (meanMul_pos E K) mean.nonneg hC bd
      (tr.fee_le σ)⟩

private lemma cheap :
    G.Cheap a c ε C
      (fun c' => horizObj S.coord (fun _ : Fin d => c'))
      (fun c' i g => horizPkt S.coord E (fun _ => c') i g) := by
  intro B τ _ σ L k l D x a' c' F n rank good hl hD hle hx gain hF stat
  obtain ⟨ha',hc'⟩ := gain.pos B.band.lower_pos ha hc
  let a₀ := fun _ : Fin d => a'
  let c₀ := fun _ : Fin d => c'
  have ha₀ : ∀ i, 0 < a₀ i := fun _ => ha'
  have hc₀ : ∀ i, 0 < c₀ i := fun _ => hc'
  have hx' := hx.trans (gain_limit gain)
  have mean := (board B h ha₀ hc₀).tested (frame_diag ha₀ m) Function.injective_id n σ k
    hl hD hle (fun i => hx'.trans (crit X B a₀ c₀ ha₀ hc₀ i)) hF stat
  rw [fee B ha'] at mean
  obtain ⟨g, rfl, he, fits, ok, bd⟩ := pick B h hl hr hle hx mean
  have tr := ht B g fits ok a' c' gain
  let t : Stock.Trial S.A (Label d) := ⟨τ, σ, L, k, rank, n, good⟩
  simp only [← raw_cut] at bd
  change ((raw X B a₀ c₀ g).obj ⊗ᵦ t.K).cost ((raw X B a₀ c₀ g).tested t) ≤ _ at bd
  rw [(tr.src.tested_good t).cost_eq, WithTop.coe_le_coe] at bd
  exact ⟨g.e, he, fun j => tr.tgt.good (σ j), tr.tgt.tested_good t,
    sold (tr.src.tested_rank_pos t) (tr.tgt.tested_rank_pos t)
      (meanMul_pos E K) mean.nonneg hC bd (tr.bound t)⟩

end

public theorem auction [RFClosed] [BoardAPI] [MeanAPI] : Auction where
  settle {_ _ _ d _ _ _ _ _ _ _ _ _} h hr hd ha hc ht hC := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact ⟨cheap h hr ha hc ht hC, single h hr ha hc ht hC⟩

end OAI.NumberTheory.BSD.C13.Casting
