module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Arch

/-!
# Uniform trial recipe for net values

Every flavor uses exactly the same supremum over injective histogram trials.
This is the key to comparing places.
-/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits ScoreSector Filter
open scoped Classical

open Config

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {K : Type} [Field K] {t : ℕ+}
  {J X : Type} [Finite X] {N : Layout J X} {w : X → ℝ}

variable {P : Primer D K} {v : Flavor K} (p : Panel P v t)
  (l : J → D.S.Site) {T : X → K}

omit [Finite X] in
lemma emb_ne {L : Type} [Field L] (σ : K →+* L) :
    σ ∘ T ≠ 0 ↔ T ≠ 0 := by simp [Ne, funext_iff]

omit [Finite X] in
lemma emb_read {L : Type} [Field L] (σ : K →+* L) (d : Trial N) :
    d.read (σ ∘ T) = σ ∘ d.read T := by
  ext; simp [Trial.read]

private lemma sector_bound {W : Finset D.S.Site → ℝ} {av : AbsoluteValue K ℝ}
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W av) (hT : T ≠ 0) (hw : N.IsScore w) {b : ℝ} :
    (p.sector (N.map l) w T).toReal ≤ b ↔
      ∀ d : Trial N, Function.Injective d.word → d.Hist → d.read T ≠ 0 → ∀ a,
        p.real (d.M.map l) (d.read T) + d.score w a ≤ d.len * b := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (p.sector_ne_top _ _ _)
    (p.sector_eq_bot.not.mpr hT)]
  constructor
  · intro h d _ hh hd a
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hd
    have hf := hh.flat hw
    have hy' := (p.mPay_le_sector l hf hy).trans h
    rw [EReal.coe_le_coe_iff, Trial.mPay, div_le_iff₀ d.cast_len_pos] at hy'
    rwa [hf a y, mul_comm]
  · intro h
    refine p.sector_map_le_of_hist N.finite_supp l fun d hh hi a ha => ?_
    rw [EReal.coe_le_coe_iff, Trial.mPay, div_le_iff₀ d.cast_len_pos, mul_comm]
    exact h d hi hh (Function.ne_iff.mpr ⟨a, ha⟩) a

open Aero in
/-- Characterize all upper bounds on net value by trial inequalities. -/
lemma bound (hT : T ≠ 0) (hw : N.IsScore w) {b : ℝ} :
    p.net (N.map l) w T ≤ b ↔
      ∀ d : Trial N, Function.Injective d.word → d.Hist → d.read T ≠ 0 → ∀ a,
        p.cost (d.M.map l) (d.read T) + d.score w a ≤ d.len * b := by
  have ht := (emb_ne (v.emb P.σ₀)).mpr hT
  suffices h : p.net (N.map l) w T ≤ b ↔
      ∀ d : Trial N, Function.Injective d.word → d.Hist →
        d.read (v.emb P.σ₀ ∘ T) ≠ 0 → ∀ a,
        p.price.real (d.M.map l) (d.read (v.emb P.σ₀ ∘ T)) + d.score w a ≤ d.len * b by
    simp only [emb_read, emb_ne] at h
    exact h
  cases v with
  | cold => exact sector_bound l ((Inner.cold P.σ₀).price p.state) ht hw
  | fin v => exact sector_bound l ((Inner.fin v.2).price p.state) ht hw
  | arch σ =>
    constructor
    · intro h d hi hh hd a
      exact le_trans (arch_lower p l ht hw hi hh hd a)
        (mul_le_mul_of_nonneg_left h d.cast_len_pos.le)
    · exact fun h => arch_upper p l ht hw h

variable (pc : Panel P .cold t)

lemma cold_cost (L : Layout D.S.Site X) (T : X → K) :
    pc.cost L T = P.cost L T :=
  pc.cold rfl L (P.σ₀ ∘ T)

lemma cold (hT : T ≠ 0) (hw : N.IsScore w)
    (q : Panel P .cold t) {s : ℝ} (hs : 0 < s) :
    q.net (N.map ((s • ·) ∘ l)) (fun x => s * w x) T =
      s * pc.net (N.map l) w T := by
  apply eq_of_forall_ge_iff
  intro b
  rw [bound q ((s • ·) ∘ l) hT (hw.const_mul s), mul_comm s (pc.net ..), ← le_div_iff₀ hs,
    bound pc l hT hw]
  refine forall_congr' fun d => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => forall_congr' fun a => ?_
  have e : d.score (fun x => s * w x) a = s * d.score w a :=
    (Finset.mul_sum _ _ _).symm
  rw [cold_cost, cold_cost, Layout.map_comp, Primer.cost, Primer.cost, P.hom _ _ hs, e,
    ← mul_add, ← mul_div_assoc, le_div_iff₀ hs, mul_comm s]

/-- For upper comparison, only need a mass estimate on the trials themselves. -/
lemma compare (hT : T ≠ 0) (hw : N.IsScore w) {fee : ℝ}
    (h : ∀ d : Trial N, Function.Injective d.word → d.read T ≠ 0 →
      v.k / t * v.mass (v.emb P.σ₀ ∘ d.read T) ≤ d.len * fee) :
    p.net (N.map l) w T ≤ pc.net (N.map l) w T + fee := by
  rw [bound p l hT hw]
  intro d hi hh hd a
  have h₁ := (bound pc l hT hw).mp le_rfl d hi hh hd a
  rw [cold_cost] at h₁
  rw [Panel.cost, mul_add]
  exact (add_le_add (p.dom _ _) le_rfl).trans (by
    rw [add_right_comm]
    exact add_le_add h₁ (h d hi hd))

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing
