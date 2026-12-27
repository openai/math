module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Compact

/-! Switch (localizer) on the normalized spectrum. Separating pairs
of tests give strict discrepancies off a neighborhood; their powers
and direct sums produce a price difference low away from the center,
while at the center the losses are independently bounded. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Filter Topology

namespace TF

variable [Field K] [Finite P]

section

theorem Normalized.real_diag {F : TF P K} (h : F.Normalized)
    (L : Type) [Finite L] :
    F.real (Ten.diag K (full P) L) = Real.log (Nat.card L) := by
  rw [TF.real_diag,h.2,one_mul]

private theorem offset_pos (P K : Type) [Finite P] [Field K] (r : ℝ) (hr : 0 ≤ r) :
    ∃ u : Ten P K, u.NZ ∧ ∀ F : TF P K, F.Normalized →
      F.real u ≤ r ∧ r - Real.log 2 ≤ F.real u := by
  let n := ⌊r / Real.log 2⌋₊
  refine ⟨(Ten.diag K (full P) Bool)^n, (Ten.diag_nz _ _).pow _, fun F h => ?_⟩
  rw [F.real_pow,h.real_diag]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat]
  refine ⟨(le_div_iff₀ log_two_pos).mp (Nat.floor_le (div_nonneg hr log_two_pos.le)), ?_⟩
  have : r ≤ (n+1 : ℝ) * Real.log 2 :=
    (div_le_iff₀ log_two_pos).mp (Nat.lt_floor_add_one _).le
  linarith

theorem offset (P K : Type) [Finite P] [Field K] (r : ℝ) :
    ∃ u v : Ten P K, u.NZ ∧ v.NZ ∧ ∀ F : TF P K, F.Normalized →
      F.real v - F.real u ≤ r ∧ r - Real.log 2 ≤ F.real v - F.real u := by
  rcases le_total 0 r with h|h
  · obtain ⟨v,hv,e⟩ := offset_pos P K r h
    exact ⟨1,v,Ten.one_nz,hv,fun F h => by simpa [real_one] using e F h⟩
  obtain ⟨u,hu,e⟩ := offset_pos P K (Real.log 2 - r) (sub_nonneg.mpr (h.trans log_two_pos.le))
  refine ⟨u,1,hu,Ten.one_nz,fun F h => ?_⟩
  rw [real_one]
  obtain ⟨ha,hb⟩ := e F h
  constructor <;> linarith

private theorem separate {F G : TF P K} (hne : F ≠ G)
    (hF : F.Normalized) (hG : G.Normalized) (B : ℝ) :
    ∃ a b : Ten P K, a.NZ ∧ b.NZ ∧
      F.real b ≤ F.real a ∧ B < G.real b - G.real a := by
  have test : ∃ t : Ten P K, t.NZ ∧ F.real t ≠ G.real t := by
    by_contra! h
    refine hne (ext fun t => ?_)
    by_cases ht : t.NZ
    · rw [← F.coe_real ht,← G.coe_real ht,h t ht]
    · rw [(F.eq_bot_iff t).mpr ht, (G.eq_bot_iff t).mpr ht]
  obtain ⟨x,y,hx,hy,h⟩ : ∃ x y : Ten P K, x.NZ ∧ y.NZ ∧ F.real y - F.real x < G.real y - G.real x := by
    obtain ⟨t,ht,h⟩ := test
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨1,t,Ten.one_nz,ht,by simpa [real_one]⟩
    · exact ⟨t,1,ht,Ten.one_nz,by simpa [real_one]⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((B + Real.log 2) / ((G.real y - G.real x) - (F.real y - F.real x)))
  replace hn := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  obtain ⟨u,v,hu,hv,e⟩ := offset P K (n*(F.real x - F.real y))
  refine ⟨u*x^n,v*y^n,hu.mul (hx.pow _),hv.mul (hy.pow _),?_,?_⟩
  · rw [F.real_mul hv (hy.pow _),F.real_mul hu (hx.pow _),real_pow,real_pow]
    linarith only [(e F hF).1]
  · rw [G.real_mul hv (hy.pow _),G.real_mul hu (hx.pow _),real_pow,real_pow]
    linarith only [(e G hG).2,hn]

private structure Test (F : TF P K) where
  a : Ten P K
  b : Ten P K
  ha : a.NZ
  hb : b.NZ
  h : F.real b ≤ F.real a

private theorem tests (F : TF P K) (hF : F.Normalized)
    (U : Set (TF P K)) (hU : U ∈ 𝓝 F) (B : ℝ) :
    ∃ n : ℕ, ∃ t : Fin n → Test F, ∀ G : TF P K, G.Normalized → G ∉ U →
      ∃ i, B ≤ G.real (t i).b - G.real (t i).a := by
  let O (t : Test F) := {G : TF P K | B < G.real t.b - G.real t.a}
  have hc := isCompact_normalized.inter_right (isOpen_interior (s := U)).isClosed_compl
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover O
    (fun t => isOpen_lt continuous_const ((continuous_real _).sub (continuous_real _))) (by
      rintro G ⟨hG,h⟩
      obtain ⟨a,b,ha,hb,e,he⟩ := separate (by rintro rfl; exact h (mem_interior_iff_mem_nhds.mpr hU))
        hF hG B
      exact Set.mem_iUnion.mpr ⟨⟨a,b,ha,hb,e⟩,he⟩)
  refine ⟨_, fun i => (Fintype.equivFin s).symm i, fun G hG h => ?_⟩
  obtain ⟨t,ht,e⟩ := Set.mem_iUnion₂.mp (hs (show G ∈ _ from ⟨hG,fun e => h (interior_subset e)⟩))
  exact ⟨Fintype.equivFin s ⟨t,ht⟩, by simpa using (show B < G.real t.b - G.real t.a from e).le⟩

variable [Nonempty P]

theorem real_add_le {a b : Ten P K} (F : TF P K) (ha : a.NZ) (hb : b.NZ) :
    F.real (a+b) ≤ max (F.real a) (F.real b) + F.width (full P) * Real.log 2 := by
  rw [← WithBot.coe_le_coe,F.coe_real ((Ten.add_nz ..).mpr (.inl ha)),
    add, WithBot.coe_add]
  have h := (lse_le (F.width_nonneg (full P))
    (f := fun i : Bool => cond i (F a) (F b))
    (x := ↑(max (F.real a) (F.real b))) (by
      rintro (_|_)
      · simpa only [F.coe_real hb] using! WithBot.coe_le_coe.mpr (le_max_right (F.real a) (F.real b))
      · simpa only [F.coe_real ha] using! WithBot.coe_le_coe.mpr (le_max_left (F.real a) (F.real b))))
  simpa [Nat.card_eq_fintype_card] using h

private theorem penalty (F : TF P K) (hF : F.Normalized)
    (U : Set (TF P K)) (hU : U ∈ 𝓝 F) (B : ℝ) :
    ∃ R : ℝ, ∀ k : ℕ, ∃ c d : Ten P K, c.NZ ∧ d.NZ ∧
      F.real c - F.real d ≤ R ∧
      ∀ G : TF P K, G.Normalized → 0 ≤ G.real c - G.real d ∧
        (G ∉ U → k*B ≤ G.real c - G.real d) := by
  obtain ⟨n,t,h⟩ := tests F hF U hU B
  refine ⟨∑ _ : Fin n, Real.log 2, fun k => ?_⟩
  let a i := (t i).a ^ k
  let b i := (t i).b ^ k
  have ha i : (a i).NZ := (t i).ha.pow _
  have hb i : (b i).NZ := (t i).hb.pow _
  have hc i : (a i + b i).NZ := (Ten.add_nz ..).mpr (.inl (ha i))
  have e (G : TF P K) :
      G.real (Ten.pi fun i => a i + b i) - G.real (Ten.pi a) =
        ∑ i, (G.real (a i + b i) - G.real (a i)) := by
    rw [G.real_pi _ hc, G.real_pi _ ha,Finset.sum_sub_distrib]
    simp only [finsum_eq_sum_of_fintype]
  refine ⟨_,_,(Ten.pi_nz _).mpr hc,(Ten.pi_nz _).mpr ha, ?_, ?_⟩
  · rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    have hm : F.real (b i) ≤ F.real (a i) := by
      rw [real_pow,real_pow]
      exact mul_le_mul_of_nonneg_left (t i).h (by positivity)
    rw [sub_le_iff_le_add']
    simpa [hm,hF.2] using F.real_add_le (ha i) (hb i)
  intro G hG
  rw [e]
  have hn (i) : 0 ≤ G.real (a i + b i) - G.real (a i) :=
    sub_nonneg.mpr (G.real_le (ha i) (hG.1.monotone (Ten.le_add_left ..)))
  refine ⟨Finset.sum_nonneg (fun i _ => hn i),fun hout => ?_⟩
  obtain ⟨i,hi⟩ := h G hG hout
  calc
    (k:ℝ) * B ≤ G.real (b i) - G.real (a i) := by
      rw [real_pow,real_pow,← mul_sub]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ G.real (a i + b i) - G.real (a i) :=
      sub_le_sub (G.real_le (hb i) (hG.1.monotone (Ten.le_add_right ..))) le_rfl
    _ ≤ _ := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

/-- Quantitative localization. At scale `k`, two tensors whose price
difference is bounded by `k*x`, attains it at F up to a fixed loss,
and is even bounded by `k*y` outside the neighborhood. -/
theorem switch_bounded (F : TF P K) (hF : F.Normalized)
    (U : Set (TF P K)) (hU : U ∈ 𝓝 F) (x y : ℝ) :
    ∃ R : ℝ, ∀ k : ℕ, ∃ c d : Ten P K, c.NZ ∧ d.NZ ∧
      k*x - R ≤ F.real d - F.real c ∧
      ∀ G : TF P K, G.Normalized →
        G.real d - G.real c ≤ k*x ∧ (G ∉ U → G.real d - G.real c ≤ k*y) := by
  obtain ⟨R,h⟩ := penalty F hF U hU (x-y)
  refine ⟨R + Real.log 2, fun k => ?_⟩
  obtain ⟨u,v,hu,hv,e⟩ := offset P K (k*x)
  obtain ⟨c,d,hc,hd,h0,h⟩ := h k
  refine ⟨u*c,v*d,hu.mul hc,hv.mul hd,?_,fun G hG => ?_⟩
  · rw [F.real_mul hv hd,F.real_mul hu hc]
    linarith only [(e F hF).2,h0]
  rw [G.real_mul hv hd,G.real_mul hu hc]
  exact ⟨by linarith only [(e G hG).1,(h G hG).1],
    fun hout => by linarith only [(e G hG).1,(h G hG).2 hout]⟩

theorem switch_eventually (F : TF P K) (hF : F.Normalized)
    (U : Set (TF P K)) (hU : U ∈ 𝓝 F) (x y ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ c d : Ten P K, c.NZ ∧ d.NZ ∧
      k*(x-ε) < F.real d - F.real c ∧
      ∀ G : TF P K, G.Normalized →
        G.real d - G.real c ≤ k*x ∧ (G ∉ U → G.real d - G.real c ≤ k*y) := by
  obtain ⟨R,h⟩ := F.switch_bounded hF U hU x y
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (R/ε))] with k hk
  obtain ⟨c,d,hc,hd,h0,h⟩ := h k
  exact ⟨c,d,hc,hd, by linarith only [h0,(div_lt_iff₀ hε).mp hk], h⟩

theorem switch (F : TF P K) (hF : F.Normalized)
    (U : Set (TF P K)) (hU : U ∈ 𝓝 F) (x y ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ c d : Ten P K, c.NZ ∧ d.NZ ∧
      k*(x-ε) < F.real d - F.real c ∧
      ∀ G : TF P K, G.Normalized →
        G.real d - G.real c ≤ k*x ∧ (G ∉ U → G.real d - G.real c ≤ k*y) := by
  exact ((eventually_gt_atTop 0).and (F.switch_eventually hF U hU x y ε hε)).exists

end
end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
