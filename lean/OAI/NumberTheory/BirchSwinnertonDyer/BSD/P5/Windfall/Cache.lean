module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FundLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Note

/-!
# Clearing by a common integer

And the resulting scalar bounds for the sharp plot.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open _root_.CategoryTheory CategoryTheory Real

variable {I : Type}

/-- A polynomial key and moderate height; allows clearing by a common
denominator of controlled size. -/
structure Cached (t : I → ℝ) (z : I → ℤ) : Prop where
  moderate : Moderate t (fun i => z i)
  key : ∃ d : I → ℕ, Poly t (fun i => d i) ∧ ∀ i j, d i = d j → z i = z j

variable {t : I → ℝ} {z : I → ℤ}

lemma Cached.clear (h : Cached t z) :
    ∃ A : Growth, ∀ s, ∃ m : ℕ, 0 < m ∧ m ≤ exp (A s) ∧
      ∀ i, |t i| ≤ s → z i ≠ 0 → z i ∣ (m:ℤ) := by
  obtain ⟨P,hP⟩ := h.moderate.bound
  obtain ⟨d, ⟨K,hK⟩, find⟩ := h.key
  refine ⟨(K+1) * P, fun s => ?_⟩
  have pick (k : ℕ) : ∃ n : ℕ, 0 < n ∧ n ≤ exp (P s) ∧
      ∀ i, d i = k → |t i| ≤ s → z i ≠ 0 → z i ∣ (n:ℤ) := by
    by_cases H : ∃ j, d j = k ∧ |t j| ≤ s ∧ z j ≠ 0
    · obtain ⟨j,rfl,hj,ne⟩ := H
      refine ⟨(z j).natAbs, Int.natAbs_pos.mpr ne, ?_, fun i e _ _ => ?_⟩
      · simpa using (hP j).trans (exp_le_exp.mpr (P.mono hj))
      · rw [find i j e, Int.dvd_natAbs]
    · exact ⟨1, by simp, by simpa using (P.nonneg s),
        fun i e hi ne => (H ⟨i,e,hi,ne⟩).elim⟩
  choose n pos le div using pick
  refine ⟨∏ k ∈ Finset.range (⌊K s⌋₊+1), n k,
    Finset.prod_pos (fun k _ => pos k), ?_, fun i hi ne => ?_⟩
  · rw [Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => le k)).trans ?_
    rw [Finset.prod_const, Finset.card_range, ← exp_nat_mul]
    simp only [Nat.cast_add, Nat.cast_one, Growth.mul_apply, Growth.add_apply, Growth.one_apply]
    gcongr
    exact Nat.floor_le (K.nonneg s)
  · rw [Nat.cast_prod]
    exact (div _ i rfl hi ne).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor (((le_abs_self _).trans (hK i)).trans (K.mono hi))))))

lemma poly_pair_key {a b : I → ℕ}
    (ha : Poly t (fun i => a i)) (hb : Poly t (fun i => b i)) :
    Poly t (fun i => Nat.pair (a i) (b i)) := by
  refine (((ha.max hb).add (.const _ 1)).pow 2).of_le' fun i => ?_
  rw [Nat.abs_cast]
  exact_mod_cast (Nat.pair_lt_max_add_one_sq (a i) (b i)).le

lemma Cached.pair (h : Moderate t (fun i => z i)) {a b : I → ℕ}
    (ha : Poly t (fun i => a i)) (hb : Poly t (fun i => b i))
    (key : ∀ i j, a i = a j → b i = b j → z i = z j) : Cached t z :=
  ⟨h, _, poly_pair_key ha hb, fun i j e => (Nat.pair_eq_pair.mp e).elim (key i j)⟩

universe u

variable {P : Probe.{u}} [P.Saturated] {X : I → Lat P}

lemma Cached.denomTame (h : Cached t z) :
    Lat.DenomTame t (fun i => (z i : ℚ)⁻¹ • 𝟙 (X i)) := by
  obtain ⟨A,hA⟩ := h.clear
  refine ⟨A, fun s _ => ?_⟩
  obtain ⟨m,pos,le,dvd⟩ := hA s
  refine ⟨m,pos,le,fun i hi => ?_⟩
  by_cases ne : z i = 0
  · simp [ne]
  obtain ⟨a,eq⟩ := dvd i hi ne
  have : (m:ℚ) = z i * a := by exact_mod_cast eq
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, this, mul_comm _ (a:ℚ),
    mul_assoc, mul_inv_cancel₀ (by exact_mod_cast ne), mul_one,
    Int.cast_smul_eq_zsmul, ((Lat.integral_id _).zsmul a).denom_eq_zero]
  exact bot_le

namespace Currency

variable {cash : Bool} {b : Budget I}

theorem of_explicit {Y : I → Lat P} {F : ∀ i, X i ⟶ Y i}
    {s : I → ℝ} (hs : Subquad b.u s) (p : ∀ i, price (F i) (s i) 0)
    (d : cash = true → Lat.DenomTame b.u F) : Currency cash b F := by
  refine ⟨?_, .of_subQ ?_, d⟩
  · obtain ⟨A,hA⟩ := hs.poly
    exact ⟨A, fun i h hh => price_mono (p i)
      (((le_abs_self _).trans (hA i)).trans (A.mono (by linarith))) (exp_pos _).le⟩
  · exact fun _ => ⟨_, hs, fun i => price_mono (p i) le_rfl (exp_pos _).le⟩

theorem zsmul_id (h : Subquad b.u (fun i => ell (z i))) :
    Currency cash b (fun i => z i • 𝟙 (X i)) :=
  of_explicit h (fun _ => price_zsmul_id _ _) (fun _ => Lat.DenomTame.id.zsmul _)

theorem inv_smul_id (h : cash = true → Cached b.u z) :
    Currency cash b (fun i => (z i : ℚ)⁻¹ • 𝟙 (X i)) := by
  refine of_explicit (.const _ 0) (fun i => ?_) (fun c => (h c).denomTame)
  change price ((z i : ℚ)⁻¹ • 𝟙 (X i).arch) 0 0
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  refine price_smul (price_id _) _ ?_
  by_cases e : z i = 0
  · simp [e]
  simp
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs e)

end Currency

variable (R : P2.Realization) (cash : Bool) {b : Budget I}

theorem fund_intCast_tame (hz : Subquad b.u (fun i => ell (z i))) :
    (fund R cash).Tame b (fun i => (z i : Metal R)) := by
  rw [fund_tame, terms_iff_currency]
  simp only [map_intCast, End.coeHom_intCast]
  exact .zsmul_id hz

theorem fund_inv_tame (hz : cash = true → Cached b.u z) :
    (fund R cash).Tame b (fun i => algebraMap ℚ (Metal R) ((z i : ℚ)⁻¹)) := by
  rw [fund_tame, terms_iff_currency]
  simp only [ore_algebraMap, R.W.act_algebraMap]
  exact .inv_smul_id hz

theorem fund_rational (b : Budget I) (q : ℚ) :
    (fund R cash).Tame b (fun _ => algebraMap ℚ (Metal R) q) := by
  rw [fund_tame, terms_iff_currency]
  simp only [ore_algebraMap]
  exact .of_scaledTame (R.W.plot_tame_iff.mp (R.W.plot_tame_algebraMap b q))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
