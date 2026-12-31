module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.Count
import OAI.NumberTheory.Langlands.Tensor.Calc

/-! # Ordinary scores of a directed price

On every powered box the scores are bounded below by any box minimum;
this gives the upper bound for the ordinary score. Conversely, summing
over the sectors of a high power costs only logarithmically more than
the highest scored sector in the directed price; that sector contributes
to the ordinary score since its total local score is constant.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price

open scoped Ac
open Tensor (Format Tariff)

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
  {p : Price C H} {good : C → Prop} (hp : p.Law good)
  {L K : Type} [Finite L] [Finite K]
  {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s : L → ℝ} {t : K → ℝ}

namespace Law
include hp

private theorem reidx (hs : F.LocalSum s) (a : L → ℚ) (b : K → ℚ)
    (e : L ≃ K) (hg : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (ht : ∀ i, t (e i) = s i) (h : ∀ i, b (e i) = a i) :
    p.quoteRat F s a = p.quoteRat G t b :=
  (hp.reindex (allowed_quoteRat hs a) e hg ht
    (g := fun i => b i • aid (tUnit C)) (fun i => by rw [h])).symm

variable (F) in
private abbrev powFmt (ι : Type) [Finite ι] := Format.pi (fun _ : ι => F)

private abbrev powS (s : L → ℝ) (ι : Type) (j : ι → L) := ∑ᶠ i, s (j i)
private abbrev powA (a : L → ℚ) (ι : Type) (j : ι → L) := ∏ᶠ i, a (j i)

omit [Zero H] [Finite L] hp in
private theorem powLS (hs : F.LocalSum s) (ι : Type) [Finite ι] :
    (powFmt F ι).LocalSum (powS s ι) := .pi (fun _ => hs)

private theorem powerFin (hs : F.LocalSum s) (a : L → ℚ) (n : ℕ) :
    p.quoteRat (powFmt F (Fin n)) (powS s _) (powA a _) = n • p.quoteRat F s a := by
  induction n with
  | zero =>
      rw [zero_smul, ← hp.unit]
      have h : p.quoteRat .triv (0 : Unit → ℝ) (fun _ => 1) = p.scalar (aid (tUnit C)) := by
        unfold quoteRat
        simp only [one_smul]
      rw [← h]
      apply reidx hp (powLS hs _) _ _ (Equiv.ofUnique _ _)
      · simp [powFmt]
      · simp [powS, finsum_eq_sum_of_fintype]
      · simp [powA, finprod_eq_prod_of_fintype]
  | succ n ih =>
      rw [succ_nsmul', ← ih, ← hp.quoteRat_prod hs (powLS hs _)]
      apply reidx hp (powLS hs _) _ _ (Fin.consEquiv (fun _ => L)).symm
      · intro x i j
        change (_ ∧ ∀ k : Fin n, F.eqAt x (i k.succ) (j k.succ)) ↔ ∀ k, F.eqAt x (i k) (j k)
        rw [Fin.forall_fin_succ]
        rfl
      · intro i
        simp only [powS, finsum_eq_sum_of_fintype]
        rw [Fin.sum_univ_succ]
        rfl
      · intro i
        simp only [powA, finprod_eq_prod_of_fintype]
        rw [Fin.prod_univ_succ]
        rfl

private theorem power (hs : F.LocalSum s) (a : L → ℚ) (ι : Type) [Finite ι] :
    p.quoteRat (powFmt F ι) (powS s _) (powA a _) = ↑(Nat.card ι) * p.quoteRat F s a := by
  let e := Finite.equivFin ι
  rw [Tensor.nat_mul_price, ← powerFin hp hs]
  apply reidx hp (powLS hs _) _ _ (e.arrowCongr (Equiv.refl _))
  · intro x i j
    change _ ↔ ∀ k, F.eqAt x (i k) (j k)
    symm
    exact e.symm.surjective.forall
  · exact fun i => finsum_comp_equiv (f := fun k => s (i k)) e.symm
  · exact fun i => finprod_comp_equiv (f := fun k => a (i k)) e.symm

private theorem const (F : Format (H × ℝ) L) (a : L → ℚ) (c : ℝ) :
    p.quoteRat F (fun _ => c) a = p.ordinary.eval F a + c := by
  rw [hp.ordinary_eval]
  simpa only [zero_add] using! hp.shift (allowed_quoteRat (F := F) (.const 0) a) c

private theorem mask (hs : F.LocalSum s) (a : L → ℚ) {P} (hP : F.IsBox P)
    (c : ℝ) (hc : ∀ i ∈ P, c ≤ s i) :
    p.ordinary.eval F (P.indicator a) + c ≤ p.quoteRat F s a := by
  classical
  let r i := if i ∈ P then some i else none
  have e : (fun i => P.indicator a i • aid (tUnit C)) =
      eraseSum r (fun i => a i • aid (tUnit C)) := by
    funext i
    by_cases hi : i ∈ P
    · rw [Set.indicator_of_mem hi]
      symm; apply eraseSum_eq_single i (by simp [r, hi])
      intro j hj ne
      dsimp [r] at hj
      split at hj <;> cases hj
      exact (ne rfl).elim
    · rw [Set.indicator_of_notMem hi, zero_smul]
      symm
      apply eraseSum_zero
      simp only [r]
      intro j hj
      split at hj <;> cases hj
      exact (hi ‹_›).elim
  rw [← const hp, quoteRat, e]
  apply hp.erase_le (allowed_quoteRat hs a) _ _ (.const c)
  · intro i _ k hik
    dsimp [r] at hik
    split at hik <;> cases hik
    exact hc i ‹_›
  constructor
  · intro i _ hi
    simp [r] at hi
    obtain ⟨x, hx⟩ := not_forall.mp (mt (hP i) hi)
    exact ⟨x, fun j _ hij => ite_eq_right (fun hj => hx ⟨j,hj,hij⟩)⟩
  · intro i j _ _ k l hik hjl
    dsimp [r] at hik hjl
    split at hik <;> cases hik
    split at hjl <;> cases hjl
    exact fun _ h => h

private theorem upper (hs : F.LocalSum s) (a : L → ℚ) :
    p.quoteRat F s a ∈ upperBounds (p.ordinary.boxRates F a s) := by
  rintro b ⟨ι, _, _, P, c, hP, hc, h⟩
  have hι : 0 < (↑(Nat.card ι) : WithBot ℝ) := by
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_lt_coe.mpr (Nat.cast_pos.mpr Nat.card_pos)
  rw [← mul_le_mul_iff_right₀ hι, ← power hp hs]
  exact h.trans (mask hp (powLS hs _) _ hP c hc)

variable {ι : Type} [Finite ι] [Nonempty ι]

private theorem lowerBox (hs : F.LocalSum s) (a : L → ℚ) (j : ι → L) :
    p.quoteRat (powFmt F ι) (powS s _) ((F.sector j).indicator (powA a _)) ≤
      ↑(Nat.card ι) * p.ordinary.score F a s := by
  let c := powS s ι j
  let b := (F.sector j).indicator (powA a _)
  let r := p.ordinary.eval (powFmt F ι) b + (c : WithBot ℝ)
  refine le_trans (b := r) ?_ ?_
  · unfold r
    rw [← const hp]
    apply hp.relax (allowed_quoteRat (.const c) b) (powLS hs ι) (fun _ _ _ _ _ h => h)
    intro k hk
    apply le_of_eq
    apply hs.sum_eq
    by_contra he
    exact hk (by simp [b, he])
  · have hi : 0 < (Nat.card ι : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have e : (Nat.card ι : WithBot ℝ) * (↑((Nat.card ι : ℝ)⁻¹) * r) = r := by
      rw [← WithBot.coe_natCast, Tensor.mul_inv_price hi.ne']
    rw [← e]
    apply mul_le_mul_of_nonneg_left
    · exact le_csSup ⟨_, upper hp hs a⟩
        ⟨ι, ‹_›, ‹_›, F.sector j, c, F.sector_isBox j, fun k hk => (hs.sum_eq hk).ge, e.le⟩
    · rw [← WithBot.coe_natCast]
      exact WithBot.coe_le_coe.mpr hi.le

variable (ι) in
private theorem lowerPow (hs : F.LocalSum s) (a : L → ℚ) :
    ↑(Nat.card ι) * p.quoteRat F s a ≤ ↑(Nat.card ι) * p.ordinary.score F a s +
      ↑(p.width F.support * (Nat.card L) * Real.log (Nat.card ι + 1)) := by
  let I := Set.range (F.sector (ι := ι))
  let := Fintype.ofFinite I
  let b (i : I) := i.1.indicator (powA a ι)
  have part : powA a ι = (fun j => ∑ i, b i j) := by
    funext j
    rw [Fintype.sum_eq_single (⟨F.sector j, j, rfl⟩ : I)]
    · simp [b]
    rintro ⟨-,k,rfl⟩ ne
    exact Set.indicator_of_notMem
      (fun hj => ne (Subtype.ext (Format.sector_eq hj).symm)) _
  have on : (powFmt F ι).On F.support :=
    fun _ hx _ _ _ => F.on_support hx _ _
  rw [← power hp hs, part]
  apply (hp.quoteRat_sum_le F.support on (powLS hs ι) b).trans
  have w := hp.width_nonneg F.support
  apply (Tensor.soft_le w (a := ↑(Nat.card ι) * p.ordinary.score F a s) (by
    rintro ⟨-, j, rfl⟩
    exact lowerBox hp hs a j)).trans
  apply add_le_add le_rfl
  apply WithBot.coe_le_coe.mpr
  rw [mul_assoc, ← Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ w
  rcases (Nat.card I).eq_zero_or_pos with e | e
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (one_le_pow₀ (by simp))
  exact Real.log_le_log (Nat.cast_pos.mpr e) (by exact_mod_cast F.card_sector_le ι)

omit hp in
open Filter Topology in
private theorem dropLog {x y : WithBot ℝ} (D : ℝ)
    (h : ∀ n : ℕ, 0 < n → ↑n*x ≤ ↑n*y + ↑(D * Real.log (n+1))) : x ≤ y := by
  cases y with
  | bot => simpa using h 1 Nat.one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x =>
      apply WithBot.coe_le_coe.mpr
      have u : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have v : Tendsto (fun n : ℕ => (x-y + D*Real.log (n+1))/ (n+1)) atTop (𝓝 0) := by
        simpa only [add_div, mul_div_assoc, Function.comp_def, id_eq, mul_zero, add_zero] using
          ((tendsto_const_nhds (x := x-y)).div_atTop u).add
            ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u).const_mul D)
      apply sub_nonpos.mp
      apply ge_of_tendsto v
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn := h n hn
      rw [← WithBot.coe_natCast, ← WithBot.coe_mul, ← WithBot.coe_mul,
        ← WithBot.coe_add, WithBot.coe_le_coe] at hn
      rw [le_div_iff₀ (by positivity : (0:ℝ) < n+1)]
      linarith

/-- The directed price of rational multiples of the unit arrow agrees
with the ordinary scored price (valid scores). -/
public theorem ordinary_score (hs : F.LocalSum s) (a : L → ℚ) :
    p.ordinary.score F a s = p.quoteRat F s a := by
  apply le_antisymm (csSup_le' (upper hp hs a))
  apply dropLog (p.width F.support * Nat.card L)
  intro n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Nat.card_fin] using! lowerPow hp (Fin n) hs a

end Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
