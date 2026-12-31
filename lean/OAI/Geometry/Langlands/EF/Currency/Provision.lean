module

public import OAI.Geometry.Langlands.EF.Currency.Catalog
public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.Currency.Pattern.Amplify
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
Catalog availability.

Provision all amplifiers using a common modulus. For every large v
use a multiple n of the modulus fitting nD ≤ v ≤ n(D+1).
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Filter

/-- Scale for year volume. -/
def pace (v : ℕ) : ℕ := v * (1 + v.log2)

lemma le_pace (v : ℕ) : v ≤ pace v :=
  Nat.le_mul_of_pos_right _ (by omega)

lemma log2_large (C : ℕ) : ∀ᶠ v : ℕ in atTop, C ≤ v.log2 := by
  filter_upwards [eventually_ge_atTop (2^C)] with v hv
  exact not_lt.mp (fun h => (not_lt.mpr hv)
    ((Nat.log2_lt (ne_of_gt (lt_of_lt_of_le (by positivity) hv))).mp h))

variable {k Z : ℕ} {p : Plan k Z}

def Catalog.Available (c : Catalog p) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ v in atTop,
      ∃ n, n * p.D ≤ v ∧ Nonempty (Year c ε n v (K+v.log2) (K * pace v))

private lemma pick {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    ∀ᶠ v : ℕ in atTop, ∃ n, 0 < n ∧ m ∣ n ∧ n * D ≤ v ∧ v ≤ n * (D+1) := by
  have hd := Nat.mul_pos hm hD
  filter_upwards [eventually_ge_atTop (D*(m*D))] with v hv
  let r := v / (m*D)
  have high : D ≤ r := (Nat.le_div_iff_mul_le hd).mpr hv
  refine ⟨r*m, Nat.mul_pos (hD.trans_le high) hm, dvd_mul_left _ _, ?_, ?_⟩
  · rw [mul_assoc]; exact Nat.div_mul_le_self ..
  · rw [mul_add, mul_one, mul_assoc]
    exact (Nat.lt_div_mul_add hd).le.trans
      (Nat.add_le_add_left ((mul_comm ..).le.trans (Nat.mul_le_mul_right _ high)) _)

private def Often (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ m C : ℕ, 0 < m ∧ ∀ n d vol, 0 < n → m ∣ n → C*n < 2^d → C*(n*d) ≤ vol → P n d vol

private lemma Often.and {P Q} (h : Often P) (g : Often Q) :
    Often (fun n d v => P n d v ∧ Q n d v) := by
  obtain ⟨a, A, pa, f⟩ := h
  obtain ⟨b, B, pb, g⟩ := g
  refine ⟨a*b, A+B, Nat.mul_pos pa pb, fun n d v hn hd hc hv => ?_⟩
  rw [add_mul] at hc hv
  exact ⟨f n d v hn (dvd_of_mul_right_dvd hd) (by omega) (by omega),
    g n d v hn (dvd_of_mul_left_dvd hd) (by omega) (by omega)⟩

private lemma Often.all {ι : Type} [Finite ι] {P : ι → ℕ → ℕ → ℕ → Prop}
    (h : ∀ i : ι, Often (P i)) :
    Often (fun n d v => ∀ i, P i n d v) := by
  classical
  have step (s : Finset ι) : Often (fun n d v => ∀ i ∈ s, P i n d v) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, 1, by decide, by simp⟩
    | insert i s _ ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact (h i).and ih
  let := Fintype.ofFinite ι
  simpa using step Finset.univ

private lemma Often.large {P} (h : Often P) {D : ℕ} (hD : 0 < D) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ v in atTop,
      ∃ n, n * D ≤ v ∧ v ≤ n * (D+1) ∧ P n (K+v.log2) (K * pace v) := by
  obtain ⟨m, C, hm, f⟩ := h
  let K := 2*C+2
  refine ⟨K, by unfold K; omega, ?_⟩
  filter_upwards [pick hD hm, log2_large K] with v hp high
  obtain ⟨n, hn, hd, lo, hi⟩ := hp
  have le := (Nat.le_mul_of_pos_right n hD).trans lo
  refine ⟨n, lo, hi, f _ _ _ hn hd ?_ ?_⟩
  · calc C*n ≤ 2^C*n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
         _ < 2^C * 2^(v.log2+1) := Nat.mul_lt_mul_of_pos_left
            (le.trans_lt Nat.lt_log2_self) (by positivity)
         _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold K; omega)
  · refine (Nat.mul_le_mul_left C (Nat.mul_le_mul le
      (show K+v.log2 ≤ 2*(1+v.log2) by omega))).trans ?_
    unfold pace
    rw [mul_left_comm v, ← mul_assoc, mul_comm C]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private lemma Pattern.often {V D J : Type} [Finite V] [Finite D] [Finite J]
    {s : Pattern V D J} (a : s.Amplifies) :
    ∃ U, ∀ ε : ℝ, 0 < ε → Often (fun n d vol =>
      ∀ x, (∀ i, x i ≤ n * s.want i) → Nonempty (s.Expansion U ε n d vol x)) := by
  obtain ⟨U, f⟩ := a
  refine ⟨U, fun ε h => ?_⟩
  obtain ⟨m, C, pm, _, r⟩ := f ε h
  refine ⟨m, C, pm, fun n d vol pn hd hc hv x hx => ?_⟩
  obtain ⟨e⟩ := r n d pn hd hc x hx
  exact ⟨⟨e.gates, e.identity, fun b v => (e.tv b v).mono hv, e.charge⟩⟩

lemma catalog [Compactor.API] (W : World) (tpl : TemplatePrinciple (@W.Has))
    (test : p.first.Test W.Has) : ∃ c : Catalog p, c.Available := by
  obtain ⟨U, base⟩ := Pattern.often (Pattern.amplifies W tpl test)
  choose cap redeemed using fun (h : Span p) (b : p.first.Bin U) =>
    Pattern.often (s := p.redeem h b)
      (Pattern.amplifies W tpl (p.second_test W h.le _ b.coin_cap))
  let c : Catalog p := ⟨U, cap⟩
  refine ⟨c, fun ε pos => ?_⟩
  have freq := (base ε pos).and (Often.all fun h => Often.all fun b => redeemed h b ε pos)
  obtain ⟨K, pk, ev⟩ := freq.large p.D_pos
  refine ⟨K, pk, ?_⟩
  filter_upwards [ev] with v ok
  obtain ⟨n, lo, hi, one, two⟩ := ok
  refine ⟨n, lo, ⟨⟨?_, fun h b => (two h b _ (fun _ => le_rfl)).some⟩⟩⟩
  refine (one _ ?_).some
  have bound w : w*v ≤ n * (w*(p.D+1)) := by
    rw [mul_left_comm n]
    exact Nat.mul_le_mul_left _ hi
  rintro (_|_) <;> exact bound _

end OAI.Geometry.Langlands.EF.Currency
