module

public import OAI.NumberTheory.BSD.C04.Small.OrbitBound
import OAI.NumberTheory.ShaFiniteness.Section.Pencil
import OAI.NumberTheory.ShaFiniteness.Section.Monomials
import OAI.NumberTheory.ShaFiniteness.Green.Height

noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Module Real
open scoped Pointwise

/-- Common numerical recurrence for unary and matrix widths. Reduce
from n to n−2m², choosing the largest m with 4m²<n. This keeps positive
width left over after subtracting a second time; the log cost paid at
each such step is uniformly bounded. -/
public lemma pencil_recurrence (P : ℕ → ℝ → Prop)
    (mono : ∀ n A B, A ≤ B → P n A → P n B)
    (C : ℝ) (hC : 0 ≤ C)
    (base : ∀ n, 0 < n → n ≤ 4 → P n C)
    (step : ∀ m n A, 0 < m → m^2 * 2 < n → P n A → P (m^2 * 2 + n) (C + A)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, 0 < n → P n (D * (1 + log n)) := by
  refine ⟨8*C, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 4
    · exact mono _ _ _ (by nlinarith only [hC, log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)])
        (base _ hn small)
    obtain ⟨m,low,high⟩ : ∃ m : ℕ, 4*m^2 < n ∧ n ≤ 4*(m+1)^2 := by
      have ex : ∃ i : ℕ, n ≤ 4*(i+1)^2 := ⟨n, by nlinarith⟩
      refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
      cases e : Nat.find ex with
      | zero => simpa
      | succ i => exact lt_of_not_ge (Nat.find_min ex (show i < _ by omega))
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact small high)
    let k := n - m^2 * 2
    have decomp : m^2 * 2 + k = n := by dsimp [k]; omega
    have hk : m^2 * 2 < k := by omega
    have hpow : 0 < m^2 := by positivity
    have h := step m k _ hm hk (ih k (by omega) (by omega))
    rw [decomp] at h
    refine mono _ _ _ ?_ h
    have hn' : 0 < (n:ℝ) := by positivity
    have hk' : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    have hlow : n ≤ 16*m^2 := by nlinarith
    have drop : (k:ℝ) * 8 ≤ n * 7 := by exact_mod_cast show k*8 ≤ n*7 by omega
    have e := Real.log_le_sub_one_of_pos (div_pos hk' hn')
    rw [Real.log_div hk'.ne' hn'.ne'] at e
    have div : (k:ℝ)/n ≤ 7/8 := (div_le_iff₀ hn').mpr (by linarith)
    have coef : 8*(1+log k)+1 ≤ 8*(1+log n) := by linarith
    linarith only [mul_le_mul_of_nonneg_left coef hC]

namespace UnarySpan

variable (E : Geo)

private def cheap (d : ℕ) (H : ℝ) : Set (Pt → ℂ) :=
  {f | f ∈ Sects E 1 d ∧
    Covariant (fun g => E.auto g) ⊥ f ∧
    (∀ (p : Nat.Primes) (e : Pad p) P, feeS E 1 d (.fin e) f P ≤ 1) ∧
    ∀ g P, feeS E 1 d (.inf g) f P ≤ exp H}

private def Spans (d : ℕ) (H : ℝ) : Prop :=
  Submodule.span ℂ (cheap E d H) = Sects E 1 d

private lemma mono (d : ℕ) (A B : ℝ) (le : A ≤ B) (h : Spans E d A) : Spans E d B := by
  apply le_antisymm (Submodule.span_le.mpr fun _ hf => hf.1)
  rw [← h]
  exact Submodule.span_mono fun _ hf =>
    ⟨hf.1,hf.2.1,hf.2.2.1, fun g P => (hf.2.2.2 g P).trans (exp_le_exp.mpr le)⟩

private lemma cheap_mul (d n : ℕ) (A B : ℝ) :
    cheap E d A * cheap E n B ⊆ cheap E (d+n) (A+B) := by
  rintro _ ⟨f,hf,g,hg,rfl⟩
  refine ⟨Sects.mul hf.1 hg.1, ?_, ?_, ?_⟩
  · intro σ h P
    simp only [Pi.mul_apply,hf.2.1 σ h,hg.2.1 σ h,map_mul]
  · intro p e P
    rw [feeS_mul]
    exact (mul_le_of_le_one_left (feeS_nonneg ..) (hf.2.2.1 p e P)).trans (hg.2.2.1 p e P)
  · intro σ P
    rw [feeS_mul, exp_add]
    exact mul_le_mul (hf.2.2.2 σ P) (hg.2.2.2 σ P) (feeS_nonneg ..) (exp_pos _).le

private lemma cheap_free_pull (m : ℕ) (C : ℝ) (h : Spans E 2 C) (P : Pt) :
    ∃ g ∈ cheap E (m^2*2) C, g P ≠ 0 := by
  obtain ⟨f,hf,ne⟩ := Sects.free_of_span h (by norm_num) (m • P)
  let F := raiseS E 1 2 f
  let d := m^2*2
  have hh : E.T.Sec (1^2*d : ℕ) 0 (fun x => F (m • x)) :=
    ((mem_Sects.mp hf.1).pull_nat m).adjust (by simp [d]) (by simp)
  let g := lowerS E 1 d (fun x => F (m • x))
  have eq (Q : Pt) : g Q =
      f (m • Q) * E.T.lead (m • Q.up) ^ 2 / E.T.lead Q.up ^ d := by
    simp [g, F, lowerS_apply, raiseS_apply]
  have fee (w : World) (Q : Pt) :
      feeS E 1 d w g Q = feeS E 1 2 w f (m • Q) := by
    obtain ⟨x,rfl⟩ := pr_surjective Q
    have e := E.weight_pull w m (1^2*2 : ℕ) 0 x
    rw [← map_nsmul, feeS_pr, feeS_pr, raiseS_lowerS hh]
    simp only [natCast_zsmul] at e
    rw [e]
    simp [d,F]
  refine ⟨g, ⟨Sects_lowerS hh, ?_, fun p e Q => (fee _ Q).trans_le (hf.2.2.1 p e _),
    fun σ Q => (fee _ Q).trans_le (hf.2.2.2 σ _)⟩, by simp [eq, ne]⟩
  intro σ hσ Q
  let x : E.Match σ :=
    ⟨(Q.up, (E.auto σ Q).up), show E.auto σ (pr Q.up) = pr (E.auto σ Q).up by simp⟩
  have e := E.lead_ratio (m • x)
  rw [map_nsmul, map_nsmul, E.ratio_nsmul] at e
  rw [eq, eq, ← map_nsmul, hf.2.1 σ hσ, map_div₀, map_mul, map_pow, map_pow]
  change _ = _ * σ (E.T.lead (m • E.first x)) ^ 2 / σ (E.T.lead (E.first x)) ^ d
  rw [e, E.lead_ratio, mul_pow, ← pow_mul]
  have : E.second x = (E.auto σ Q).up := rfl
  rw [this]
  dsimp only [d]
  mon_eq

private lemma cheap_span :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d, 0 < d → Spans E d (D * (1 + log d)) := by
  obtain ⟨B,hB,h⟩ := cheap_span_Sects E
  have base (n : ℕ) (_hn : 0 < n) (le : n ≤ 4) : Spans E n (B * 4) :=
    mono E _ _ _ (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hB) (h n)
  refine pencil_recurrence _ (mono E) _ (by positivity) base ?_
  intro m n A hm hmn hA
  apply le_antisymm (Submodule.span_le.mpr fun _ hf => hf.1)
  rw [← Sects.pencil_span _ _ _ (cheap_free_pull E m _ (base 2 (by decide) (by decide)))
    hA (by positivity) hmn]
  · exact Submodule.span_mono (cheap_mul ..)
  · exact fun _ hf => hf.1

variable {E} {d : ℕ}

@[expose] public def Lattice (x : Sects E 1 d) : Prop :=
  UnaryShift.Rational x ∧ ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p), supS E d (.fin e) x ≤ 1

public lemma span (E : Geo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d →
      Submodule.span ℂ {x : Sects E 1 d | Lattice x ∧
        supS E d (.inf 1) x ≤ exp (C * (1 + log d))} = ⊤ := by
  obtain ⟨C,hC,h⟩ := cheap_span E
  refine ⟨C,hC,fun d hd => ?_⟩
  apply top_unique
  apply (Submodule.map_le_map_iff_of_injective (Sects E 1 d).subtype_injective _ _).mp
  rw [Submodule.map_subtype_top, Submodule.map_span]
  conv_lhs => rw [← h d hd]
  apply Submodule.span_mono
  intro f hf
  exact ⟨⟨f,hf.1⟩, ⟨⟨fun g => hf.2.1 g (fixes_bot g),
    fun p e => ciSup_le (hf.2.2.1 p e)⟩, ciSup_le (hf.2.2.2 1)⟩, rfl⟩

/-- Torsion avoids the finite zero set. -/
private lemma sample (x : Sects E 1 d) (hne : x ≠ 0) :
    ∃ P, IsOfFinAddOrder P ∧ x.val P ≠ 0 := by
  by_contra! h
  let s := {P | x.val P = 0}
  let : Fintype s := (Sects.finite_zeros x.property (by
    exact fun h => hne (Subtype.ext h))).fintype
  let m := Fintype.card s + 1
  let f (t : Grid m) : s :=
    ⟨t, h _ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m, Nat.succ_pos _, Grid.val_killed _⟩)⟩
  have le := Fintype.card_le_of_injective f
    (fun _ _ e => Subtype.ext (congrArg (fun P : s => P.val) e))
  rw [Grid.card] at le
  dsimp [m] at le
  nlinarith

public lemma arch_lower (x : Sects E 1 d) (hne : x ≠ 0)
    (hq : UnaryShift.Rational x)
    (hfin : ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p) P,
      feeS E 1 d (.fin e) x P ≤ 1)
    {A : ℝ} (hinf : ∀ g P, feeS E 1 d (.inf g) x P ≤ A) :
    1 ≤ A := by
  obtain ⟨P,hP,hx⟩ := sample x hne
  have hp := algebraic_of_tors E hP
  have ha : x.val P ∈ alg :=
    mem_iff_fixed.mpr fun g hg => by rw [← hq g, hp g hg]
  have pos (w : World) : 0 < feeS E 1 d w x P :=
    mul_pos (w.v.pos hx) (pow_pos (green_pos ..) _)
  have le (w : World) :
      log (w.v (x.val P)) + d * log (green E w P) ≤ winf (log A) w := by
    rw [← Real.log_pow, ← Real.log_mul (w.v.pos hx).ne' (pow_pos (green_pos ..) d).ne']
    have le' : log (feeS E 1 d w x P) ≤ winf (log A) w := by
      cases w with
      | inf g => exact Real.log_le_log (pos _) (hinf g P)
      | @fin p e => exact Real.log_nonpos (pos _).le (hfin p e P)
    simpa only [feeS, one_smul] using le'
  have hs := asum_mono
    ((WFinite.log_v ha).add ((WFinite.log_green hp).const_mul d))
    (WFinite.winf _) le
  have ht : asum (fun w => log (green E w P)) = 0 := by
    simpa only [height, neg_eq_zero] using height_tors E hP
  rw [asum_add, asum_log_v ha, asum_const_mul, ht, mul_zero, add_zero, asum_winf] at hs
  exact (Real.log_nonneg_iff ((pos _).trans_le (hinf 1 P))).mp hs

end UnarySpan

end OAI.NumberTheory.BSD.AG
