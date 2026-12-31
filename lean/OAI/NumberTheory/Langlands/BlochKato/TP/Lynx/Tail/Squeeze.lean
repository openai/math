module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic rates: extracting scores

Use limsup over factorials. This builds on `../../Peak/Finite`, but here we will need to squeeze to get equalities,
using windows lower-bounding powered scores.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail

open Analysis.Langlands
open Tensor Price.ScoreProof Peak Filter Topology

private abbrev fac : Filter ℕ := map Nat.factorial atTop

/-- Limsup of the rate `f n / n` along factorials. -/
public def asym (f : ℕ → EReal) : EReal :=
  sInf ((↑) '' {r : ℝ | ∀ᶠ n in fac, f n ≤ ↑((n : ℝ) * r)} : Set EReal)

section
variable {f g : ℕ → EReal}

private theorem upper {r : ℝ} (h : ∀ᶠ n in fac, f n ≤ ↑((n : ℝ) * r)) :
    asym f ≤ r :=
  sInf_le ⟨r, h, rfl⟩

private theorem lower {a : EReal}
    (h : ∀ r : ℝ, (∀ᶠ n in fac, f n ≤ ↑((n : ℝ) * r)) → a ≤ r) :
    a ≤ asym f := by
  apply le_sInf; rintro _ ⟨r, hr, rfl⟩; exact h r hr

public theorem asym_zero : asym (fun _ => 0) = 0 := by
  rw [← EReal.coe_zero]
  refine le_antisymm (upper (by simp)) (lower fun r hr => ?_)
  obtain ⟨n, hn⟩ := (eventually_map.mp hr).exists
  rw [EReal.coe_le_coe_iff] at hn ⊢
  exact nonneg_of_mul_nonneg_right hn (by exact_mod_cast n.factorial_pos)

private theorem asym_bot (h : ∀ n, 0 < n → f n ≤ ⊥) : asym f = ⊥ := by
  by_contra! ne
  obtain ⟨r, -, hr⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr ne)
  exact hr.not_ge (upper (eventually_map.mpr
    (.of_forall fun n => (h _ n.factorial_pos).trans bot_le)))

private theorem shift {δ : ℝ}
    (h : ∀ d > δ, ∀ᶠ n in fac, g n ≤ f n + ↑((n : ℝ) * d)) :
    asym g ≤ asym f + δ := by
  apply (EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))).mp
  refine lower fun r hr => (EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))).mpr ?_
  by_contra! lt
  obtain ⟨s, hrs, hs⟩ := EReal.exists_between_coe_real lt
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hrs
  refine hs.not_ge (upper ?_)
  filter_upwards [hr, h (s-r) (by linarith)] with n hn hg
  exact hg.trans ((add_le_add hn le_rfl).trans_eq
    (by rw [← EReal.coe_add, ← mul_add, add_sub_cancel]))

public theorem asym_shift {δ : ℝ} (h : ∀ n, g n ≤ f n + ↑((n : ℝ) * δ)) :
    asym g ≤ asym f + δ :=
  shift fun _ hd => .of_forall fun n =>
    (h n).trans (add_le_add le_rfl <| EReal.coe_le_coe_iff.mpr <|
      mul_le_mul_of_nonneg_left hd.le (by positivity))

public theorem asym_sublinear {c : ℝ}
    (h : ∀ n, 0 < n → g n ≤ f n + ↑(c * Real.log (2*n))) :
    asym g ≤ asym f := by
  have e : Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n) * (c * 2)) atTop (𝓝 0) := by
    have k := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa using k.mul_const (c * 2)
  rw [← add_zero (asym f), ← EReal.coe_zero]
  refine shift fun d hd => ?_
  apply Eventually.filter_mono (show fac ≤ atTop from
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
  filter_upwards [eventually_gt_atTop 0, e.eventually (gt_mem_nhds hd)] with n hn err
  refine (h n hn).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))
  change Real.log (2 * n) / (2 * n) * (c * 2) < d at err
  field_simp at err
  linarith

private theorem squeeze (q : WithBot ℝ)
    (hi : ∀ n, g n ≤ f n + wExtend (n • q))
    (lo : ∀ d : ℝ, ↑d < q → ∀ᶠ n in fac, f n + ↑((n : ℝ) * d) ≤ g n) :
    asym g = asym f + wExtend q := by
  cases q with
  | bot =>
    rw [wExtend_bot, EReal.add_bot]
    refine asym_bot fun n hn => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [succ_nsmul] using hi (n+1)
  | coe q =>
    rw [wExtend_coe]
    refine le_antisymm (asym_shift fun n => ?_) ?_
    · specialize hi n
      rw [← WithBot.coe_nsmul, nsmul_eq_mul, wExtend_coe] at hi
      exact hi
    apply (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mp
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    refine shift fun d hd => ?_
    filter_upwards [lo (-d) (WithBot.coe_lt_coe.mpr (by linarith))] with n h
    rw [mul_neg, EReal.coe_neg, ← sub_eq_add_neg] at h
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp h

end

variable {X I : Type} [Finite I] {p : Price X ℚ}

public abbrev repTable (F : Table X I) (n : ℕ) := Table.pi fun _ : Fin n => F

/-- Adding scored price to `a` gives an upper bound on `b`; adding
any window cost gives a lower bound. See `asym_squeeze`: bracketing
along all powers leads to equality at asymptotic rates. -/
@[expose] public def Brackets (p : Price X ℚ) (F : Table X I) (t : I → ℚ) (a b : EReal) :=
  b ≤ a + wExtend (F.quote p t) ∧
    ∀ W : Window F.fmt F.s, a + wExtend (cost p t W) ≤ b

private theorem eventually_cost (hp : p.Law .trivial) (F : Table X I) (t : I → ℚ)
    (r : WithBot ℝ) (hr : r < F.quote p t) :
    ∀ᶠ n in fac, ∃ W : Win F.fmt F.s (Fin n), n • r ≤ cost p (tp t) W := by
  have a : ¬ (∀ v ∈ p.boxRates F.fmt t F.s, v ≤ r) := fun h => hr.not_ge (csSup_le' h)
  push Not at a
  obtain ⟨v, hv, lt⟩ := a
  obtain ⟨ι, _, _, W, hW⟩ := rate_rep.mp hv
  refine eventually_map.mpr ((eventually_ge_atTop (Fintype.card ι)).mono fun n hn => ?_)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial Fintype.card_pos hn
  obtain ⟨V, hV⟩ := repeat_win hp W t
    (Fintype.equivOfCardEq (α := Fin k × ι) (β := Fin n.factorial)
      (by simp [hk, mul_comm]))
  refine ⟨V, ?_⟩
  rw [hV, Fintype.card_fin, hk, Nat.mul_comm, mul_smul]
  exact nsmul_le_nsmul_right ((nsmul_le_nsmul_right lt.le _).trans hW) k

public theorem asym_squeeze [ScoreAPI] (hp : p.Law .trivial)
    (F : Table X I) (t : I → ℚ) {f g : ℕ → EReal}
    (h : ∀ n, Brackets p (repTable F n) (tp t) (f n) (g n)) :
    asym g = asym f + wExtend (F.quote p t) := by
  apply squeeze
  · intro n
    have e : (repTable F n).quote p (tp t) = n • F.quote p t := by
      have a := hp.score.pi (fun _ : Fin n => F.fmt) (fun _ => t) (fun _ => F.s) (fun _ => F.valid)
      simpa [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype] using! a
    rw [← e]
    exact (h n).1
  · intro d hd
    filter_upwards [eventually_cost hp F t d hd] with n hn
    obtain ⟨W, le⟩ := hn
    rw [← WithBot.coe_nsmul, nsmul_eq_mul] at le
    exact (add_le_add le_rfl (wExtend_mono le)).trans ((h n).2 W)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail
