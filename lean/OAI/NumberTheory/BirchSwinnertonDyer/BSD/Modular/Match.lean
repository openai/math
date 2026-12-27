module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Adelic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Newvector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Modularity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.WildAPI

/-!
# Newform; matching conductor and coefficients

From a weak system (cusp form with almost all Euler recurrences)
produce a newform, satisfying recurrences at every prime, a Fricke equation
and newness/minimality criteria. This is simply a normalized holomorphic
`IsNewvector`, via adelic language. We don't need an old/new decomposition
or even a multiplicity-one colimit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

namespace BSD.Modular.Auto

variable {a : Nat.Primes → ℂ} {x : Holo} {N : ℕ} {q : Nat.Primes}

def Holo.coeff (x : Holo) : ℕ → ℂ :=
  qcoef 1 (x 1)

lemma coeff_induction {P : ℕ → Prop} (n : ℕ) (zero : P 0) (one : P 1)
    (step : ∀ (q : Nat.Primes) m, P m → P (m / q) → P (q * m)) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · exact h ▸ zero
    by_cases h' : n = 1
    · exact h' ▸ one
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h'
    have hm : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) hp.one_lt
    rw [← Nat.mul_div_cancel' hpn]
    exact step ⟨p,hp⟩ _ (ih _ hm) (ih _ ((Nat.div_le_self _ _).trans_lt hm))

namespace IsNewvector

lemma cusp (hx : IsNewvector a N x) :
    IsCuspForm (Gamma0 N) 2 (x 1) := by
  have : NeZero N := ⟨hx.pos.ne'⟩
  exact Holo.cusp hx.fixed

lemma series (hx : IsNewvector a N x) : QSeries 1 (x 1) x.coeff :=
  hx.cusp.qseries_one

lemma coeff_hecke (hx : IsNewvector a N x)
    {c : ℂ} (he : Auto.hecke q x = c • x) (n : ℕ) :
    x.coeff (q * n) = c * x.coeff n -
      (if (q : ℕ) ∣ n then (q : ℕ) * x.coeff (n / q) else 0) := by
  have : NeZero N := ⟨hx.pos.ne'⟩
  have h := hx.series.heckeT q
  rw [← Holo.hecke_eval hx.fixed, he, Holo.smul_apply] at h
  rw [eq_sub_iff_add_eq]
  simpa only [mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul] using
    congrFun (h.unique (hx.series.smul c) zero_lt_one) n

lemma coeff_up (hx : IsNewvector a N x)
    {c : ℂ} (he : Auto.up q x = c • x) (n : ℕ) :
    x.coeff (q * n) = c * x.coeff n := by
  have : NeZero N := ⟨hx.pos.ne'⟩
  have h := hx.series.heckeU q
  rw [← Holo.up_eval hx.fixed, he, Holo.smul_apply] at h
  exact congrFun (h.unique (hx.series.smul c) zero_lt_one) n

lemma coeff_zero (hx : IsNewvector a N x) : x.coeff 0 = 0 :=
  (hx.series.vanishes_iff zero_lt_one).mp (by simpa using hx.cusp.vanishing 1)

lemma coeff_one_ne (hx : IsNewvector a N x) : x.coeff 1 ≠ 0 := by
  intro h1
  have hz : x.coeff = 0 := by
    funext n
    change x.coeff n = 0
    induction n using coeff_induction with
    | zero => exact hx.coeff_zero
    | one => exact h1
    | step q m ih ih' =>
      by_cases hq : N.factorization q = 0
      · obtain ⟨c, hc⟩ := hx.hecke q hq
        simp [hx.coeff_hecke hc m, ih, ih']
      · obtain ⟨c, hc⟩ := hx.up (Nat.pos_of_ne_zero hq)
        rw [hx.coeff_up hc, ih, mul_zero]
  exact hx.ne (Holo.fixed_ext hx.fixed .zero (hx.series.ext (by
    rw [hz]
    exact .zero)))

lemma normalize (hx : IsNewvector a N x) :
    ∃ y : Holo, IsNewvector a N y ∧ y.coeff 1 = 1 := by
  let c := (x.coeff 1)⁻¹
  have hy := hx.smul (inv_ne_zero hx.coeff_one_ne)
  refine ⟨_, hy, ?_⟩
  rw [hy.series.unique (hx.series.smul c) zero_lt_one]
  exact inv_mul_cancel₀ hx.coeff_one_ne

lemma rec_ae (hx : IsNewvector a N x) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ,
      x.coeff (q * n) = a q * x.coeff n -
        (if (q : ℕ) ∣ n then (q : ℕ) * x.coeff (n / q) else 0) :=
  hx.ae.mono fun _ h => hx.coeff_hecke h

local notation "𝟚" => (2 : ℤ)

lemma slash_fricke [NeZero N] (hx : IsNewvector a N x) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x 1 ∣[𝟚] frickeQ N = s • x 1 := by
  let g := ratG (frickeQ N)
  have h : g • x = x ∨ g • x = -x := hx.fixed.frickeQ_sign hx.signed
  have e : (g⁻¹ • x) 1 = x 1 ∣[𝟚] frickeQ N := by
    simpa [g] using x.at_rat (frickeQ N)⁻¹
  rw [← e]
  rcases h with h|h
  · exact ⟨1, .inl rfl, by rw [one_smul, show g⁻¹ • x = x by rwa [inv_smul_eq_iff, eq_comm]]⟩
  · exact ⟨-1, .inr rfl, by rw [show g⁻¹ • x = -x by rw [inv_smul_eq_iff]; simp [h]];simp⟩

open Hecke

lemma lower_trace (hx : IsNewvector a N x) (h : 2 ≤ N.factorization q) :
    ∑ i : ZMod q, x 1 ∣[𝟚] GQ.lower (i.val * ((N / q : ℕ) : ℚ)) = 0 := by
  have : NeZero N := ⟨hx.pos.ne'⟩
  have hd : (q : ℕ) ∣ N := dvd_of_factor_pos (by omega)
  let M := N / q
  have : NeZero M := ⟨(Nat.div_pos (Nat.le_of_dvd hx.pos hd) q.property.pos).ne'⟩
  have e : (q.val : ℚ) * (M : ℚ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  have mul (i : ZMod q) :
      frickeQ N * GQ.lower (i.val * (M : ℚ)) =
      uMat q (- (i.val : ℚ)) * frickeQ M := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [frickeQ, GQ.mul_apply, e, -ZMod.natCast_val]
  have hu : U q (x 1) = 0 := by
    rw [← Holo.up_eval hx.fixed, hx.up_zero h, Holo.zero_apply]
  have hu' : ∑ i : ZMod q, x 1 ∣[𝟚] uMat q (- (i.val : ℚ)) = 0 := by
    rw [← hu, U_apply]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun i => ?_
    simpa using slash_uMat_congr (k := 2) q hx.cusp.invariant.period_one
      (x := -(i.val : ℤ)) (y := (-i).val) (by simp)
  apply_fun GQ.slashLinear 𝟚 (frickeQ M) at hu'
  rw [map_sum, map_zero] at hu'
  simp only [GQ.slashLinear_apply, ← SlashAction.slash_mul, ← mul] at hu'
  obtain ⟨s, hs, hs'⟩ := hx.slash_fricke
  simp only [SlashAction.slash_mul, hs'] at hu'
  rcases hs with rfl|rfl <;> simpa [SlashAction.neg_slash] using hu'

end IsNewvector

/-- From a weak modular system. -/
theorem exists_newform {f : ℍ → ℂ} {u : ℕ → ℂ} (hN : 0 < N)
    (hf : IsCuspForm (Gamma0 N) 2 f) (hu : QSeries 1 f u) (hne : u ≠ 0)
    (hrec : ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ,
      u (q * n) = a q * u n - (if (q : ℕ) ∣ n then (q : ℕ) * u (n/q) else 0)) :
    ∃ M : ℕ, M ∣ N ∧ ∃ x : Holo, IsNewvector a M x ∧ x.coeff 1 = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨x, hx, rfl⟩ := Holo.of_cusp hf
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (hu.unique .zero zero_lt_one)
  have ha : AeEigen a x := by
    filter_upwards [hrec, (Level.kZero N).full] with q h hq
    apply Holo.fixed_ext (hx.hecke hq) (hx.smul _)
    rw [Holo.hecke_eval hx, Holo.smul_apply]
    symm
    apply (hu.smul (a q)).ext
    change QSeries 1 _ (fun n => a q * u n)
    simpa [h, mul_ite] using hu.heckeT q
  obtain ⟨M, hd, y, hy⟩ := exists_newvector (fun k hk => @Holo.finite k ⟨hk.ne'⟩)
    (fun _ _ => Holo.central) hN hx ha hx0
  exact ⟨M, hd, hy.normalize⟩

end BSD.Modular.Auto

/-! ## Conclusion

Use weak modularity + exists_newform to get candidate.
The [wild matching theorem](WildAPI.lean) uses
hx.cusp, hx.series, hx.rec_ae, hx.lower_trace.
Small exponents via Euler: use Holo.symbol on candidate; nonzero,
equivariant, Hecke; newAt; up_zero; fricke. Exponent≥3 implies Swan>0.
Thus degree determined for all exponents, conductor matches, and the
candidate satisfies exact recurrences (hx.coeff_hecke, hx.coeff_up).
Hence coefficients E.an. Finish via hx.slash_fricke.
-/

namespace BSD.Modular

open Common Auto

structure Candidate (E : EC ℚ) (N : ℕ) (x : Holo) : Prop extends
    IsNewvector (fun q => E.ap q) N x where
  one : x.coeff 1 = 1

theorem exists_candidate (E : EC ℚ) : ∃ N x, Candidate E N x := by
  obtain ⟨S, a, ha, N, hN, f, hf, hu⟩ := modularity E
  have hne : (fun n => (a n : ℂ)) ≠ 0 := by
    intro h
    simpa [ha.one] using congrFun h 1
  have hs : ∀ᶠ q in cofinite, q ∉ S := S.finite_toSet.compl_mem_cofinite
  obtain ⟨M, _, x, hx, h1⟩ := exists_newform (a := fun q => E.ap q) hN hf hu hne (by
    filter_upwards [E.degree_eventually, hs] with q hq h n
    rw [ha.hecke q h n, (ha.factor q h).unique (E.euler_of_two hq)]
    push_cast
    rfl)
  exact ⟨M, x, hx, h1⟩

namespace Candidate

open Holo

variable {E : EC ℚ} {N : ℕ} {x : Holo} (hx : Candidate E N x) {q : Nat.Primes}
include hx

lemma matched : Matched E (symbol x) where
  nonzero := by simpa using symbol_injective.ne hx.ne
  central := symbol_central.mpr (central hx.fixed)
  eigen := by
    filter_upwards [hx.ae] with q hq
    rw [← symbol_hecke, hq, map_smul, Int.cast_smul_eq_zsmul]

lemma zero (hq : N.factorization q = 0) :
    E.degree q = 2 ∧ hecke q x = (E.ap q : ℂ) • x := by
  obtain ⟨d, e⟩ := hx.matched.spherical (q := q) ((symbol_fixed.mpr hx.fixed).fixedAt
    (by simp [Level.kZero_apply, hq]))
  refine ⟨d, symbol_injective ?_⟩
  rwa [symbol_hecke, map_smul, Int.cast_smul_eq_zsmul]

lemma first (hq : N.factorization q = 1) :
    E.degree q = 1 ∧ up q x = (E.ap q : ℂ) • x := by
  obtain ⟨σ, hσ, e⟩ := hx.fricke q
  rw [hq, fricke_one] at e
  have hs : HereMap q symbol := fun _ _ => symbol_translate ..
  have hs' := hx.newAt hq
  obtain ⟨d,a⟩ := hx.matched.iw_new (hs.newAt hs') (sq_eq_one_iff.mpr hσ) (by
    rw [← symbol_translate, e, map_zsmul])
  refine ⟨d, ?_⟩
  rw [hs'.up_eq, e, a, Int.cast_smul_eq_zsmul, neg_zsmul]

lemma second (hq : N.factorization q = 2) : E.degree q = 0 := by
  obtain ⟨σ, _, e⟩ := hx.fricke q
  rw [hq] at e
  have hs : HereMap q symbol := fun _ _ => symbol_translate ..
  refine hx.matched.second ((symbol_fixed.mpr hx.fixed).fixedAt
    (by simp [Level.kZero_apply, hq])) ?_ (σ := σ) ?_
  · rw [← hs.map_up, hx.up_zero hq.ge, map_zero]
  · rw [← symbol_translate, e, map_zsmul]

lemma wild (q : Nat.Primes) :
    max 2 (N.factorization q : ℝ) = 2 + E.swan q := by
  have : NeZero N := ⟨hx.pos.ne'⟩
  exact wild_match E q hx.cusp hx.series hx.one hx.rec_ae (fun h => hx.lower_trace h.le)

lemma high (hq : 2 ≤ N.factorization q) :
    E.degree q = 0 ∧ up q x = (E.ap q : ℂ) • x := by
  have d : E.degree q = 0 := by
    rcases hq.eq_or_lt with h|h
    · exact hx.second h.symm
    by_contra hd
    have gt : (2 : ℝ) < N.factorization q := by exact_mod_cast h
    have e := hx.wild q
    rw [max_eq_right gt.le, E.swan_eq_zero hd, add_zero] at e
    exact gt.ne' e
  exact ⟨d, by simp [E.ap_of_zero d, hx.up_zero hq]⟩

lemma hasConductor : E.HasConductor N where
  pos := hx.pos
  factorization q := by
    rw [E.conductorExp_eq]
    rcases show N.factorization q = 0 ∨ N.factorization q = 1 ∨ 2 ≤ N.factorization q
        by omega with h|h|h
    · have d := (hx.zero h).1
      rw [E.swan_eq_zero (by omega), d, h]
      norm_num
    · have d := (hx.first h).1
      rw [E.swan_eq_zero (by omega), d, h]
      norm_num
    · rw [(hx.high h).1, Nat.cast_zero, sub_zero, ← hx.wild,
        max_eq_right (by exact_mod_cast h)]

lemma recurrence (q : Nat.Primes) (n : ℕ) :
    x.coeff (q * n) = E.ap q * x.coeff n -
      (if (q : ℕ) ∣ n then E.detCoeff q * x.coeff (n / q) else 0) := by
  unfold EC.detCoeff
  rcases show N.factorization q = 0 ∨ N.factorization q = 1 ∨ 2 ≤ N.factorization q
      by omega with h|h|h
  · simp [(hx.zero h).1, hx.coeff_hecke (hx.zero h).2]
  · simp [(hx.first h).1, hx.coeff_up (hx.first h).2]
  · simp [(hx.high h).1, hx.coeff_up (hx.high h).2]

lemma coeff : x.coeff = fun n => (E.an n : ℂ) := by
  funext n
  induction n using coeff_induction with
  | zero => simp [hx.coeff_zero]
  | one => simp [hx.one]
  | step q m ih ih' =>
    rw [hx.recurrence, E.an_mul, ih, ih']
    push_cast
    rfl

end Candidate

public theorem strong_match (E : EC ℚ) :
    E.HasConductor E.conductor ∧
    ∃ f, IsCuspForm (Gamma0 E.conductor) 2 f ∧ QSeries 1 f (fun n => E.an n) ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        f ∣[(2 : ℤ)] GQ.of 0 (-1) E.conductor 0 (by simpa using E.conductor_pos) = s • f := by
  obtain ⟨N, x, hx⟩ := exists_candidate E
  have eq := hx.hasConductor.eq
  subst N
  have : NeZero E.conductor := ⟨hx.pos.ne'⟩
  exact ⟨hx.hasConductor, _, hx.cusp, hx.coeff ▸ hx.series, hx.slash_fricke⟩

public theorem conductor_dvd_aux {N : ℕ} {f : ℍ → ℂ} {u : ℕ → ℂ} (E : EC ℚ)
    (hN : 0 < N) (hf : IsCuspForm (Gamma0 N) 2 f) (hu : QSeries 1 f u) (hne : u ≠ 0)
    (hrec : ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ,
      u (q * n) = (E.ap q : ℂ) * u n - (if (q : ℕ) ∣ n then (q : ℕ) * u (n/q) else 0)) :
    E.conductor ∣ N := by
  obtain ⟨M, hd, x, hx, h1⟩ := exists_newform (a := fun q => E.ap q) hN hf hu hne hrec
  have eq := (show Candidate E M x from ⟨hx, h1⟩).hasConductor.eq
  subst M
  exact hd

end BSD.Modular

end OAI.NumberTheory.BirchSwinnertonDyer
