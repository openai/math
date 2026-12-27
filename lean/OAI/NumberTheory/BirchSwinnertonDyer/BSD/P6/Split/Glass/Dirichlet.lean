module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Token
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass.Cosine
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Analytic token via a Dirichlet character
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass

open BSD.Common Orbit
variable {p : Nat.Primes} {ξ : G p →* ℂˣ} {d : Bool}

/-- Use the level matching parity. -/
@[expose] def Color (ξ : G p →* ℂˣ) (d : Bool) : Prop :=
  (ξ (-1) : ℂ) = if d then -1 else 1

theorem exists_color (ξ : G p →* ℂˣ) : ∃ d, Color ξ d := by
  have h : (ξ (-1) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow]; simp
  rcases sq_eq_one_iff.mp h with h|h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private def ch (ξ : G p →* ℂˣ) (d : Bool) : DirichletCharacter ℂ (N p d) :=
  MulChar.ofUnitHom (ξ.comp (cap p d))

private theorem ch_val (ξ : G p →* ℂˣ) (d : Bool) (t : (ZMod (N p d))ˣ) :
    ch ξ d t = ξ (cap p d t) := by simp [ch]

private theorem ch_even (hc : Color ξ d) : (ch ξ d).Even := by
  change ch ξ d (-1 : (ZMod (N p d))ˣ) = 1
  rw [ch_val, cap_neg_one]
  cases d
  · exact hc
  · simp

private abbrev ψ (ξ : G p →* ℂˣ) := ξ.comp (cut p)

private theorem compat (hc : Color ξ d) (g : GalAbs ℚ) :
    ch ξ d (cycMod ℚ (N p d) g) = ψ ξ g := by
  rw [ch_val, cap_cyc]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, ψ, MonoidHom.comp_apply, cut_apply]
    split
    · rfl
    · rw [← neg_one_mul, map_mul, Units.val_mul,
        show (ξ (-1) : ℂ) = 1 from hc, one_mul]
  · rfl

private theorem ram_p (hne : ξ ≠ 1) :
    ¬ (ratPlace p).inertia ≤ (ψ ξ).ker := by
  intro h
  apply hne
  refine MonoidHom.ext fun a => ?_
  obtain ⟨g, hg, rfl⟩ := cut_inertia p a
  exact h hg

private theorem ψne (hne : ξ ≠ 1) : ψ ξ ≠ 1 := by
  intro h
  exact ram_p hne (by rw [h]; exact fun _ _ => rfl)

private theorem ch_ne (hc : Color ξ d) (hne : ξ ≠ 1) : ch ξ d ≠ 1 := by
  intro h
  apply ψne hne
  refine MonoidHom.ext fun g => Units.ext ?_
  rw [← compat hc g, h, MulChar.one_apply_coe]
  rfl

private theorem ram (hc : Color ξ d) (hne : ξ ≠ 1)
    (ℓ : Nat.Primes) (hl : ℓ.val ∣ N p d) :
    ¬ (ratPlace ℓ).inertia ≤ (ψ ξ).ker := by
  by_cases h : ℓ.val ∣ p.val
  · rw [show ℓ = p from Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.prop p.prop).mp h)]
    exact ram_p hne
  have h' := (ℓ.prop.dvd_mul.mp hl).resolve_left h
  cases d
  · exact (ℓ.prop.not_dvd_one h').elim
  have : ℓ = two := Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.prop two.prop).mp
    (ℓ.prop.dvd_of_dvd_pow (show ℓ.val ∣ 2 ^ 2 from h')))
  subst ℓ
  obtain ⟨g, hg, hg'⟩ := gauss_inertia_two
  intro hh
  have hv : (ξ (cut p g) : ℂ) = 1 := congrArg Units.val (hh hg)
  rw [cut_apply, hg', _root_.ite_eq_right (by decide), cycMod_inertia (ratPlace two) h hg,
    show (ξ (-1) : ℂ) = -1 from hc] at hv
  norm_num at hv

private theorem smooth (ξ : G p →* ℂˣ) : Lisse (ψ ξ) :=
  lisse_comp (cut_openKer p) ξ

private theorem local_eq (hc : Color ξ d) (hne : ξ ≠ 1) (ℓ : Nat.Primes) (s : ℂ) :
    (rep (ψ ξ)).euler.D (ratPlace ℓ) s =
      1 - ch ξ d ℓ.val * (ℓ.val : ℂ) ^ (-s) := by
  by_cases h : ℓ.val ∣ N p d
  · have hu : ¬ IsUnit (ℓ.val : ZMod (N p d)) := by
      rwa [ZMod.isUnit_iff_coprime, ℓ.prop.coprime_iff_not_dvd, not_not]
    rw [MulChar.map_nonunit _ hu, zero_mul, sub_zero]
    exact rep_D_ram (smooth ξ) _ (ram hc hne ℓ h) _
  rw [rep_D_unr (smooth ξ), ← compat hc, cycMod_arithFrob _ h]
  · rfl
  intro g hg
  change ψ ξ g = 1
  apply Units.ext
  rw [← compat hc, cycMod_inertia _ h hg, Units.val_one, map_one]
  rfl

open DirichletCharacter Complex

private theorem Euler_eq (hc : Color ξ d) (hne : ξ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    (rep (ψ ξ)).euler.L s = LFunction (ch ξ d) s := by
  rw [LFunction_eq_LSeries _ hs, ← LSeries_eulerProduct_tprod _ hs]
  exact tprod_congr fun ℓ => congrArg Inv.inv (local_eq hc hne ℓ s)

private theorem packet_eq (hc : Color ξ d) (hne : ξ ≠ 1) :
    packet ℚ (ψ ξ) = completedLFunction (ch ξ d) := by
  refine AnalyticOnNhd.eq_of_eventuallyEq
    (fun _ _ => (packet_differentiable _ _).analyticAt _)
    (fun _ _ => (differentiable_completedLFunction (ch_ne hc hne)).analyticAt _)
    (z₀ := 2) ?_
  filter_upwards [(continuous_re.tendsto 2).eventually
    (lt_mem_nhds (show 1 < re 2 by norm_num))] with s hs
  have he : ψ ξ qbarConj = 1 := by rw [ψ, MonoidHom.comp_apply, cut_conj, map_one]
  rw [packet_rat_even (smooth ξ) (ψne hne) he hs, Euler_eq hc hne hs,
    LFunction_eq_completed_div_gammaFactor _ _ (.inl (ne_zero_of_one_lt_re hs)),
    (ch_even hc).gammaFactor_def,
    mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (one_pos.trans hs))]

@[expose] def ray (p : Nat.Primes) (d : Bool) (t : (ZMod (N p d))ˣ) : ℝ :=
  Real.log ‖qbarComplex (1 - root t)‖

private theorem phase {n : ℕ} [NeZero n] (t : (ZMod n)ˣ) :
    (AddCircle.toCircle (ZMod.toAddCircle t.val) : ℂ) = qbarComplex (root t) := by
  change (ZMod.toCircle t.val : ℂ) = _
  rw [ZMod.toCircle_apply, root, map_pow, bettiRoot_complex, ← exp_nat_mul]
  congr 1
  ring

theorem packet_log (hc : Color ξ d) (hne : ξ ≠ 1) :
    packet ℚ (ξ.comp (cut p)) 0 = -∑ t, (ξ (cap p d t) : ℂ) * ray p d t := by
  have : Fact (1 < N p d) := ⟨N_gt p d⟩
  change packet ℚ (ψ ξ) 0 = _
  rw [packet_eq hc hne, completedLFunction, ZMod.completedLFunction_def_even
    (ch_even hc).to_fun, neg_zero, cpow_zero, one_mul, ← Finset.sum_neg_distrib]
  symm
  refine Fintype.sum_of_injective _ Units.val_injective _ _ ?_ ?_
  · intro t ht
    rw [MulChar.map_nonunit _ ht, zero_mul]
  intro t
  have h : ZMod.toAddCircle t.val ≠ 0 := fun h => t.ne_zero (ZMod.toAddCircle_eq_zero.mp h)
  rw [completed_zero h, phase, ch_val, mul_neg, ray, map_sub, map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass
