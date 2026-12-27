module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Newton
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio

/-!
# Basic facts on the recovery target

No appeal to right-half-plane nonvanishing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

open Abelian P5 Filter Sonar BSD.Sonar
open scoped Topology

namespace Target

variable (T U : Target)

theorem constant (p : ℕ) : (T.P p).coeff 0 = 1 := by
  have h := (T.tuned p).coeff
  rw [coeff_toC] at h
  exact_mod_cast h

theorem degree (p : ℕ) : (T.P p).natDegree ≤ 2*T.g :=
  card_eigen (T.constant p) ▸ (T.tuned p).degree

theorem weil (p : ℕ) (z : ℂ) : z ∈ eigen (T.P p) → ‖z‖ ≤ Real.sqrt p :=
  (T.tuned p).norm_le z

theorem toTrace_row (p j : ℕ) :
    toTrace ((List.range ((T.P p).natDegree+1)).map (T.P p).coeff) j = T.t p j := by
  rw [t, ← toTrace_eq (T.constant p) j]
  simp

theorem t_cast (p j : ℕ) : (T.t p j : ℂ) = powers (T.P p) j := by
  rw [← T.toTrace_row, toTrace_eq (T.constant p)]

theorem ofTrace_t (p d : ℕ) (u : ℕ → ℤ) (hd : (T.P p).natDegree ≤ d)
    (hu : ∀ j, 1 ≤ j → j ≤ d → u j = T.t p j) :
    ofTrace d u = (List.range ((T.P p).natDegree+1)).map (T.P p).coeff :=
  ofTrace_eq (T.constant p) d u hd (fun j hj lj => by rw [hu j hj lj, T.t_cast])

theorem P_eq_of_t_eq (p : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ max (2*T.g) (2*U.g) → T.t p j = U.t p j) :
    T.P p = U.P p :=
  poly_eq_of_row_eq ((T.ofTrace_t p _ (T.t p) ((T.degree p).trans (le_max_left ..))
    (fun _ _ _ => rfl)).symm.trans
    (U.ofTrace_t p _ _ ((U.degree p).trans (le_max_right ..)) h))

theorem trace_bound (p j : ℕ) :
    |(T.t p j : ℝ)| ≤ 2*(T.g : ℝ) * Real.sqrt p ^ j := by
  have h := (T.tuned p).norm_jet j
  change ‖powers (T.P p) j‖ ≤ _ at h
  rw [← T.t_cast] at h
  simpa using h

theorem isogenous_of_t
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → T.t p 1 = U.t p 1) : T.A.Isogenous U.A := by
  apply T.isogenous_of_powers
  filter_upwards [h] with p hh hp
  rw [← T.t_cast, ← U.t_cast, hh hp]

theorem t_congr (h : T.A.Isogenous U.A) : T.t = U.t := by
  funext p j; rw [t, t, T.P_congr U h]

theorem D_congr (h : T.A.Isogenous U.A) : T.D = U.D := by
  rw [D, D, T.P_congr U h]

open MeasureTheory in
private theorem vm_congr (h : T.A.Isogenous U.A) : T.v = U.v ∧ T.m = U.m := by
  have me : MeasurableSet initial :=
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  obtain ⟨hv,hm⟩ := U.spectrum.unique T.v T.m
    (fun z => ⟨_, T.spectrum.singularities z⟩) (by
      rw [← T.P_congr U h]
      filter_upwards [ae_restrict_mem me] with z hz
      exact T.spectrum.matches_log hz)
  refine ⟨?_, hm⟩
  funext z
  obtain ⟨f,hf,fz,ef⟩ := T.spectrum.singularities z
  obtain ⟨g,hg,gz,eg⟩ := U.spectrum.singularities z
  rw [← fz, ← gz]
  let l := 𝓝 z ⊓ ae volume
  have : l.NeBot := Filter.inf_neBot_iff.mpr (fun s hs _ ht => by
    have fr : ∃ᵐ w : ℂ, w ∈ s :=
      frequently_ae_iff.mpr (volume.measure_pos_of_mem_nhds hs).ne'
    exact (fr.and_eventually ht).exists)
  refine tendsto_nhds_unique_of_eventuallyEq (l:=l)
    (hf.1.continuousAt.tendsto.mono_left inf_le_left)
    (hg.1.continuousAt.tendsto.mono_left inf_le_left) ?_
  filter_upwards [ef, eg, hv.filter_mono inf_le_right] with w h1 h2 h3
  rw [h1, h2, hm] at h3
  exact add_left_cancel h3

theorem v_congr (h : T.A.Isogenous U.A) : T.v = U.v := (vm_congr T U h).1

theorem m_congr (h : T.A.Isogenous U.A) : T.m = U.m := (vm_congr T U h).2

theorem poles_congr (h : T.A.Isogenous U.A) : T.poles = U.poles := by
  rw [poles, poles, T.spectrum.support, U.spectrum.support, T.m_congr U h]

theorem Q_congr (h : T.A.Isogenous U.A) : Set.EqOn T.Q U.Q T.polesᶜ := by
  intro z hz
  rw [T.spectrum.wirtinger z hz, T.v_congr U h]
  rw [T.poles_congr U h] at hz
  rw [U.spectrum.wirtinger z hz]

theorem B_congr (h : T.A.Isogenous U.A) : T.X.B = U.X.B :=
  Real.log_injOn_pos T.B_pos U.B_pos (by
    rw [← T.spectrum.center.2, ← U.spectrum.center.2, T.v_congr U h])

theorem rank_congr (h : T.A.Isogenous U.A) : T.A.rank = U.A.rank := by
  have : (T.A.rank : ℝ) = U.A.rank := by
    rw [← T.spectrum.center.1, ← U.spectrum.center.1, T.m_congr U h]
  exact_mod_cast this

theorem marks_D : Marks T.D T.m :=
  ⟨T.Q, T.spectrum.extends_derivative.1,
    T.spectrum.extends_derivative.2, T.spectrum.residue⟩

theorem marks : Marks T.A.euler T.m := T.D_eq ▸ T.marks_D

theorem gammaDegree_eq : gammaDegree T.A = T.g := by
  simp [gammaDegree, T.g_eq]

theorem level_congr (h : T.A.Isogenous U.A) (N : ℝ) :
    HasLevel T.A N ↔ HasLevel U.A N := by
  have he : T.A.euler = U.A.euler := by rw [← T.D_eq, ← U.D_eq, T.D_congr U h]
  have hg : gammaDegree T.A = gammaDegree U.A := by
    rw [T.gammaDegree_eq, U.gammaDegree_eq, T.g_congr U h]
  apply exists_congr; intro Λ
  constructor <;> rintro ⟨hp,hm,hl,hr⟩ <;> refine ⟨hp,hm,?_,hr⟩
  · rw [← hg, ← he]; exact hl
  · rw [hg, he]; exact hl

/-- Tone coefficients, indexed by prime numbers. -/
def pitch (p : Nat.Primes) (j : ℕ) : ℂ := T.t p j

theorem has_index : ∃ e : Nat.Primes ≃ FinitePrime ℚ,
    q ∘ e = (↑) ∧ tones T.D ∘ e = T.pitch := by
  obtain ⟨e,he⟩ := rational_primes
  refine ⟨e, funext he, ?_⟩
  funext p j
  change powers (T.P (q (e p))) j = T.t p j
  rw [he, T.t_cast]

theorem radio_D : Radio q (tones T.D) T.m :=
  BSD.Sonar.radio T.av T.euler T.marks_D

theorem radio : Radio (↑) T.pitch T.m := by
  obtain ⟨e,he,ht⟩ := T.has_index
  rw [← he, ← ht]
  exact T.radio_D.reindex e

theorem m_conj : ∀ z, T.m (starRingEnd ℂ z) = T.m z :=
  BSD.Sonar.marks_conj T.av T.euler T.marks_D

theorem played_D : Played T.D := played fun v => T.tuned (q v)

theorem hasSum_Q (z : ℂ) (hz : 1/2 < z.re) :
    HasSum (fun i => atom (↑) T.pitch i * Complex.exp (-z * time (↑) i))
      (T.Q z) := by
  obtain ⟨e,he,ht⟩ := T.has_index
  rw [← he, ← ht, T.spectrum.extends_derivative.2 hz]
  exact (e.prodCongr (Equiv.refl ℕ)).hasSum_iff.mpr
    (T.played_D.derivative T.radio_D.toCarrier z hz)

theorem hasSum_amp (z : ℂ) (hz : 1/2 < z.re) :
    ∃ u : ℂ,
      HasSum (fun i => amp (↑) T.pitch i * Complex.exp (-z * time (↑) i)) u ∧
      Complex.exp (-u) = T.D.L (1+z) := by
  obtain ⟨u,h,hu⟩ := T.played_D z hz
  obtain ⟨e,he,ht⟩ := T.has_index
  rw [← he, ← ht]
  exact ⟨u, (e.prodCongr (Equiv.refl ℕ)).hasSum_iff.mpr h, hu⟩

theorem L_analytic (z : ℂ) (hz : 1/2 < z.re) :
    AnalyticAt ℂ (fun w => T.A.euler.L (1+w)) z := by
  rw [← T.D_eq]
  exact T.outcome.analytic z hz

theorem L_ne_zero (z : ℂ) (hz : 1/2 < z.re) :
    T.A.euler.L (1+z) ≠ 0 := by
  rw [← T.D_eq]
  exact T.outcome.nonvanishing z hz

end Target

theorem founded : Founded where
  targets := exists_target
  unique T U h :=
    ⟨T.g_congr U h, T.rank_congr U h, T.B_congr U h, T.P_congr U h,
      T.poles_congr U h, T.m_congr U h, T.Q_congr U h, T.v_congr U h⟩
  bound := Target.bound
  degree := Target.degree
  constant := Target.constant
  trace := Target.t_cast
  weil := Target.weil

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
