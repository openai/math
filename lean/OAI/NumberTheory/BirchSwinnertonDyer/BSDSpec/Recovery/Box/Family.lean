module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Small.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Lens.Digital
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.PrimeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Read

/-!
# Isogeny and uniform thresholds
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Filter
open Complex (I)

theorem identify {M g P Y L R D k β W f} (r : Reads M g P Y L R D k β W f)
    {N} (w : width g N ≤ P) {d} {T U : Target}
    (t : Promise M g Y L R D k β T d) (u : Promise M g Y L R D k β U d)
    (bt : T.Bound N) (bu : U.Bound N) :
    T.A.Isogenous U.A :=
  (primeTest T U g N t.1 u.1 bt bu).mpr (fun p hp _ _ h =>
    r.traces d T U t u p 1 ⟨hp, Or.inl (by exact_mod_cast h.trans w)⟩)

theorem eventually_prior (T : Target) :
    ∀ᶠ Y : ℝ in atTop, Prior T.m 3 Y (2 * log (log Y)) := by
  filter_upwards [near_estimate T.radio zero_lt_one,eventually_ge_atTop (0:ℝ)] with Y h y
  have hh := h Y (by rw [abs_of_nonneg y]; linarith)
  unfold Prior
  rw [← one_add_one_eq_two]
  exact mass_of_bound (fun z => by positivity)
    (fun s => (hh s).trans (div_le_self (exp_pos _).le (by norm_num)))


/-- Uniformize by finite separation. -/
theorem uniform_prior (g N P : ℕ) (w : width g N ≤ P) :
    ∀ᶠ Y : ℝ in atTop, ∀ T : Target, T.g ≤ g → T.Bound N →
      Prior T.m 3 Y (2 * log (log Y)) := by
  let B (p : Fin (P+1)) : ℤ := ⌈2*g*Real.sqrt (p.val:ℝ)⌉
  let V := (p : Fin (P+1)) → Set.Icc (-B p) (B p)
  let matchesVec (T : Target) (v : V) :=
    T.g ≤ g ∧ T.Bound N ∧ ∀ p : Fin (P+1), T.t p 1 = (v p).val
  have rows : ∀ᶠ Y : ℝ in atTop, ∀ (v : V) (T : Target), matchesVec T v →
      Prior T.m 3 Y (2 * log (log Y)) := by
    rw [eventually_all]
    intro v
    by_cases h : ∃ T, matchesVec T v
    · obtain ⟨U,u⟩ := h
      filter_upwards [eventually_prior U] with Y hy T t
      have iso : T.A.Isogenous U.A := by
        refine (primeTest T U g N t.1 u.1 t.2.1 u.2.1).mpr (fun p _ _ _ hp => ?_)
        let i : Fin (P+1) := ⟨p,Nat.lt_succ_of_le (by exact_mod_cast hp.trans w)⟩
        exact (t.2.2 i).trans (u.2.2 i).symm
      rwa [T.m_congr U iso]
    · exact Eventually.of_forall fun _ T t => (h ⟨T,t⟩).elim
  filter_upwards [rows] with Y hy T ht bt
  have sub (p : Fin (P+1)) : T.t p 1 ∈ Set.Icc (-B p) (B p) := by
    have b : |(T.t p 1:ℝ)| ≤ (B p : ℝ) := by
      refine (T.trace_bound _ _).trans ?_
      rw [pow_one]
      refine le_trans ?_ (Int.le_ceil _)
      gcongr
    exact abs_le.mp (by exact_mod_cast b)
  exact hy (fun p => ⟨_,sub p⟩) T ⟨ht,bt,fun _ => rfl⟩

theorem coarse_exists (Y L : ℝ) (l : 0 < L) :
    ∃ y l', Coarse Y L y l' := by
  obtain ⟨y,lo,hi⟩ := exists_rat_btwn (show Y < Y+1 by linarith)
  obtain ⟨t,t1,t2⟩ := exists_rat_btwn (show L/2 < 2*L by linarith)
  exact ⟨y,t,abs_le.mpr ⟨by linarith,by linarith⟩,t1.le,t2.le⟩

public theorem recovery : BoxRecovery where
  prior T _ he := prior_rate T.radio he
  tall := Tall.tall Lens.detectors
  square := Small.square Lens.detectors
  isogeny _ _ _ _ _ _ _ _ _ _ _ r _ w _ _ _ t u := identify r w t u
  family g N η e h := by
    obtain ⟨P,w⟩ := exists_nat_gt (width g N)
    obtain ⟨u,hu⟩ := exists_nat_gt (max (1/η) 10)
    obtain ⟨ue,u10⟩ := max_lt_iff.mp hu
    have ten : 10 ≤ u := by exact_mod_cast u10.le
    have up : (0:ℝ) < u := by linarith
    have loss : 1/(u:ℝ) ≤ η := by
      rw [div_le_iff₀ up,mul_comm]; exact ((div_lt_iff₀ e).mp ue).le
    let C : ℝ := constant 3 P u
    have cp : 0 < C := by
      have : 0 < u := by omega
      unfold C constant scale
      positivity
    refine ⟨2*C, by positivity, ?_⟩
    let x := exp (C ^ 2 * (g + 1))
    filter_upwards [uniform_prior g N P w.le,
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually
        (eventually_ge_atTop (max 2 x))]
      with Y prior hi R k d T U t v b c ft fu
    let Z := log (log Y)
    obtain ⟨z2,zx⟩ := max_le_iff.mp (show max 2 x ≤ Z from hi)
    have zp : 0 < Z := by linarith
    let L := 2 * Z
    have zl : Z ≤ L := by unfold L; linarith
    have lp : 0 < L := zp.trans_le zl
    let r := C * L / log L
    have shrinks : r ≤ R := by
      change C * L / log L ≤ 2*C*Z / log Z
      rw [show 2*C*Z = C*L by unfold L; ring]
      exact div_le_div_of_nonneg_left (by positivity) (log_pos (by linarith))
        (log_le_log zp zl)
    have sub : box Y r r ⊆ box Y R R :=
      fun _ a => ⟨(neg_le_neg shrinks).trans a.1, a.2.trans shrinks⟩
    have noise : k ≤ L ^ (1 - 1/(u:ℝ)) :=
      (rpow_le_rpow zp.le zl (sub_nonneg.mpr h.le)).trans
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    obtain ⟨y,l,co⟩ := coarse_exists Y L lp
    obtain ⟨f,_,hf⟩ := Small.square Lens.detectors
    exact identify (hf 3 g P u Y L ten (zx.trans zl) y l co) w.le
      ⟨t,prior T t b,(ft.narrow sub).mono noise noise⟩
      ⟨v,prior U v c,(fu.narrow sub).mono noise noise⟩ b c

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
