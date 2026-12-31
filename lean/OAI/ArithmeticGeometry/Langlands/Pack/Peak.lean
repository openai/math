module

public import OAI.ArithmeticGeometry.Langlands.Pack.Locale
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Height peak and rate tools
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter Real

variable {p : Nat.Primes} {T : ℝ}

@[simp] theorem tau_one (p : Nat.Primes) : tau p 1 = stamp p := by simp [tau,stamp]

theorem stamp_tau {j : ℕ} (jp : 0 < j) : stamp p ≤ tau p j :=
  le_mul_of_one_le_left (stamp_pos p).le (by exact_mod_cast jp)

theorem source_range (h : p ∈ source T) : InRange (3*T/4) p 1 :=
  ⟨Nat.zero_lt_one,(tau_one _).le.trans (band_bounds h).2⟩

theorem band_range {t : ℝ} (h : p ∈ band t T) : InRange T p 1 :=
  ⟨Nat.zero_lt_one,(tau_one _).le.trans (band_bounds h).2⟩

namespace Scores

def values (h : Seq ℝ) (T : ℝ) : Set ℝ :=
  insert 1 {x | ∃ p j, InRange T p j ∧ h p j = x}

theorem finite (h : Seq ℝ) (T : ℝ) : (values h T).Finite := by
  apply Set.Finite.insert
  apply Set.Finite.subset
    ((((band 0 T).finite_toSet).prod (Set.finite_le_nat ⌊2*T⌋₊)).image
      (fun q : Nat.Primes × ℕ ↦ h q.1 q.2))
  rintro _ ⟨p,j,⟨jp,le⟩,rfl⟩
  refine ⟨(p,j),⟨mem_band.mpr ⟨(stamp_pos _).le,(stamp_tau jp).trans le⟩,?_⟩,rfl⟩
  change j ≤ _
  apply Nat.le_floor
  change (j : ℝ)*stamp p ≤ T at le
  nlinarith [stamp_half p]

end Scores

variable (h : Seq ℝ)

/-- Height peak with baseline 1. -/
def peak (h : Seq ℝ) (T : ℝ) := sSup (Scores.values h T)

theorem peak_one (T : ℝ) : 1 ≤ peak h T :=
  le_csSup (Scores.finite h T).bddAbove (Set.mem_insert _ _)

theorem le_peak {j : ℕ} (hp : InRange T p j) : h p j ≤ peak h T :=
  le_csSup (Scores.finite h T).bddAbove (Or.inr ⟨p,j,hp,rfl⟩)

theorem peak_mono : Monotone (peak h) := by
  intro T S le
  refine csSup_le ⟨_,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl|⟨p,j,hp,rfl⟩)
  · exact peak_one ..
  · exact le_peak _ ⟨hp.1,hp.2.trans le⟩

theorem peak_max (hp : 1 < peak h T) : ∃ p j, InRange T p j ∧ h p j = peak h T :=
  Or.resolve_left (Set.Nonempty.csSup_mem ⟨_,Set.mem_insert _ _⟩ (Scores.finite h T)) hp.ne'

/-- Polynomial growth condition in continuous time. -/
def Poly (B : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ T in atTop, B T ≤ T ^ d

/-- Doubling growth (step 4/3). -/
structure Doubles (B : ℝ → ℝ) : Prop where
  mono : Monotone B
  one : ∀ T, 1 ≤ B T
  step : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, B T ≤ C * B (3*T/4)

/-- Unit-gap induction along the real line. -/
theorem ascend {P : ℝ → Prop} {t : ℝ}
    (step : ∀ x, t ≤ x → (∀ y, t ≤ y → y + 1 ≤ x → P y) → P x) :
    ∀ x, t ≤ x → P x := by
  have aux (n : ℕ) : ∀ x, t ≤ x → x < t+n → P x := by
    induction n with
    | zero => intro x hx h; push_cast at h; exfalso; linarith
    | succ n ih =>
      intro x hx lt
      exact step x hx (fun y hy le ↦ ih y hy (by push_cast at lt; linarith))
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (x-t)
  exact aux n x hx (by linarith)

namespace Doubles

variable {B : ℝ → ℝ}

theorem stretch (d : Doubles B) :
    ∃ e : ℕ, ∀ᶠ T in atTop, ∀ S, T ≤ S → B S ≤ (2*S/T)^e * B T := by
  obtain ⟨C,cp,step⟩ := d.step
  obtain ⟨e,heavy⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 4/3 from by norm_num)
  obtain ⟨T₀,ok⟩ := eventually_atTop.mp step
  refine ⟨e,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 4] with T ht tp
  apply ascend
  intro S hS ih
  apply (ok S (ht.trans hS)).trans
  have tpos : 0 < T := by linarith
  have enough : B (3*S/4) ≤ (2*(3*S/4)/T)^e * B T := by
    rcases le_total T (3*S/4) with g|g
    · exact ih _ g (by linarith)
    · exact (d.mono g).trans (le_mul_of_one_le_left (zero_le_one.trans (d.one _))
        (one_le_pow₀ ((le_div_iff₀ tpos).mpr (by linarith))))
  apply (mul_le_mul heavy.le enough (zero_le_one.trans (d.one _)) (by positivity)).trans
  rw [← mul_assoc,← mul_pow,show 4/3 * (2*(3*S/4)/T) = 2*S/T from by ring]

theorem poly (d : Doubles B) : Poly B := by
  obtain ⟨e,g⟩ := d.stretch
  obtain ⟨x,xp,h⟩ := ((eventually_ge_atTop 2).and g).exists
  refine ⟨e+1,?_⟩
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop (B x)] with T ht he
  apply (h T ht).trans
  rw [pow_succ]
  have xp' : 0 < x := by linarith
  have tp : 0 < T := xp'.trans_le ht
  apply mul_le_mul _ he (zero_le_one.trans (d.one _)) (by positivity)
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ xp').mpr (by nlinarith)) _

end Doubles

variable {I : Type} {U : UFrame I} {T : I → ℝ}

theorem top_iff : Huge (U.cls T) ↔ Tendsto T U.f atTop := by
  constructor
  · intro ht
    exact tendsto_atTop.mpr (fun _ ↦ by growth [ht])
  · intro ht
    refine huge_iff.mpr (fun _ ↦ ?_)
    ultra
    exact ht.eventually (eventually_gt_atTop _)

theorem at_large (ht : Huge (U.cls T)) {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ i in U.f, P (T i) :=
  (top_iff.mp ht).eventually h

theorem omega_huge : Huge (UFrame.omega.cls (fun n ↦ (n:ℝ))) :=
  top_iff.mpr (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)

/-- Witness sequence, constant type so nonemptiness not needed. -/
theorem witness {X : Type*} {P : I → X → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, P i x) : ∃ f : I → X, ∀ᶠ i in U.f, P i (f i) := by
  obtain ⟨_,x,_⟩ := h.exists
  have : Nonempty X := ⟨x⟩
  exact U.eventually_exists.mp h

/-- To prove a uniform positive constant factor exists, contradict strict asymptotic
domination along an ultrafilter. -/
theorem uniform_factor {f g : ℝ → ℝ} (gp : ∀ᶠ t in atTop, 0 < g t)
    (no : ∀ (I : Type) (U : UFrame I) (T : I → ℝ), Huge (U.cls T) →
      U.cls (fun i ↦ g (T i)) ≺ₙ U.cls (fun i ↦ f (T i)) → False) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, f t ≤ C*g t := by
  by_contra! fail
  choose T big gap using fun n : ℕ ↦ frequently_atTop.mp
    (fail (n+1) (by positivity)) n
  have ht : Huge (UFrame.omega.cls T) := by
    growth [omega_huge, Eventually.of_forall (f := UFrame.omega.f) big]
  apply no _ _ _ ht
  growth [omega_huge, at_large ht gp, Eventually.of_forall (f := UFrame.omega.f) gap]

theorem Poly.moderate {f : ℝ → ℝ} (h : Poly f) (fp : ∀ t, 0 ≤ f t)
    (ht : Huge (U.cls T)) : Moderate (U.cls T) (U.cls (fun i ↦ f (T i))) := by
  obtain ⟨d,h⟩ := h
  growth [ht, at_large ht h, Eventually.of_forall (f := U.f) (fun i ↦ fp (T i))]

end OAI.ArithmeticGeometry.Langlands.Pack
