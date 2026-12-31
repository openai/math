module

public import Mathlib.Order.Filter.AtTopBot.Basic

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.T
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Pad

/-!
# Lens coefficients

Late representatives and insertion at a single channel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

open DC Filter

variable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]

/-- Tuple insertion (`flash` as a linear map). -/
def burst (n : ℕ) : (Dot n → M) →ₗ[R] T R M := (flash R M n).f

lemma flash_f (n) : (flash R M n).f = burst R M n := rfl

lemma burst_inj (n) : Function.Injective (burst R M n) := flash_inj ..

lemma burst_step (n) (x) :
    burst R M (n+1) ((step R M n).f x) = burst R M n x := flash_step ..

lemma d_burst (n) (x) :
    (T R M).d (burst R M n x) = burst R M n (delta R M n x) := (flash ..).d_f _

lemma p_burst (n) (k) (x) :
    (T R M).p k (burst R M n x) = burst R M n (project R M n k x) := (flash ..).p_f _ _

variable {n : ℕ}

/-- Single channel insertion. -/
def tap (i : Dot n) : M →ₗ[R] T R M :=
  (burst R M n).comp (LinearMap.single R (fun _ => M) i)

/-- Section insertion. -/
def eta : M →ₗ[R] T R M := tap R M .root

lemma burst_single (i : Dot n) (x) :
    burst R M n (Pi.single i x) = tap R M i x := rfl

lemma tap_root : tap R M .root = eta R M := rfl

lemma tap_inj (i : Dot n) : Function.Injective (tap R M i) := by
  intro x y e
  rw [←burst_single, ←burst_single] at e
  simpa using congrFun (burst_inj _ _ _ e) i

lemma eta_inj : Function.Injective (eta R M) := tap_inj ..

lemma burst_taps (n) (x) : burst R M n x = ∑ i, tap R M i (x i) := by
  simp only [←burst_single, ←map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

lemma tap_fork (i : Dot n) (x) : tap R M i x = tap R M i.l x + tap R M i.r x := by
  rw [←burst_single,←burst_single,←burst_single,←map_add,←burst_step]
  congr 1
  funext j; cases j <;> simp [Pi.single_apply]

lemma burst_seed (n) (x) : burst R M n (seed n R M x) = eta R M x := by
  induction n with
  | zero =>
    rw [←tap_root,←burst_single]; congr 1
    funext i; cases i; simp [seed,Dot.wt]
  | succ n ih => rw [←step_seed,burst_step,ih]

variable {R M}

lemma burst_exists (x : T R M) : ∃ n y, burst R M n y = x := flash_exists x

lemma burst_late (x : T R M) : ∀ᶠ n in atTop, ∃ y, burst R M n y = x := by
  obtain ⟨n,h⟩ := burst_exists x
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    obtain ⟨y,rfl⟩ := ih; exact ⟨_,burst_step ..⟩

lemma eta_sections (x : T R M) :
    ((T R M).p 0 x = x ∧ (T R M).d x = 0) ↔ ∃ y, eta R M y = x := by
  obtain ⟨n,v,rfl⟩ := burst_exists x
  rw [p_burst,d_burst,(burst_inj ..).eq_iff,(burst R M n).map_eq_zero_iff (burst_inj ..)]
  rw [←p_stage,←d_stage, seed_cycle_iff]
  exact exists_congr fun y => by rw [←burst_seed _ _ n,(burst_inj ..).eq_iff]

lemma p_neg (x : T R M) {k} (hk : k < 0) : (T R M).p k x = 0 := by
  obtain ⟨n,v,rfl⟩ := burst_exists x
  rw [p_burst,←map_zero (burst R M n)]
  congr 1; funext i; rw [project_apply,ite_eq_right (by omega)]
  rfl

lemma desc_burst {C : DC R} (f : ∀ n, stage R M n ⟶d C)
    (h : ∀ n x, (f (n+1)).f ((step R M n).f x) = (f n).f x)
    (n) (x) : (desc f h).f (burst R M n x) = (f n).f x := desc_flash ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
