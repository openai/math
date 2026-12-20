module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Transfer
import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Build

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05


/-- Observable with uniformly integrable polynomial weights. -/
def Samples.AllPow (S : Samples) {E : Type*} [Norm E] (X : S.Space → E) : Prop :=
  ∀ k : ℕ, S.UI (fun ω => (1 + ‖X ω‖)^k)

/-- Limiting weight with all moments. -/
def OpenProb.AllPow (P : OpenProb) {E : Type*} [Norm E] (X : P.Ω → E) : Prop :=
  ∀ k : ℕ, Integrable (fun ω => (1 + ‖X ω‖)^k) P.μ

universe u
variable {S : Samples.{u}} {P : OpenProb}
variable {E : Type*} [SeminormedAddCommGroup E]

namespace Samples

lemma UI.const_mul {f : S.Space → ℝ} (hf : S.UI f) (c : ℝ) : S.UI (fun ω => c * f ω) := by
  have hn (n : ℕ) : S.UI (fun ω => (n : ℝ) * f ω) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact UI.of_bounded fun _ => le_rfl
    | succ n ih =>
      simp only [Nat.cast_succ, add_mul, one_mul]
      exact ih.add hf
  obtain ⟨n,h⟩ := exists_nat_gt |c|
  refine (hn n).mono fun ω => ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h.le.trans (le_abs_self _)) (abs_nonneg _)

variable {X : S.Space → E}

lemma AllPow.ui (h : S.AllPow X) {f : S.Space → ℝ}
    {B : ℝ} {k : ℕ} (hb : ∀ ω, |f ω| ≤ B * (1 + ‖X ω‖)^k) : S.UI f :=
  ((h k).const_mul B).mono' hb

lemma AllPow.norm_pow (h : S.AllPow X) (k : ℕ) :
    S.UI (fun ω => ‖X ω‖ ^ k) :=
  (h k).mono' fun ω => by
    rw [abs_pow, abs_norm]
    gcongr; exact le_add_of_nonneg_left zero_le_one

lemma AllPow.of_moments (h : ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ,
      ∀ᶠ n in sampleFilter, S.expect (fun ω => ‖X ω‖^k) n ≤ B) :
    S.AllPow X := by
  intro k
  have hnorm : S.UI (fun ω => ‖X ω‖^k) := by
    rcases k with _ | k
    · simp only [pow_zero]; exact UI.of_bounded fun _ => le_rfl
    obtain ⟨B,hb⟩ := h ((k+1)*2) (by omega)
    exact UI.of_sq (C := B) (by simpa only [pow_mul] using hb)
  have h1 : S.UI (fun _ => (1:ℝ)^k) := UI.of_bounded fun _ => le_rfl
  refine ((h1.add hnorm).const_mul (2^(k-1))).mono' (fun ω => ?_)
  rw [abs_of_nonneg (by positivity)]
  exact add_pow_le zero_le_one (norm_nonneg _) k

lemma AllPow.exists_realizes [ProperSpace E] (h : S.AllPow X) :
    ∃ (P : OpenProb.{u}) (L : Loeb S P) (Y : P.Ω → E), L.Realizes X Y := by
  obtain ⟨C,hc⟩ := (h.norm_pow 1).bounded_expect
  simp only [pow_one, abs_norm] at hc
  obtain ⟨P,L,hb⟩ := Loeb.exists_bounded S _ (fun _ => norm_nonneg _) hc
  have hf (ω : P.Ω) : ∃ x, Tendsto X (L.point ω) (𝓝 x) := by
    obtain ⟨K,hK⟩ := hb ω
    have hh : Metric.closedBall (0:E) K ∈ (L.point ω).map X := by
      change ∀ᶠ w in (L.point ω).toFilter, X w ∈ Metric.closedBall 0 K
      simpa using hK
    obtain ⟨x,-,hx⟩ := (isCompact_closedBall (0:E) K).ultrafilter_le_nhds
      ((L.point ω).map X) (le_principal_iff.mpr hh)
    exact ⟨x,hx⟩
  choose Y hY using hf
  exact ⟨P,L,Y,hY⟩

end Samples

lemma Loeb.Realizes.allPow {X : S.Space → E} {Y : P.Ω → E} {L : Loeb S P}
    (hr : L.Realizes X Y) (h : S.AllPow X) : P.AllPow Y :=
  fun k => (hr.comp (fun x => (1 + ‖x‖)^k) (by fun_prop)).integrable (h k)

namespace OpenProb
variable {X : P.Ω → E}

lemma AllPow.integrable (h : P.AllPow X) {f : P.Ω → ℝ}
    (hm : AEStronglyMeasurable f P.μ)
    {B : ℝ} {k : ℕ} (hb : ∀ ω, |f ω| ≤ B * (1 + ‖X ω‖)^k) :
    Integrable f P.μ :=
  ((h k).const_mul B).mono' hm (.of_forall hb)

lemma AllPow.norm_pow (h : P.AllPow X) (k : ℕ) :
    Integrable (fun ω => ‖X ω‖ ^ k) P.μ := by
  refine (h k).mono' ?_ (.of_forall fun ω => ?_)
  · have hm := (h 1).1.sub (aestronglyMeasurable_const (b := (1:ℝ)))
    have hm' : AEStronglyMeasurable (fun ω => ‖X ω‖) P.μ := by
      simpa [Pi.sub_def] using hm
    exact hm'.pow k
  rw [_root_.norm_pow, norm_norm]
  gcongr; exact le_add_of_nonneg_left zero_le_one

end OpenProb
end OAI.NumberTheory.BSD.C05
