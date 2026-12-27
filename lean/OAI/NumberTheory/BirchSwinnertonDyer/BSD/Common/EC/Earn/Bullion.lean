module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Denominators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Interpolation Filter

open scoped Topology

namespace Earn
variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {U : Office S} {n : ℕ}
variable (t : E.Earn B S U)

def ellval (_ : E.Earn B S U) (n : ℕ) :=
  ‖((ell E).euler.without S).L n‖

def Well (n : ℕ) : Prop :=
  2 ≤ n ∧ (t.index n).HasFiniteSupport

def pay (n : ℕ) :=
  t.ellval n / (t.arch n * factor (t.index n))

lemma raw (hn : 2 ≤ n) :
    RawComputes ((ell E).charge B n) (t.gap n) (t.ellval n) (t.arch n) (t.index n) :=
  (t.called hn).2.2

lemma gap_pos (hn : 2 ≤ n) : 0 < t.gap n := (t.raw hn).c_pos

lemma tendsto_gap : Tendsto t.gap atTop (𝓝 1) :=
  (ell E).ratio_tendsto B t.here

lemma reads {x} (hn : 2 ≤ n) (h : Computes x (t.ellval n) (t.arch n) (t.index n)) :
    t.Well n ∧ t.pay n = x := by
  refine ⟨⟨hn,h.hasFiniteSupport⟩,?_⟩
  rw [pay,← h.eq,mul_assoc,mul_div_cancel_right₀]
  have := factor_pos h.hasFiniteSupport
  have := h.D_pos
  positivity

variable {A : EC ℚ}

lemma pair (s : A.Earn B S U) (hn : 2 ≤ n) :
    Computes (t.gap n / s.gap n) (t.ellval n / s.ellval n)
      (t.arch n / s.arch n) (t.index n - s.index n) := by
  have h := t.raw hn
  rw [charge_ell_eq_given B E A (by omega) t.peer s.peer] at h
  exact h.divide_pair (s.raw hn)

lemma repeats (hn : 2 ≤ n) : RepeatsAt t.ticket n :=
  fun p => t.ticket_step p hn

def Step (n d : ℕ) : Prop :=
  0 < d ∧ ∀ m, ∀ p ∈ U.away, t.ticket (n+d*m) p = t.ticket n p

lemma steps {I : Type*} [Fintype I] {A : I → EC ℚ}
    (t : ∀ i, (A i).Earn B S U) (hn : 2 ≤ n) :
    ∃ d, ∀ i, (t i).Step n d := by
  obtain ⟨d,hd,e⟩ := repeat_many _ (fun i => (t i).repeats hn) U.away
  exact ⟨d,fun i => ⟨hd,fun m => e m i⟩⟩

variable {t} {s : A.Earn B S U}
namespace Well

lemma transfer (h : t.Well n) (s : A.Earn B S U) : s.Well n := by
  refine ⟨h.1,?_⟩
  change ∀ᶠ p in cofinite, s.index n p = 0
  have e : ∀ᶠ p in cofinite, s.index n p - t.index n p = 0 := (s.pair t h.1).hasFiniteSupport
  filter_upwards [e, show ∀ᶠ p in cofinite, t.index n p = 0 from h.2] with p hp hp'
  rwa [hp',sub_zero] at hp

lemma exchange (h : t.Well n) (h' : s.Well n) :
    t.pay n / s.pay n = t.gap n / s.gap n := by
  obtain ⟨r,hp,hv,eq⟩ := (t.pair s h.1).witness
  have H := factor_pos h.2
  have H' := factor_pos h'.2
  have hr : r = factor (t.index n) / factor (s.index n) :=
    eq_of_val hp (div_pos H H') (fun p => by
      rw [hv,padicValRat.div H.ne' H'.ne',factor_val h.2,factor_val h'.2]; rfl)
  rw [pay,pay,div_div_div_comm,mul_div_mul_comm,← eq,hr,Rat.cast_div,mul_assoc,
    mul_div_cancel_right₀]
  have := (t.pair s h.1).D_pos
  exact mul_ne_zero this.ne' (by positivity)

lemma tags (h : t.Well n) : Tags (t.ticket n) (t.pay n) := by
  have Hp := factor_pos h.2
  have H := abs_pos.mpr (E.premium_ne S h.1)
  refine ⟨_,div_pos H Hp, ?_, fun p => ?_⟩
  · have hv : t.ellval n = t.arch n * (↑|E.premium S n| : ℝ) :=
      (t.note n h.1).toSigned.arch_ratio h.1
    have ne : t.arch n ≠ 0 := (t.note n h.1).toSigned.couple_ne h.1
    rw [pay,hv,Rat.cast_div,mul_div_mul_left _ _ ne]
  · rw [padicValRat.div H.ne' Hp.ne',factor_val h.2,ticket]
    rcases abs_choice (E.premium S n) with e|e <;> simp [e]

end Well
end Earn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
