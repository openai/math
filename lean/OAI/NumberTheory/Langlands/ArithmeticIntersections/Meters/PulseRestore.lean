module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pulse
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.Digit.Rescale

/-!
# Recovering a pulse by a scalar catalyst
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Digit Real Set

variable {p : Nat.Primes}

lemma periodize_mono {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
    {U V : DShell p D} {a : ℝ}
    (h : ∀ u ∈ Ioc a (a+logP p), U u ≤ V u) :
    periodize a U ≤ periodize a V := by
  intro u
  apply Submodule.span_mono
  rintro _ ⟨q,x,hx,e⟩
  exact ⟨q,x,h _ (toIocMod_mem_Ioc ..) hx,e⟩

local notation "Z" => ZMod (p : ℕ)
local notation "g" => physical p Z

variable [CatalystAPI] {a b h : ℝ}

lemma pulse_cat (w : Band p a b h) (d : Z →+ DepthRing p (b*h))
    (hd : ∃ i, IsUnit (d i)) :
    (g).dSq (pulse p (-log b) (log (b/a)) h) (catalyst a b h d) = 0 := by
  have hb := w.pos.trans w.lt
  have hL : 0 ≤ log (b/a) := log_nonneg ((one_lt_div w.pos).mpr w.lt).le
  have hP : log (b/a) ≤ logP p :=
    log_le_log (div_pos hb w.pos) ((div_le_iff₀ w.pos).mpr w.fits)
  have hp : IsShell (pulse p (-log b) (log (b/a)) h) := pulse_valid hL hP
  have hc := catalyst_shell w d
  have he : pulse p (-log b) (log (b/a)) h ≤ catalyst a b h d := by
    rw [pulse_periodic.eq_period (-log b)]
    apply periodize_mono
    intro u hu

    rw [pulse_eq hu,log_div hb.ne' w.pos.ne',show -log b + (log b - log a) = -log a by ring,
      catalystBand]
    split
    · rename_i h'
      rw [piecewise_eq_of_mem _ _ _ (show u ∈ Ioc _ _ from ⟨hu.1,h'⟩)]
      exact (ReadFacts.between_readLat d (mul_nonneg w.nonneg (exp_pos _).le)).1
    · rename_i h'
      rw [piecewise_eq_of_notMem _ _ _ (fun k => h' k.2)]
      exact le_rfl
  rw [(g).dSq_eq_zero_iff hp hc, (g).rank_eq_cost_sub hp hc ((g).gap_of_le hp hc he),
    pulse_cost hL hP,CatalystFacts.cost_catalyst w hd,sub_self]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
