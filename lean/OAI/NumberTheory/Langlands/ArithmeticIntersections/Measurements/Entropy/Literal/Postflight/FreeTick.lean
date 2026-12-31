module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Postflight.Fan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Postflight.Advance

/-!
# Response and deficits upon advancing at a free tick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

namespace Postflight


variable {J L : Type} [Finite J] [Finite L] {A : Stack V L} {a : J → Actor L} {n : ℕ}

namespace FreeTick

variable (h : FreeTick A a n)
include h

lemma fan_uses : Scale.Uses n (fan A a) := by
  intro σ τ e
  funext z
  simp only [fan, Post.send, Post.time, h.uses e, h.clock _ e]

lemma loss {c} (k : Budget A c) (p) :
    Tendsto (fun σ => (fan A a σ (fun _ => σ n)).loss p - (A σ 0).loss p)
      through (𝓝 0) := by
  refine Scale.tendsto_fresh n
    (f := fun σ t => (fan A a σ (fun _ => t)).loss p - (A σ 0).loss p)
    ?_ tendsto_const_nhds ?_
  · intro σ τ e
    simp [h.fan_uses e,h.uses e]
  · exact Eventually.of_forall fun k' => fan_loss h.ready k (fun _ => Nat.cast_nonneg k') p


lemma response (j : J) (d) :
    Tendsto (fun σ =>
        (fan A a σ (pulse j d (σ n))).rate - (fan A a σ (fun _ => σ n)).rate)
      through (𝓝 (d * (a j).e)) := by
  classical
  refine Scale.tendsto_fresh n
    (f := fun σ t => (fan A a σ (pulse j d t)).rate - (fan A a σ (fun _ => t)).rate)
    ?_ tendsto_const_nhds ?_
  · intro σ τ e
    simp [h.fan_uses e]
  have ht : Tendsto (fun t : ℕ => (t : ℝ)) Scale.free atTop :=
    tendsto_natCast_atTop_atTop.mono_left Scale.free_le_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (-d))] with t ht
  change -d ≤ t at ht
  have hpos : ∀ i, 0 ≤ pulse j d t i := fun i => by
    unfold pulse; split <;> linarith
  have cost := (fan_rate h.ready hpos).sub
    (fan_rate h.ready (z := fun _ => ↑t) (fun _ => Nat.cast_nonneg _))
  let := Fintype.ofFinite J
  have sum : (∑ᶠ i, pulse j d t i * (a i).e) = (∑ᶠ i, ↑t * (a i).e) + d * (a j).e := by
    simp [pulse, finsum_eq_sum_of_fintype, add_mul, ite_mul, Finset.sum_add_distrib]
  simpa [sum] using cost

lemma paid {r H c} (k : Badge A r H c) (d : Nat.Primes → ℝ)
    (s : Summable d) (lim : ∀ p, Tendsto (fun σ => (fan A a σ (fun _ => σ n)).loss p)
      through (𝓝 (d p))) :
    H - ∑' p, d p ≤ c := by
  have old p : Tendsto (fun σ => (A σ 0).loss p) through (𝓝 (d p)) := by
    simpa using (lim p).sub (h.loss (c := c) ⟨_,_,k⟩ p)
  have t E : Tendsto (fun σ => bill E (A σ 0)) through (𝓝 (∑ p ∈ E, d p)) :=
    tendsto_finsetSum _ fun p _ => old p
  have nn (p) : 0 ≤ d p :=
    ge_of_tendsto (old p) (Eventually.of_forall fun σ => (k.base σ).loss_nonneg p)
  obtain ⟨E,b⟩ := k.paid.exists
  exact sub_le_comm.mp ((b.le (t E)).trans (s.sum_le_tsum E (fun p _ => nn p)))

end FreeTick

end Postflight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
