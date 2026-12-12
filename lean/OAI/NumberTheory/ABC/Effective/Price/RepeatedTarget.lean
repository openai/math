module

public import OAI.NumberTheory.ABC.Effective.Price.Obstruction
import OAI.NumberTheory.ABC.Effective.Price.Budget
import OAI.NumberTheory.ABC.Effective.Price.Transfer
import OAI.NumberTheory.ABC.Effective.Primes
import OAI.NumberTheory.ABC.Cost.Main
import OAI.NumberTheory.ABC.Cost.FinalNumbers
import OAI.NumberTheory.ABC.Cost.StackBoundApply
import OAI.NumberTheory.ABC.Cost.MarkedResult
import OAI.NumberTheory.ABC.ScaleBounds

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC Cost NumberField
open Real (log)

/-- Contradiction from a bounded range of prices and an improvement of more
than `1/(2*mstar)` per step. -/
private lemma exhaust (σ : Scale) {ι : Type} [Finite ι] [Nonempty ι]
    (benchmark : ℝ) (cost : ℕ → ι → ℝ)
    (bounds : ∀ n a, 0 < n →
      benchmark - 3 * σ.n * σ.S ^ 120 ≤ cost n a ∧ cost n a ≤ benchmark)
    (step : ∀ i : Fin σ.N, 1 ≤ i.val → ∀ a,
      ∃ b, cost i.val a + 1 / (2 * σ.mstar) < cost (i.val + 1) b) : False := by
  choose a ha using fun n => Finite.exists_max (cost n)
  obtain ⟨i, hi, slow⟩ := Cost.small_step (σ := σ) (fun n => cost n (a n)) (by
    linear_combination (bounds σ.N (a σ.N) σ.N_pos).2 + (bounds 1 (a 1) (by decide)).1)
  obtain ⟨b, hb⟩ := step i hi (a i.val)
  exact hb.not_ge ((ha _ b).trans slow)

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (d : Data K p.σ p.Label)

/-- If the first n positions agree after a ring map (e.g., before appending,
or modulo an auxiliary prime), so do the stacks up to length n. -/
private lemma consistent {A : Type} [CommRing A] (φ : 𝓞 K →+* A)
    (n : ℕ) (f g : Fin p.σ.N → p.Label)
    (h : ∀ i : Fin p.σ.N, i.val < n →
      (∀ l r c, φ (d.probe (f i) l r c) = φ (d.probe (g i) l r c)) ∧
      (∀ j y x, φ (d.R (f i) j y x) = φ (d.R (g i) j y x))) :
    φ ∘ (d.restrict f).U n = φ ∘ (d.restrict g).U n := by
  funext ⟨⟨a, x, ⟨i, l, y, c⟩, b⟩, r⟩
  refine ((d.restrict f).map_stack_apply φ _ a x i l y c b r).trans ?_
  refine Eq.trans ?_ ((d.restrict g).map_stack_apply φ _ a x i l y c b r).symm
  refine congrArg (fun z => if a = (d.restrict f).minus ∘ x ∧
      b = (d.restrict f).plus ∘ y then z else 0) ?_
  by_cases hi : i.val < n
  · simp only [Data.old, ite_eq_left hi]
    obtain ⟨hp, hR⟩ := h i hi
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun j _ => ?_)) ?_
    · exact ((map_intCast φ _).symm.trans (hR j _ _)).trans (map_intCast φ _)
    · change φ (d.probe (f i) d.first r c - d.probe (f i) l r c) =
        φ (d.probe (g i) d.first r c - d.probe (g i) l r c)
      rw [map_sub, map_sub, hp d.first r c, hp l r c]
  · simp only [Data.old, ite_eq_right hi]
    change _ * φ 0 = _ * φ 0
    rw [map_zero, mul_zero, mul_zero]

/-- The replacement-stack congruence at ℓ. -/
private lemma congruent (hc : Controlled p d.toLooseProbeData)
    (ℓ : p.primes)
    (hr : ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j))
    (n : ℕ) (f g : Fin p.σ.N → p.Label)
    (h : ∀ i, f i = g i ∨ f i = none ∧ g i = some ℓ)
    (x : (d.restrict f).X) :
    (ℓ.val : 𝓞 K) ∣ (d.restrict f).U n x - (d.restrict g).U n x := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine congrFun (consistent d (Ideal.Quotient.mk _) n f g ?_) x
  intro i _
  rcases h i with same | ⟨target, repl⟩
  · rw [same]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [target, repl]
  constructor
  · intro a r c
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hc.congr ℓ a r c
  · intro j y z
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hR : (d.R (some ℓ) j y z : ZMod ℓ) = d.R none j y z := congrFun (congrFun (hr j) y) z
    simpa using map_dvd (Int.castRingHom (𝓞 K)) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hR)

/-- Tall enough for the price jump on any list. -/
private lemma tall (hc : Controlled p d.toLooseProbeData)
    (hd : log (Fintype.card d.D) ≤ p.H ^ 3) (f : Fin p.σ.N → p.Label) :
    (d.restrict f).Tall (Cost.threshold p.σ) := by
  intro i
  change _ ≤ d.h (f i)
  rw [hc.height]
  exact tall_height p _ _ _ hc.row hc.col hd (f i)

/-- A saving at the target, with height dominating previous positions. -/
private lemma wins (hc : Controlled p d.toLooseProbeData)
    (i : Fin p.σ.N) (f : Fin p.σ.N → p.Label)
    (target : f i = none) (old : ∀ j, j < i → f j ≠ none) :
    (d.restrict f).Wins i := by
  constructor
  · intro j hj
    change p.σ.separation * d.h (f j) ≤ d.h (f i)
    rw [target, hc.height]
    cases h : f j with
    | none => exact (old j hj h).elim
    | some ℓ => exact height_gap p ℓ
  · change d.Saves (f i)
    rw [target]
    exact hc.saving

private lemma retained {x y z m : ℝ} (jump : x + 1 / m < y)
    (transfer : y ≤ z + 1 / (2 * m)) :
    x + 1 / (2 * m) < z := by
  rw [div_mul_eq_div_div_swap] at transfer ⊢
  linarith

/-- No decoding with a saving target and a supply of replacements. -/
public theorem obstruction : Obstruction := by
  intro p K _ _ d hc hd hr dec
  obtain ⟨H, menu, recov⟩ := Cost.prices K
  -- `restrict` along any list uses this same layout and benchmark.
  let blank := d.restrict (fun _ : Fin p.σ.N => none)
  let cost (n : ℕ) (f : Fin p.σ.N → p.Label) :=
    H.real blank.layout (algebraMap (𝓞 K) K ∘ (d.restrict f).U n)

  have bounds (n : ℕ) (f : Fin p.σ.N → p.Label) (hn : 0 < n) :=
    (Cost.boundSpec (d.restrict f) H (dec f)).1 n hn
  let cheap (e : Fin p.σ.N → p.primes) (j : Fin p.σ.N) : p.Label := some (e j)
  have : Nonempty (↥p.primes) :=
    (Finset.card_pos.mp
      (Nat.cast_pos.mp ((pow_pos p.H_pos _).trans_le p.primes_card))).to_subtype
  refine exhaust p.σ blank.P (fun n e => cost n (cheap e)) ?_ ?_
  · intro n e hn
    exact ⟨(bounds n (cheap e) hn).lower, (bounds n (cheap e) hn).upper⟩
  intro i hi e

  -- Adjoin the target after the first i positions, obtaining the larger jump.
  let f (j : Fin p.σ.N) := if j = i then none else cheap e j
  let n := i.val + 1
  have target : f i = none := ite_eq_left rfl
  have win := wins d hc i f target (by intro j hj; simp [f, hj.ne, cheap])
  have ht := tall d hc hd f
  have jump : cost i.val (cheap e) + 1 / p.σ.mstar < cost n f := by
    have same : cost i.val (cheap e) = cost i.val f :=
      congrArg (H.real blank.layout) (consistent d (algebraMap (𝓞 K) K) i.val _ f (by
        intro j hj
        rw [show f j = cheap e j from ite_eq_right (ne_of_lt (show j < i from hj))]
        exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩))
    rw [same]
    exact Cost.price_jump (d.restrict f) H menu recov i hi win ht (dec f)

  -- Replace the target at this position (options indexed by primes).
  let rep (ℓ : p.primes) (j : Fin p.σ.N) := if j = i then ℓ else e j
  have rule (ℓ : p.primes) (j : Fin p.σ.N) :
      f j = cheap (rep ℓ) j ∨ f j = none ∧ cheap (rep ℓ) j = some ℓ := by
    by_cases h : j = i <;> simp [h, f, cheap, rep]

  have size := (d.restrict f).height_bound ht i win
  have bill : (d.restrict f).h i = p.height none := by
    change d.h (f i) = _
    rw [target, hc.height]
  rw [bill] at size

  -- Some option retains half the required jump.
  have hm : 0 < (p.σ.mstar : ℝ) := Nat.cast_pos.mpr p.σ.mstar_pos
  obtain ⟨ℓ, keep⟩ := transfer H menu _ blank.layout p.primes
    ((d.restrict f).U n) (fun ℓ => (d.restrict (cheap (rep ℓ))).U n)
    (p.height none) (1 / (2 * p.σ.mstar))
    (fun ℓ h => p.prime ⟨ℓ, h⟩) (by positivity) (transfer_cost_le_card_primes p)
    p.σ.scene.sites_nonempty blank.layout_supp
    (bounds n f (Nat.succ_pos _)).ne size.1 size.2
    (fun ℓ => congruent d hc ℓ (hr ℓ) n f _ (rule ℓ))
  exact ⟨rep ℓ, retained jump keep⟩

end OAI.NumberTheory.ABC.Effective.Price
