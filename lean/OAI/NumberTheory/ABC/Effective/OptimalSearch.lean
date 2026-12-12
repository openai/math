module

public import OAI.NumberTheory.ABC.Effective.Statement
public import Mathlib.Computability.Partrec
import OAI.NumberTheory.ABC.Effective.OptimalMultiplier
import OAI.NumberTheory.ABC.Effective.Search
import OAI.NumberTheory.ABC.Effective.PrimitiveRecursion

/-!
# Computable search for pairs maximizing the abc ratio

For an admissible triple the last coordinate is the sum of the first two.
Forgetting that coordinate turns the primitive recursive list of triples
into a computable list of precisely the globally maximizing pairs.
-/

namespace OAI.NumberTheory.ABC.Effective

private def toTriple (t : ℕ × ℕ) : RawTriple := (t.1, t.2, t.1 + t.2)

private def toPair (v : RawTriple) : ℕ × ℕ := (v.1, v.2.1)

private theorem admissible_toTriple {t : ℕ × ℕ} (h : AllowedPair t) :
    Admissible (toTriple t) :=
  ⟨h.1, h.2.1, rfl, h.2.2⟩

private theorem toTriple_toPair {v : RawTriple} (h : Admissible v) :
    toTriple (toPair v) = v := by
  rcases v with ⟨a, b, c⟩
  change (a, b, a + b) = (a, b, c)
  have e : a + b = c := h.2.2.1
  rw [e]

private def maximizingPairs (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  (winners x.1 x.2).map toPair

/-- Project the triple search to pairs without losing any ties. -/
public theorem optimal_search_of_log_radical_bound (hB : LogRadicalBound) :
    ∃ pairs : ℕ × ℕ → List (ℕ × ℕ), Computable pairs ∧
      ∀ p q : ℕ, 0 < p → 0 < q →
        let δ : ℝ := (p : ℝ) / q
        pairs (p, q) ≠ [] ∧
        (∀ t, t ∈ pairs (p, q) ↔
          AllowedPair t ∧ ∀ u, AllowedPair u → pairRatio δ u ≤ pairRatio δ t) ∧
        (∀ t ∈ pairs (p, q), t.1 + t.2 < cutoff δ) := by
  refine ⟨maximizingPairs, ?_, ?_⟩
  · have f : Primrec (fun x : ℕ × ℕ => winners x.1 x.2) := primrec_winners
    have g : Primrec toPair := Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
    have e : Primrec₂ (fun (_ : ℕ × ℕ) v => toPair v) := g.comp Primrec.snd
    exact (Primrec.list_map f e).to_comp
  intro p q hp hq δ
  have hd : 0 < δ := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have every (t : ℕ × ℕ) (ht : AllowedPair t) : pairRatio δ t ≤ optimum δ :=
    ratio_le_optimum_of_admissible hB hd (admissible_toTriple ht)
  have found (t : ℕ × ℕ) :
      t ∈ maximizingPairs (p, q) ↔ AllowedPair t ∧ pairRatio δ t = optimum δ := by
    constructor
    · intro ht
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp ht
      obtain ⟨hm, he⟩ := (mem_winners_global hB hp hq).mp hv
      have pt : toTriple t = v := by rw [← ev, toTriple_toPair hm]
      rw [← pt] at hm he
      exact ⟨⟨hm.1, hm.2.1, hm.2.2.2⟩, he⟩
    · rintro ⟨ht, he⟩
      exact List.mem_map.mpr
        ⟨toTriple t, (mem_winners_global hB hp hq).mpr ⟨admissible_toTriple ht, he⟩, rfl⟩
  have nonempty : maximizingPairs (p, q) ≠ [] :=
    fun e => winners_ne_nil hp hq (List.map_eq_nil_iff.mp e)
  refine ⟨nonempty, ?_, ?_⟩
  · intro t
    rw [found]
    constructor
    · rintro ⟨ht, he⟩
      exact ⟨ht, fun u hu => (every u hu).trans_eq he.symm⟩
    · rintro ⟨ht, hmax⟩
      obtain ⟨hu, he⟩ := (found _).mp (List.head_mem nonempty)
      exact ⟨ht, le_antisymm (every t ht) (he ▸ hmax _ hu)⟩
  · intro t ht
    obtain ⟨hok, he⟩ := (found t).mp ht
    by_contra! hn
    exact (ratio_lt_optimum hB hd (admissible_toTriple hok) hn).ne he

end OAI.NumberTheory.ABC.Effective
