module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.Home
import OAI.NumberTheory.Langlands.BlochKato.Price.HomeClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.Projection
import OAI.NumberTheory.Langlands.BlochKato.Price.Cut
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Remote

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
variable {s : Set I} {p : Finset I}

lemma find (hp : Active s p) (R : Room k s) {t : Test k I} (ht : t.On p)
    (z : ℕ → R.V) :
    ∃ (q : Finset I) (hs : (↑q : Set I) ⊆ s),
      (↑p : Set I) ⊆ ↑q ∧ R.ratio t z ≤ (R.restrict hs).profile t := by
  let vars := t.P.vars ∪ t.Q.vars
  obtain ⟨c, hc, live⟩ := R.lives_all (fun i : vars => z i)
  let q := p ∪ c
  have grow : (↑p : Set I) ⊆ ↑q := Finset.coe_subset.mpr Finset.subset_union_left
  have grow' : (↑c : Set I) ⊆ ↑q := Finset.coe_subset.mpr Finset.subset_union_right
  have hs : (↑q : Set I) ⊆ s := by
    rw [show q = p ∪ c from rfl, Finset.coe_union]
    exact Set.union_subset hp.2 hc
  refine ⟨q, hs, grow, ?_⟩
  let B := R.restrict hs
  let f := R.restrictHom hs
  let w (j : ℕ) : B.V :=
    if h : j ∈ vars then
      ⟨z j, (live ⟨j, h⟩).mono grow'⟩
    else 0
  have fw j (h : j ∈ vars) : z j = f.map (w j) := by
    unfold w
    rw [dite_eq_left h]
    rfl
  have e {P : Pencil k I} (h : P.On q) (sub : P.vars ⊆ vars) :
      R.h (R.eval P z) = B.h (B.eval P w) := by
    rw [← f.eval_price h w]
    exact congrArg R.h (R.eval_congr P (fun i hi => fw i (sub hi)))
  have tq := ht.mono grow
  rw [Room.ratio, e tq.1 Finset.subset_union_left, e tq.2 Finset.subset_union_right]
  exact B.ratio_le_profile tq w

/-- Repatriation of a complete profile. -/
public theorem home : Home := by
  intro k I _ _ s R p hp
  obtain ⟨E, -, le, ge⟩ := Room.pack (D := R) hp ∅
    (S := Set.Iic R.profile) isClosed_Iic (by
      intro t ht r pos lt
      have ne : t.P ≠ 0 := by
        intro h
        exact (pos.trans lt).ne' (R.profile_zero_P h)
      have ratio : ∃ z, r < R.ratio t z := by
        by_contra! bad
        exact lt.not_ge (R.profile_le (ht.mono hp.2) bad)
      obtain ⟨z, hz⟩ := ratio
      obtain ⟨q, hs, grow, low⟩ := find hp R ht z
      let B := R.restrict hs
      obtain ⟨D, -, le, eq, -⟩ := normalize ⟨hp.1, grow⟩
        (B.restrictHom grow) ht ne
      have le' := le.trans (R.restrictHom hs).pass.dominates
      exact ⟨D, Room.width_eq_of_le subset_rfl hp.2 (fun u _ => le' u),
        by simp, le', (hz.trans_le low).trans_eq eq.symm⟩)
  change E.profile ≤ R.profile at le
  exact ⟨E, (Profile.le_cut E.profile_cut le).antisymm ge,
    Room.width_eq_of_le subset_rfl hp.2 (fun t _ => le t)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Remote
