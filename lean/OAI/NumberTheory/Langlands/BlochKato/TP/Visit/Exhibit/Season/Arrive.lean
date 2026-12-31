module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Season
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Crane
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Ascent
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Descent

/-!
# The volume argument
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

/-- Conclusion of the spectator volume argument.

* Shrink: accounting with triangular coordinates.
* Spread, Ascent: pay using initial Fat and get wide bounds;
  recover crude bounds at a layer, keeping enough slack.
* Crane: beat those estimates on the regular x-prefix of a layer.
* Descent: thus recover tiny bounds on the layer itself,
  using the cheap reverse direction flight and cooling.
-/
theorem arrive : Subsingleton F.S.Base := by
  rcases subsingleton_or_nontrivial F.S.Base with s|s
  · exact s
  exfalso
  obtain ⟨r, Cf, rp, spread⟩ := a.spread (6*G.K)
  have r0 := zero_lt_one.trans_le rp
  obtain ⟨D, ascend⟩ := a.ascend r0
  obtain ⟨b, Cw, bp, crane⟩ := a.crane r rp
  obtain ⟨δ, dp, gain⟩ := a.core.slope s
  obtain ⟨probes, desc⟩ := a.descend D bp (half_pos dp)
  let K := 4*G.fees + Wind.sum G.M
  obtain ⟨n, ⟨⟨⟨sz, g⟩, up⟩, dn⟩, nn⟩ :=
    ((((size_lim.and gain).and (ascend probes)).and desc).and
      (eventually_absorb (2+Cf+Cw+K) (half_pos dp))).exists
  obtain ⟨S, fs, wake⟩ := crane n
  let A := G.Portrait (wide (size n)) r (6*G.K)
  have sub : A ⊆ F.Yoke r 0 _ := fun _ h k p =>
    a.read (zero_lt_one.trans_le (wide_ge _)) r0 h _ k p
  let U := F.S.full (size n) ⁻¹' (A ∩ S)
  have reach : Fare E (F.start (size n)) U ((Cf+Cw)*size n) := by
    rw [add_mul]
    exact (spread _ sz).stepBoth
      (((fs.onSet sub).pull (F.S.full _)).onSet inter_subset_right)
  have layer (j : Fin (size n)) :
      Fare E (trail U j) {x | x j ∈ (F.S.T 0).B (jump n)⁻¹} (K + δ/2 * n) := by
    let V := F.S.i (rest j) (wide _) ⁻¹' (A ∩ S)
    have f := (((up j).onSet (C:=V) (fun _ x => x.1)).both
      ((wake j).onSet (fun _ x => x.2))).trans (dn j)
    refine ((f.pull (F.S.tail j)).onSet ?_).give ?_
    · intro x h
      change F.S.i _ _ (F.S.tail j x) ∈ A ∩ S
      rw [a.sol.deep j _ h.2]
      exact h.1
    · intro x h
      simpa only [mem_ofPred_eq, mem_preimage, a.sol.toe_tail] using h
  have := a.core.obstruction (size_pos n) a.sol.upper dp g reach layer
  linarith only [this, nn]
