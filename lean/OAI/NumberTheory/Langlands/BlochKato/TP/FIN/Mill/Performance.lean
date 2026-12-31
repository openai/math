module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Drum

/-!
## Abstract FIN Blade results, via BearingTheory

Assume BearingTheory.
Assume Mill readiness.
Assume Globe for this Mill over the Exam obeying Reflection. Conclusion:
scaled V-test length plus column bonus ≤ rate.

Instead assume a Strict Globe for this Mill unrestored (out = identity).
Conclusion: transferred Tate-test triviality iff zero rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Filter
open scoped ENNReal

variable {A : Point}
variable {V E : Type} {x y : E → V}
variable {M : Mill A.R x y}

lemma Mill.Primed.size_le (h : M.Primed)
    {I : Type} {u : Ultrafilter I} {s : I → ℝ≥0∞} {κ : I → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A) u s κ) (k : I → ℕ) :
    M.raw.size P k ≤ P.target.length (P.grindstone (M.blade h.t_cart) k).K := by
  rw [Point.Transfer.grindstone, P.hilt_K]
  exact P.target.length_mono (P.submodule_mono (Eventually.of_forall (fun i => h.goal_le (k i))))

namespace Mill.Ready
variable [BearingTheory] [Finite V] [Finite E]
variable {p : ℕ} [Fact p.Prime]
variable {W : Nominal A.R} {B : Album W} {b : ℕ → ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {I : Ink p ι κ} {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}

variable (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v)

theorem bound
    (ready : M.Ready p)
    (hj : 4 ≤ J.card)
    (w : ↥S) (r : ℕ)
    (lit : B.Lit) (card : 2 ≤ S.card) (seed : I.Seed w r)
    (G : Globe M p ((c.toOperates.examTower hs v hi J).L p))
    (globe : G.Reflection (c.toOperates.Reflected hs v hi J w)) :
    M.raw.Bound p (B.rate S h v I J) r := by
  obtain ⟨f, range, refl⟩ := globe.result ready
  intro _ _ _ _ P k hk norm
  have h := BearingTheory.bound c hs v hi hj P hk norm _
    ready.valid f w r lit card seed range refl
  exact le_trans (add_le_add_left (ready.size_le P k) _) h

theorem detect
    (ready : M.Ready p)
    (hj : 4 ≤ J.card)
    (G : Globe M.unrestored p ((c.toOperates.examTower hs v hi J).L p))
    (globe : G.Strict) :
    Rack.Detect M.rack p (B.rate S h v I J) := by
  obtain ⟨f, inj, range⟩ := globe.result ready.unrestored
  have nn := (BearingTheory.converge c hs v hi hj).2
  intro _ _ _ _ P k hk norm
  have eq := BearingTheory.sync c hs v hi hj P hk norm _
    ready.unrestored.valid f inj range
  refine (M.unrestored.transfer_iff P k ready.unrestored.t_cart
    (M.clear_unrestored ready.unrestored.t_cart)).trans ?_
  rw [eq, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => le_antisymm h nn, fun h => h.le⟩

end Mill.Ready
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
