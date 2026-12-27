module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wax

/-!
# Unit bin estimates

Read coloured sectors by using a singleton table, through the rail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P5.Lie Hol Filter

variable {C : Context} (B : Bead C) {τ : ℕ}

namespace Rail

variable {B} (r : B.Rail τ) (p : Nat.Primes)
variable {I : Type}

open Swatch TopologicalSpace

def unitBox (B : Bead C) : Bin B.steadyRing Unit :=
  ⟨fun _ => 1, by rintro ⟨⟩ ⟨⟩; simp⟩

lemma unit_cool (I : Type) : (r.spine p).Cool 0
    (fun _ : I => (unitBox B).dye (r.spine p)) := by
  classical
  let D := (unitBox B).dye (r.spine p)
  let U (x : Bits Unit ℤ) := LC.fiber (x.val ()) 1
  have e (x : Bits Unit ℤ) : B.flow (D.ink x.val) = B.piece (U x) 1 := by
    ext γ
    rw [flow_apply,piece,LC.indicator_apply]
    change ((unitBox B).ink x.val γ).val = if γ ∈ U x then _ else _
    rw [Bin.ink_apply]
    rcases x.property () γ with h|h <;> simp [U,unitBox,h]
  constructor
  exact r.pace_sector p (fun z => U z.2) (fun z => e z.2)

lemma theta_weight (φ : I → Sec ℝ) {w : I → ℝ}
    (h : ∀ i γ, |φ i γ| ≤ Real.exp (w i)) (u : I → ℝ) :
    (C.R.lie p).Weight u w (fun i => (r.spine p).theta (φ i)) := by
  refine ((r.unit_cool p I).hue_weight (x := fun i _ => φ i) (fun _ _ => h _) u).congr
    fun i => ?_
  change (unitBox B).hue (r.spine p) (fun _ => φ i) = _
  rw [Bin.hue_mix, Fintype.sum_unique]
  have e : (r.spine p).mix 1 = (r.spine p).theta 1 := by
    rw [mix_one]; exact (B.daylight_one r.small).symm
  change (r.spine p).theta (φ i) * (r.spine p).mix 1 = _
  rw [e,← map_mul,mul_one]

lemma theta_tame (φ : I → Sec ℝ) (K) (h : ∀ i γ, |φ i γ| ≤ K) :
    (C.R.lie p).Tame 0 (fun i => (r.spine p).theta (φ i)) :=
  (r.theta_weight p φ (w := fun _ => K)
    (fun i γ => (h i γ).trans (by linarith [Real.add_one_le_exp K])) 0).tame (.const ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
