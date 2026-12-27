module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject

/-!
# Detection normalized to pulse mass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

lemma leak_eq (d : Depth A) (f : X ⟶ Y) (B : Cut X) :
    d.leak f B = dgap ((sat B).push f) (d.down Y) := by
  change subdeg _ = _
  rw [← dgap_bot_right, Subobject.push_comp, dgap_push (d.π Y), Subobject.pull_bot,
    Depth.kernel_π]

lemma sense_le [Shifts A] (T : Tape A) [T.Detection] (v : Place F) (g : F.G)
    {s a δ : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hd : 0 < δ ∨ δ = 0 ∧ ∃ z, v = Place.finite z)
    {x : ℝ} {B : ℕ → FreqBox} (h : ThinBox x B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let d := A.shiftAt F (g⁻¹ • v) (Real.exp x * s)
      let p := (B n).pulse F g
      dgap ((sat (T.cut a (s • (Cell.place F v).pole + δ • Pole.H))).push
        (T.eval a p)) (d.down _) ≤ ε * p.mu := by
  have k := (Detection.sense (T := T) F v g hs ha hd h).mul_const (F.degree : ℝ)
  rw [zero_mul] at k
  filter_upwards [k.eventually (ge_mem_nhds hε)] with n hn
  dsimp only
  rw [← leak_eq, ← div_le_iff₀ ((B n).mu_pulse_pos F g), FreqBox.mu_pulse,
    div_div_eq_mul_div]
  simpa [div_mul_eq_mul_div] using hn

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
