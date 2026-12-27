module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry

/-! # Cutoff switch condition -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster

variable {ι G : Type}

structure CanSwitch (A B : Aster ι G) (x y : ℝ) : Prop where
  same : A.root = B.root → x ≤ y
  move : A.root ≠ B.root → ∀ g t, 0 < B.wind A.root g t →
    Real.exp t * B.wind A.root g t ≤ Real.exp y ∧ x + t ≤ y

variable {A B : Aster ι G} {x y x' y' : ℝ}

lemma canSwitch_same (e : A.root = B.root) (h : x ≤ y) : A.CanSwitch B x y :=
  ⟨fun _ => h, fun n => (n e).elim⟩

lemma CanSwitch.mono (h : A.CanSwitch B x y) (hx : x' ≤ x) (hy : y ≤ y') :
    A.CanSwitch B x' y' := by
  refine ⟨fun e => hx.trans ((h.same e).trans hy), ?_⟩
  intro n g t p
  obtain ⟨a,b⟩ := h.move n g t p
  exact ⟨a.trans (Real.exp_le_exp.mpr hy), by linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster
