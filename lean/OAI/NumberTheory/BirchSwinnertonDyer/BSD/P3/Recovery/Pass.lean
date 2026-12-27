module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Spine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl

/-!
# Early shift; guard for leaf depth passing.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars P2 P4 Filter Real
open scoped Topology

variable {F : Level} {γ : F.G} {w p q : Window} {v : Place ℚ}

@[expose]
public noncomputable def early (w : Window) (T : ℝ) : Window :=
  w.shift (-T)

@[simp] lemma early_apply (w : Window) (T t : ℝ) : early w T t = w (t+T) := by
  simp [early]

@[simp] lemma mass_early (w : Window) (T : ℝ) : (early w T).mass = w.mass := Window.mass_shift ..

@[expose]
def Pass (v : Place ℚ) (γ : F.G) (w : Window) (s t : ℝ) : Prop :=
  Guards (Rx.ofSeam (ink γ w)) (Rx.ofX (s • Pole.atBase v)) (t • Pole.atBase v)

variable {s t t' : ℝ}

lemma Pass.mono (h : Pass v γ w s t) (le : t ≤ t') :
    Pass v γ w s t' :=
  Guards.mono h (smul_le_smul_of_nonneg_right le (Pole.atBase_nonneg _))
    ((Pole.isPin_atBase _).smul _)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
