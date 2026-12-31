module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.PigmentTests
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.Good.PigmentGood
public import OAI.NumberTheory.Langlands.AF.Scales.ColumnsScale

/-!
# Transport of column laws across exact functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}

open Filter

variable {C D : Ac.{0}} [Abel C] [Abel D] {X : C} {X' : D}
variable (F : AF C D) (a : IsoA (F X) X')

theorem Lens.subVia_shadow (l : Lens V) (he : F.Exact)
    (p : Sb (copies l.Index X)) :
    F.subVia a (l.shadow p) = l.shadow (F.colVia a p) := by
  rw [shadow, shadow, he.subVia_sup]
  exact congrArg₂ (· ⊔ ·)
    ((F.carries_proj_bipro (fun _ => a) _).subVia_push he _)
    ((F.carries_proj_bipro (fun _ => a) _).subVia_push he _)

namespace Pigment

variable [Scalar C] [Scalar D]

theorem follows_colVia (he : F.Exact) (hs : Scalar.Pres F)
    (γ : Pigment V X) :
    Follows (pure ()) (fun _ => γ) (fun l => F.colVia a (γ l)) := by
  intro J _ A B h
  have h := F.subVia_mono (F.biproFrame (fun _ => a)) (eventually_pure.mp h)
  change F.colVia a _ ≤ F.colVia a _ at h
  rw [A.natural F he hs, B.natural F he hs] at h
  simpa only [AF.subVia_top] using h

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable {γ : Pigment V X} {h : V → ℝ} {d r s : ℝ}

theorem Good.colVia [Measured C] [Measured D] (hg : γ.Good h d r)
    (hf : F.Scales s) (hs : Scalar.Pres F) :
    Good (fun l => F.colVia a (γ l)) h d (r * s) := by
  have ff : Follows (pure ()) (fun _ => γ) (fun l => F.colVia a (γ l)) :=
    follows_colVia F a hf.exact hs γ
  constructor
  · intro l hl
    rw [hf.colVia_mul, hg.rank l hl, ← mul_assoc _ r, mul_comm s]
  · intro l hl hw
    rw [← l.subVia_shadow F a hf.exact, hg.span l hl hw, F.subVia_top]
  · exact fun l hl => ff.detect (Eventually.of_forall (fun _ => hg.detect l hl))
  · exact fun ls hls => ff.vanish (Eventually.of_forall (fun _ => hg.vanish ls hls))
  · exact fun ls l hls hl => ff.hit (Eventually.of_forall (fun _ => hg.hit ls l hls hl))

end Pigment
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
