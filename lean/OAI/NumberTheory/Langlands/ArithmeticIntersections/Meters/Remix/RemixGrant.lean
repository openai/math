module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ShotSoft

/-!
# Remixed readings at ordinary rates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

open Filter First CaseData
open scoped Topology

variable {K : Type} [Fintype K]
variable {o : OrdFrame} (d : Drum o) (c : Case o) (b : Basis K ℤ (𝓞 c.F)) (soft : Bool)

abbrev register (n : ℕ) :=
  (d.ordinary n).register (Double (d.I n) (c.m.ι n) (cube c n).lab)

def beat (soft : Bool) (n : ℕ) : Crest := if soft then .tent (feather n) else .sharp

def remix : Grant (register d c) :=
  fun n l m t => belt (d.ordinary n) _ fun j =>
    echo (d.I n) <| echo (c.m.ι n) <| modulate l (cube c n) b (beat soft n) m t j

def original : Grant (register d c) :=
  fun n l m t => belt (d.ordinary n) _ fun j =>
    echo (d.I n) <| echo (c.m.ι n) <| classic l (cube c n) (beat soft n) m t j

lemma original_sharp : original d c false = d.shotOrd c := rfl
lemma original_soft : original d c true = d.softShot c := rfl

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
