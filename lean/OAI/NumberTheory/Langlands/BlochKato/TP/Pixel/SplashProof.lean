module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Splash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Wall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Leaf

/-!
# Pixel: splash construction

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}

theorem splash (R : Rates K) [R.Valid] : SplashAPI R where
  wall {l I E side fee J} _ {α} b r := by
    let := Fintype.ofFinite J
    obtain ⟨m,h⟩ := (allow_fit R r b.nn b.short).exists
    obtain ⟨A,h⟩ := h.exists
    let Y (n) (i : I n) := (reps fee n i).1
    have d : Draw fee (fun n i => Pole.pin K (Y n i)) := by
      apply Studio.draw_iff.mpr
      filter_upwards [b.pin] with n hn i
      exact Prod.ext rfl (hn i).2
    have g : ∀ᶠ n in uf.f, ∀ i, ∃ c,
        Leaf R m n (A n) side (Y n i) (reps E n i) α c := by
      filter_upwards [h,b.span,b.pays,b.pin,eventually_cheap R m]
        with n hn span pay pin cheap i
      obtain ⟨P,pr,f⟩ := hn i
      exact ⟨_,f.leaf none pr
        (wall_pays R f r pr (span i) cheap (pin i).1.1 (pay i))⟩
    obtain ⟨c,hc⟩ := choice_array (blank K).toComb g
    exact ⟨⟨c⟩, etches_leaves (α := fun j _ _ => α j) b.nn b.short d hc⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
