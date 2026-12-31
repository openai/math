module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Hall
import OAI.NumberTheory.Langlands.BlochKato.TP.BuoySlices

/-!
Flat floating charts at the Fleetline.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable {x y : ℕ} {E : HS I K} (line : FleetlineAPI K)

namespace Floatpost

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma nonneg (a : Floatpost I K) : 0 ≤ a.pole := a.buoy.pole_nonneg

include line

lemma directed : IsDirectedOrder (Floatpost I K) := by
  constructor
  intro a b
  obtain ⟨c,f,g,e,e'⟩ := line.upper a.floats b.floats
  exact ⟨⟨c,f,g⟩,e,e'⟩

lemma big (w : HB I) :
    ∃ a : Floatpost I K, w ≤ HP.width a.pole := by
  obtain ⟨b,f,g,h⟩ := line.wide w
  exact ⟨⟨b,f,g⟩,h⟩

lemma out (a : Floatpost I K) (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short) :
    ∀ᶠ b : Floatpost I K in atTop, HEligible (seam x y E) (mark x a.pole) (mark y b.pole) := by
  obtain ⟨b,f,g,h⟩ := line.propagate a.floats nn sh
  let b' : Floatpost I K := ⟨b,f,g⟩
  exact (eventually_ge_atTop b').mono fun _ ab => h ab ne

lemma back (a : Floatpost I K) (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short) :
    ∀ᶠ b : Floatpost I K in atTop, HEligible (seam x y E) (mark y a.pole) (mark x b.pole) := by
  rw [← seam_turn]
  exact out line a ne.symm (turn_nonneg.mpr nn) sh.turn

lemma atlas (p : Panel K) (weft : F.HBasicWeft) :
    F.Atlas (p.bed I) (hRoad I K) Floatpost.pole atTop where
  neBot := by
    have := directed (I := I) line
    obtain ⟨a, -⟩ := big (I := I) line 0
    have := Nonempty.intro a
    infer_instance
  nonneg := nonneg
  wide b := by
    obtain ⟨a,h⟩ := big line b
    exact (eventually_ge_atTop a).mono fun _ ab => h.trans (HP.width_mono ab)
  edge ne nn sh a := (back line a ne nn sh).mono fun _ =>
    weft.guard (.seam_mark ne nn a.nonneg sh)

lemma legible (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short) :
    Fabric.Legible atTop fun a b : Floatpost I K =>
      HEligible (seam x y E) (mark x a.pole) (mark y b.pole) ∨
      HEligible (seam x y E) (mark y b.pole) (mark x a.pole) :=
  fun a => ((out line a ne nn sh).and (back line a ne nn sh)).mono fun _ h =>
    ⟨Or.inl h.1, Or.inr h.2⟩

end Floatpost

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
