module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant.TracksImpl

/-!
# Stamps tracking refined changes
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter

namespace BSD.P3
open P2

variable {p : Nat.Primes} {n : ℕ}

namespace Tracks

theorem ordinary_local {P : Pole} (hp : RefinedPole.localPart p P = P) (h : 0 ≤ P)
    (b : ℝ) (B : PhaseBlock p n) :
    Tracks b B (RefinedPole.duration p P) P 0 0 :=
  Tracks.ordinary _ _ hp h
    ((P.locallyConstant_lab (.finite p)).continuous.comp Phase.continuous_place)
    (RefinedPole.duration_ae ..) (by rw [RefinedPole.mass_duration, hp])

variable {f g : Duration p} {ε : ℝ} {F K U : Set (Phase p)}

theorem supported (hn : 0 ≤ f) (hU : IsOpen U) (hs : f.Supported U)
    (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s : Seam, Tracks b B f 0 s ε ∧
      ∀ x ∈ tsupport s, ∀ r ∈ B.phases, x • r ∈ U := by
  exact Implant.stamp_supported Implant.density hn hU hs b hε

theorem exists_seam (hn : 0 ≤ f) (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s : Seam, Tracks b B f 0 s ε := by
  filter_upwards [supported hn isOpen_univ (by simp [Duration.Supported]) b hε] with n h
  intro B; obtain ⟨s,hs,-⟩ := h B; exact ⟨s,hs⟩

theorem mismatch (hf : 0 ≤ f) (hF : IsClosed F) (hs : f.Supported F)
    {E : Seam} (hc : E.Compact) (hK : IsClosed K)
    (hd : ∀ z ∈ tsupport E, ∀ q ∈ F, z • q ∉ K) :
    ∃ g : Duration p, 0 ≤ g ∧ g.Supported Kᶜ ∧ SideF E f g := by
  exact Implant.mismatch Implant.density hf hF hs hc hK hd

theorem disjoint_pair (hf : 0 ≤ f) (hg : 0 ≤ g) (h : apart f g)
    (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s t : Seam,
      Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧ apart s t ∧
      ∃ G, Guards (.ofSeam s) (.ofSeam t) G ∧
        apart G (b • Pole.sector (.finite p) B.places) := by
  exact Implant.disjoint_pair hf hg h b hε

theorem compare {B : PhaseBlock p n} {b : ℝ} {P Q : Pole} {s t : Seam}
    (hs : Tracks b B f P s ε) (ht : Tracks b B f Q t ε) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ C : PhaseBlock p m, C.phases ⊆ B.phases →
      ∃ c : Seam, ∃ u : ℝ,
        let U := u • Pole.atBase (.finite p)
        let Z := b • Pole.sector (.finite p) C.places
        c.Compact ∧ 0 ≤ c ∧ u - c.mu = mass f + 6*ε ∧
        Guards (.ofSeam (s+c).transpose) (.ofX Z) (U-P) ∧
        Guards (.ofSeam (t+c).transpose) (.ofX Z) (U-Q) := by
  exact Implant.compare_guard hs ht hb hε

end Tracks
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
