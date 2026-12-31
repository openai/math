module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SkyCling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.ScrollBasic

/-!
# Pairwise ranks in a complete extension.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]
variable {d : Disk (Tilt p (Cp p))} (b : Basin (Fog d))

namespace Nib

open Combinatorics.Langlands

variable {R : Rack p} (a : Nib V D R)

def veilCol (d : Disk K) (hd : d.g ∈ V) : D →+ Haze d ⊗[A] a.Target :=
  (spout (mistify d)).toAddMonoidHom.comp <|
    (spout (spray d hd)).toAddMonoidHom.comp a.etch

def centerCol (d : Disk K) (z : K) : D →+ Haze d ⊗[A] a.Target :=
  (drip A (Haze d)).toAddMonoidHom.comp (a.feel z)

def veilSky (hd : d.g ∈ V) : Submodule b.Sky (b.Sky ⊗[A] DA p D) :=
  (relay b.high (a.veilCol d hd)).ker

def centerSky (z : K) : Submodule b.Sky (b.Sky ⊗[A] DA p D) :=
  (relay b.high (a.centerCol d z)).ker

def skyRank (hd : d.g ∈ V) (z : K) : ℝ :=
  (valGap (tinVal p) (a.veilSky b hd) (a.centerSky b z)).toReal +
    (valGap (tinVal p) (a.centerSky b z) (a.veilSky b hd)).toReal

variable [Finite D]

lemma skyGaps (hd : d.g ∈ V) (z : K) :
    valGap (tinVal p) (a.veilSky b hd) (a.centerSky b z) =
        valGap (hazeVal d) (a.gauze d hd) (a.middle d z) ∧
    valGap (tinVal p) (a.centerSky b z) (a.veilSky b hd) =
        valGap (hazeVal d) (a.middle d z) (a.gauze d hd) := by
  obtain ⟨_,_,h⟩ := a.bounded
  have ht := cement_ker (D := D) (hazeAdhere d) b.cling b.high (fun x ↦ (b.value_high x).le) h
  exact ⟨ht (a.veilCol d hd) (a.centerCol d z), ht (a.centerCol d z) (a.veilCol d hd)⟩

lemma skyRank_eq (hd : d.g ∈ V) (z : K) :
    a.skyRank b hd z = a.gaussRank d hd z := by
  obtain ⟨h₁,h₂⟩ := a.skyGaps b hd z
  rw [skyRank, h₁, h₂, gaussRank]

end Nib

namespace Scroll

def skyBill (c : Scroll V D) (hd : d.g ∈ V) (z : K) : ℝ :=
  ∫ u in slit p, Real.exp u * (c.nib u).skyRank b hd z

lemma skyBill_eq [Finite D] (c : Scroll V D) (hd : d.g ∈ V) (z : K) :
    c.skyBill b hd z = c.bill d hd z := by
  simp_rw [skyBill, Nib.skyRank_eq, bill]

theorem pair_of_sky {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
    (s : Scale) (c : ∀ i, Scroll V (L i))
    (h : ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ hd : d.g ∈ V, ∀ b : Basin (Fog d),
      Tendsto (fun i => (c i).skyBill b hd z / ((s.n i : ℝ)^2 * s.M i)) s.l (𝓝 0)) :
    Scroll.pair s c := by
  intro z hz
  filter_upwards [h z hz] with d t
  intro hd
  obtain ⟨b⟩ := basin_exists d
  simpa only [skyBill_eq] using t hd b
