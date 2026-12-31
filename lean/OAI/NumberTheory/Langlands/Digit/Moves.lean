module

public import OAI.NumberTheory.Langlands.Digit.Ordinary
public import OAI.NumberTheory.Langlands.Digit.PPower
public import OAI.NumberTheory.Langlands.Study.StudyWitt

/-!
# Analytic-presentation test families of digit lattices

Paper 1 specifications H1.6–7. The curve set
is typically open; the Study admissible. Physical labels typically have
`[Finite D] [PPower p D]`; ordinary ones also `s.FiniteRate D`. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set Filter BLine Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D : Type} [AddCommGroup D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
local notation "I" => Ioc (-logP p) 0

variable (S V)

/-- An analytic change of coordinates over Ainf. Only its forward map has to be regular. -/
structure IsoOn (e : ℝ → K → DA p D ≃ₗ[A] DA p D) : Prop where
  step : StepOn e I
  reg : ∀ u ∈ I, ∀ x, S.MRegOn V (fun z => e u z x)

/-- Grading a fixed lattice after analytic change of coordinates.
Subsumes both row and generator presentations with weights via graph lattices. -/
inductive ShowsOn (U : K → DShell p D) (h k : ℝ) : Prop where
  | fst {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
      (X : DShell p (D × E))
      (e : ℝ → K → DA p (D × E) ≃ₗ[A] DA p (D × E))
      (hX : IsShell X) (hb : BetweenOn h k X (-logP p) 0) (he : IsoOn S V e)
      (eqn : ∀ z, pt z ∈ V → EqOn (U z) (left (twist (fun u => e u z) X)) I)
  | snd {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
      (X : DShell p (E × D))
      (e : ℝ → K → DA p (E × D) ≃ₗ[A] DA p (E × D))
      (hX : IsShell X) (hb : BetweenOn h k X (-logP p) 0) (he : IsoOn S V e)
      (eqn : ∀ z, pt z ∈ V → EqOn (U z) (right (twist (fun u => e u z) X)) I)

/-- Presentable using some finite temperature window. -/
def PresentedOn (U : K → DShell p D) : Prop :=
  ∃ h k, ShowsOn S V U h k

/-- Physical test family. -/
structure MovesOn (U : K → DShell p D) : Prop where
  presented : PresentedOn S V U
  harm : HarmOn V (fun z => (physical p D).cost (U z))

/-- Ordinary test family. -/
structure OMovesOn {L : ℕ → Type} [∀ i, AddCommGroup (L i)]
    (s : Scale) (S : Study K) (V : Set (BLine K)) (U : K → OShell p L) : Prop where
  shows : ∃ h k : ℝ, ∀ᶠ i in s.l, ShowsOn S V (fun z => U z i) (s.n i * h) (s.n i * k)
  harm : ∀ᶠ i in s.l, HarmOn V (fun z => (physical p (L i)).cost (U z i))
  equicont : ∀ z : K, pt z ∈ V → ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 z, ∀ᶠ i in s.l, ∀ y ∈ W,
    (physical p (L i)).dSq (U y i) (U z i) / ((s.n i : ℝ)^3 * s.M i) < ε

end OAI.NumberTheory.Langlands.Digit
