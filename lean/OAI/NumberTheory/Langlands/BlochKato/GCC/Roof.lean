module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.NumberTheory.Langlands.CompactURep

/-!
A compact group over a profinite group Γ. In GCC this is the setting
for comparing the two compact groups and their levels (keeping all of Γ).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open TopologicalSpace

@[expose] public noncomputable section

structure Roof (Γ : Type) [Group Γ] [TopologicalSpace Γ] where
  Carrier : Type
  [group : Group Carrier]
  [top : TopologicalSpace Carrier]
  [topGroup : IsTopologicalGroup Carrier]
  [t2 : T2Space Carrier]
  [compact : CompactSpace Carrier]
  [second : SecondCountableTopology Carrier]
  π : Carrier →* Γ
  continuous : Continuous π
  surjective : Function.Surjective π

namespace Roof

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

instance : CoeSort (Roof Γ) Type := ⟨Carrier⟩

attribute [instance] group top topGroup t2 compact second

variable (G : Roof Γ)

abbrev cont : G →ₜ* Γ := ⟨G.π, G.continuous⟩

abbrev ker : Subgroup G := G.π.ker

def tab (U : Subgroup Γ) : Subgroup G := U.comap G.π

lemma mem_tab {U : Subgroup Γ} {g : G} : g ∈ G.tab U ↔ G.π g ∈ U := .rfl

instance [T1Space Γ] : CompactSpace G.π.ker :=
  isCompact_iff_compactSpace.mp
    (show IsClosed (G.π.ker : Set G) from isClosed_singleton.preimage G.continuous).isCompact

lemma isOpen_tab {U : Subgroup Γ} (h : IsOpen (U : Set Γ)) :
    IsOpen (G.tab U : Set G) := h.preimage G.continuous

instance : SecondCountableTopology G.π.ker :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def sub (U : Subgroup Γ) (h : IsOpen (U : Set Γ)) : Roof U where
  Carrier := G.tab U
  second := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  compact := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (G.isOpen_tab h)).isCompact
  π := (G.π.comp (G.tab U).subtype).codRestrict U (fun x => x.2)
  continuous := (G.continuous.comp continuous_subtype_val).subtype_mk _
  surjective := by
    intro u
    obtain ⟨x, e⟩ := G.surjective u
    refine ⟨⟨x, G.mem_tab.mpr ?_⟩, Subtype.ext e⟩
    exact e.symm ▸ u.2

end Roof

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

def Matches {G P : Roof Γ} (r : G → P → Prop) {U : Subgroup Γ}
    (X : URep (G.tab U)) (Y : URep (P.tab U)) : Prop :=
  ∀ g p, r g p → ∀ hg hp, X.char ⟨g, hg⟩ = Y.char ⟨p, hp⟩

structure Paired (G P : Roof Γ) (r : G → P → Prop) : Prop where
  left (g : G) : ∃ p, r g p
  right (p : P) : ∃ g, r g p
  π_eq ⦃g p⦄ : r g p → G.π g = P.π p
  pow ⦃g p⦄ (h : r g p) (n : ℕ) : r (g ^ n) (p ^ n)
  conj ⦃g p⦄ (h : r g p) ⦃x y⦄ (e : G.π x = P.π y) :
    r (x * g * x⁻¹) (y * p * y⁻¹)
  transportLR ⦃U : Subgroup Γ⦄ (h : IsOpen (U : Set Γ)) (X : URep (G.tab U)) :
    ∃ Y, Matches r X Y
  transportRL ⦃U : Subgroup Γ⦄ (h : IsOpen (U : Set Γ)) (Y : URep (P.tab U)) :
    ∃ X, Matches r X Y

def Aligned (G P : Roof Γ) (r : G → P → Prop) : Prop :=
  ∃ e : G ≃ₜ* P, (∀ g, P.π (e g) = G.π g) ∧ ∀ g p, r g p →
    ∃ c : P, P.π c = 1 ∧ p = c * e g * c⁻¹

end
end OAI.NumberTheory.Langlands.BlochKato.GCC
