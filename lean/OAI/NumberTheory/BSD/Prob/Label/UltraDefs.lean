module

public import OAI.NumberTheory.BSD.Prob.Label

/-!
# Weak limit relation

Portmanteau inequalities as *cut inclusions* for open and closed
sets. This is more convenient than equality on continuity sets for
naturality: it composes even in singular situations (e.g. a
non-mass-preserving functor).

The transfer on cuts is typically given by ultraproduct transport or
`RLim`; the label calculus itself only needs a homomorphism on cuts
(`OAI.NumberTheory.BSD.CutTransfer`). For numerical limits, also need rank limit
(`OAI.NumberTheory.BSD.CutLimit`).

No actual ultrafilter needed to state `Label.RelUltra`. Uniqueness
under metrizability and monotonicity of `cut`; existence for
`CutTransfer`, Polish target and `Label.Tight` (automatic if compact).
Tightness presented in a topological form, no uniform compact
containment necessary (though that's sufficient).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]

/-- `cut` transports bounded lattice operations. -/
structure CutTransfer (cut : (∀ i, L i) → M) : Prop where
  bot : cut (fun _ => ⊥) = ⊥
  top : cut (fun _ => ⊤) = ⊤
  inf (u v) : cut (fun i => u i ⊓ v i) = cut u ⊓ cut v
  sup (u v) : cut (fun i => u i ⊔ v i) = cut u ⊔ cut v

/-- In addition to `CutTransfer`, lengths are ultralimits. Unlike `RLim`, no surjectivity. -/
structure CutLimit (U : Ultrafilter ι) (s : ι → ℝ) (cut : (∀ i, L i) → M) : Prop
    extends CutTransfer cut where
  nonneg : ∀ᶠ i in (U : Filter ι), 0 ≤ s i
  tendsto_len (u) : Tendsto (fun i => s i * len (u i)) U (𝓝 (len (cut u)))

namespace Label

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- Weak limit relation, expressed using transferred cuts. -/
structure RelUltra (cut : (∀ i, L i) → M)
    (x : ∀ i, Label (L i) α) (y : Label M α) : Prop where
  closed_le (s : Set α) : IsClosed s → cut (fun i => (x i).ev s) ≤ y.ev s
  open_le (s : Set α) : IsOpen s → y.ev s ≤ cut (fun i => (x i).ev s)

/-- Tightness criterion for weak limit existence. -/
def Tight (cut : (∀ i, L i) → M) (x : ∀ i, Label (L i) α) : Prop :=
  ∀ s : ℕ → Set α, (∀ n, IsOpen (s n)) → (⋃ n, s n) = univ →
    (⨆ n, cut (fun i => (x i).ev (s n))) = ⊤

/-- Chosen weak limit. -/
def ultra (cut : (∀ i, L i) → M) (x : ∀ i, Label (L i) α)
    [Nonempty α] : Label M α :=
  choose (RelUltra cut x) fun _ => inferInstance

end Label
end OAI.NumberTheory.BSD
