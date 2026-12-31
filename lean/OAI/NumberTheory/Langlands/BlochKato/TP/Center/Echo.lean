module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Nest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.CanAPI.Can

/-!
# Genuine: transfer of pair costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open Script ED ArithmeticGeometry.Langlands.Script Spike
open scoped Ac

variable {P V : Type}
variable {I : Type} {C : StageCat} [Division] [TorsionData]
variable {D S : Type} [AddCommGroup S]

/-- Pair costs sharp on the raw tape, also against per-axis pigments. -/
def Echo (U : UFrame I) (A : I → Raw C.cat P) (γ : ∀ i, ℕ → Pigment V (A i).Y)
    (c : Catalog D S) (μ : Catalog.MixedRate D V) (j : S → P) : Prop :=
  let a := Raw.layout A .pair
  let w := fun (i : I) (p : Bool → S) => (a i).w (j ∘ p)
  let g := Raw.palette A γ .pair
  ∃ J : ∀ i, D → Sb (a i).Y, c.RawSharp U.f w J ∧
    ∀ ℓ : Bool ↪ ℕ, c.RawMixed μ U.f (fun _ => sbSize)
      (fun i d p => {x | x ∈ J i d ⊓ w i p})
      (fun i k l p => {x | bipro.tuple x ∈ (g ℓ i k).clip l (w i p)})

variable {U : UFrame I} {A : I → Raw C.cat P} {γ : ∀ i, ℕ → Pigment V (A i).Y}
variable {c : Catalog D S} {μ : Catalog.MixedRate D V} {j : S → P}

theorem Echo.reindex (he : Echo U A γ c μ j)
    {I' : Type} {U' : UFrame I'} (r : U'.Reindex U) :
    Echo U' (fun i => A (r i)) (fun i => γ (r i)) c μ j := by
  obtain ⟨J, sharp, mixed⟩ := he
  refine ⟨_, sharp.reindex r.tendsto, ?_⟩
  intro ℓ d p l l' m neg L h
  exact r.tendsto.eventually (mixed ℓ h)

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] [Preorder S]
  [Serre.Available.{0}] [CanAPI]

theorem genuine (ha : Raw.Sound U (fun p => max (Poles.width p) 0) A)
    (hj : Monotone j) (he : Echo U A γ c μ j) : (env ha γ).Genuine c μ j := by
  obtain ⟨J, sharp, mixed⟩ := he
  intro ℓ
  obtain ⟨code, lane⟩ := coded ha γ .pair ℓ
  exact CanAPI.physical c μ j hj _ _ code (Raw.palette A γ .pair ℓ)
    (fun _ _ _ _ => lane _ _ _) J sharp (mixed ℓ)

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
