module

public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- The embedding for markers that apply τ⁻¹. -/
def emb (v : FinPlace K) (τ : Gal(K/ℚ)) : K →+* ℂ_[v.resPrime] :=
  (algebraMap _ _).comp (v.embedding.comp τ.symm.toRingHom)

theorem emb_apply (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    emb v τ x = v.embedding (τ⁻¹ x) := rfl

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}

/-- Ghost windows on global literals are the ordinary windows at
shifted frequencies. -/
def Realized (F : Frame L.series P b) : Prop :=
  ∀ {n : ℕ}, n ≤ b.shifts → ∀ (τ : Gal(K/ℚ)) (g : Strip b)
    {W : World L.series} (c : Cut) (x : W.Val (fun _ => 𝓞 K)),
    W.Typed c.I x → W.At 0 x →
    (W.Has ((F.ghost (n, emb v τ) c.J g).raw.focus c.I 0)
       (fun i w => F.literal i (modO _ (x i w))) ↔
      L.RealizesProfile W c (fun r => g (r / (κ * v.resPrime.val ^ n))) (τ⁻¹ • x))

/-- Realizations for a fixed place and prism. -/
def Available (v : FinPlace K) (P : Prism v.resPrime K) : Prop :=
  ∀ {κ : ℝ} (L : ScaledModel v κ), 0 < κ → ∀ b : Budget v.resPrime,
    ∃ F : Frame L.series P b, Realized F

/-- Lower jet interface. -/
def Lower (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinPlace K, ∃ P, Available v P

end OAI.NumberTheory.Beal.Jets
