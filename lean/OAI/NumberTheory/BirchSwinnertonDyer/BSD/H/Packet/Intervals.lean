module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Ordinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Moving

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

variable {F : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]

open Real Filter
local notation "d" => (Module.finrank ℚ F : ℝ)

omit [IsGalois ℚ F] in
/-- Anchor packets at order one. -/
theorem anchor (e : Axis) (b : Basis F) (I : Band)
    (ha : I.a = 1) (hb : I.b = 3/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : F →ₐ[ℚ] F) (n : ℕ), 0 < n →
      ∃ q, Possible b g ⟨.full e,⟨I,1⟩,n⟩ q ∧
        d * log n - I.len ≤ q.E ∧
        q.h - (I.mass / d) * q.E ≤ C := by
  exact fixed_anchor F e b I ha hb

/-- Moving packets. Note that the perturbation of endpoints is shared across
all widths and colors. -/
theorem moving (e : Axis) (b : Basis F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ m : ℕ,
      (∃ k : ℕ, m = 2^k) → t^3 ≤ m → m * exp (-t/2) ≤ 2 →
      ∃ (θ : ℝ) (I : Band), 0 < θ ∧ θ < exp (-5*t) ∧
        I.a = exp t * (1-θ) ∧ I.b = exp t * (3/2+θ) ∧
        ∀ (g : F →ₐ[ℚ] F) (n : ℕ), 0 < n →
          ∃ q, Possible b g ⟨.full e,⟨I,m⟩,n⟩ q ∧
            d * log n - m * I.len - exp (-t) ≤ q.E ∧
            q.h - (m * I.mass / d) * q.E ≤ C * t * (m * exp (-t/2))^2 := by
  exact moving_impl e b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
