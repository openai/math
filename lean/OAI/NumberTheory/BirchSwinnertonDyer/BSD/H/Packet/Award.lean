module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open scoped RealInnerProductSpace
open MeasureTheory

/-- Availability of packets in every frame of the given request,
at an integrable upper cost with controlled mean. -/
def Funded {F K : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    (b : Basis K) (g : K →ₐ[ℚ] F) (req : Frame → Request) (P budget : ℝ) : Prop :=
  ∃ price : Frame → ℝ, Integrable price haar ∧
    (∫ u, price u ∂haar) ≤ budget ∧
    ∀ u, ∃ q, Possible b g (req u) q ∧ (req u).price (Module.finrank ℚ K) P q ≤ price u

/-- Angular-packet theorem, with the advertised tariff loss.
Uniform in band position, width and price (within fixed bounds in their
natural units), and narrow angle. The threshold does not get worse
as the angle tends to zero. -/
def Award (t : Model.Tariff) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
    {K : IntermediateField ℚ P2.Qbar} [NumberField K]
    (b : Basis K) (g : K →ₐ[ℚ] F)
    {H : ℝ}, Model.Generators K H →
    ∀ {e z : Axis}, ⟪e.val,z.val⟫ = 0 →
    ∀ {y : ℝ}, 1 < y → y ≤ 1.85 →
    ∀ {M : ℝ}, 1 ≤ M →
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ,
      ∀ (s : Stamp), k ≤ s.m → s.band.b / s.band.a = y →
      ∀ (n : ℕ), 0 < n → Real.log n ≤ M * s.m →
      ∀ (P : ℝ), 0 ≤ P → P ≤ M * s.mass →
      ∀ (l r : ℝ), l ≤ 0 → 0 ≤ r → l < r → r - l ≤ δ →
        Funded b g (fun u ↦ ⟨.slab (u.turn e) (u.turn z) l r,s,n⟩) P
          ((Sector.slab e z l r).share * s.mass *
            (Real.log n + s.m * (t.C * (Module.finrank ℚ K : ℝ) ^ t.A * H / s.band.len)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
