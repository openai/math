module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Gets
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.RankCircuits.Aero.Raw
public import OAI.NumberTheory.RankCircuits.Virtual.Logic
public import OAI.NumberTheory.RankCircuits.World

/-!
# Recognition of digit demand payment from spectral Worlds

This bridge (#42) need use only the original RankCircuits sensor
syntax. In the enriched backend with shows, its hypothesis will
apply to the legacy restriction of each packet; show holdings are
additional ledgers which don't affect these inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Spectrum Momentum
open Filter Topology MeasureTheory

variable {S : Scene} {p : Nat.Primes}
variable {K : Type} [Field K]
variable {Ω α : Type}

-- Legacy receipt.
def raw (v : K →+* Cp p) (c : Config S K Ω) : Ledger S p Ω :=
  pack fun i => (Aero.Inner.fin v).raw i.pf c

variable [Finite Ω]

/-- World seen in the limit in bare legacy configurations. -/
structure SeesWorst (v : K →+* Cp p)
    {J : Type*} (l : Filter J) (c : J → Config S K Ω)
    (port : Ω → α) (w : World S p α) : Prop where
  valid : ∀ᶠ j in l, (c j).Valid ∧ (c j).Holds 0 port
  conv (z : Word S (Cp p) α) :
    Tendsto (fun j => Virtual.worst v (c j) 0 0 (z.map port)) l (𝓝 (w.N z))

class LegacyAPI : Prop where
  digit {S : Scene} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {Ω α : Type} [Finite Ω] [Nonempty Ω] [Finite α]
    {v : K →+* Cp p} {J : Type} {l : Filter J} {c : J → Config S K Ω}
    {port : Ω → α} {w : World S p α}
    (see : SeesWorst v l c port w)
    (F : Frame S) (f : α → Ainf p) (k : ℕ)
    {h : F.M → ℝ} (legal : Licit h) (b : ℝ)
    (deep : ∀ᵐ q ∂Λ F.M, 0 < h q → h q ≤ b ∧
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → 0 ∉ U → W.Deep k b (w.proj F U f)) :
    Gets l (fun j => raw v (c j)) (digit F 0 (f ∘ port) k h)

end OAI.NumberTheory.BSD.RADCOM.Dusk
