module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnData
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ArithmeticReturns
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction
import all OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Comparison

/-!
# From offers to packet supply

An application of *Arithmetic estimates* packets. We use the `select` lemma from
`ArithmeticOrbits.InsertionMatch.Back` directly (hence import-all); as in `exists_colorPacket`,
combining with Dispatch and PacketSupply.
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence.PeriodBounds ReturnBounds MarkedSystems ArithmeticOrbits

/-- Offers on a marked port give packet supply at monotone prices. -/
theorem supply_of_offers {Y : Hall} {σ ι : Type} [Fintype σ] [Fintype ι]
    {P : Port Y σ} {cc : ι → Y.A} {price : ℝ → ℝ → ℝ → Prop} {R : Set Y.Mark}
    (hr : Set.MapsTo P.mark P.disk R)
    (ho : Offers Y P.disk (Y.loc ∘ P.mark) cc (fun d => price d))
    (hp : ∀ d : ℕ, ∀ h δ₁ δ₂, δ₁ ≤ δ₂ → price d h δ₁ → price d h δ₂) :
    Supply Y cc R price := by
  intro M J _ tag j₀
  let s : Slip Y := { Z := Y, pass := Pass.id Y, σ := σ, port := P }
  have d := Dispatch.of_prerequisites
  obtain ⟨C⟩ := d.exists_etaleActionCover M
  have := (d.slopes C).domain
  obtain ⟨c, ret, cheap⟩ := ho C.T
  rw [(d.slopes C).degree] at cheap
  obtain ⟨mass, nets⟩ := (PacketSupply.of_prerequisites d).all s C c tag ret
  obtain ⟨w, -, full⟩ := nets _ le_rfl
  obtain ⟨b, home, ⟨j, he⟩, ht, hits⟩ := InsertionMatch.select w d j₀ id
  refine ⟨b, home _ rfl, ?_, fun p => (hits _ p).2, ?_⟩
  · intro i p
    obtain ⟨u, e⟩ := (hits i p).1
    rw [e]
    exact hr (w.z _ u).property
  · rw [ht, he]
    exact hp _ _ _ _ (mass w full j) cheap

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
