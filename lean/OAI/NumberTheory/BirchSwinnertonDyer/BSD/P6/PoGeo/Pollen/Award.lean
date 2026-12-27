module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Foster

/-!
# CY period flexibility

Blueprints for families offering compact-limit toric nonvanishing
or cusp period jets of arithmetic Gevrey type, with auxiliary jet
generation in both cases.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Plate Ad.Door Common.TruncPath Filter
open scoped TensorProduct

abbrev Probe := ∀ (L : Latch) (t : Tip L.U), Arc t.base L.one → ℂ → Univ t.base

variable {n : ℕ}

/-- A blueprint with sparse spanning auxiliary jets and prescribed behavior
of the spilled top form at the cusp, after enrollment. -/
@[expose] def Offers (u : Probe) (m : ℕ) (b : BaseLeaf (2*n) Qbar)
    (G : (ℂ → ℂ ⊗[ℚ] U.B b.g) → Prop) : Prop :=
  ∃ N, ∃ p : Blueprint (2*n) Qbar, p.atZero = b.square ∧
    ∀ (L : Latch) t a (bk : BaseLeaf (2*n) L.K) (F : Flower L (2*n)), F.Splits bk →
      bk.bc L.K.val.toRingHom = b → F.blue = p → ∀ S : Sky F t a,
        FullJet m N (S.omega ∘ u L t a) ∧
        ∃ j : Spill S.seed (U.center b.g), G (fun τ => spill j.sp (S.omega (t.mark τ)))

theorem awards :
    ∃ u : Probe, ∀ n m : ℕ, 0 < n → 0 < m → ∀ b : BaseLeaf (2*n) Qbar,
      (U.top b.g (U.inv b.g) ≠ 0 →
        Offers u m b (fun g => ∀ᶠ τ in high, g τ ≠ 0)) ∧
      (b.Potent → ∀ v ∈ (U.center b.g).D, ∀ w ∈ (U.center b.g).D,
        Offers u m b (WishJet (U.center b.g) v w)) := by
  exact ⟨fun _ _ => auxGerm, fun _ _ _ hm b => ⟨
    fun h => foster hm b (Cusp.feasible_toric b h),
    fun h v hv w hw => foster hm b (Cusp.feasible_wish b h v hv w hw)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
