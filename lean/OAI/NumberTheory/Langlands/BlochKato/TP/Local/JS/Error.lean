module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Upper
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Sample bound on a cut, with fixed endpoint error
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio LinearMap

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric E.R D} {K : Set D} {c d e : D}
  {ι : Type} [Fintype ι] {A : ℝ}
  {L : Type} [AddCommGroup L] [Module E.R L]

local notation "G" => fun (J : Set D) (t : D) => (DC.cycles (Fabric.slot F J t) 0 : Type)

def endpointError (E : Point) (F : Fabric E.R D) (K : Set D) (n : ℕ) (d₀ e₀ : D) : ℝ :=
  (E.length ((F.slot K d₀).H 1)).toReal + n * (E.length ((F.slot K e₀).cycles 0)).toReal

lemma cut_error (pos : F.Pos)
    (finite : ∀ d, E.length (G K d) ≠ ⊤)
    (finite1 : ∀ d, E.length ((F.slot K d).H 1) ≠ ⊤)
    (cm : F.Monic K c)
    (hv : E.length (G (insert c K) d) ≠ ⊤)
    (le : d ≤ e)
    (ha : 0 ≤ A)
    (mask : Module.End E.R (G (insert c K) d))
    (r : G (insert c K) d →ₗ[E.R] L)
    (samples : ι → G K d →ₗ[E.R] G K e)
    (tests : ι → Module.End E.R (G (insert c K) d))
    (sq : ∀ i, (F.cut K c e).cycles 0 ∘ₗ samples i =
      (F.up _ le).cycles 0 ∘ₗ tests i ∘ₗ (F.cut K c d).cycles 0)
    (kill : ∀ x, (∀ i, samples i x = 0) → r ((F.cut K c d).cycles 0 x) = 0)
    (tile : ∀ i, A * E.rk (tests i * mask) = E.rk mask) :
    A * E.rk (r ∘ₗ mask) ≤ Fintype.card ι * E.rk mask +
      A * endpointError E F K (Fintype.card ι) (d-c) (e-c) := by
  let δ := (cm.short d).δ 0 1 rfl ∘ₗ (F.slot _ d).mkH 0
  refine masked_upper hv (finite _) (finite1 _) (finite _) mask r samples tests _ _ _
    δ ?_ ((F.up _ (sub_le_self _ cm.nonneg)).cycles 0) ?_ sq kill ha tile
  · intro z hz
    obtain ⟨w,hw⟩ := ((cm.short d).exact_H_δ 0 1 rfl ((F.slot _ d).mkH 0 z)).mp (mem_ker.mp hz)
    obtain ⟨x,rfl⟩ := (pos.slot _ _).bij.2 w
    exact ⟨x, (pos.slot _ _).inj hw⟩
  · intro z hz
    obtain ⟨w,hw⟩ := ((cm.short e).exact_H 0 ((F.slot _ e).mkH 0 z)).mp (by
      rw [DC.Hom.H_mkH, mem_ker.mp hz, map_zero])
    obtain ⟨x,rfl⟩ := (pos.slot _ _).bij.2 w
    exact ⟨x, (pos.slot _ _).inj hw⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
