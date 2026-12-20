module

public import OAI.NumberTheory.BSD.C14.Signed.Transport.RMap
public import OAI.NumberTheory.BSD.C04.RLim.FLim

/-! Weak and strong flag limits without surjectivity. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]

namespace RMap

/-- See `RLim.FLim`. -/
structure FLim (r : RMap U k L K) (x : ∀ i, F (L i)) (y : F K) : Prop where
  scut_le (t : ℝ) : scut y t ≤ r.lim (fun i => cut (x i) t)
  le_cut (t : ℝ) : r.lim (fun i => cut (x i) t) ≤ cut y t

/-- See `RLim.FLim2`. -/
structure FLim2 (r : RMap U k L K) (x : ∀ i, F (L i)) (y : F K) : Prop
    extends FLim r x y where
  tendsto_size_sq : Tendsto (fun i => k i * size (x i) ^ 2) U (𝓝 (size y ^ 2))

/-- Flag limit if it exists, zero otherwise. -/
def flim (r : RMap U k L K) (x : ∀ i, F (L i)) : F K := by
  classical
  exact if h : ∃ y, r.FLim x y then h.choose else 0

end RMap

namespace RLim

variable (r : RLim U k L K) {x : ∀ i, F (L i)} {y : F K}

lemma toRMap_FLim : r.toRMap.FLim x y ↔ r.FLim x y :=
  ⟨fun h => ⟨h.scut_le, h.le_cut⟩, fun h => ⟨h.scut_le, h.le_cut⟩⟩

lemma toRMap_FLim2 : r.toRMap.FLim2 x y ↔ r.FLim2 x y :=
  ⟨fun h => ⟨(toRMap_FLim r).mp h.toFLim, h.tendsto_size_sq⟩,
    fun h => ⟨(toRMap_FLim r).mpr h.toFLim, h.tendsto_size_sq⟩⟩

end RLim
end OAI.NumberTheory.BSD
