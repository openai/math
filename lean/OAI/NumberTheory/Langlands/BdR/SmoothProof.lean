module

public import OAI.NumberTheory.Langlands.RingModel
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
import OAI.NumberTheory.Langlands.BdR.Filtration
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Smooth elements of BdR

Part of the proof of `PeriodRingFacts`. Tate's H⁰ computation comes in here.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BdR

open ArithmeticGeometry.Langlands

open Topology

variable [PeriodRings] [PeriodRingModel] [Sen.TateH0]
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (hH : IsOpen (H : Set (Gp p)))

include hH in
private theorem coeff_nonzero {x : BdR p} (hx : ∀ g : H, g • x = x) (hne : x ≠ 0) :
    x ∈ fil p 0 ∧ coeff p 0 x ≠ 0 := by
  obtain ⟨n, hn, h⟩ := exists_lead hne
  suffices n = 0 by subst n; exact ⟨hn, h⟩
  by_contra hn'
  exact h (Sen.TateH0.twist hH hn' (fun g =>
    (coeff_smul (g : Gp p) hn).symm.trans (congrArg (coeff p n) (hx g))))

include hH in
public theorem invariant_of_tate {x : BdR p} (hx : ∀ g : H, g • x = x) :
    ∃ a : IntermediateField.fixedField H, algebraMap (QpBar p) (BdR p) a = x := by
  rcases eq_or_ne x 0 with rfl | hne
  · exact ⟨0, map_zero _⟩
  have h (g : H) : g • coeff p 0 x = coeff p 0 x := by
    have e := (coeff_smul (g : Gp p) (coeff_nonzero hH hx hne).1).symm
    rw [zpow_zero, one_smul] at e
    exact e.trans (congrArg _ (hx g))
  obtain ⟨a, ha⟩ := Sen.TateH0.invariant hH h
  let y := algebraMap (QpBar p) (BdR p) a
  have hy (g : H) : g • y = y :=
    (smul_bar (g : Gp p) a).trans (congrArg _ (a.property g))
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra hne'
  refine (coeff_nonzero hH (x := y - x) (fun g => by rw [smul_sub, hy, hx]) hne').2 ?_
  rw [map_sub, coeff_bar, sub_eq_zero, ← ha]
  rfl

public theorem smooth_of_tate (x : BdR p) (hx : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a : QpBar p, algebraMap _ (BdR p) a = x := by
  let H := MulAction.stabilizer (Gp p) x
  obtain ⟨a, ha⟩ := invariant_of_tate (H.isOpen_of_mem_nhds (g := 1) hx) (x := x)
    (fun g => g.property)
  exact ⟨a, ha⟩

public theorem fixed_of_tate (x : BdR p) (hx : ∀ g : Gp p, g • x = x) :
    ∃ a : ℚ_[p], algebraMap _ (BdR p) a = x := by
  obtain ⟨y, rfl⟩ := smooth_of_tate x (Filter.Eventually.of_forall hx)
  have hy (g : Gp p) : g y = y :=
    (algebraMap (QpBar p) (BdR p)).injective ((smul_bar g y).symm.trans (hx g))
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy
  exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩

end OAI.NumberTheory.Langlands.BdR
