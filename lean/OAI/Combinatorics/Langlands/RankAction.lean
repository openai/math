module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Actions preserving rank
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

/-- An action on a ranked lattice preserving order and rank. -/
class RankAction (G L : Type*) [Group G] [Lattice L] [Ranked L] [MulAction G L] : Prop where
  mono (g : G) : Monotone (g • · : L → L)
  rk_smul (g : G) (x : L) : rk (g • x) = rk x

namespace RankAction

variable {G L : Type*} [Group G] [Lattice L] [Ranked L] [MulAction G L] [RankAction G L]
variable (g : G)

theorem le_iff (x y : L) : g • x ≤ g • y ↔ x ≤ y :=
  ⟨fun h => by simpa using mono g⁻¹ h, fun h => mono g h⟩

variable (L) in
def iso : L ≃o L where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_rel_iff' := le_iff g _ _

@[simp] theorem iso_apply (x : L) : iso L g x = g • x := rfl
@[simp] theorem iso_symm : (iso L g).symm = iso L g⁻¹ := OrderIso.ext rfl

theorem sup (x y : L) : g • (x ⊔ y) = g • x ⊔ g • y := (iso L g).map_sup ..
theorem inf (x y : L) : g • (x ⊓ y) = g • x ⊓ g • y := (iso L g).map_inf ..

theorem gap_smul (x y : L) : gap (g • x) (g • y) = gap x y := by
  simp [gap, ← inf, rk_smul]

theorem rdist_smul (x y : L) : rdist (g • x) (g • y) = rdist x y := by simp [rdist, gap_smul]

variable (L) in
theorem isometry [MetricSpace L] [RankMetric L] : Isometry (g • · : L → L) :=
  Isometry.of_dist_eq fun _ _ => by simp [dist_eq_rdist, rdist_smul]

instance : RankAction G Lᵒᵈ where
  mono g _ _ h := RankAction.mono (L := L) g h
  rk_smul g x := by
    change _ - rk (g • OrderDual.ofDual x) = _ - rk (OrderDual.ofDual x)
    rw [rk_smul]

variable [BoundedOrder L]

variable (L) in
theorem top : g • (⊤ : L) = ⊤ := (iso L g).map_top

variable (L) in
theorem bot : g • (⊥ : L) = ⊥ := (iso L g).map_bot

variable (L) in
def map : RankMono L L where
  toFun := (g • ·)
  monotone := mono g
  map_top := top L g
  map_bot := bot L g
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply _ := by simp [rk_smul]

@[simp] theorem map_apply (x : L) : map L g x = g • x := rfl
@[simp] theorem map_scale : (map L g).scale = 1 := rfl

end RankAction

end OAI.Combinatorics.Langlands
