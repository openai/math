module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Data
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLimAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost

/-!
# Combining cost properties
-/

public section
noncomputable section
open OAI.NumberTheory.BSD.RADCOM.C04.Lift OAI.NumberTheory.HeckeWeil.AR Filter
open scoped ENNReal Topology
universe u v

namespace OAI.NumberTheory.HeckeWeil.AR.Arith

theorem goodCost [CutAPI.{u}] [AngleAPI.{u,v}]
    {P : Type v} {ν : P → ℝ} (A : Arith.{u} ν) :
    GoodCost A.eht where
  lsc := A.lowerSemicontinuous_eht
  submod := A.eht_submod
  bot := A.eht_bot
  top := A.eht_top

end OAI.NumberTheory.HeckeWeil.AR.Arith

namespace OAI.NumberTheory.BSD.RADCOM.RankCone

variable {ι : Type*} {U : Ultrafilter ι} [FreeUl U] {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
variable {M : Type*} [RankLat M]

theorem goodCost (c : RankCone U L M r) (hs : Function.Surjective c.lim)
    (h : ∀ i, L i → ℝ≥0∞)
    (hsub : ∀ᶠ i in U, ∀ x y, h i (x ⊓ y) + h i (x ⊔ y) ≤ h i x + h i y)
    (hb : Tendsto (fun i => h i ⊥) U (𝓝 0)) (ht : Tendsto (fun i => h i ⊤) U (𝓝 0)) :
    GoodCost (c.relax h) where
  lsc := c.relax_lsc h hs
  submod := c.relax_submod h hs hsub
  bot := by
    rw [← c.lim_bot]
    exact le_antisymm (c.relax_le h _ hb) zero_le
  top := by
    rw [← c.lim_top]
    exact le_antisymm (c.relax_le h _ ht) zero_le

theorem goodCost_arith {P : ι → Type v} {ν : ∀ i, P i → ℝ} [AngleAPI.{u,v}]
    {A : ∀ i, Arith.{u} (ν i)}
    (c : RankCone U (fun i => (A i).L) M r) (hs : Function.Surjective c.lim) :
    GoodCost (c.relax (fun i => (A i).eht)) :=
  c.goodCost hs _ (.of_forall fun i => (A i).eht_submod)
    (by simp only [Arith.eht_bot]; exact tendsto_const_nhds)
    (by simp only [Arith.eht_top]; exact tendsto_const_nhds)

end OAI.NumberTheory.BSD.RADCOM.RankCone
