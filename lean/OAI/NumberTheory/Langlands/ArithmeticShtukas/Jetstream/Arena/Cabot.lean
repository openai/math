module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Taxi
import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Rank costs in bulk
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}

open LatticeModifications PIT Filter
open scoped ENNReal Topology

variable {I : Type} {U : UFrame I}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] (m : Bulk U C)

namespace Arena

@[instance_reducible]
def bulk (x : ∀ i, Arena (C i) n) : Arena m.plan.cat n where
  obj v := m.obj (fun i => (x i).obj v)
  edge v w g := m.plan.map _ _ fun i => (x i).edge v w g
  hi v := m.plan.sub _ fun i => (x i).hi v
  lo v := m.plan.sub _ fun i => (x i).lo v


set_option backward.isDefEq.respectTransparency.types false in
theorem bulk_gauge (x : ∀ i, Arena (C i) n) (k) (t) :
    Nonempty (IsoA (m.obj (fun i => (x i).gauge k t)) ((bulk m x).gauge k t)) := by
  let F : Fuse C m.plan.cat :=
    ⟨m.plan.into (Ac.eval _) (fun _ => trivial),
      m.plan.into_exact _ _ (.of_forall (Ac.eval_exact _))⟩
  have cp {X : ∀ i, C i} (S : ∀ i, Sb (X i)) :
      (F.link X).Cut S (m.plan.sub _ S) := by
    refine (F.cut_cut S).trans ?_
    unfold Fuse.cut
    simp only [F, ULPlan.into_sub, Fuse.eval_pack]

  let c : Taxi F x (bulk m x) := {
    seat _ := F.link _
    edges _ _ _ := F.arrow_map _
    roof _ := cp _
    floor _ := cp _ }
  exact c.gauge_iso k t

theorem bulk_cost (x : ∀ i, Arena (C i) n) (k) (f : Runway → ℝ)
    (nn : ∀ t, 0 ≤ f t)
    (h : ∀ t, elen _ ((bulk m x).gauge k t) = ENNReal.ofReal (f t)) :
    Tendsto (fun i => m.factor i * (x i).cost (len _) k) U.f (𝓝 (shortage f)) := by
  let g i t := m.factor i * len _ ((x i).gauge k t)
  have a t : Tendsto (fun i => g i t) U.f (𝓝 (f t)) := by
    have step : Tendsto (fun i => ENNReal.ofReal (g i t)) U.f (𝓝 (ENNReal.ofReal (f t))) := by
      rw [← h, ← (elen _).iso (bulk_gauge m x k t).some]
      refine (m.plan.tendsto_elen _).congr (fun i => ?_)
      exact (ENNReal.ofReal_mul (m.nonneg i)).symm
    have b := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp step
    rw [ENNReal.toReal_ofReal (nn t)] at b
    exact b.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (m.nonneg i) ((len _).nonneg _))
  have result : Tendsto (fun i => shortage (g i)) U.f (𝓝 (shortage f)) :=
    tendsto_const_nhds.max ((a .mid).sub ((a .source).add (a .target)))
  exact result.congr (fun i => shortage_mul _ (m.nonneg i))

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
