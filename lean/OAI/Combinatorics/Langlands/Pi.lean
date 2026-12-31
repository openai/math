module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finite product rank

A finite product of ranked lattices, with rank the sum of component ranks.

As usual, the rank metric is not installed as instance; note Pi can already have a topology
(even through a locally activated metric on factors), so if you install the rank metric
locally, also install the topology/uniformity it induces and avoid using Pi-specific
topological results unless you first reconcile the topologies.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

open Set Filter

variable {ι : Type*} {L : ι → Type*}

section Ranked
variable [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]

instance [Finite ι] : Ranked (∀ i, L i) :=
  letI := Fintype.ofFinite ι
  { rk := fun x => ∑ i, rk (x i)
    rk_strictMono := by
      rintro x y h
      obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
      exact Finset.sum_lt_sum (fun j _ => rk_mono (hle j))
        ⟨i, Finset.mem_univ i, rk_strictMono hi⟩
    rk_sup_add_rk_inf := by
      intro x y
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rk_sup_add_rk_inf (x i) (y i) }

theorem rk_pi [inst : Fintype ι] (x : ∀ i, L i) : rk x = ∑ i, rk (x i) :=
  Finset.sum_congr (congrArg (@Finset.univ ι) (Subsingleton.elim (Fintype.ofFinite ι) inst))
    fun _ _ => rfl

theorem gap_pi [Fintype ι] (x y : ∀ i, L i) : gap x y = ∑ i, gap (x i) (y i) := by
  rw [gap, rk_pi, rk_pi, ← Finset.sum_sub_distrib]
  rfl

theorem rdist_pi [Fintype ι] (x y : ∀ i, L i) :
    rdist x y = ∑ i, rdist (x i) (y i) := by
  rw [rdist, gap_pi, gap_pi, ← Finset.sum_add_distrib]
  rfl

theorem rdist_apply_le [Finite ι] (x y : ∀ i, L i) (i : ι) :
    rdist (x i) (y i) ≤ rdist x y := by
  let := Fintype.ofFinite ι
  rw [rdist_pi]
  exact Finset.single_le_sum (f := fun j => rdist (x j) (y j))
    (fun _ _ => rdist_nonneg ..) (Finset.mem_univ i)

instance [Finite ι] [∀ i, RankCC (L i)] : RankCC (∀ i, L i) where
  complete x y := by
    let (i : ι) := Ranked.metricSpace (L i)
    let m := Ranked.metricSpace (∀ i, L i)
    let := m.toUniformSpace
    let := m.toUniformSpace.toTopologicalSpace
    intro f hf h
    have aux (i : ι) :
        ∃ z ∈ Icc (x i) (y i), Tendsto (fun a => rdist (a i) z) f (nhds 0) := by
      let p (a : ∀ i, L i) := a i
      have hp : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun a b => by
        rw [NNReal.coe_one, one_mul]
        exact rdist_apply_le a b i
      have hi : map p f ≤ 𝓟 (Icc (x i) (y i)) := by
        apply le_trans (map_mono (m := p) h)
        rw [map_principal, principal_mono]
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨ha.1 i, ha.2 i⟩
      obtain ⟨z, hz, hl⟩ := RankCC.complete _ _ _ (hf.map hp.uniformContinuous) hi
      exact ⟨z, hz, tendsto_iff_dist_tendsto_zero.mp (show Tendsto p f (nhds z) from hl)⟩
    choose z hz hl using aux
    refine ⟨z, ⟨fun i => (hz i).1, fun i => (hz i).2⟩, ?_⟩
    apply tendsto_id'.mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun a => rdist a z) f (nhds 0)
    let := Fintype.ofFinite ι
    simpa only [rdist_pi, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hl i)

end Ranked

instance [Finite ι] [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)] :
    CutOK (∀ i, L i) where
  rk_bot := by
    let := Fintype.ofFinite ι
    rw [rk_pi]
    exact Finset.sum_eq_zero fun i _ => show rk (⊥ : L i) = 0 from CutOK.rk_bot

end OAI.Combinatorics.Langlands
