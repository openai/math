module

public import OAI.NumberTheory.BSD.C02.Packet.Split
public import OAI.NumberTheory.BSD.C02.Charge.Run

import OAI.NumberTheory.BSD.C02.Timbre.Analytic
import OAI.NumberTheory.RankCircuits.W.Depth

/-!
# Exporting spectral properties from wafers

In a wafer's ideal worlds, get the local persistence condition
for carts. Discard all relevant wall hyperplanes, then off-sector
each point has a neighborhood with vanishing spectrum on all cells
(by confinement on the positive side and forwardness of desk
worlds in general). And in-sector each band point has a neighborhood
with the mark on all cells, since every other sector is shielded.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits Spectrum DeskTheory Momentum
open Filter Topology MeasureTheory
open scoped NumberField RealInnerProductSpace

variable {K : NF} {P : Press K} {α : Type} {x : Desk P α}
variable {j : Job K} {i : j.I} {q : Plane}

structure Regular (j : Job K) (q : Plane) : Prop where
  nz : q.fst ≠ 0
  generic (i : j.I) : ∀ n ∈ (j.sector i).normals, ⟪n,q⟫ ≠ 0

lemma aeRegular (j : Job K) : ∀ᵐ q ∂Λ Plane, Regular j q := by
  have nz : ∀ᵐ q ∂Λ Plane, q.fst ≠ 0 := by
    simpa only [flat.inner_H] using Timbre.ae_wall flat.H_ne_zero 0
  have g : ∀ᵐ q ∂Λ Plane, ∀ i, ∀ n ∈ (j.sector i).normals, ⟪n,q⟫ ≠ 0 :=
    ae_all_iff.mpr fun i =>
      (ae_ball_iff (j.sector i).normals.countable_toSet).mpr fun n hn =>
        Timbre.ae_wall (ne_of_mem_of_not_mem hn (j.sector i).nz) 0
  exact (nz.and g).mono fun _ h => ⟨h.1,h.2⟩

lemma Regular.near (h : Regular j q) (hq : 0 < q.fst) :
    ∃ V ∈ 𝓝 q, ∀ U ⊆ V, ∀ i, q ∉ (j.sector i).region → (j.sector i).Shield U := by
  let V := {z : Plane | ∀ i, ∀ n ∈ (j.sector i).normals, 0 ≤ ⟪n,q⟫ → 0 ≤ ⟪n,z⟫}
  have v : V ∈ 𝓝 q := by
    show ∀ᶠ z in 𝓝 q, _
    refine eventually_all.mpr fun i =>
      (eventually_all_finset (j.sector i).normals).mpr fun n hn => ?_
    by_cases h0 : 0 ≤ ⟪n,q⟫
    · have c : Continuous (fun z : Plane => ⟪n,z⟫) := by fun_prop
      exact (c.continuousAt.eventually (le_mem_nhds
        (h0.lt_of_ne (h.generic i n hn).symm))).mono fun _ t _ => t
    · exact Eventually.of_forall fun _ t => (h0 t).elim
  refine ⟨V, v, ?_⟩
  intro U hu i hi
  have : ¬ ∀ n ∈ (j.sector i).normals, ⟪n,q⟫ < 0 := fun t => hi ⟨hq,t⟩
  push Not at this
  obtain ⟨n, hn, t⟩ := this
  exact ⟨n,hn, fun z hz => hu hz i n hn t⟩

lemma level (q : Plane) : Tendsto (fun z : Plane => z.fst) (𝓝 q) (𝓝 q.fst) := by
  apply Continuous.tendsto
  fun_prop

variable [Laws P] {f : α → 𝓞 j.req.F}

lemma Hue.off (h : Hue j i x f) (hq : Regular j q) (ht : q ∉ (j.sector i).region) :
    ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → Silent U x f := by
  rcases lt_or_gt_of_ne hq.nz with ha|ha
  · obtain ⟨a, qa, a0⟩ := exists_between ha
    exact ⟨_, level q (gt_mem_nhds qa), fun U hu hcell v g =>
      (Probing.single x v).forward flat _ hcell ⟨a,a0,fun _ hz => hu hz⟩ _⟩
  obtain ⟨V, v, sh⟩ := hq.near ha
  obtain ⟨a, a0, aq⟩ := exists_between ha
  obtain ⟨b,qb⟩ := exists_gt q.fst
  exact ⟨_, inter_mem v (level q (Ioo_mem_nhds aq qb)), fun U hu hcell =>
    h.fence.silent hcell ⟨a, b, a0, hu.trans Set.inter_subset_right⟩
      (sh U (hu.trans Set.inter_subset_left) i ht)⟩

lemma Hue.localMark (h : Hue j i x f) (hq : Regular j q)
    (ht : q ∈ (j.sector i).region → q.fst ∈ j.req.band) :
    ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → Mark j.req U x f := by
  by_cases hi : q ∈ (j.sector i).region
  · obtain ⟨V, v, sh⟩ := hq.near hi.1
    obtain ⟨b, bi, m⟩ := Band.exists_inside (ht hi)
    have bq : flat.slab b ∈ 𝓝 q := level q (Ioo_mem_nhds m.1 m.2)
    refine ⟨_, inter_mem v bq, fun U hu hcell => h.mark ?_ ?_⟩
    · have ub := hu.trans Set.inter_subset_right
      exact ⟨hcell,⟨_,_, b.pos, ub⟩,b,bi,ub⟩
    · exact fun k ne => sh U (hu.trans Set.inter_subset_left) k
        (Set.disjoint_left.mp (j.partition.disjoint ne.symm) hi)
  · obtain ⟨V,v,s⟩ := h.off hq hi
    exact ⟨V,v, fun U hu hcell => (s U hu hcell).mark⟩

variable [Timbre] [SenseFacts] [Finite α] {u : Plane → ℝ}

public theorem Hue.digits (h : Hue j i x f)
    (v : K.Pl) (g : 𝓞 j.req.F → Ainf v.1) (k : ℕ) (hu : Costed u)
    (hs : ∀ q ∈ (j.sector i).region, u q ≤ 0) :
    (digit 0 (g ∘ f) k u).Persists 0 (x.world v) := by
  refine SenseFacts.digit_persists _ _ _ _ hu ?_
  refine (aeRegular j).mono ?_
  intro q hq d hd
  obtain ⟨V,vq,t⟩ := h.off hq fun hi => (hs q hi).not_gt (hd.1.trans hd.2)
  refine ⟨V,vq, ?_⟩
  intro U cell _ huv
  have eq : (x.world v).proj baseFrame U (g ∘ f) = 0 := t U huv cell v g
  rw [eq]
  exact W.deep_zero

public theorem Hue.branches (h : Hue j i x f)
    (v : K.Pl) (hu : Costed u)
    (hs : ∀ q ∈ (j.sector i).region, q.fst ∉ j.req.band → u q ≤ 0) :
    (branch 0 (j.req.color v) 0 f j.req.order u).Persists 0 (x.world v) := by
  refine SenseFacts.branch_persists _ _ _ _ _ _ hu ?_
  refine (aeRegular j).mono ?_
  intro q hq d hd
  obtain ⟨V,vq,t⟩ := h.localMark hq fun hi =>
    Classical.byContradiction fun out => (hs q hi out).not_gt (hd.1.trans hd.2)
  exact ⟨V,vq, fun U cell _ huv => BranchDeep.of_mem (t U huv cell v)⟩

end OAI.NumberTheory.BSD.C02.Packet
