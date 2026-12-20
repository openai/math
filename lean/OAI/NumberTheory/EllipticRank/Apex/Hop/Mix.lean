module
public import OAI.NumberTheory.EllipticRank.Apex.Hop.Cuff
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Hop

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

open Filter Topology

def shift (i : C.I) (h : ℝ) :=
  h • dir (A.sz (C.z i)).solid.choose

lemma shift_in (i : C.I) {h} (hh : 0 < h) :
    C.shift i h ∈ interior (A.sz (C.z i)).cone :=
  Sector.smul_interior hh ((Sector.dir_mem_interior_cone _).mpr
    (A.sz (C.z i)).solid.choose_spec)

structure Works (h : ℝ) : Prop where
  cert : C.Valid 1
  pos : 0 < h
  le : h ≤ C.q
  mix : ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
    p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h

variable {C}

/-- Matching sums still land for small relative collar width and
small output shift, by compactness. -/
lemma Valid.works (g : C.Valid 1) : ∃ h, C.Works h := by
  refine Eventually.exists (f := 𝓝[>] 0) ?_
  have q := g.δ_pos.trans_le g.δ_le
  suffices ∀ᶠ h in 𝓝[>] 0,
      ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
        p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h by
    filter_upwards [Ioc_mem_nhdsGT q,this] with h hh e
    exact ⟨g,hh.1,hh.2,e⟩
  refine eventually_all.mpr fun i => ?_
  let X := (C.K i : Set (Slope ι))
  let Y := (A.sy (C.y i) : Set (Slope ι))
  let U := interior (A.sz (C.z i)).cone
  have tube : ∀ᶠ s : ℝ × ℝ × ℝ in 𝓝 (0,1-C.δ,C.δ), ∀ w ∈ X ×ˢ Y,
      s.2.1 • dir w.1 + s.2.2 • dir w.2 - C.shift i s.1 ∈ U := by
    refine ((C.K i).compact.prod (A.sy (C.y i)).compact)
      |>.eventually_forall_of_forall_eventually fun w hw =>
        (isOpen_interior.preimage (by unfold shift; fun_prop)).mem_nhds ?_
    rw [mem_preimage]
    simp only [shift,zero_smul,sub_zero]
    rw [← dir_mix (by ring),Sector.dir_mem_interior_cone]
    exact g.mix i _ hw.1 _ hw.2
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp tube
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh
  intro p hp r hr
  have a := cuff_vert hp
  have b := cuff_vert hr
  constructor
  · simp
    rw [abs_le] at a b
    constructor <;> linarith only [a,b]
  obtain ⟨x,_,u,hu,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hp
  obtain ⟨y,_,v,hv,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hr
  have d : dist (h,x,y) ((0:ℝ),1-C.δ,C.δ) < ε := by
    simp at a b
    simp only [Prod.dist_eq]
    cash [hh.1,hh.2,g.δ_pos,g.δ_le,g.q_le]
  rw [mem_ofPred_eq]
  exact interior_subset (H d (u,v) ⟨hu,hv⟩)

end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
