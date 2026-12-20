module

public import OAI.NumberTheory.EllipticRank.ANG.Polyhedron

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

def hullSet (k l : Sector ι) : Set (Slope ι) :=
  {x | ∃ p ∈ k.cone, dir x - p ∈ l.cone}

lemma hullSet_left (k l : Sector ι) : k.carrier ⊆ hullSet k l :=
  fun x m => ⟨dir x,(Sector.dir_mem_cone x).mpr m,by simp⟩

lemma hullSet_poly (k l : Sector ι) : Poly (hullSet k l) := by
  let r := ContinuousLinearMap.fst ℝ (Mom ι) (Mom ι)
  let p := ContinuousLinearMap.snd ℝ (Mom ι) (Mom ι)
  obtain ⟨F,h⟩ := (((PolyCone.sector k).preimage p).inter
    ((PolyCone.sector l).preimage (r - p))).proj
  exact ⟨F, fun x => h (dir x)⟩

lemma hullSet_compact (k l : Sector ι) : IsCompact (hullSet k l) := by
  let g (z : Mom ι × Mom ι) (i : ι) := (z.1 + z.2) (some i)
  apply (((k.cone_slice_compact 1).prod (l.cone_slice_compact 1)).image
    (show Continuous g by unfold g; fun_prop)).of_isClosed_subset (hullSet_poly k l).isClosed
  rintro x ⟨p,m,n⟩
  refine ⟨(p,dir x - p), ⟨⟨m,?_⟩,⟨n,?_⟩⟩, ?_⟩
  · simpa using Sector.nonneg n
  · simpa using Sector.nonneg m
  · ext; simp [g]

/-- Hull of two sectors. -/
def hull (k l : Sector ι) : Sector ι :=
  ⟨hullSet k l, hullSet_poly k l, hullSet_compact k l, k.solid.mono (interior_mono (hullSet_left k l))⟩

lemma hull_left (k l : Sector ι) : k ≤ hull k l := hullSet_left k l
lemma hull_right (k l : Sector ι) : l ≤ hull k l := fun x m =>
  ⟨0,k.zero_mem_cone,by simpa using (Sector.dir_mem_cone x).mpr m⟩

variable {k l : Sector ι}

lemma hull_split {r : Mom ι} (m : r ∈ (hull k l).cone) :
    ∃ p ∈ k.cone, ∃ q ∈ l.cone, p + q = r := by
  obtain ⟨t,t0,x,⟨p,p0,q0⟩,rfl⟩ := m
  exact ⟨_,Sector.smul t0 p0,_,Sector.smul t0 q0,by rw [←smul_add,add_sub_cancel]⟩

lemma hull_le {n : Sector ι} (m : k ≤ n) (j : l ≤ n) :
    hull k l ≤ n := by
  intro x mx
  obtain ⟨p,h,q,g,e⟩ := hull_split ((Sector.dir_mem_cone x).mpr mx)
  exact (Sector.dir_mem_cone _).mp (e ▸ Sector.add (Sector.cone_mono m h) (Sector.cone_mono j g))

lemma side_cone {f : Face ι} (m : k.carrier ⊆ side f) {p : Mom ι} (hp : p ∈ k.cone) :
    f p ≤ 0 := by
  obtain ⟨t,t0,x,h,rfl⟩ := hp
  rw [map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos t0 (m h)

lemma hull_side {f : Face ι} (m : k.carrier ⊆ side f) (j : l.carrier ⊆ side f) :
    (hull k l).carrier ⊆ side f := by
  intro x hx
  obtain ⟨p,h,q,g,e⟩ := hull_split ((Sector.dir_mem_cone x).mpr hx)
  change f (dir x) ≤ 0
  rw [← e,map_add]
  exact add_nonpos (side_cone m h) (side_cone j g)

lemma hull_interior {r : Mom ι} (m : r ∈ interior (hull k l).cone) :
    ∃ p ∈ interior k.cone, ∃ q ∈ interior l.cone, p + q = r := by
  obtain ⟨x,hx⟩ := k.solid
  obtain ⟨y,hy⟩ := l.solid
  have t : Tendsto (fun t : ℝ => r - t • (dir x + dir y)) (𝓝[>] 0) (𝓝 r) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const (dir x + dir y)).const_sub r
  obtain ⟨t,t0,g⟩ := ((eventually_mem_nhdsWithin).and (t.eventually
    (mem_interior_iff_mem_nhds.mp m))).exists
  obtain ⟨p,h,q,j,e⟩ := hull_split g
  exact ⟨_, Sector.interior_add
      (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hx)) h,
    _, Sector.interior_add
      (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hy)) j,
    by rw [add_add_add_comm, ← smul_add,e,add_sub_cancel]⟩

end OAI.NumberTheory.EllipticRank.ANG
