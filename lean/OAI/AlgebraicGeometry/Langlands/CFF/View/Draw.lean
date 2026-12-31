module

public import OAI.AlgebraicGeometry.Langlands.CFF.Limit

/-! # Drawing the spectrum -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace View

open NumberTheory.Langlands

variable {Γ : Frame K S A} (V : View Γ R)

include V in
theorem nonempty : Nonempty (Berk A) := ⟨Berk.pt (V.point 0)⟩

def draw (x : BLine K) : Berk A :=
  have := V.nonempty
  limUnder (V.cn x) (fun z => Berk.pt (V.point z))

variable [IsAlgClosed K] {x : BLine K}

theorem tendsto_draw (hx : x ∈ V.c.box.set) :
    Tendsto (fun z => Berk.pt (V.point z)) (V.cn x) (𝓝 (V.draw x)) := by
  have := V.cn_neBot hx
  choose y hy using fun a => V.limit x a
  have ht : Tendsto (fun z => (Berk.pt (V.point z) : A → ℝ)) (V.cn x) (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simp only [Berk.pt_apply]
    exact hy a
  obtain ⟨w, rfl⟩ := (Berk.isClosedEmbedding_coe (A := A)).isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  have hw : Tendsto (fun z => Berk.pt (V.point z)) (V.cn x) (𝓝 w) :=
    Berk.isClosedEmbedding_coe.tendsto_nhds_iff.mpr ht
  rw [show V.draw x = w from hw.limUnder_eq]
  exact hw

theorem tendsto_val (hx : x ∈ V.c.box.set) (a) :
    Tendsto (fun z => ‖V.point z a‖) (V.cn x) (𝓝 (V.draw x a)) :=
  (((Berk.continuous_eval a).tendsto _).comp (V.tendsto_draw hx)).congr (fun _ => Berk.pt_apply ..)

theorem continuousOn : ContinuousOn V.draw V.c.box.set :=
  continuousOn_cnBox _ (fun _ hx => V.tendsto_draw hx)

theorem draw_pt {z} (hz : pt z ∈ V.c.box.set) :
    V.draw (pt z) = Berk.pt (V.point z) := by
  have h := V.tendsto_draw hz
  rw [V.cn_eq (V.c.box.pt_mem_interior hz), BLine.cn_pt] at h
  exact tendsto_nhds_unique (h.mono_left (pure_le_nhds z)) (tendsto_pure_nhds _ _)

theorem surjOn : SurjOn V.draw V.c.box.set univ := by
  have hc := (V.c.box.isCompact.image_of_continuousOn V.continuousOn).isClosed
  intro y _
  refine (Berk.denseRange_pt (K := K)).induction_on y hc ?_
  intro z
  exact ⟨_, V.coord_mem z, by rw [V.draw_pt (V.coord_mem z), V.point_coord]⟩

include V in
theorem preconnected : PreconnectedSpace (Berk A) := by
  constructor
  rw [← Subset.antisymm (subset_univ _) V.surjOn]
  exact V.c.box.isConnected.isPreconnected.image _ V.continuousOn

theorem draw_eval (hx : x ∈ V.c.box.set)
    {f : affine (S : Set (Place k F))} (hf : f ≠ 0) :
    V.draw x (Γ.eval f) = V.D.wt f x := by
  have := V.cn_neBot hx
  refine tendsto_nhds_unique (V.tendsto_val hx _) ?_
  refine (((V.c.continuous_wt f.2) _ hx).tendsto.comp (cnBox_within ..)).congr' ?_
  filter_upwards [cnBox_mem _ x] with z hz
  exact (V.norm_point_eval hz hf).symm

end View

end OAI.AlgebraicGeometry.Langlands.CFF
