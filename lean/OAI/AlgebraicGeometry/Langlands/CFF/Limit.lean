module

public import OAI.AlgebraicGeometry.Langlands.CFF.BoxCn
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Center
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Patch
import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel

/-! # Limits of model evaluations -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

open NumberTheory.Langlands

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open BLine Study Polynomial

variable [IsAlgClosed K]

omit [CompleteSpace K] in
private theorem poly_limit (x : BLine K) (l : Filter K) (hl : Tendsto pt l (𝓝 x)) :
    ∀ f ∈ (aeval (R := K) (id : K → K)).range, NormLimit l f := by
  rintro _ ⟨P, rfl⟩
  change NormLimit l (aeval id P)
  induction P using Berk.split_induction with
  | const a =>
    rw [aeval_C]
    exact ⟨‖a‖, tendsto_const_nhds⟩
  | linear a =>
    rw [map_sub, aeval_X, aeval_C]
    refine ⟨x a, (((continuous_eval a).tendsto x).comp hl).congr ?_⟩
    intro z
    exact dist_eq_norm_sub _ _
  | mul P Q hp hq =>
    rw [map_mul]
    obtain ⟨_, hp⟩ := hp
    obtain ⟨_, hq⟩ := hq
    unfold NormLimit
    simp_rw [Pi.mul_apply, norm_mul]
    exact ⟨_, hp.mul hq⟩

namespace View

variable {Γ : Frame K S A} (V : View Γ R)

def cn (x : BLine K) : Filter K := cnBox V.c.box x

section

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] [IsAlgClosed K]

theorem cn_pt (x) : Tendsto pt (V.cn x) (𝓝 x) := cnBox_pt ..

theorem cn_mem (x) : ∀ᶠ z in V.cn x, pt z ∈ V.c.box.set := cnBox_mem ..

theorem cn_eq {x} (hx : x ∈ interior V.c.box.set) : V.cn x = x.cn :=
  cnBox_eq _ hx

theorem patch {w : Place k F} {x : BLine K} {s : ℝ}
    (hx : V.D.r w x < s) (hs : s < 1) :
    let U := {z | pt z ∈ V.c.box.set ∧ V.D.r w (pt z) ≤ s}
    V.Patch w U ∧ U ∈ V.cn x := by
  intro U
  refine ⟨⟨fun _ h => h.1, s, ((V.D.r_nonneg ..).trans hx.le), hs, fun _ h => h.2⟩, ?_⟩
  filter_upwards [V.cn_mem x,
    (((V.D.continuous_r w).tendsto x).comp (V.cn_pt x)).eventually (gt_mem_nhds hx)] with z h h'
  exact ⟨h, h'.le⟩

theorem exists_patch {x : BLine K} (hx : x ≠ gauss 0 1) :
    ∃ U ∈ V.cn x, ∃ w, V.Patch w U := by
  obtain ⟨w, hw⟩ := V.D.exists_r_lt hx
  obtain ⟨s, h, hs⟩ := exists_between hw
  exact ⟨_, (V.patch h hs).2, w, (V.patch h hs).1⟩

end

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem cn_neBot {x} (hx : x ∈ V.c.box.set) : (V.cn x).NeBot := cnBox_neBot _ hx

theorem limit (x : BLine K) (a : A) :
    NormLimit (V.cn x) (fun z => V.point z a) := by
  by_cases hx : x = gauss 0 1
  · subst x
    let L := Γ.alg.map (AlgHom.pi V.point)
    rw [V.cn_eq (V.c.inner_box V.c.center_inner)]
    have hap : ApproxOn L univ (fun z => V.point z a) :=
      V.approx_all (fun f => (perfOn_mem (A := L)
        (show (fun z => V.point z (Γ.eval f)) ∈ L from ⟨_, Γ.eval_mem f, rfl⟩)).approx) _
    refine hap.limit univ_mem ?_
    rintro _ ⟨b, hb, rfl⟩
    by_cases hn : b = 0
    · rw [hn, map_zero]
      exact ⟨‖(0 : K)‖, tendsto_const_nhds (x := ‖(0 : K)‖)⟩
    obtain ⟨_, _, _, _, _, ht⟩ := V.reduce_center hb hn
    exact ⟨_, ht⟩
  · obtain ⟨U, hm, w, hp⟩ := V.exists_patch hx
    exact (V.approx_all (hp.approx_eval
      (show id ∈ (aeval (R := K) (id : K → K)).range from ⟨X, aeval_X _⟩)) a).limit
        hm (poly_limit x _ (V.cn_pt x))

end View

end OAI.AlgebraicGeometry.Langlands.CFF
