module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunEdges
public import Mathlib.Topology.Algebra.Group.Order
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OAI.NumberTheory.Langlands.ScoreCutLimit

/-!
# Paired indicator deficits for opposite specialization

Layer integrals will allow detected motion at a **single** cut
to force positive Busemann sum for unbounded opposite actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Scope

open Set _root_.Filter Topology MeasureTheory

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W] (R : Scope L W)

def slice (x : Score2 L) (z : R.Room) (t : ℝ) :=
  R.J (Score2.ind (x.ge t)) z - if t ≤ 0 then rk z else 0

def shadow (x y : Score2 L) (z : R.Room) (t : ℝ) :=
  rk z - R.J (Score2.ind (x.ge t)) z - R.J (Score2.ind (y.gt (-t))) z

variable {R} (h : R.Valid)
include h

namespace Valid

open Langlands

variable [SunAPI]

lemma orbit_J {α : Type*} {l : Filter α} {u : α → Score2 L} {v : α → R.Room} {x z}
    (a : Tendsto u l (𝓝 x)) (b : Tendsto v l (𝓝 z)) :
    Tendsto (fun i => R.J (u i) (v i)) l (𝓝 (R.J x z)) := by
  simp_rw [h.sf.J_eq]
  have c : LipschitzWith 1 R.dir :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using h.sf.dir_dist x y
  exact (((c.continuous.tendsto x).comp a).busemann tendsto_const_nhds b).neg

variable [RoomAPI]

lemma depth_integral (x) {u} (m : R.Sees u) :
    Integrable (R.slice x (R.pt u)) ∧ R.J x (R.pt u) = ∫ t, R.slice x (R.pt u) t := by
  obtain ⟨a,b,g,k⟩ := h.bounded m
  have lo := (h.pt_le_iff (h.sees_base _) m).mpr g
  have hi := (h.pt_le_iff m (h.sees_base _)).mpr k
  have ab := rk_mono (lo.trans hi)
  rw [h.fm.rk_pt (h.sees_base _), h.fm.rk_pt (h.sees_base _),
    h.height_base,h.height_base] at ab
  rw [h.fm.pt_base] at lo hi
  have i j : h.prism.fee (R.pt u) a b j = R.J (Score2.ind j) (R.pt u) := by
    rw [← h.J_prism]
    exact (h.prism.J_ind ab lo hi j).symm
  have p := (h.prism.hasRay x.l2).by_layer x.l2.l1 ab lo hi
  simp_rw [i,h.J_top,h.J_prism] at p
  exact p
lemma shadow_integral (x y) {u} (m : R.Sees u) :
    Integrable (R.shadow x y (R.pt u)) ∧
    -(R.J x (R.pt u) + R.J y (R.pt u)) = ∫ t, R.shadow x y (R.pt u) t := by
  obtain ⟨ix,ex⟩ := h.depth_integral x m
  obtain ⟨iy,ey⟩ := h.depth_integral y m
  have p := (volume : Measure ℝ).measurePreserving_neg
  have e : (fun t => -(R.slice x (R.pt u) t + R.slice y (R.pt u) (-t))) =ᵐ[volume]
      R.shadow x y (R.pt u) := by
    filter_upwards [p.quasiMeasurePreserving.ae y.ae_ge_eq_gt,
      show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t g n
    simp only [slice,shadow,g]
    split_ifs <;> grind
  have ineg : Integrable (fun t => R.slice y (R.pt u) (-t)) :=
    p.integrable_comp_of_integrable iy
  refine ⟨((ix.add ineg).neg).congr e,?_⟩
  rw [← integral_congr_ae e, integral_neg, integral_add ix ineg,
    p.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding,ex,ey]

lemma no_shadow {x y} (nn : ∀ z t, 0 ≤ R.shadow x y z t) {z}
    (hz : R.J x z + R.J y z = 0) (t) : R.shadow x y z t = 0 := by
  apply le_antisymm _ (nn z t)
  by_contra! p
  have c : Tendsto (fun a : R.Room × ℝ => R.shadow x y a.1 a.2) (𝓝 z ×ˢ 𝓝[<] t)
      (𝓝 (R.shadow x y z t)) := by
    let := Ranked.metricSpace L
    have i : Continuous (Score2.ind (L:=L)) := by simpa using
      (Score2.continuous_dilate_ind (L:=L) zero_le_one)
    simp only [shadow, ← h.J_top]
    apply Tendsto.sub (Tendsto.sub (h.orbit_J tendsto_const_nhds tendsto_fst)
      (h.orbit_J ?_ tendsto_fst)) (h.orbit_J ?_ tendsto_fst)
    · exact (i.tendsto _).comp ((x.tendsto_ge_left t).comp tendsto_snd)
    · exact (i.tendsto _).comp ((y.tendsto_gt_right (-t)).comp
        (tendsto_neg_nhdsLT.comp tendsto_snd))
  obtain ⟨d,d0,dt⟩ := exists_between p
  obtain ⟨U,u,V,v,b⟩ := mem_prod_iff.mp (c (lt_mem_nhds dt))
  obtain ⟨s,st,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp v
  have lp : 0 < volume.real (Ioo s t) * d := by
    rw [Real.volume_real_Ioo]; exact mul_pos (lt_max_of_lt_left (sub_pos.mpr st)) d0
  have small : ∀ᶠ q in 𝓝 z, -(R.J x q + R.J y q) < volume.real (Ioo s t) * d :=
    (((h.orbit_J tendsto_const_nhds tendsto_id).add
      (h.orbit_J tendsto_const_nhds tendsto_id)).neg).eventually
        (gt_mem_nhds (by rwa [hz,neg_zero]))
  obtain ⟨_,⟨qU,e⟩,q,m,rfl⟩ := mem_closure_iff_nhds.mp (h.fm.dense_pt z) _
    (inter_mem u (show _ from small))
  obtain ⟨i,j⟩ := h.shadow_integral x y m
  simp only [mem_ofPred] at e
  apply not_le_of_gt e
  rw [j]
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Ioo]
  refine integral_mono ?_ i fun r => ?_
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (measure_Ioo_lt_top.ne)
  · by_cases r' : r ∈ Ioo s t
    · rw [indicator_of_mem r']
      exact le_of_lt (b (a:=(R.pt q,r)) ⟨qU,sub r'⟩)
    · rw [indicator_of_notMem r']
      exact nn _ _

end Valid
end Section.Scope
end OAI.NumberTheory.Langlands.BlochKato
