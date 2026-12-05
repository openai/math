module

public import OAI.DifferentialTopology.Handles.FingerHeight
public import OAI.DifferentialTopology.Handles.NormalCrossings

namespace OAI

@[expose] public section

/-! Chord relations through a new double point. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def crossingCoordinates (c : normalThreeSpace → ℝ) (p : fingerCoordinates) :
    coordinatePlane×coordinatePlane :=
   ((p.1, p.2.1.2), (p.1-c p.2, p.2.2))

variable {c : normalThreeSpace → ℝ} {x : ℝ}

lemma crossingCoordinates_localDiffeoAt (t : ℝ)
 (k : SmoothAt c (longitudinalAxis x)) (a : LocalDiffeoAt (c ∘ longitudinalAxis) x) :
   LocalDiffeoAt (crossingCoordinates c) (t, longitudinalAxis x) := by

 have : SmoothAt c (t, longitudinalAxis x).2 := k
 apply ImmersionAt.localDiffeoAt_of_dim_eq _ (by simp only[crossingCoordinates, localDim_eq_finrank]; simp)
 refine ⟨by unfold crossingCoordinates; fun_prop,?_⟩
 rintro ⟨d, ⟨u, b⟩, e⟩ _ h
 unfold crossingCoordinates at h
 simp only[differentialProc] at h
 simp only [longitudinalAxis, tangentProjection_eq_id] at h

 change ((d, b), (d-differential c (longitudinalAxis x) ((u, b), e), e)) = ((0, 0), (0, 0)) at h

 simp only [Prod.mk.injEq] at h
 obtain ⟨⟨rfl, rfl⟩, h, rfl⟩ := h
 have p : u = 0 := a.injectiveDifferential _ (by simp[mem_tangentSpace_vector]) (by
    rw[differential_apply_comp (smoothAt_longitudinalAxis x) k]

    have w : differential longitudinalAxis x u = ((u, 0), 0) := by
      change differential (fun x : ℝ => ((x, (0 : ℝ)), (0 : ℝ))) x u = _
      simp[differentialProc, tangentProjection_eq_id]
    rw[w]
    exact (sub_eq_zero.mp h).symm)
 rw[p]; rfl

lemma fixedPanel_iff_fst_zero {p : fingerCoordinates} :
    (crossingCoordinates c p).1 = 0 ↔ p ∈ fixedPanel := fixedCoordinates_iff
lemma displacedPanel_iff_snd_zero {p : fingerCoordinates} :
    (crossingCoordinates c p).2 = 0 ↔ p ∈ displacedPanel c := displacedCoordinates_iff

structure ExteriorModel (o : FingerChart X) (c : normalThreeSpace → ℝ) (U : Set X) : Prop
 extends RegularFingerChart o, AdmissibleHeight o c where
 openExterior : IsOpen U
 incidence :∀ p ∈ o.domain, o.chart p ∉ U ↔ p ∈ fixedPanel ∪ displacedPanel c

variable {U : Set X} {o : FingerChart X} {p : fingerCoordinates}

variable {G : Type} [Group G] {H : (timeParameter → X) → G}
lemma ExteriorModel.transverse (n : ExteriorModel o c U)
 (i : p ∈ o.domain) (j : p ∈ fixedPanel) (k : p ∈ displacedPanel c)
 (h : IsPathTransport U H)
 (a : LocalDiffeoAt (crossingCoordinates c) p) :
 ∃ W, IsOpen W ∧ o.chart p ∈ W ∧ AbelianHolonomy (U ∩ W) H := by
 obtain ⟨r, b⟩ := (n.diffeoOn.localDiffeoAt _ i).inverseGerms
 refine transverse_abelianHolonomy h (b.flip.localDiffeoAt.join (b.leftInverse_apply.symm ▸ a)) ?_ ?_
 · rw[comp_apply, b.leftInverse_apply]
   exact Prod.ext (fixedPanel_iff_fst_zero.mpr j) (displacedPanel_iff_snd_zero.mpr k)
 · filter_upwards[b.rightInverseNear, b.inverseSmoothAt.continuousAt.eventually
     (n.isOpen_domain.eventually_mem (b.leftInverse_apply.symm ▸ i))] with x y z
   have e := n.incidence _ z
   rw[show o.chart (r x) = x from y] at e
   simpa only[coordinateAxesComplement, comp_apply, mem_ofPred_eq, fixedPanel_iff_fst_zero, displacedPanel_iff_snd_zero, ne_eq] using by
        simpa only[mem_union, not_or, not_not] using not_congr e

lemma productPatch_of_sheet_chart {g : fingerCoordinates → X}
    {d : fingerCoordinates → coordinatePlane×coordinatePlane}
 (i : LocalDiffeoAt g p) (j : LocalDiffeoAt d p)
 (l : (d p).2 = 0)
 (e:∀ᶠq in 𝓝 p,g q∉U ↔ (d q).2=0):
 HasProductPatch U (g p) := by
 obtain ⟨r, a⟩ := j.inverseGerms
 have y : d p = ((d p).1, 0) := Prod.ext rfl l
 have p': LocalDiffeoAt (g ∘ r) (d p) := a.flip.localDiffeoAt.join (a.leftInverse_apply.symm ▸ i)
 have e':∀ᶠv in 𝓝 (d p),(g∘r) v∉U↔v.2=0:=
   ((a.inverseSmoothAt.continuousAt.eventually (a.leftInverse_apply.symm ▸ e)).and a.rightInverseNear).mono fun x z => by
      rw[comp_apply, z.1, show d (r x) = x from z.2]
 rw[y] at p' e'
 obtain ⟨A, B, k, n, _⟩ := patchData_of_chart p' e' (show univ ∈ 𝓝 _ from univ_mem)
 exact ⟨patchImage (g ∘ r) A B, ⟨((d p).1, 0), ⟨mem_of_mem_nhds k, n.containsZero⟩, by rw[←y, comp_apply, a.leftInverse_apply]⟩, n.productPatch⟩

lemma ExteriorModel.fixedCoordinates_wall (n : ExteriorModel o c U)
 (i : p ∈ o.domain) (j : p ∈ fixedPanel) (d : p ∉ displacedPanel c) : HasProductPatch U (o.chart p) := by
 refine productPatch_of_sheet_chart (n.diffeoOn.localDiffeoAt _ i) (fixedCoordinates_localDiffeoAt p) (fixedCoordinates_iff.mpr j) ?_
 filter_upwards [n.isOpen_domain.eventually_mem i, ((displacedCoordinates_localDiffeoAt p (n.smoothAt p.2)).smoothAt.continuousAt.snd.eventually
      (eventually_ne_nhds (mt displacedCoordinates_iff.mp d)))] with w z e
 rw[n.incidence _ z, mem_union, fixedCoordinates_iff, or_iff_left (mt displacedCoordinates_iff.mpr e)]

lemma ExteriorModel.displacedCoordinates_wall (n : ExteriorModel o c U)
 (i : p ∈ o.domain) (j : p ∈ displacedPanel c) (d : p ∉ fixedPanel) : HasProductPatch U (o.chart p) := by
 refine productPatch_of_sheet_chart (n.diffeoOn.localDiffeoAt _ i) (displacedCoordinates_localDiffeoAt p (n.smoothAt p.2)) (displacedCoordinates_iff.mpr j) ?_
 filter_upwards[n.isOpen_domain.eventually_mem i, ((fixedCoordinates_localDiffeoAt p).smoothAt.continuousAt.snd.eventually
    (eventually_ne_nhds (mt fixedCoordinates_iff.mp d)))] with w z e
 rw[n.incidence _ z, mem_union, displacedCoordinates_iff, or_iff_right (mt fixedCoordinates_iff.mpr e)]

end DifferentialTopology.Handles

end

end

end OAI
