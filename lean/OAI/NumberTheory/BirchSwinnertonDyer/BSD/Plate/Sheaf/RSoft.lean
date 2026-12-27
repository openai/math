module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.MetricSoft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RExact

/-!
# Soft and taut comparison

On a paracompact Hausdorff space, a soft complex computes derived sections.
`RCompare` is a quasi-isomorphism on closed subsets; on metrizable spaces,
it is a quasi-isomorphism on every subset.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}
  {U : Set X} {V : Set Y}

open TopologicalSpace

section Closed
variable [T2Space X] [ParacompactSpace X]

theorem soft_R (A : Sheaf X) : A.R.Soft := A.flabby_R.soft

theorem Soft.η (h : A.Soft) : A.η.Γ.QI :=
  A.qi_η.Γ_soft h A.soft_R

theorem Soft.η_on (h : A.Soft) (c : IsClosed U) : (A.η.on U).QI :=
  A.qi_η.on Cohort.closed h A.soft_R c

theorem pullRCompare_qi_closed (A : Sheaf X) (f : CMap Y X)
    (hf : IsClosedEmbedding f) :
    (A.pullRCompare f).Γ.QI := by
  let := hf.paracompactSpace
  let := hf.isEmbedding.t2Space
  exact (A.qi_pullRCompare f).Γ_soft
    (A.soft_R.pull f hf.isInducing (fun _ => hf.isClosedMap _)) (A.pull f).soft_R

theorem RCompare_qi_closed (A : Sheaf X) (c : IsClosed U) : (A.RCompare U).QI :=
  A.pullRCompare_qi_closed _ c.isClosedEmbedding_subtypeVal

end Closed

section Metric
variable [MetrizableSpace X]

theorem Soft.η_metric (h : A.Soft) : A.η.Γ.QI := by
  have := metrizable_para X
  exact h.η

theorem pullRCompare_qi_metric (A : Sheaf X) (f : CMap Y X)
    (hf : IsInducing f) :
    (A.pullRCompare f).Γ.QI :=
  (A.qi_pullRCompare f).Γ_flabby
    (A.flabby_R.pull_metric f hf) (A.pull f).flabby_R

theorem RCompare_qi_metric (A : Sheaf X) (U) : (A.RCompare U).QI :=
  A.pullRCompare_qi_metric _ .subtypeVal

end Metric

theorem η_on_qi_iff (q : (A.RCompare U).QI) :
    (A.η.on U).QI ↔ (A.restrict U).η.Γ.QI := by
  rw [← q.comp_left_iff]
  rw [show (A.RCompare U).comp (A.η.on U) = (A.restrict U).η.Γ from
    DG.Hom.ext (A.RCompare_η U)]

theorem Soft.η_on_metric [MetrizableSpace X] (h : A.Soft) (U) : (A.η.on U).QI :=
  (η_on_qi_iff (A.RCompare_qi_metric U)).mpr (h.restrict_metric U).η_metric

theorem Flabby.η_on_metric [MetrizableSpace X] (h : A.Flabby) (U) : (A.η.on U).QI :=
  (η_on_qi_iff (A.RCompare_qi_metric U)).mpr (h.restrict_metric U).η

namespace Map

theorem RΓOn_qi_iff (u : A.Map f B i) (h : Set.MapsTo f V U)
    (q : (A.RCompare U).QI) (r : (B.RCompare V).QI) :
    (u.RΓOn h).QI ↔ (u.restrict h).RΓ.QI := by
  have e : (B.RCompare V).composeLeft (u.RΓOn h) =
      (u.restrict h).RΓ.composeRight (A.RCompare U) :=
    DG.Hom.ext (u.RCompare_RΓOn h)
  have t : ((B.RCompare V).composeLeft (u.RΓOn h)).QI ↔ (u.RΓOn h).QI :=
    (DG.Hom.qi_cast _).trans r.compose_left_iff
  rw [← t,e]
  exact (DG.Hom.qi_cast _).trans q.compose_right_iff

theorem Ron_qi_of_compare (u : A.Hom D i)
    (q : (A.RCompare U).QI) (r : (D.RCompare U).QI)
    (h : ∀ x ∈ U, (u x).QI) :
    (u.Ron U).QI := by
  have g : (u.pull (.subtype U)).QI := fun z => h z z.property
  exact (u.RΓOn_qi_iff (Set.mapsTo_id U) q r).mpr g.RΓ

theorem Ron_qi_closed [T2Space X] [ParacompactSpace X] (u : A.Hom D i)
    (c : IsClosed U) (h : ∀ x ∈ U, (u x).QI) :
    (u.Ron U).QI :=
  u.Ron_qi_of_compare (A.RCompare_qi_closed c) (D.RCompare_qi_closed c) h

theorem Ron_qi_metric [MetrizableSpace X] (u : A.Hom D i)
    (h : ∀ x ∈ U, (u x).QI) :
    (u.Ron U).QI :=
  u.Ron_qi_of_compare (A.RCompare_qi_metric U) (D.RCompare_qi_metric U) h

end Map

theorem H_RΓOn_of_compare (q : (A.RCompare U).QI)
    (h : ∀ x ∈ U, (A.stalk x).H.GE i) :
    (A.RΓOn U).H.GE i := by
  have v : (A.restrict U).H.GE i := fun z => h z z.property
  exact fun _ e => (v.H_RΓ e).of_injective _ q.1

theorem edgeOn_of_compare (q : (A.RCompare U).QI)
    (h : ∀ x ∈ U, (A.stalk x).H.GE i) :
    Function.Bijective ((A.edgeOn U).slice i) := by
  have v : (A.restrict U).H.GE i := fun z => h z z.property
  have b : (A.pullH (.subtype U)).Bijective := fun _ => Function.bijective_id
  have b' := (DG.Hom.bijective_iff_slice _).mp b.Γ i
  apply (b'.of_comp_iff' _).mp
  have e : (A.restrict U).edge.slice i ∘ (A.RCompare U).H.slice i =
      (A.pullH (.subtype U)).Γ.slice i ∘ (A.edgeOn U).slice i :=
    funext fun a => Subtype.ext (A.edge_compare U a)
  rw [← e]
  exact v.H_edge.comp ((DG.Hom.bijective_iff_slice _).mp q i)

theorem Map.Surjective.Ron_of_res {u : A.Hom D i} (h : u.Surjective)
    (s : Function.Surjective (D.R.res U)) :
    Function.Surjective (u.Ron U) := by
  intro t
  obtain ⟨t,rfl⟩ := s t
  obtain ⟨w,rfl⟩ := h.RΓ t
  exact ⟨A.R.res U w,rfl⟩

namespace SES
variable {u : A.Hom D} {v : D.Hom E}

theorem Ron_of_res (h : SES u v) (s : Function.Surjective (E.R.res U)) :
    DG.SES (u.Ron U) (v.Ron U) :=
  h.R.on_of_surjective U (h.surjective.Ron_of_res s)

theorem Ron_closed [T2Space X] [ParacompactSpace X] (h : SES u v) (c : IsClosed U) :
    DG.SES (u.Ron U) (v.Ron U) :=
  h.Ron_of_res (E.soft_R c)

theorem Ron_metric [MetrizableSpace X] (h : SES u v) (U) :
    DG.SES (u.Ron U) (v.Ron U) :=
  h.Ron_of_res (E.flabby_R.res_any U)

end SES

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
