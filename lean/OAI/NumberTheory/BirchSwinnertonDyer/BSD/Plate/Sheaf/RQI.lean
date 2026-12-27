module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.REdge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.FlexibleQI

/-!
# Godement resolutions, flabby objects and quasi-isomorphisms

`Map.QI.RΓ`: a quasi-isomorphism induces a quasi-isomorphism on derived sections.
`Flabby.η`: comparison for flabby sheaves.
`GE.H_edge`: first edge in the first cohomological degree.
Local versions.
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
  {U : Set X}

theorem flabby_R (A : Sheaf X) : A.R.Flabby :=
  fun _ => A.R_res_surjective

theorem Flabby.η (h : A.Flabby) : A.η.Γ.QI :=
  A.qi_η.Γ_flabby h A.flabby_R

theorem Flabby.η_on (h : A.Flabby) (o : IsOpen U) : (A.η.on U).QI :=
  A.qi_η.on Cohort.opens h A.flabby_R o

namespace Map

theorem QI.RΓ {u : A.Hom D i} (h : u.QI) : u.RΓ.QI :=
  h.R.Γ_flabby A.flabby_R D.flabby_R

theorem QI.Ron {u : A.Hom D i} (h : u.QI) (o : IsOpen U) : (u.Ron U).QI :=
  h.R.on Cohort.opens A.flabby_R D.flabby_R o

theorem Ron_qi_local (u : A.Hom D i) (o : IsOpen U) (h : ∀ x ∈ U, (u x).QI) :
    (u.Ron U).QI := by
  have g : (u.R.pull (.subtype U)).QI :=
    fun z => (u.R_stalk_qi_iff z).mpr (h z z.property)
  exact g.Γ_flabby (A.flabby_R.restrict o) (D.flabby_R.restrict o)

end Map

namespace GE

variable (h : A.H.GE i)
include h

theorem H_R : A.R.H.GE i :=
  fun x _ e => (h x e).of_injective _ (A.dr.Hp_bijective x).1

theorem H_RΓ : A.RΓ.H.GE i :=
  Cohort.opens.ge_Γ (fun _ _ => A.flabby_R.deg _) h.H_R

theorem H_RΓOn (o : IsOpen U) : (A.RΓOn U).H.GE i :=
  Cohort.opens.ge_ΓOn (fun _ _ => A.flabby_R.deg _) h.H_R o

theorem H_edge : Function.Bijective (A.edge.slice i) := by
  rw [edge_eq]
  have b := (DG.Hom.bijective_iff_slice _).mp A.dr.Hp_bijective.Γ i
  have d := Cohort.opens.edgeΓ (fun _ _ => A.flabby_R.deg _) h.H_R le_rfl
  have := b.comp d
  exact this

theorem H_edgeOn (o : IsOpen U) : Function.Bijective ((A.edgeOn U).slice i) := by
  rw [edgeOn_eq]
  have b := (DG.Hom.bijective_iff_slice _).mp (A.dr.Hp_bijective.on U) i
  have d := Cohort.opens.edgeΓOn (fun _ _ => A.flabby_R.deg _) h.H_R le_rfl o
  have := b.comp d
  exact this

end GE

theorem Acyclic.RΓ (h : A.Acyclic) : A.RΓ.Acyclic :=
  (R_acyclic_iff.mpr h).Γ Cohort.opens A.flabby_R

theorem Acyclic.RΓOn (h : A.Acyclic) (o : IsOpen U) : (A.RΓOn U).Acyclic :=
  (R_acyclic_iff.mpr h).ΓOn Cohort.opens A.flabby_R o

namespace Map

variable {u : A.Map f B i}

theorem QI.Γ_of_pull (h : u.QI) {P : Set Y → Prop} (c : Cohort P)
    (ha : Flexible P (A.pull f)) (hb : Flexible P B)
    (q : (A.toPull f).Γ.QI) :
    u.Γ.QI := by
  have := ((show u.adjoint.QI from h).Γ c ha hb).composeRight q
  exact this

theorem QI.Γ_flabby_of_inducing (h : u.QI) (ha : A.Flabby) (hb : B.Flabby)
    (hf : IsInducing f) (surj : Function.Surjective f) :
    u.Γ.QI :=
  h.Γ_of_pull Cohort.opens
    (ha.pull f hf (hf.isOpenMap (by rw [Set.range_eq_univ.mpr surj]; exact isOpen_univ)))
    hb (DG.Hom.qi_of_bijective _ (A.toPull_Γ_bijective f hf surj))

theorem QI.RΓ_of_inducing (h : u.QI) (hf : IsInducing f) (surj : Function.Surjective f) :
    u.RΓ.QI :=
  h.R.Γ_flabby_of_inducing A.flabby_R B.flabby_R hf surj

theorem RΓOn_qi_of_inducing (u : A.Map f B i)
    {V} (oU : IsOpen U) (oV : IsOpen V) (m : Set.MapsTo f V U)
    (h : ∀ y ∈ V, (u y).QI) (hf : IsInducing (f.restrict m)) (surj : Set.SurjOn f V U) :
    (u.RΓOn m).QI := by
  have g : (u.R.restrict m).QI :=
    fun z => (u.R_stalk_qi_iff z).mpr (h z z.property)
  refine g.Γ_flabby_of_inducing (A.flabby_R.restrict oU) (B.flabby_R.restrict oV) hf ?_
  intro x
  obtain ⟨y,hy,e⟩ := surj x.property
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩

theorem QI.RΓ_iff (h : u.QI) :
    u.RΓ.QI ↔ (A.toPull f).RΓ.QI := by
  have g := (show u.adjoint.QI from h).RΓ
  rw [show u = u.adjoint.composeRight (A.toPull f) from rfl,RΓ_composeRight]
  exact (DG.Hom.qi_cast _).trans g.compose_left_iff

theorem qi_Γ_iff_RΓ (u : A.Map f B i)
    (ha : A.η.Γ.QI) (hb : B.η.Γ.QI) :
    u.Γ.QI ↔ u.RΓ.QI := by
  have e : u.RΓ.composeRight A.η.Γ = B.η.Γ.composeLeft u.Γ :=
    DG.Hom.ext u.RΓ_η
  have g : (B.η.Γ.composeLeft u.Γ).QI ↔ u.Γ.QI :=
    (DG.Hom.qi_cast _).trans hb.compose_left_iff
  rw [← g, ← e]
  exact (DG.Hom.qi_cast _).trans ha.compose_right_iff

end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
