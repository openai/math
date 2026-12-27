module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.FlexibleLift

/-!
# Flexible acyclic criterion and first edge

If stalk cohomology vanishes below degree i and terms are flexible below degree i,
then cycle sheaves are flexible below i, boundary sheaves are flexible through i,
and the edge comparing cohomology of sections to sections of cohomology is bijective
through i (over sets in the cohort). In particular the vanishing range passes to
sections; also sections of an acyclic flexible complex are acyclic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C : Sheaf X} {P : Set X → Prop} {U V : Set X}

theorem ses_classMap (A : Sheaf X) :
    SES (Sub.inclusion boundaries_le_cycles) A.classMap where
  injective := Sub.injective_inclusion _
  exact x y := (classMap_eq_zero y).trans
    ⟨fun h => ⟨⟨y,h⟩,rfl⟩, by rintro ⟨b,rfl⟩; exact b.prop⟩
  surjective := A.surjective_classMap

theorem exact_differential (A : Sheaf X) : ExactHom A.cycles.ι A.differential :=
  fun _ _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.prop⟩

theorem FlexibleAt.of_boundaries (c : Cohort P)
    (hc : FlexibleAt P A.cycles.sheaf i) (ha : FlexibleAt P A i)
    (e : i + 1 = j) {s : A.Sub} (hs : A.boundaries ≤ s)
    (tot : ∀ (x : X) (a : s.sheaf.stalk x),
      (A.stalk x).Deg j a → (A.stalk x).Boundary a) :
    FlexibleAt P s.sheaf j := by
  let v := A.differential.codRestrict s (fun x a => hs x ⟨a,rfl⟩)
  have ex : ExactHom A.cycles.ι v :=
    fun x a => (Subtype.ext_iff).trans (A.exact_differential x a)
  refine ex.flexibleAt_right (Sub.injective_ι _) c hc ha (add_zero _) e ?_
  intro x a da
  obtain ⟨b,h⟩ := tot x a ((s.ι x).deg₀ da)
  exact ⟨b,Subtype.ext h⟩

theorem FlexibleAt.edgeΓOn_injective (c : Cohort P)
    (hc : FlexibleAt P A.cycles.sheaf (i-1)) (p : P U) :
    Function.Injective ((A.edgeΓOn U).slice i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,da⟩ e
  change (A.ΓOn U).H.Deg i a at da
  obtain ⟨w,g,dw,rfl⟩ := da.exists_cl
  have im (z : U) : ∃ y, A.differential z y = w z := by
    have ez : A.edgeΓOn U ((A.ΓOn U).cl w g) z = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val e) z
    rwa [edgeΓOn_cl,DG.cl_eq_zero] at ez
  obtain ⟨s,_,hs⟩ := A.exact_differential.lift_deg (Sub.injective_ι _)
    c hc p (add_zero _) (by omega) dw im
  exact Subtype.ext ((DG.cl_eq_zero _).mpr ⟨s,hs⟩)

theorem FlexibleAt.edgeΓOn_surjective (c : Cohort P)
    (hb : FlexibleAt P A.boundaries.sheaf i) (p : P U) :
    Function.Surjective ((A.edgeΓOn U).slice i) := by
  rintro ⟨t,dt⟩
  obtain ⟨s,ds,rfl⟩ := A.ses_classMap.exact.lift_deg A.ses_classMap.injective
    c hb p (add_zero _) (add_zero _) dt (fun z => A.surjective_classMap z _)
  let w := A.cycles.ι.on U s
  have g := (Γ.cycle_iff w).mpr (fun z => (s z).prop)
  exact ⟨⟨_,((A.cycles.ι.on U).deg₀ ds).cl g⟩,Subtype.ext (Γ.ext (edgeΓOn_cl w g))⟩

namespace Cohort

variable (c : Cohort P) (ha : ∀ j < i, FlexibleAt P A j) (v : A.H.GE i)
include c ha v

theorem cycles_flexible (e : j < i) : FlexibleAt P A.cycles.sheaf j := by
  obtain ⟨n,h⟩ := A.cycles.sheaf.bdd
  by_cases d : j < n
  · exact flexibleAt_of_vanishes (fun x => h x d)
  have m : n - 1 ≤ j := by omega
  clear d
  induction j, m using Int.leInduction with
  | base => exact flexibleAt_of_vanishes (fun x => h x (by omega))
  | succ j _ ih =>
    refine FlexibleAt.of_boundaries c (ih (by omega)) (ha _ (by omega))
      rfl boundaries_le_cycles (fun x a da => ?_)
    exact DG.vanishes_H_iff.mp (v x e) _ da a.prop

theorem boundaries_flexible (e : j ≤ i) : FlexibleAt P A.boundaries.sheaf j :=
  FlexibleAt.of_boundaries c (c.cycles_flexible ha v (show j-1<i by omega))
    (ha _ (by omega)) (by omega) le_rfl (fun _ a _ => a.prop)

theorem edgeΓOn (e : j ≤ i) (p : P U) :
    Function.Bijective ((A.edgeΓOn U).slice j) :=
  ⟨FlexibleAt.edgeΓOn_injective c (c.cycles_flexible ha v (by omega)) p,
   FlexibleAt.edgeΓOn_surjective c (c.boundaries_flexible ha v e) p⟩

theorem edgeΓ (e : j ≤ i) :
    Function.Bijective (A.edgeΓ.slice j) := by
  have b := (DG.Hom.bijective_iff_slice _).mp A.H.res_univ_bijective j
  have d := (DG.Hom.bijective_iff_slice _).mp
    ((A.res _).qi_of_bijective A.res_univ_bijective).bijective j
  apply (b.of_comp_iff' _).mp
  have eq : (A.H.res Set.univ).slice j ∘ A.edgeΓ.slice j =
      (A.edgeΓOn Set.univ).slice j ∘ (A.res Set.univ).H.slice j :=
    funext fun a => Subtype.ext (A.edgeΓ_res _ a).symm
  rw [eq]
  exact (c.edgeΓOn ha v e c.univ).comp d

theorem ge_ΓOn (p : P U) : (A.ΓOn U).H.GE i := by
  intro j e a da
  have z := v.pull (CMap.subtype U) |>.Γ e ((A.edgeΓOn U).deg₀ da)
  have h : (⟨a,da⟩ : (A.ΓOn U).H.slice j) = 0 := by
    apply (c.edgeΓOn ha v e.le p).1
    rw [map_zero]; exact Subtype.ext z
  exact congrArg Subtype.val h

theorem ge_Γ : A.Γ.H.GE i :=
  fun _ e => (c.ge_ΓOn ha v c.univ e).of_injective _ <|
    ((A.res _).qi_of_bijective A.res_univ_bijective).bijective.1

end Cohort

namespace Acyclic

theorem ge_H (h : A.Acyclic) (i) : A.H.GE i :=
  fun x _ _ => DG.acyclic_iff_vanishes.mp (h x) _

theorem cycles_flexible (h : A.Acyclic) (c : Cohort P) (ha : Flexible P A) :
    Flexible P A.cycles.sheaf :=
  flexible_iff.mpr fun i => c.cycles_flexible (fun _ _ => ha.deg _) (h.ge_H (i+1)) (by omega)

theorem ΓOn (h : A.Acyclic) (c : Cohort P) (ha : Flexible P A) (p : P U) :
    (A.ΓOn U).Acyclic :=
  DG.acyclic_iff_vanishes.mpr fun i =>
    c.ge_ΓOn (fun _ _ => ha.deg _) (h.ge_H (i+1)) p (by omega)

theorem Γ (h : A.Acyclic) (c : Cohort P) (ha : Flexible P A) : A.Γ.Acyclic :=
  DG.acyclic_iff_vanishes.mpr fun i =>
    c.ge_Γ (fun _ _ => ha.deg _) (h.ge_H (i+1)) (by omega)

end Acyclic

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
