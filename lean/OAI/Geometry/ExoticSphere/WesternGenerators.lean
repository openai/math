import OAI.Geometry.ExoticSphere.PeripheralRelations

/-!
The relations among the western generators determine the remaining slopes after abelianization and
give the required system of exterior relations.
-/

/-! Keep path-order G. -/

namespace OAI.Geometry.ExoticSphere.PeripheralRelations

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants Lattice.CollarWidth CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient SeamRelations BarHolonomy.MatchRelations BarHolonomy
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open PunctureHolonomy.CircleProduct hiding fiber
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
variable {G : Type*} [Group G] (U : Transport Unfilled.FilledSpace G)

/-- Distinguished basings in O. -/
structure WesternGenerators (p q y b c : G) : Prop where
  relations : WesternRelations p q y b c
  generated : Subgroup.closure {p,q,y,b} = ⊤
  fiber5_represents_c : Represents (U.pull seam5) region5 (shearCharts height5) 0 firstAxis c
  section5_represents_p : Represents (U.pull seam5) region5 (shearCharts height5) 0 secondAxis p
  cable6_generators : ∃ z v, Cable.Generators6 p b (U.pull MatchRelations.seam6) z v
  cable7_generators : ∃ z v, Cable.Generators7 ((q^2)⁻¹) q y (U.pull MatchRelations.seam7) z v

abbrev fiber2 := peripheral2 U 2 1 firstAxis
abbrev fiber3 := peripheral3 U 0 1 firstAxis
abbrev leg8 := peripheral3 U 1 1 secondAxis
abbrev leg9 := peripheral3 U 2 1 secondAxis
abbrev fiber6 := peripheral6 U 0 1 firstAxis
abbrev leg10 := peripheral6 U 1 1 secondAxis
abbrev leg11 := peripheral7 U 0 1 secondAxis

lemma cableSlope6_eq (x : Manifold.TorusModel.Torus) (v : BarHolonomy.Slope) : Cable.boundaryHolonomy Cable.nodeTorus (U.pull MatchRelations.seam6) x v= peripheral6 U 2 x v := by
  unfold peripheral6 peripheral cableTransport6 Cable.boundaryHolonomy; rw [pull_comp (T:=U.pull MatchRelations.seam6)]; apply holonomy_congr; apply Transport.pull_congr; exact cable_embedding6 1
lemma cableSlope7_eq (x : Manifold.TorusModel.Torus) (v : BarHolonomy.Slope) : Cable.boundaryHolonomy Cable.freeTorus (U.pull MatchRelations.seam7) x v= peripheral7 U 1 x v := by
  unfold peripheral7 peripheral cableTransport7 Cable.boundaryHolonomy; rw [pull_comp (T:=U.pull MatchRelations.seam7)]; apply holonomy_congr; apply Transport.pull_congr; exact cable_embedding7 0

variable {U} (D : Compatible U) {p q y b c : G} (P : WesternGenerators U p q y b c)
namespace WesternGenerators

include P
lemma fiber5_conj (i) : IsConj c (peripheral5 U i 1 firstAxis) := IsConj.trans P.fiber5_represents_c (fiber_isConj CuspC.nodePants.pants height5 _ 0 i)
lemma fiber7_conj (i) : IsConj ((q^2)⁻¹) (peripheral7 U i 1 firstAxis) := by
  obtain ⟨z,v,h⟩ := P.cable7_generators; have k := h.fiber_eq; rw [cableSlope7_eq] at k
  refine IsConj.trans (b := peripheral7 U 1 z firstAxis) (isConj_iff.2 ⟨v,k⟩).symm ?_
  refine IsConj.trans (b := peripheral7 U 1 1 firstAxis) (peripheral_isConj z 1) ?_; exact fiber_isConj CuspC.innerPants height7 _ 1 i
lemma leg7_conj : IsConj y (peripheral7 U 1 1 secondAxis) := by
  obtain ⟨z,v,h⟩ := P.cable7_generators; have k := h.section_eq; rw [cableSlope7_eq] at k; exact IsConj.trans ((isConj_iff.2 ⟨_,k⟩).symm) (peripheral_isConj ..)
lemma leg6_conj : IsConj b (peripheral6 U 2 1 secondAxis) := by
  obtain ⟨z,v,h⟩ := P.cable6_generators; have k := h.section_eq; rw [cableSlope6_eq] at k; exact IsConj.trans ((isConj_iff.2 ⟨_,k⟩).symm) (peripheral_isConj ..)
include D
lemma fiber1_conj (i) : IsConj y (peripheral1 U i 1 firstAxis) :=
  IsConj.trans (b:=peripheral1 U 1 1 firstAxis) (D.fiber1_1.symm ▸ P.leg7_conj) (fiber_isConj pants height1 _ 1 i)
lemma fiber0_conj (i) : IsConj p (peripheral0 U i 1 firstAxis) := IsConj.trans (b:=peripheral0 U 2 1 firstAxis)
  (D.fiber0_2.symm ▸ P.section5_represents_p) (fiber_isConj FourthHoleFilling.pants height0 _ 2 i)
lemma fiber4_conj (i) : IsConj b (peripheral4 U i 1 firstAxis) := IsConj.trans (b:=peripheral4 U 2 1 firstAxis) (D.leg6_1 ▸ P.leg6_conj) (fiber_isConj CuspB.nodePants.pants height4 _ 2 i)

omit D P in
lemma fiber2_conj (U : Transport Unfilled.FilledSpace G) (i) : IsConj (fiber2 U) (peripheral2 U i 1 firstAxis) := fiber_isConj pants height2 _ 2 i
omit D P in
lemma fiber3_conj (U : Transport Unfilled.FilledSpace G) (i) : IsConj (fiber3 U) (peripheral3 U i 1 firstAxis) := fiber_isConj CuspA.pants height3 _ 0 i
omit D P in
lemma fiber6_conj (U : Transport Unfilled.FilledSpace G) (i) : IsConj (fiber6 U) (peripheral6 U i 1 firstAxis) := fiber_isConj cable6Holes height6 _ 0 i

omit P D in
lemma section_product {A : Type*} [CommGroup A] (K : Manifold.Surface.DiskFamily RiemannSphere.smoothStructure (Fin 3)) (u : Fin 3 → ℤ)
    (T : Transport (Space K) G) (f : G→* A) (i : Fin 3) (R : Pants.HolomorphicCharts K) :
    f (peripheral T (CircleProduct.body K) (shearCharts u) 0 1 secondAxis)* f (peripheral T (CircleProduct.body K) (shearCharts u) 1 1 secondAxis)* f (peripheral T (CircleProduct.body K) (shearCharts u) 2 1 secondAxis) =
      f (peripheral T (CircleProduct.body K) (shearCharts u) i 1 firstAxis) ^ (u 0+u 1+u 2) := by
  have e := PunctureHolonomy.CircleProduct.section_product K u (T.mapGroup f) i R
  unfold sectionHolonomy PunctureHolonomy.CircleProduct.fiber at e; simpa only [peripheral, mapGroup_pull,holonomy_scalar] using e

omit P D in
lemma eq_of_conj {A : Type*} [CommGroup A] (f : G→*A) {a b : G} (h : IsConj a b) : f a=f b := isConj_iff_eq.1 (isConj_map _ h)

open Abelianization
variable {A' : Type*} [CommGroup A'] (f : G→*A')

omit D in
lemma q_ab : f q = f p := by rw [←P.relations.conj_b_inv_q,GroupTheory.ParitySubgroup.map_conj,GroupTheory.ParitySubgroup.conj_of_commute (Commute.all ..)]
omit D in
lemma c_ab : f c = f (p^3*y)⁻¹ := by rw [P.relations.elim_c]; simp only [map_mul,map_pow, map_inv,P.q_ab]

omit D P in
lemma transition_slope (i) (U : Transport Unfilled.FilledSpace G) : peripheral3 U i 1 ((-1,2):BarHolonomy.Slope) = (peripheral3 U i 1 secondAxis)^2*(peripheral3 U i 1 firstAxis)⁻¹ := by
  rw [show ((-1,2):BarHolonomy.Slope) = (2:ℕ) • secondAxis-firstAxis from by decide]; unfold peripheral3 peripheral; rw [holonomy_sub,holonomy_nsmul]
lemma relation1 : f b * f ((p^2)⁻¹) * f (leg8 U) = f y := by
  have e := WesternGenerators.section_product pants height1 (U.pull seam1) f A Pants.regular
  rw [show height1 0+height1 1+height1 2=1 from by decide,zpow_one] at e
  change f (peripheral1 U 0 1 secondAxis)*f (peripheral1 U 1 1 secondAxis)*f (peripheral1 U 2 1 secondAxis) = f (peripheral1 U 2 1 firstAxis) at e
  rw [D.leg1_0,D.leg1_1,D.leg1_2,← eq_of_conj f (P.fiber4_conj D 0),←eq_of_conj f (P.fiber7_conj 1),←eq_of_conj f (P.fiber1_conj D 2),map_inv, map_pow,P.q_ab] at e
  rw [map_inv,map_pow]; exact e
lemma relation2 : f b * f c * f (leg9 U) = f (fiber2 U) := by
  have e := WesternGenerators.section_product pants height2 (U.pull seam2) f A Pants.regular
  rw [show height2 0+height2 1+height2 2=1 from by decide,zpow_one] at e
  change f (peripheral2 U 0 1 secondAxis)*f (peripheral2 U 1 1 secondAxis)*f (peripheral2 U 2 1 secondAxis) = _ at e
  rw [D.leg2_0,D.leg2_1,D.leg2_2,← eq_of_conj f (P.fiber4_conj D 1),←eq_of_conj f (P.fiber5_conj 1)] at e
  exact e
lemma relation3 : f p*f (leg8 U)*f (leg9 U)=f (fiber3 U) := by
  have e := WesternGenerators.section_product CuspA.pants height3 (U.pull seam3) f 0 CuspA.profile.regular
  rw [show height3 0+height3 1+height3 2=1 from by decide,zpow_one] at e
  change f (peripheral3 U 0 1 secondAxis)*f (leg8 U)*f (leg9 U)=f (fiber3 U) at e
  rw [← D.fiber0_0, ← eq_of_conj f (P.fiber0_conj D 0)] at e; exact e
lemma transition3 : f y = f (leg8 U) ^ 2*(f (fiber3 U))⁻¹ := by
  rw [eq_of_conj f (P.fiber1_conj D 2), D.fiber1_2, transition_slope,map_mul,map_pow,map_inv, ← eq_of_conj f (fiber3_conj U 1)]
lemma relation4 : f y * f (fiber2 U) * f (fiber6 U) = f b ^ 2 := by
  have e := WesternGenerators.section_product CuspB.nodePants.pants height4 (U.pull seam4) f 0 CuspB.nodePants.regular
  erw [show height4 0+height4 1+height4 2=2 from by decide, zpow_natCast] at e
  change f (peripheral4 U 0 1 secondAxis)*f (peripheral4 U 1 1 secondAxis)*f (peripheral4 U 2 1 secondAxis)=f (peripheral4 U 0 1 firstAxis)^2 at e
  rw [← D.fiber1_0, ← D.fiber2_0, ← D.fiber6_1, ← eq_of_conj f (fiber2_conj U 0), ← eq_of_conj f (P.fiber1_conj D 0),
    ← eq_of_conj f (fiber6_conj U 2), ← eq_of_conj f (P.fiber4_conj D 0)] at e; exact e
lemma relation6 : f p * f (leg10 U) * f b=f (fiber6 U) := by
  have e := WesternGenerators.section_product cable6Holes height6 (cableTransport6 U) f 0 CuspB.cableProfile.regular
  rw [show height6 0+height6 1+height6 2=1 from by decide, zpow_one] at e
  change f (peripheral6 U 0 1 secondAxis) * f (leg10 U) * f (peripheral6 U 2 1 secondAxis)=f (fiber6 U) at e
  rw [← D.fiber0_1,←eq_of_conj f (P.fiber0_conj D 1),← eq_of_conj f (P.leg6_conj)] at e; exact e
lemma relation7 : f (leg11 U)*f y*f c=f ((q^2)⁻¹)^2 := by
  have e := WesternGenerators.section_product CuspC.innerPants height7 (cableTransport7 U) f 1 CuspC.regular
  erw [show height7 0+height7 1+height7 2=2 from by decide, zpow_natCast] at e
  change f (leg11 U)*f (peripheral7 U 1 1 secondAxis)*f (peripheral7 U 2 1 secondAxis)= f (peripheral7 U 1 1 firstAxis)^2 at e
  rw [← eq_of_conj f P.leg7_conj, D.leg7_1, ← eq_of_conj f (P.fiber5_conj 2),← eq_of_conj f (P.fiber7_conj 1)] at e; exact e
end WesternGenerators
end

end OAI.Geometry.ExoticSphere.PeripheralRelations

/-! ## Algebraic solve on the chart data -/

namespace OAI.Geometry.ExoticSphere.PeripheralRelations.WesternGenerators

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants Lattice.CollarWidth CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient SeamRelations BarHolonomy.MatchRelations BarHolonomy
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open PunctureHolonomy.CircleProduct hiding fiber
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {G E : Type*} [Group G] [CommGroup E]

local macro "combine_groups" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_pow,ofMul_inv,ofMul_mul]; abel))

variable {U : Transport Unfilled.FilledSpace G} (D : Compatible U) {p q y b c : G} (P : WesternGenerators U p q y b c)

open Abelianization
open Additive
variable (f : G→*E)
include D P
lemma leg8_ab : f (leg8 U)= f (p^2 * y * b⁻¹) := by
  rw [show f (leg8 U)= (f b*f ((p^2)⁻¹))⁻¹ * f y from eq_inv_mul_of_mul_eq (relation1 D P f)]
  simp only [map_mul,map_inv,map_pow]; combine_groups
lemma fiber3_ab : f (fiber3 U)= f (p^4*y*(b^2)⁻¹) := by
  have h := transition3 D P f; rw [leg8_ab D P] at h
  have k : f (fiber3 U)= (f y)⁻¹ * f (p^2*y*b⁻¹)^2 := eq_inv_mul_of_mul_eq (eq_mul_inv_iff_mul_eq.mp h)
  rw [k]; simp only [map_mul,map_pow,map_inv]; combine_groups
lemma leg9_ab : f (leg9 U)= f (p * b⁻¹) := by
  have e := eq_inv_mul_of_mul_eq (relation3 D P f); rw [e,leg8_ab D P, fiber3_ab D P]; simp only [map_mul,map_pow,map_inv]; combine_groups
lemma fiber2_ab : f (fiber2 U)=f ((p^2)⁻¹*y⁻¹) := by
  rw [←relation2 D P,leg9_ab D P, P.c_ab]; simp only [map_mul,map_pow,map_inv]; combine_groups
lemma fiber6_ab : f (fiber6 U)=f (b^2*p^2) := by
  have e := eq_inv_mul_of_mul_eq (relation4 D P f); rw [e,fiber2_ab D P]; simp only [map_mul,map_pow,map_inv]; combine_groups
lemma leg10_ab : f (leg10 U)=f (b*p) := by
  have e : f p * f (leg10 U) = f (fiber6 U)*(f b)⁻¹ := eq_mul_inv_iff_mul_eq.mpr (relation6 D P f)
  rw [eq_inv_mul_of_mul_eq e,fiber6_ab D P]; simp only [map_mul,map_pow]; combine_groups
lemma leg11_ab : f (leg11 U)=f (p⁻¹) := by
  have e := relation7 D P f; rw [mul_assoc] at e; rw [eq_mul_inv_iff_mul_eq.mpr e, P.c_ab]; simp only [map_mul,map_pow,map_inv, P.q_ab]; combine_groups

def exteriorSystem : ExteriorSystem G := ⟨p,q,y,b,fiber2 U,fiber3 U,c,leg8 U,leg9 U,leg10 U,leg11 U,P.relations,P.generated,
  fiber2_ab D P of,fiber3_ab D P of,leg8_ab D P of,leg9_ab D P of,leg10_ab D P of,leg11_ab D P of⟩

lemma realization : Realization (exteriorSystem D P) U where
 fiber2 := IsConj.refl (fiber2 U)
 section2_outer := (show IsConj (leg9 U) (peripheral2 U 2 1 secondAxis) from D.leg2_2.symm ▸ IsConj.refl (peripheral3 U 2 1 secondAxis))
 section2_left := (show IsConj b (peripheral2 U 0 1 secondAxis) from D.leg2_0.symm ▸ P.fiber4_conj D 1)
 section2_right := (show IsConj c (peripheral2 U 1 1 secondAxis) from D.leg2_1.symm ▸ P.fiber5_conj 1)
 fiber3 := IsConj.refl (fiber3 U)
 section3_left := IsConj.refl (leg8 U)
 section3_outer := (show IsConj p (peripheral3 U 0 1 secondAxis) from D.fiber0_0 ▸ P.fiber0_conj D 0)
 section3_right := IsConj.refl (leg9 U)
 fiber5 := P.fiber5_conj 1
 section5_outer := (show IsConj (fiber2 U) (peripheral5 U 1 1 secondAxis) from D.fiber2_1 ▸ fiber2_conj U 1)
 section5_left := P.section5_represents_p
 section5_right := (show IsConj ((q^2)⁻¹) (peripheral5 U 2 1 secondAxis) from D.fiber7_1 ▸ P.fiber7_conj 2)
 image1_mem := by
   let L : Set G := {y,leg8 U,b,(q^2)⁻¹}; change ∀ x, HolonomyLE _ x (normalClosure L)
   apply PunctureHolonomy.CircleProduct.generated_by_peripheral height1 L
   · intro i; refine Subgroup.subset_closure ⟨y, ?_, P.fiber1_conj D i⟩; simp [L]
   intro i; change peripheral1 U i 1 secondAxis ∈ normalClosure L; fin_cases i
   · erw [D.leg1_0]
     exact Subgroup.subset_closure ⟨b,by simp [L],P.fiber4_conj D 0⟩
   · erw [D.leg1_1]; exact Subgroup.subset_closure ⟨(q^2)⁻¹,by simp [L],P.fiber7_conj 1⟩
   erw [D.leg1_2]; exact Subgroup.subset_closure ⟨leg8 U, by simp [L], IsConj.refl _⟩
 generators6 := P.cable6_generators
 generators7 := P.cable7_generators
 cone := ⟨IsConj.refl (leg10 U), IsConj.refl (leg11 U),P.fiber7_conj 0⟩

omit D P
variable {Y M Y' W K : Type} [TopologicalSpace Y]
 {Z : SmoothStructure Y 3} {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar horizontal.collar Y}
 {R : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (E : Surgery.HandleAttachment R M Y')
 [TopologicalSpace W] [TopologicalSpace K] [PathConnectedSpace M]
variable (F : Bars.Attachment.BarAttachment E W K) (x : M)

lemma vertexGroups_trivial {p q y b c} (D : WesternGenerators ((universalTransport (basedPaths x)).pull (westInclusion E)) p q y b c) : ExteriorFundamentalGroup.TrivialVertexGroups F x :=
  BarHolonomy.vertexGroups_trivial F x _ (WesternGenerators.realization (U:=((universalTransport (basedPaths x)).pull (westInclusion E))) ⟨holonomy_compatible E _⟩ D)
end

end OAI.Geometry.ExoticSphere.PeripheralRelations.WesternGenerators
