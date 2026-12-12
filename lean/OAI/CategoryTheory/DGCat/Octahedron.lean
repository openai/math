import OAI.CategoryTheory.DGCat.HomotopyCategory

/-!
For a composable pair, explicit maps between the three cones give the octahedron in the homotopy
category.
-/

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory _root_.CategoryTheory.Limits

noncomputable section
open scoped Classical
variable {A : DGCategory} (T : CohomologyShift A)
namespace ZeroObject
variable {a b c : Objects A}

lemma unitClass_eq_zero_iff (x : Objects A) : unitClass x = 0 ↔ IsZero x := by
  rw [IsZero.iff_id_eq_zero]; exact ⟨fun h => hom_ext h, congrArg toTotal⟩

lemma isZero_of_chain (w : Objects A) (e : A.unit (toObj w) = 0) : IsZero w := by
  apply (unitClass_eq_zero_iff w).1
  change (A.homComplex (toObj w) (toObj w)).cl _ _ = 0
  exact ((A.homComplex (toObj w) (toObj w)).cl_congr (k := map_zero _) e).trans
    ((A.homComplex _ _).cl_zero _)

instance linearCat : Linear ℂ (Objects A) where
 homModule x y := inferInstanceAs (Module ℂ (↑(hom x y)))
 smul_comp x y z r f g := Subtype.ext (map_smul ((A.comp (toObj x) (toObj y) (toObj z)).H.e (toTotal g)) r (toTotal f))
 comp_smul x y z f r g := Subtype.ext (map_smul ((A.comp (toObj x) (toObj y) (toObj z)).H.e.flip (toTotal f)) r (toTotal g))

lemma toTotal_smul {X Y : Objects A} (r : ℂ) (f : X ⟶ Y) : toTotal (r • f) = r • toTotal f := rfl

instance (n : ℤ) : Functor.Linear ℂ (shiftFun T n) where
 map_smul f r := hom_ext (by
  rw [toTotal_shift, toTotal_smul, toTotal_smul, toTotal_shift]
  have sem (x y z : Objects A) (f : totalHom x y) (g : totalHom y z) :
      totalComp f (r • g) = r • totalComp f g :=
    map_smul ((A.comp (toObj x) (toObj y) (toObj z)).H.e.flip f) _ _
  have st (x y z : Objects A) (f : totalHom x y) (g : totalHom y z) :
      totalComp (r • f) g = r • totalComp f g :=
    map_smul ((A.comp _ _ _).H.e g) r f
  rw [shiftHom, sem, st]; rfl)

end ZeroObject
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory Limits

noncomputable section
namespace Octahedron
variable {A : DGCategory} {α β γ x y z : Objects A} {f : ChainLevel.homComplex α β}
  {g : ChainLevel.homComplex β γ}
local infixl:75 " ⟴ " => ChainLevel.compose
open ChainLevel
variable (s : ConeData A α β x f) (j : ConeData A β γ y g) (K : ConeData A α γ z (f ⟴ g))

def firstMap : homComplex x z := s.third ⟴ K.inl + s.snd ⟴ g ⟴ K.second

def secondMap : homComplex z y := K.third ⟴ f ⟴ j.inl + K.snd ⟴ j.second

def nullHomotopy : homComplex x y := s.snd ⟴ j.inl

section

private lemma compose_degree {x y z : Objects A} {i j k} (e : i+j = k) (f : homComplex x y)
    (g : homComplex y z) (a : f ∈ (homComplex x y).G i) (b : g ∈ (homComplex y z).G j) :
 f ⟴ g ∈ (homComplex x z).G k := e ▸ ChainLevel.compose_degree a b

private lemma d_eq_zero {x y : Objects A} {i} {f : homComplex x y}
    (h : f ∈ (homComplex x y).cx.cycles i) :
    (homComplex x y).d f = 0 := h.2

end

private abbrev differential {x y : Objects A} := (homComplex x y).d

omit K in
lemma nullHomotopy_degree : nullHomotopy s j ∈ (homComplex x y).G (-step) :=
  Octahedron.compose_degree (by simp) _ _ s.snd_degree j.inl_degree

lemma firstMap_inr {K : ConeData A α γ z (f ⟴ g)} :
 s.second ⟴ firstMap (g := g) s K = g ⟴ K.second := by
 unfold firstMap; simp [-ChainLevel.assoc, s.inr_fst, ← ChainLevel.assoc, s.inr_snd]

lemma fst_firstMap : (firstMap (g := g) s K) ⟴ K.third = s.third := by
 unfold firstMap; simp [K.inl_fst, K.inr_fst]

lemma secondMap_inr : K.second ⟴ secondMap j K = j.second := by
  unfold secondMap; rw [add_right, ← ChainLevel.assoc K.second, ← ChainLevel.assoc, K.inr_fst, ← ChainLevel.assoc _ K.snd, K.inr_snd]; simp

lemma fst_secondMap : secondMap j K ⟴ j.third = K.third ⟴ f := by
  simp [secondMap, j.inl_fst, j.inr_fst]
include j
lemma firstMap_cycle : firstMap (g := g) s K ∈ (homComplex x z).cx.cycles 0 := by
 constructor
 · unfold firstMap; apply Submodule.add_mem
   · exact Octahedron.compose_degree (by simp) s.third K.inl s.third_cycle.1 K.inl_degree
   exact Octahedron.compose_degree (by simp) _ _ (ChainLevel.compose_degree s.snd_degree
       j.first_cycle.1) K.second_cycle.1
 change (homComplex x z).d _ = 0
 unfold firstMap
 rw [map_add, ChainLevel.d_compose K.inl_degree, ChainLevel.d_compose K.second_cycle.1,
     ChainLevel.d_compose j.first_cycle.1, s.d_snd, K.d_inl, d_eq_zero s.third_cycle,
     d_eq_zero K.second_cycle, d_eq_zero j.first_cycle]
 simp
include s
lemma secondMap_cycle : secondMap j K ∈ (homComplex z y).cx.cycles 0 := by
 constructor
 · unfold secondMap; apply Submodule.add_mem
   · exact Octahedron.compose_degree (by simp) _ _ (ChainLevel.compose_degree K.third_cycle.1
         s.first_cycle.1) j.inl_degree
   exact Octahedron.compose_degree (by simp) _ _ K.snd_degree j.second_cycle.1
 change (homComplex z y).d _ = 0; unfold secondMap
 rw [map_add, ChainLevel.d_compose j.inl_degree, ChainLevel.d_compose s.first_cycle.1,
     ChainLevel.d_compose j.second_cycle.1, j.d_inl, K.d_snd, d_eq_zero j.second_cycle,
     d_eq_zero K.third_cycle, d_eq_zero s.first_cycle]
 simp

lemma d_nullHomotopy :
    (homComplex x y).d (nullHomotopy s j) = firstMap (g := g) s K ⟴ secondMap j K := by
 unfold nullHomotopy; rw [ChainLevel.d_compose j.inl_degree, j.d_inl, s.d_snd]
 conv_rhs => arg 2; rw [secondMap]
 rw [add_right, ← ChainLevel.assoc (firstMap s K), ← ChainLevel.assoc (firstMap s K), fst_firstMap,
     ← ChainLevel.assoc (firstMap s K)]
 unfold firstMap; simp only [ChainLevel.add_left, ChainLevel.assoc, K.inl_snd, ChainLevel.zero_right]
 erw [← ChainLevel.assoc K.second K.snd, K.inr_snd]; simp [add_comm]
 rw [show sign ℂ (-1, 0) = -1 from by unfold sign; norm_num]; simp

variable {w : Objects A} (n : ConeData A x z w (firstMap s K))

def comparison : homComplex w y := n.snd ⟴ secondMap j K + n.third ⟴ nullHomotopy s j

def comparisonInv : homComplex y w := (j.third ⟴ s.second) ⟴ n.inl + j.snd ⟴ K.second ⟴ n.second

def connectingMap : homComplex y x := j.third ⟴ s.second

lemma comparison_inr : n.second ⟴ comparison s j K n = secondMap j K := by
  unfold comparison; rw [add_right, ← ChainLevel.assoc, n.inr_snd, ← ChainLevel.assoc, n.inr_fst]; simp

omit K in
lemma connectingMap_cycle : connectingMap s j ∈ (homComplex y x).cx.cycles step :=
  ⟨Octahedron.compose_degree (by simp) _ _ j.third_cycle.1 s.second_cycle.1,
      (A.comp ..).deriv_closed s.second_cycle.2 j.third_cycle.2⟩

lemma comparison_cycle : comparison s j K n ∈ (homComplex w y).cx.cycles 0 := by
 constructor
 · unfold comparison; exact Submodule.add_mem _ (Octahedron.compose_degree (by simp) _ _ n.snd_degree (secondMap_cycle s j K).1) (Octahedron.compose_degree (by simp) _ _ n.third_cycle.1 (nullHomotopy_degree ..))
 change differential (comparison s j K n) = _; unfold comparison differential
 rw [map_add, ChainLevel.d_compose (secondMap_cycle s j K).1, ChainLevel.d_compose (nullHomotopy_degree s j), d_nullHomotopy s j K, d_eq_zero n.third_cycle, d_eq_zero (secondMap_cycle s j K), n.d_snd]; simp

lemma snd_comparison : comparison s j K n ⟴ j.snd = n.snd ⟴ K.snd := by
 unfold comparison secondMap nullHomotopy; simp only [ChainLevel.assoc, add_left]
 simp [j.inl_snd, j.inr_snd]

lemma comparisonInv_cycle : comparisonInv s j K n ∈ (homComplex y w).cx.cycles 0 := by
 constructor
 · unfold comparisonInv; exact Submodule.add_mem _ (Octahedron.compose_degree (by simp) _ _ (connectingMap_cycle s j).1 n.inl_degree) (Octahedron.compose_degree (by simp) _ _ (ChainLevel.compose_degree j.snd_degree K.second_cycle.1) n.second_cycle.1)
 change differential (comparisonInv s j K n) = _; unfold comparisonInv differential
 rw [map_add, ChainLevel.d_compose n.inl_degree, ChainLevel.d_compose n.second_cycle.1, n.d_inl, d_eq_zero n.second_cycle, show (homComplex y x).d (j.third ⟴ s.second) = 0 from d_eq_zero (connectingMap_cycle s j), ChainLevel.d_compose K.second_cycle.1, d_eq_zero K.second_cycle, j.d_snd]; simp
 rw [← ChainLevel.assoc s.second, firstMap_inr]; simp

def connectingHomotopy : homComplex w x := n.snd ⟴ K.third ⟴ s.inl

lemma d_connectingHomotopy :
    differential (connectingHomotopy s K n) = comparison s j K n ⟴ connectingMap s j - n.third := by
 unfold connectingHomotopy comparison connectingMap differential
 rw [ChainLevel.d_compose s.inl_degree, s.d_inl, ChainLevel.d_compose K.third_cycle.1,
     d_eq_zero K.third_cycle, n.d_snd]
 have H : nullHomotopy s j ⟴ j.third = s.snd := by simp [nullHomotopy,j.inl_fst]
 have E1 : (secondMap j K) ⟴ (j.third ⟴ s.second) = K.third ⟴ (f ⟴ s.second) := by rw [← ChainLevel.assoc,fst_secondMap,ChainLevel.assoc]
 have E2 : (nullHomotopy s j) ⟴ (j.third ⟴ s.second) = s.snd ⟴ s.second := by rw [← ChainLevel.assoc,H]
 rw [assoc n.snd, ChainLevel.add_left (n.snd⟴ secondMap j K) (n.third⟴nullHomotopy s j),
     assoc n.snd (secondMap j K), assoc n.third (nullHomotopy s j), E1, E2]
 simp only [sign_neg, sign_step, neg_smul, one_smul, neg_left, zero_right, zero_add, neg_neg]
 rw [assoc n.third, fst_firstMap]
 have F : n.third ⟴ (s.snd ⟴ s.second) + n.third ⟴ (s.third ⟴ s.inl) = n.third := by rw [← add_right,s.total]; simp
 simp only [ChainLevel.assoc] ; rw [eq_sub_of_add_eq' F]; abel

def inverseHomotopy : homComplex w w := connectingHomotopy s K n ⟴ n.inl

lemma d_inverseHomotopy :
    (homComplex w w).d (inverseHomotopy s K n) = ChainLevel.identity w -
      comparison s j K n ⟴ comparisonInv s j K n := by
 unfold inverseHomotopy
 rw [ChainLevel.d_compose n.inl_degree, n.d_inl, d_connectingHomotopy s j K n]

 rw [sign_neg, sign_step, neg_smul, one_smul]
 have iq : s.inl ⟴ firstMap s K = K.inl := by
   unfold firstMap; rw [add_right, ← ChainLevel.assoc, s.inl_fst, ← ChainLevel.assoc s.inl, ← ChainLevel.assoc s.inl, s.inl_snd]; simp
 have hz : connectingHomotopy s K n ⟴ (firstMap s K ⟴ n.second) = n.snd ⟴ (K.third ⟴ (K.inl ⟴ n.second)) := by simp only [connectingHomotopy,ChainLevel.assoc, ← ChainLevel.assoc s.inl,iq]
 have hg :
     n.snd ⟴ (K.third ⟴ (K.inl ⟴ n.second)) + n.snd ⟴ (K.snd ⟴ (K.second ⟴ n.second)) =
       n.snd ⟴ n.second := by
   rw [← ChainLevel.add_right, ← ChainLevel.assoc K.third, ← ChainLevel.assoc K.snd, ← add_left, add_comm, K.total]; simp
 have hw :
     comparison s j K n ⟴ comparisonInv s j K n = comparison s j K n ⟴ connectingMap s j ⟴ n.inl +
       n.snd ⟴ (K.snd ⟴ (K.second ⟴ n.second)) := by
    unfold connectingMap comparisonInv
    rw [add_right, ← ChainLevel.assoc (comparison ..), ← ChainLevel.assoc (comparison ..) (j.snd ⟴ K.second), ← ChainLevel.assoc (comparison ..) j.snd, snd_comparison]; simp
 rw [hz, hw, show _ = _ from n.total.symm]
 simp only [sub_eq_add_neg, ChainLevel.add_left, ChainLevel.neg_left]
 rw [← hg]; abel

lemma left_inv : comparisonInv s j K n ⟴ comparison s j K n = ChainLevel.identity y := by
 unfold comparisonInv
 rw [add_left, assoc, assoc _ n.second, comparison_inr]
 have θ : n.inl ⟴ comparison s j K n = nullHomotopy s j := by unfold comparison; rw [add_right, ← ChainLevel.assoc n.inl, ← ChainLevel.assoc n.inl n.third,n.inl_snd,n.inl_fst]; simp
 rw [θ, assoc j.snd, secondMap_inr]; unfold nullHomotopy; rw [assoc, ← assoc s.second, s.inr_snd]; simp only [identity_compose]; rw [add_comm]; exact j.total

end Octahedron
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory _root_.CategoryTheory.Limits

open ChainLevel _root_.OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles.ZeroObject _root_.CategoryTheory.Pretriangulated ConeData Triangulated
noncomputable section
namespace Octahedron
variable {A : DGCategory} {α β γ x y z : Objects A} {f : ChainLevel.homComplex α β}
  {g : ChainLevel.homComplex β γ}
   (s : ConeData A α β x f) (j : ConeData A β γ y g) (K : ConeData A α γ z (compose f g))
     {w : Objects A} (n : ConeData A x z w (firstMap s K))
local infixl:75 " ⟴ " => ChainLevel.compose
local infixl:70 " ⦒ " => totalComp

def comparisonIso : CategoryTheory.Iso w y := {
 hom := Triangles.cycleClass ⟨comparison s j K n, comparison_cycle s j K n⟩
 inv := Triangles.cycleClass ⟨comparisonInv s j K n, comparisonInv_cycle s j K n⟩
 hom_inv_id := by
   apply hom_ext
   change (homComplex w w).cl (comparison s j K n ⟴ comparisonInv s j K n) _ =
     (homComplex w w).cl (ChainLevel.identity w) _
   apply (Cochain.cl_eq (homComplex w w) _ _).mpr
   use - inverseHomotopy s K n
   rw [map_neg, d_inverseHomotopy]; abel
 inv_hom_id := by apply hom_ext; exact (homComplex y y).cl_congr (left_inv s j K n) }

variable (J : ChainShift A)

abbrev firstClass : x ⟶ z := Triangles.cycleClass ⟨firstMap s K, firstMap_cycle s j K⟩

abbrev secondClass : z ⟶ y := Triangles.cycleClass ⟨secondMap j K, secondMap_cycle s j K⟩

section
include s j K
lemma cycleClass_comp :
    Triangles.cycleClass (x := α) (y := β) ⟨f, s.first_cycle⟩ ≫ Triangles.cycleClass (x := β)
      (y := γ) ⟨g, j.first_cycle⟩ = Triangles.cycleClass ⟨f ⟴ g, K.first_cycle⟩ := rfl

lemma first_square :
    Triangles.cycleClass (y:=x) ⟨s.second,s.second_cycle⟩ ≫ (firstClass s j K) = Triangles.cycleClass ⟨g,j.first_cycle⟩ ≫ Triangles.cycleClass ⟨K.second,K.second_cycle⟩ := hom_ext <| (homComplex β z).cl_congr (firstMap_inr ..)

lemma third_square :
    Triangles.cycleClass (y:=z) ⟨K.second,K.second_cycle⟩ ≫ (secondClass s j K) = Triangles.cycleClass ⟨j.second,j.second_cycle⟩ := hom_ext <| (homComplex γ y).cl_congr (secondMap_inr ..)

lemma second_square_total :
    toTotal (firstClass s j K) ⦒ (gradedClass ⟨K.third, K.third_cycle⟩).val =
      (gradedClass ⟨s.third, s.third_cycle⟩).val := (homComplex x α).cl_congr (fst_firstMap ..)

lemma fourth_square_total :
    (gradedClass ⟨K.third, K.third_cycle⟩).val ⦒ toTotal (Triangles.cycleClass ⟨f, s.first_cycle⟩) =
      toTotal (secondClass s j K) ⦒ (gradedClass ⟨j.third, j.third_cycle⟩).val :=
      (homComplex z β).cl_congr (fst_secondMap ..).symm

lemma second_square : letI := hasShift J.toCohomologyShift;
 (firstClass s j K) ≫ (K.triangle J).mor₃ = (s.triangle J).mor₃ := by
  let := hasShift J.toCohomologyShift

  apply hom_ext
  change toTotal (firstClass s j K) ⦒ ((gradedClass ⟨K.third, K.third_cycle⟩).val ⦒
      (J.toCohomologyShift.hom 1 α).val) = ((gradedClass ⟨s.third, s.third_cycle⟩).val ⦒
      (J.toCohomologyShift.hom 1 α).val)
  suffices ho : toTotal (firstClass s j K) ⦒ ((gradedClass ⟨K.third,K.third_cycle⟩).val ⦒ (J.toCohomologyShift.hom 1 α).val) = _ by exact ho
  erw [← Triangles.totalComp_assoc, second_square_total]

lemma fourth_square : letI := hasShift J.toCohomologyShift;
 (K.triangle J).mor₃ ≫ (s.triangle J).mor₁⟦(1 : ℤ)⟧' = (secondClass s j K) ≫
   (j.triangle J).mor₃ := by
  let := hasShift J.toCohomologyShift
  apply hom_ext
  change (gradedClass ⟨K.third, K.third_cycle⟩).val ⦒ (J.toCohomologyShift.hom 1 α).val ⦒
    ((J.toCohomologyShift.inv 1 α).val ⦒ toTotal (Triangles.cycleClass ⟨f, s.first_cycle⟩) ⦒
      (J.toCohomologyShift.hom 1 β).val) = toTotal (secondClass s j K) ⦒
    ((gradedClass ⟨j.third, j.third_cycle⟩).val ⦒ (J.toCohomologyShift.hom 1 β).val)
  simp only [Triangles.totalComp_assoc, J.toCohomologyShift.hom_inv_assoc]
  rw [← Triangles.totalComp_assoc _ _ (J.toCohomologyShift.hom _ _).val,
      ← Triangles.totalComp_assoc _ _ (J.toCohomologyShift.hom _ _).val, fourth_square_total s j K]

end

section

local notation "κ" => secondClass s j K
private lemma comparisonIso_second : Triangles.cycleClass (x:=z) (y:=w) ⟨n.second,n.second_cycle⟩ ≫ (comparisonIso s j K n).hom = κ := hom_ext <| (homComplex z y).cl_congr (comparison_inr ..)

lemma comparisonIso_third_total :
    toTotal ((comparisonIso s j K n).hom) ⦒ (gradedClass (x := y) (y := x) (i := step)
        ⟨connectingMap s j, connectingMap_cycle ..⟩).val =
      (gradedClass ⟨n.third, n.third_cycle⟩).val := by
  exact (Cochain.cl_eq (homComplex w x) _ _).mpr ⟨connectingHomotopy s K n, d_connectingHomotopy ..⟩

lemma connectingMap_eq : letI := hasShift J.toCohomologyShift;
 (gradedClass ⟨j.third, j.third_cycle⟩).val ⦒ toTotal (Triangles.cycleClass ⟨s.second,
       s.second_cycle⟩) = (gradedClass ⟨connectingMap s j, connectingMap_cycle ..⟩).val := rfl

lemma comparisonIso_third : letI := hasShift J.toCohomologyShift;
    (comparisonIso s j K n).hom ≫ ((j.triangle J).mor₃ ≫ (s.triangle J).mor₂⟦(1 : ℤ)⟧') =
      (n.triangle J).mor₃ := by
  let := hasShift J.toCohomologyShift
  apply hom_ext
  change toTotal ((comparisonIso s j K n).hom) ⦒ (((gradedClass ⟨j.third, j.third_cycle⟩).val ⦒
        (J.toCohomologyShift.hom 1 β).val) ⦒ ((J.toCohomologyShift.inv 1 β).val ⦒ toTotal
        (Triangles.cycleClass ⟨s.second, s.second_cycle⟩) ⦒ (J.toCohomologyShift.hom 1 x).val)) =
    (gradedClass ⟨n.third, n.third_cycle⟩).val ⦒ (J.toCohomologyShift.hom 1 x).val
  simp only [Triangles.totalComp_assoc, J.toCohomologyShift.hom_inv_assoc]
  rw [← Triangles.totalComp_assoc _ _ (J.toCohomologyShift.hom _ _).val, connectingMap_eq s j,
      ← Triangles.totalComp_assoc _ _ (J.toCohomologyShift.hom _ _).val, comparisonIso_third_total]

end

def triangleIso : letI := hasShift J.toCohomologyShift;
   (n.triangle J) ≅ (Triangle.mk (firstClass s j K) (secondClass s j K) ((j.triangle J).mor₃ ≫
         (s.triangle J).mor₂⟦(1 : ℤ)⟧')) := by
  letI := hasShift J.toCohomologyShift
  refine Triangle.isoMk _ _ (CategoryTheory.Iso.refl x) (CategoryTheory.Iso.refl z)
    (comparisonIso s j K n) ?_ ?_ ?_
  · change (firstClass s j K) ≫ 𝟙 _ = 𝟙 _ ≫ _; simp
  · exact ((comparisonIso_second s j K n).trans (Category.id_comp (secondClass s j K)).symm)

  · change _ ≫ (𝟙 x)⟦(1 : ℤ)⟧' = (comparisonIso s j K n).hom ≫ _
    exact (congrArg (fun u => (n.triangle J).mor₃ ≫ u) ((shiftFunctor (Objects A) (1 : ℤ)).map_id
          x)).trans
      ((Category.comp_id ((n.triangle J).mor₃)).trans (comparisonIso_third s j K n J).symm)

section Travel
variable [HasZeroObject (Objects A)]

include n
lemma octahedron_of_cones : letI := hasShift J.toCohomologyShift;
    ∀ [∀ m : ℤ, Functor.Additive (shiftFunctor (Objects A) m)] [_p : Pretriangulated (Objects A)]
      (H : ∀ x y z f (S : ConeData A x y z f), S.triangle J ∈ distTriang _),
      Nonempty (Octahedron (cycleClass_comp s j K) (H α β x f s) (H β γ y g j) (H α γ z _ K)) := by
  let := hasShift J.toCohomologyShift
  intro add p H
  refine ⟨{ m₁ := firstClass s j K
            m₃ := secondClass s j K
            comm₁ := first_square ..
            comm₂ := second_square ..
            comm₃ := third_square ..
            comm₄ := fourth_square ..
            mem := isomorphic_distinguished _ (H _ _ _ _ n) _ (triangleIso s j K n J).symm }⟩

end Travel

private lemma exists_cycle_representative (i j : Objects A) (f : i ⟶ j) :
    ∃x : ((homComplex i j).cx.cycles 0), Triangles.cycleClass x = f := by
  let c : ↑(Triangles.hom i j) := f
  obtain ⟨x, h, d, e⟩ := (A.homComplex ..).surj_G c.prop
  use ⟨x, ⟨h, d⟩⟩; exact hom_ext e

open scoped _root_.ZeroObject
 theorem octahedral_axiom [HasZeroObject (Objects A)] (L : HasCones A) :
  letI := hasShift L.toChainShift.toCohomologyShift
  ∀ [∀m : ℤ, CategoryTheory.Functor.Additive (shiftFunctor (Objects A) m)] [_p : Pretriangulated (Objects A)]
     (_H : ∀ x y z f (s : ConeData A x y z f), s.triangle L.toChainShift ∈ distTriang (Objects A)),
    CategoryTheory.IsTriangulated (Objects A) := by
  let := hasShift L.toChainShift.toCohomologyShift
  intro plus pre U
  apply CategoryTheory.IsTriangulated.mk'
  intro x y z a b
  obtain ⟨⟨f, df⟩, rfl⟩ := exists_cycle_representative x y a
  obtain ⟨⟨g, dg⟩, rfl⟩ := exists_cycle_representative y z b
  obtain ⟨w, ⟨s⟩⟩ := L.cone f df
  obtain ⟨w₂, ⟨j⟩⟩ := L.cone g dg
  have dfg : f ⟴ g ∈ (homComplex x z).cx.cycles 0 :=
    ⟨add_zero (0 : Degree) ▸ ChainLevel.compose_degree df.1 dg.1, (A.comp ..).deriv_closed dg.2 df.2⟩
  obtain ⟨w₃, ⟨K⟩⟩ := L.cone (f ⟴ g) dfg
  obtain ⟨w₄, ⟨t⟩⟩ := L.cone (firstMap s K) (firstMap_cycle s j K)
  use x, y, z, w, w₂, w₃, (Triangles.cycleClass ⟨f, df⟩), (Triangles.cycleClass ⟨g, dg⟩), (CategoryTheory.Iso.refl _), (CategoryTheory.Iso.refl _), (CategoryTheory.Iso.refl _)
  refine ⟨by simp,by simp, (s.triangle L.toChainShift).mor₂, (s.triangle L.toChainShift).mor₃, U _ _ _ _ s,
     (j.triangle L.toChainShift).mor₂, (j.triangle L.toChainShift).mor₃, U _ _ _ _ j, (K.triangle L.toChainShift).mor₂, (K.triangle L.toChainShift).mor₃, ?_, ?_⟩
  ·
    exact U _ _ _ _ K
  exact octahedron_of_cones s j K t L.toChainShift U

end Octahedron
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles
