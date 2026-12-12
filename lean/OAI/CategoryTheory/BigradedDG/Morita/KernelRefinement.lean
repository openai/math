import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.CategoryTheory.BigradedDG.Morita.PointedKernels

/-!
Refinements compare pointed kernel classes. Representation and right adjunction behave naturally
under composition.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {F : QuasiFunctor A B f}

lemma Pointed.KernelClass.comp_mk {i j k} {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {t : P.cohomology i j} {s : Q.cohomology j k} (g : Homogeneous 0 t) (g' : Homogeneous 0 s) :
    (PointedBimodule.mk (P ⊚ Q) (t ⋈ s) (g.barPairing_zero g')).kernelClass =
      (PointedBimodule.mk P t g).kernelClass ≫ᶜ (PointedBimodule.mk Q s g').kernelClass := rfl

variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B A}

/-- Condition on a counit for contracting both kernels along the given representing points. -/
def Pointed.PerfectPairing (ε : DerivedMap (Q ⊚ P) B.diagonal) : Prop :=
  ∀ i, ∃ (j : J) (t : P.cohomology i j) (s : Q.cohomology j i),
    Bimodule.RepresentsRow t ∧ Bimodule.RepresentsColumn s ∧ ε.cohomMap (s ⋈ t) = B.diagonalUnit j

lemma Pointed.PerfectPairing.bij {ε : DerivedMap (Q ⊚ P) B.diagonal} (h : PerfectPairing ε)
    {i j} {t : P.cohomology i j} (r : Bimodule.RepresentsRow t) (k) :
    Bijective (fun x : Q.cohomology k i => ε.cohomMap (x ⋈ t)) := by
  obtain ⟨j', t', s, r', q, e⟩ := h i
  obtain ⟨p, rfl⟩ := r'.compare_right r
  apply (Bijective.of_comp_iff _ (q.bij k)).mp
  simp only [Function.comp_def, ← barPairing_rightAction, ← barPairing_leftAction,
      Zigzag.rightAction, Zigzag.leftAction, e]
  -- Map x ↦ x ⋄ iso.
  have m (x : B.cohomHom j' k) : x ▷ B.diagonalUnit j' = x := cohomComp_id x
  simp only [m]
  exact p.rightAction_bijective B.diagonal k

lemma Pointed.perfectPairing_right (r : RightAdjoint F) : PerfectPairing r.counit :=
  fun i => ⟨_, _, _, F.mark_rep i, r.generator_corepresentable i, r.generator_contract i⟩

attribute [local irreducible] QuasiFunctor.rightAdjointData

private lemma Pointed.same_adj (r : RightAdjoint F) (i) :
    (r.atPt i).kernelClass = (F.rightAdjointData.atPt i).kernelClass :=
  Pointed.KernelClass.eq_of ⟨r.comparisonIso, r.comparisonIso_generator i⟩

private lemma Pointed.mark_kernelClass_eq (r s : RightAdjoint F) (i) :
    (r.atPt i).kernelClass = (s.atPt i).kernelClass :=
  (same_adj r i).trans (same_adj s i).symm

private lemma Pointed.perfectPairing_compare
    (r : RightAdjoint F) {i} {P : PointedBimodule A B i (f i)} {Q : PointedBimodule B A (f i) i}
    (e : (F.pointedAt i).kernelClass = P.kernelClass)
    (ε : DerivedMap (Q.bimodule ⊚ P.bimodule) B.diagonal) (h : PerfectPairing ε)
    (mark : ε.cohomMap (Q.point ⋈ P.point) = B.diagonalUnit (f i)) :
    (r.atPt i).kernelClass = Q.kernelClass := by
  obtain ⟨d⟩ := Pointed.KernelClass.eq_iff.mp e
  let dm := (d.map.toDerivedMap.prepend Q.bimodule).trans ε
  let s : RightAdjoint F := {
    bimodule := Q.bimodule
    counit := dm
    counit_bijective j k := by
      simp only [dm, Zigzag.trans_cohomMap, Zigzag.prepend_barPairing, Zigzag.toDerivedMap_cohomMap]
      exact h.bij ((F.mark_rep j).map d.map) _
  }
  have t : s.generator i = Q.point := by
    apply (s.counit_bijective i (f i)).injective
    dsimp only
    rw [s.generator_contract]
    have m : d.map.cohomMap (F.mark i) = P.point := d.map_point
    change _ = dm.cohomMap (Q.point ⋈ F.mark i)
    exact (by simp only [dm, Zigzag.trans_cohomMap, Zigzag.prepend_barPairing, Zigzag.toDerivedMap_cohomMap, m, mark])
  exact (mark_kernelClass_eq r s i).trans
    (Pointed.KernelClass.eq_of ⟨.refl Q.bimodule, (Zigzag.refl_cohomMap _).trans t⟩)

namespace Pointed.PointedFunctor

variable {W X Y Z : PointedCategory}

private lemma exists_rightAdjoint (v : PointedFunctor X Y) :
    ∃ b : KernelClass Y X,
      ∀ {P : PointedBimodule X.A Y.A X.basepoint Y.basepoint}
        {Q : PointedBimodule Y.A X.A Y.basepoint X.basepoint},
      v.kernel = P.kernelClass →
      ∀ (ε : DerivedMap (Q.bimodule ⊚ P.bimodule) Y.A.diagonal), PerfectPairing ε →
      ε.cohomMap (Q.point ⋈ P.point) = Y.A.diagonalUnit Y.basepoint →
      b = Q.kernelClass := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  exact ⟨_, perfectPairing_compare F.rightAdjointData⟩

def rightAdjoint (v : PointedFunctor X Y) : KernelClass Y X := v.exists_rightAdjoint.choose

lemma rightAdjoint_eq {v : PointedFunctor X Y}
    {P : PointedBimodule X.A Y.A X.basepoint Y.basepoint}
      {Q : PointedBimodule Y.A X.A Y.basepoint X.basepoint}
    (e : v.kernel = P.kernelClass)
    (ε : DerivedMap (Q.bimodule ⊚ P.bimodule) Y.A.diagonal) (h : PerfectPairing ε)
    (mark : ε.cohomMap (Q.point ⋈ P.point) = Y.A.diagonalUnit Y.basepoint) :
    v.rightAdjoint = Q.kernelClass :=
  v.exists_rightAdjoint.choose_spec e ε h mark

lemma rightAdjoint_raw {i j} {v : PointedFunctor (atObject A i) (atObject B j)}
    {t : P.cohomology i j} {s : Q.cohomology j i} (g : Homogeneous 0 t) (g' : Homogeneous 0 s)
    (e : v.kernel = (PointedBimodule.mk P t g).kernelClass)
    (ε : DerivedMap (Q ⊚ P) B.diagonal) (h : PerfectPairing ε)
    (mark : ε.cohomMap (s ⋈ t) = B.diagonalUnit j) :
    v.rightAdjoint = (PointedBimodule.mk Q s g').kernelClass :=
  rightAdjoint_eq e ε h mark

lemma rightAdjoint_pointedFunctor (r : RightAdjoint F) (i) :
    (F.pointed i).rightAdjoint = (r.atPt i).kernelClass :=
  rightAdjoint_eq (kernel_pointedFunctor F i) r.counit (perfectPairing_right r)
    (r.generator_contract i)

lemma rightAdjoint_unit (X : PointedCategory) : (unit X).rightAdjoint = KernelClass.unit X := by
  let d := X.A.diagonal.leftUnit.toDerivedMap
  have h (i : X) :
      d.cohomMap (X.A.diagonalUnit i ⋈ X.A.diagonalUnit i) = X.A.diagonalUnit i := by
    simp only [d, Zigzag.toDerivedMap_cohomMap, Bimodule.leftUnit_barPairing]
    exact one_leftAction _
  refine rightAdjoint_eq (kernel_pointedFunctor _ _) d ?_ (h X.basepoint)
  intro i
  refine ⟨_, _, _, X.A.identity.mark_rep i, ⟨X.A.one_degree i, fun j => ?_⟩, h i⟩
  change Bijective (fun x : X.A.cohomHom i j => x ⋄ X.A.one i)
  simp only [cohomComp_id]
  exact bijective_id

private lemma rightAdjoint_then {g : J → K} {G : QuasiFunctor B C g}
    (r : RightAdjoint F) (s : RightAdjoint G) (i) :
    ((F.compose G).pointed i).rightAdjoint =
      (G.pointed (f i)).rightAdjoint ≫ᶜ (F.pointed i).rightAdjoint := by
  let d : DerivedMap ((s.bimodule ⊚ r.bimodule) ⊚ F.bimodule ⊚ G.bimodule) C.diagonal :=
    (barAssociator ..).toDerivedMap.trans
      (((r.applyCounitRight s.bimodule).append G.bimodule).trans s.counit)
  have h (x : I) :
      d.cohomMap ((s.generator (f x) ⋈ r.generator x) ⋈ F.mark x ⋈ G.mark (f x)) =
        C.diagonalUnit (g (f x)) := by
    simp only [d, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, barAssociator_pair,
        Zigzag.append_barPairing,
      r.applyCounitRight_h, s.generator_contract]
  rw [rightAdjoint_pointedFunctor s, rightAdjoint_pointedFunctor r]
  refine Eq.trans ?_ (KernelClass.comp_mk (s.generator_gr _) (r.generator_gr i))
  exact rightAdjoint_raw ((F.degree_mark i).barPairing_zero (G.degree_mark _))
    ((s.generator_gr _).barPairing_zero (r.generator_gr _))
    (kernel_pointedFunctor (F.compose G) i) d (fun x =>
      ⟨_, _, _, (F.mark_rep x).barPairing (G.mark_rep _),
        (s.generator_corepresentable _).barPairing (r.generator_corepresentable _), h x⟩) (h i)

lemma rightAdjoint_compose (v : PointedFunctor X Y) (w : PointedFunctor Y Z) :
    (v ≫ᵥ w).rightAdjoint = w.rightAdjoint ≫ᶜ v.rightAdjoint := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  induction w using ind with | ofPointedQuasiFunctor U b G =>
  exact rightAdjoint_then F.rightAdjointData G.rightAdjointData X.basepoint

end Pointed.PointedFunctor

lemma RightAdjoint.counit_bij_image (r : RightAdjoint F) (ff : F.FullyFaithful) (i j) :
    Bijective (r.counit.cohomMap (i := f i) (j := j)) := by
  apply (Bijective.of_comp_iff _
    ((r.enter_bij_left ff F.bimodule i j).comp (F.universal i j))).mp
  simp only [Function.comp_def, ← barPairing_rightAction, Zigzag.rightAction, r.generator_contract]
  exact B.identity.universal _ _

lemma Zigzag.prepend_bijective_representable {e : Bool} {Q R : Morita.Bimodule B C}
    (d : Zigzag e Q R) {i j k} {t : P.cohomology i j} (r : Bimodule.RepresentsRow t)
    (b : Bijective (d.cohomMap (i := j) (j := k))) :
    Bijective ((d.prepend P).cohomMap (i := i) (j := k)) := by
  apply (Bijective.of_comp_iff _ (r.barPairing_bij Q k)).mp
  simp only [Function.comp_def, Zigzag.prepend_barPairing]
  exact (r.barPairing_bij R k).comp b

variable {X Y Z : Pointed.PointedCategory}

namespace Pointed.KernelClass

lemma eq_of_DerivedHom {i j} {P Q : PointedBimodule A B i j} (d : DerivedMap P.bimodule Q.bimodule)
    (b : ∀ i j, Bijective (d.cohomMap (i := i) (j := j))) (h : d.cohomMap P.point = Q.point) :
    P.kernelClass = Q.kernelClass :=
  eq_of ⟨d.upgrade b, by rw [Zigzag.upgrade_cohomMap, h]⟩

lemma eq_of_DerivedHom_raw {P Q : Morita.Bimodule A B} {i j} {t : P.cohomology i j}
    {s : Q.cohomology i j}
    (g : Homogeneous 0 t) (g' : Homogeneous 0 s) (d : DerivedMap P Q)
    (b : ∀ i j, Bijective (d.cohomMap (i := i) (j := j))) (h : d.cohomMap t = s) :
    (PointedBimodule.mk P t g).kernelClass = (PointedBimodule.mk Q s g').kernelClass :=
  eq_of_DerivedHom d b h

lemma compose_eq_of_represents
    {j k} {c : KernelClass X (atObject B j)} {Q R : PointedBimodule B C j k}
    (d : DerivedMap Q.bimodule R.bimodule) (h : d.cohomMap Q.point = R.point)
    (b : ∀ x, ∃ j', c.Represents x j' ∧ ∀ k', Bijective (d.cohomMap (i := j') (j := k'))) :
    c ≫ᶜ Q.kernelClass = c ≫ᶜ R.kernelClass := by
  induction c using ind with | pt P =>
  rw [← comp_eq, ← comp_eq]
  refine eq_of_DerivedHom (d.prepend P.bimodule) (fun x k' => ?_) ?_
  · obtain ⟨_, r, h'⟩ := b x
    exact d.prepend_bijective_representable (represents_iff.mp r).choose_spec (h' _)
  · simp only [PointedBimodule.comp, Zigzag.prepend_barPairing, h]

/-- Column representative at every row representative. -/
def Contains (c : KernelClass X Y) :=
  ∀ ⦃x y⦄ ⦃t : c.rep.bimodule.cohomology x y⦄, Bimodule.RepresentsRow t →
    Bimodule.RepresentsColumn t

private lemma contains_de {Q : Morita.Bimodule A B} (e : DerivedEquivalence P Q)
    (h : ∀ {i j} {t : Q.cohomology i j}, Bimodule.RepresentsRow t → Bimodule.RepresentsColumn t)
    {i j} {t : P.cohomology i j} (r : Bimodule.RepresentsRow t) : Bimodule.RepresentsColumn t := by
  have := (h (r.map e)).map e.symm
  rwa [Zigzag.symm_apply] at this

lemma contains_iff {i j} {P : PointedBimodule A B i j} :
    P.kernelClass.Contains ↔ ∀ {x y} {t : P.bimodule.cohomology x y}, Bimodule.RepresentsRow t →
      Bimodule.RepresentsColumn t := by
  obtain ⟨e⟩ := eq_iff.mp P.kernelClass.rep_eq
  constructor
  · intro h x y t r
    exact contains_de e.symm.map @h r
  · intro h x y t r
    exact contains_de e.map h r

end Pointed.KernelClass

namespace Pointed.PointedFunctor

def FullyFaithful (v : PointedFunctor X Y) := v.kernel.Contains

lemma fullyFaithful_pointedFunctor (F : QuasiFunctor A B f) (i) :
    (F.pointed i).FullyFaithful ↔ F.FullyFaithful := by
  rw [FullyFaithful, kernel_pointedFunctor, KernelClass.contains_iff]
  constructor
  · intro h x y
    apply (Bijective.of_comp_iff' (F.universal y (f x)) _).mp
    simp only [Function.comp_def, F.lift_mark]
    exact (h (F.mark_rep x)).bij _
  · intro ff x y t r
    obtain ⟨p, rfl⟩ := (F.mark_rep x).compare_right r
    exact (ff.corep x).change_right p

lemma fullyFaithful_of {a : X → Y} (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint) :
    (of X Y F h).FullyFaithful ↔ F.FullyFaithful := by
  induction h using inductionOnBasepoint
  exact fullyFaithful_pointedFunctor ..

lemma fullyFaithful_unit (X : PointedCategory) : (unit X).FullyFaithful := by
  rw [unit, fullyFaithful_pointedFunctor]
  intro x y
  have h (a : X.A.cohomHom x y) := X.A.identity.lift_mark a
  change ∀ a : X.A.cohomHom x y, X.A.one y ⋄ _ = a ⋄ X.A.one x at h
  simp only [id_cohomComp, cohomComp_id] at h
  rw [funext h]
  exact bijective_id

private lemma fullyFaithful_then_iff {g : J → K} {G : QuasiFunctor B C g} (h : G.FullyFaithful) :
    (F.compose G).FullyFaithful ↔ F.FullyFaithful := by
  unfold QuasiFunctor.FullyFaithful
  refine forall_congr' fun i => forall_congr' fun i' => ?_
  rw [funext (F.compose_h G)]
  exact Bijective.of_comp_iff' (h ..) _

variable {v : PointedFunctor X Y} {w : PointedFunctor Y Z}

namespace FullyFaithful

lemma compose_iff (h : w.FullyFaithful) : (v ≫ᵥ w).FullyFaithful ↔ v.FullyFaithful := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  induction w using ind with | ofPointedQuasiFunctor U b G =>
  rw [fullyFaithful_pointedFunctor] at h
  rw [← then_pointedFunctor, fullyFaithful_pointedFunctor, fullyFaithful_pointedFunctor]
  exact fullyFaithful_then_iff h

lemma compose (h : v.FullyFaithful) (h' : w.FullyFaithful) : (v ≫ᵥ w).FullyFaithful :=
  h'.compose_iff.mpr h

private lemma kernel_rightAdjoint_aux (r : RightAdjoint F) (h : F.FullyFaithful) (i) :
    (F.pointed i).kernel ≫ᶜ (F.pointed i).rightAdjoint = KernelClass.unit (atObject A i) := by
  rw [kernel_pointedFunctor, rightAdjoint_pointedFunctor r]
  have g : Homogeneous 0 (A.diagonalUnit i) := A.one_degree i
  have d :=
    KernelClass.eq_of_DerivedHom_raw g ((F.degree_mark i).barPairing_zero (r.generator_gr i))
    r.unit (r.unit_bij h) (r.unit_point i)
  exact (KernelClass.comp_mk (F.degree_mark i) (r.generator_gr i)).symm.trans d.symm

lemma kernel_rightAdjoint (h : v.FullyFaithful) :
    v.kernel ≫ᶜ v.rightAdjoint = KernelClass.unit X := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  exact kernel_rightAdjoint_aux F.rightAdjointData ((fullyFaithful_pointedFunctor ..).mp h) _

lemma representsBasepoint (h : v.FullyFaithful) : v.rightAdjoint.RepresentsBasepoint :=
  v.representsBasepoint.compose_iff.mp (h.kernel_rightAdjoint.symm ▸ (unit X).representsBasepoint)

lemma represents (h : v.FullyFaithful) {x y} (r : v.Represents x y) :
    v.rightAdjoint.Represents y x :=
  r.compose_iff.mp (h.kernel_rightAdjoint.symm ▸ represents_unit X x)

lemma cancel_kernelClass (h : v.FullyFaithful) {c d : KernelClass Z X}
    (e : c ≫ᶜ v.kernel = d ≫ᶜ v.kernel) :
    c = d := by
  simpa only [KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.compose_unit] using congrArg
    (· ≫ᶜ v.rightAdjoint) e

lemma cancel (h : v.FullyFaithful) {u u' : PointedFunctor Z X} (e : u ≫ᵥ v = u' ≫ᵥ v) : u = u' :=
  ext (h.cancel_kernelClass (congrArg kernel e))

lemma iso (h : v.FullyFaithful) {x x' y} (r : v.Represents x y) (r' : v.Represents x' y) :
    X.category.Isomorphic x x' :=
  (h.represents r).iso (h.represents r')

private lemma rightAdjoint_kernel_aux (r : RightAdjoint F) (h : F.FullyFaithful) {i}
    {c : KernelClass Z (atObject B (f i))} (b : ∀ z, ∃ x, c.Represents z (f x)) :
    c ≫ᶜ (F.pointed i).rightAdjoint ≫ᶜ (F.pointed i).kernel = c := by
  refine Eq.trans ?_ (KernelClass.compose_unit c)
  rw [rightAdjoint_pointedFunctor r, kernel_pointedFunctor, ← KernelClass.comp_eq, KernelClass.unit]
  apply KernelClass.compose_eq_of_represents r.counit (r.generator_contract i)
  intro z
  obtain ⟨x, bx⟩ := b z
  exact ⟨_, bx, r.counit_bij_image h x⟩

lemma rightAdjoint_kernel (h : v.FullyFaithful) {c : KernelClass Z Y}
    (b : ∀ z, ∃ x y, v.Represents x y ∧ c.Represents z y) :
    c ≫ᶜ v.rightAdjoint ≫ᶜ v.kernel = c := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  apply rightAdjoint_kernel_aux F.rightAdjointData ((fullyFaithful_pointedFunctor ..).mp h)
  intro z
  obtain ⟨x, y, r, r'⟩ := b z
  exact ⟨x, r'.change_right (r.iso (represents_pointedFunctor ..))⟩

def lift (h : v.FullyFaithful) (u : PointedFunctor Z Y)
    (b : ∀ z, ∃ x y, v.Represents x y ∧ u.Represents z y) :
    PointedFunctor Z X where
  kernel := u.kernel ≫ᶜ v.rightAdjoint
  representsBasepoint := u.representsBasepoint.compose h.representsBasepoint
  representable z := by
    obtain ⟨x, y, r, r'⟩ := b z
    exact ⟨x, r'.compose (h.represents r)⟩

lemma lift_compose (h : v.FullyFaithful) (u : PointedFunctor Z Y)
    (b : ∀ z, ∃ x y, v.Represents x y ∧ u.Represents z y) :
    h.lift u b ≫ᵥ v = u :=
  ext ((KernelClass.assoc _ _ _).trans (h.rightAdjoint_kernel b))

lemma represents_compose_iff (h : w.FullyFaithful) {x y z} (r : w.Represents y z) :
    (v ≫ᵥ w).Represents x z ↔ v.Represents x y := by
  refine ⟨fun s => ?_, fun p => represents_compose p r⟩
  have p := s.compose (h.represents r)
  rwa [kernel_compose, KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.compose_unit] at p

end FullyFaithful
end Pointed.PointedFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : PointedCategory}
variable {p p' : KernelClass X Y} {q q' : KernelClass Y Z}
variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I} {j : J}

def KernelClass.Refines (c d : KernelClass X Y) : Prop :=
  Nonempty (PointedMap c.rep d.rep)

scoped infix:50 " ≪ᶜ " => KernelClass.Refines

namespace KernelClass

theorem refines_iff {P Q : PointedBimodule A B i j} :
    P.kernelClass ≪ᶜ Q.kernelClass ↔ Nonempty (PointedMap P Q) := by
  obtain ⟨a⟩ := eq_iff.mp P.kernelClass.rep_eq
  obtain ⟨b⟩ := eq_iff.mp Q.kernelClass.rep_eq
  exact ⟨fun ⟨p⟩ => ⟨(a.symm.toPointedMap.trans p).trans b.toPointedMap⟩,
    fun ⟨p⟩ => ⟨(a.toPointedMap.trans p).trans b.symm.toPointedMap⟩⟩

theorem refines {P Q : PointedBimodule A B i j} (f : PointedMap P Q) :
    P.kernelClass ≪ᶜ Q.kernelClass :=
  refines_iff.mpr ⟨f⟩

theorem refines_of_DerivedHom_raw {P Q : Morita.Bimodule A B} {p : P.cohomology i j}
    {q : Q.cohomology i j}
    (gp : Homogeneous 0 p) (gq : Homogeneous 0 q) (f : DerivedMap P Q) (h : f.cohomMap p = q) :
    (PointedBimodule.mk P p gp).kernelClass ≪ᶜ (PointedBimodule.mk Q q gq).kernelClass :=
  refines ⟨f, h⟩

theorem refines_refl (c : KernelClass X Y) : c ≪ᶜ c :=
  ⟨.refl c.rep⟩

namespace Refines

theorem trans {p'' : KernelClass X Y} (f : p ≪ᶜ p') (g : p' ≪ᶜ p'') : p ≪ᶜ p'' :=
  ⟨f.some.trans g.some⟩

theorem compose (f : p ≪ᶜ p') (g : q ≪ᶜ q') :
    p ≫ᶜ q ≪ᶜ p' ≫ᶜ q' := by
  induction p using ind; induction q using ind
  induction p' using ind; induction q' using ind
  rw [← comp_eq, ← comp_eq]
  exact refines (((refines_iff.mp f).some.append _).trans
    ((refines_iff.mp g).some.prepend _))

theorem append (f : p ≪ᶜ p') (q : KernelClass Y Z) :
    p ≫ᶜ q ≪ᶜ p' ≫ᶜ q :=
  f.compose (refines_refl q)

theorem prepend (g : q ≪ᶜ q') (p : KernelClass X Y) :
    p ≫ᶜ q ≪ᶜ p ≫ᶜ q' :=
  (refines_refl p).compose g

end Refines
end KernelClass

scoped instance : Trans (@KernelClass.Refines X Y) KernelClass.Refines KernelClass.Refines := ⟨.trans⟩

namespace PointedFunctor

open KernelClass (refines_of_DerivedHom_raw comp_mk)

attribute [local irreducible] QuasiFunctor.rightAdjointData

private theorem triangle {f : I → J} {F : QuasiFunctor A B f} (r : RightAdjoint F) (i) :
    (F.pointed i).rightAdjoint ≫ᶜ (F.pointed i).kernel ≪ᶜ KernelClass.unit _ ∧
    KernelClass.unit _ ≪ᶜ (F.pointed i).kernel ≫ᶜ (F.pointed i).rightAdjoint := by
  rw [kernel_pointedFunctor, rightAdjoint_pointedFunctor r]
  constructor
  · rw [← comp_mk (r.generator_gr i) (F.degree_mark i)]
    have g : Homogeneous 0 (B.diagonalUnit (f i)) := B.one_degree _
    exact refines_of_DerivedHom_raw ((r.generator_gr i).barPairing_zero (F.degree_mark i)) g
      r.counit (r.generator_contract i)
  · rw [← comp_mk (F.degree_mark i) (r.generator_gr i)]
    have g : Homogeneous 0 (A.diagonalUnit i) := A.one_degree _
    exact refines_of_DerivedHom_raw g ((F.degree_mark i).barPairing_zero (r.generator_gr i)) r.unit
      (r.unit_point i)

theorem admitsUnit (v : PointedFunctor X Y) : KernelClass.unit _ ≪ᶜ v.kernel ≫ᶜ v.rightAdjoint := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor _ _ F =>
  exact (triangle F.rightAdjointData _).2

end PointedFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

def KernelClass.Projector {X : PointedCategory} (c : KernelClass X X) : Prop :=
  ∃ (P : PointedBimodule X.A X.A X.basepoint X.basepoint), P.kernelClass = c ∧
    ∃ u : PointedMap (X.A.identity.pointedAt X.basepoint) P,
      (∀ i j, Bijective ((u.map.prepend P.bimodule).cohomMap (i := i) (j := j))) ∧
      (∀ i j, Bijective ((u.map.append P.bimodule).cohomMap (i := i) (j := j)))

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
