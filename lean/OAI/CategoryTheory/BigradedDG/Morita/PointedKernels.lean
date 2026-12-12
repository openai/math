import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing

/-!
A pointed kernel is a bimodule with a chosen cohomology class at the basepoints. Representation by a
pointed functor is stable under composition.
-/

/-! Bookkeeping category of pointed bimodules up to `PointedEquivalence`. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

section
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {i i' : I} {j j' : J} {P : Morita.Bimodule A B} {t : P.cohomology i j} {f : I → J}

namespace CohomologyIso

lemma leftAction_bijective (p : CohomologyIso A i i') (P : Morita.Bimodule A B) (j) :
    Bijective fun x : P.cohomology i j => p.val ▷ x := by
  refine bijective_iff_has_inverse.mpr ⟨(p.inv ▷ ·), fun x => ?_, fun x => ?_⟩
  · dsimp only; rw [← leftAction_assoc, p.inverse_laws.2, one_leftAction]
  · dsimp only; rw [← leftAction_assoc, p.inverse_laws.1, one_leftAction]

lemma rightAction_bijective (p : CohomologyIso B j' j) (P : Morita.Bimodule A B) (i) :
    Bijective fun x : P.cohomology i j => x ◁ p.val := by
  refine bijective_iff_has_inverse.mpr ⟨(· ◁ p.inv), fun x => ?_, fun x => ?_⟩
  · dsimp only; rw [rightAction_assoc, p.inverse_laws.1, rightAction_one]
  · dsimp only; rw [rightAction_assoc, p.inverse_laws.2, rightAction_one]

end CohomologyIso

namespace Bimodule.RepresentsRow

lemma barPairing_bij (r : RepresentsRow t) (Q : Morita.Bimodule B C) (k) :
    Bijective fun x : Q.cohomology j k => t ⋈ x := by

  let F : QuasiFunctor scalarAlgebra B (fun _ => j) :=
    ⟨P.resL (A.scalar i), fun _ => t, fun _ => r.gr, fun _ => r.bij⟩
  let v : (B.diagonal.underlying.right j).Morphism (P.underlying.right i) := F.represent ()
  have q : v.ObjectwiseQuasi := F.represent_quasi ()
  have s : mapH (v.hom j) (B.diagonalUnit j) = t :=
    (F.represent_h _ _ (B.one _)).trans (rightAction_one _)
  let l := Q.underlying.left k
  let g : Hom ((B.diagonal ⊚ Q).c j k) ((P ⊚ Q).c i k) := (v.barMap l).onBar
  have e (x : Q.cohomology j k) : mapH g (B.diagonalUnit j ⋈ x) = t ⋈ x := by
    have h : mapH g (B.diagonalUnit j ⋈ x) =
        Morita.barPairing (P := P) (mapH (v.hom j) (B.diagonalUnit j))
          (show Q.cohomology j k from mapH (Q.c _ _).id x) :=
      (v.barMap l).map_pairing j _ x
    rw [h, s, mapH_id]
    rfl
  rw [← funext e]
  exact (mapH_bijective g (v.quasi q l)).comp (IndexedCategory.diagonalUnit_bijective_left ..)

lemma barPairing {Q : Morita.Bimodule B C} {k} {s : Q.cohomology j k} (r : RepresentsRow t)
    (r' : RepresentsRow s) :
    RepresentsRow (t ⋈ s) := by
  refine ⟨r.gr.barPairing_zero r'.gr, fun _ => ?_⟩
  simp only [barPairing_rightAction]
  exact (r.barPairing_bij ..).comp (r'.bij _)

lemma change_left (r : RepresentsRow t) (p : CohomologyIso A i i') : RepresentsRow (p.val ▷ t) := by
  refine ⟨zero_add (0 : Degree) ▸ p.degree.leftAction r.gr, fun _ => ?_⟩
  simp only [actions_commute]
  exact (p.leftAction_bijective ..).comp (r.bij _)

lemma change_right (r : RepresentsRow t) (p : CohomologyIso B j' j) :
    RepresentsRow (t ◁ p.val) := by
  refine ⟨zero_add (0 : Degree) ▸ r.gr.rightAction p.degree, fun k => ?_⟩
  simp only [rightAction_assoc]
  exact (r.bij k).comp (p.leftAction_bijective B.diagonal k)

private lemma lift_right (r : RepresentsRow t) {u : P.cohomology i j'} (g : Homogeneous 0 u) :
    ∃ x : B.cohomHom j' j, Homogeneous 0 x ∧ t ◁ x = u :=
  let a := CohomologyMap.atLeft (P.pairRight i j j') r.gr
  ⟨_, (a.inv (r.bij j')).map_degree g, a.apply_inv (r.bij j') u⟩

lemma compare_right (r : RepresentsRow t) {u : P.cohomology i j'} (r' : RepresentsRow u) :
    ∃ p : CohomologyIso B j' j, t ◁ p.val = u := by
  obtain ⟨x, g, h⟩ := r.lift_right r'.gr
  obtain ⟨y, k, l⟩ := r'.lift_right r.gr
  refine ⟨⟨x, g, y, k, ?_, ?_⟩, h⟩
  · apply (r.bij _).injective
    dsimp only
    rw [← rightAction_assoc, h, l, rightAction_one]
  · apply (r'.bij _).injective
    dsimp only
    rw [← rightAction_assoc, l, h, rightAction_one]

end Bimodule.RepresentsRow

namespace Bimodule.RepresentsColumn

lemma map (r : RepresentsColumn t) {Q : Morita.Bimodule A B} (e : DerivedEquivalence P Q) :
    RepresentsColumn (e.cohomMap t) := by
  refine ⟨e.cohomMap.map_degree r.gr, fun k => ?_⟩
  simp only [← e.leftAction]
  exact (e.bijective k j).comp (r.bij k)

lemma barPairing {Q : Morita.Bimodule B C} {k} {s : Q.cohomology j k} (r : RepresentsColumn t)
    (r' : RepresentsColumn s) :
    RepresentsColumn (t ⋈ s) := by
  refine ⟨r.gr.barPairing_zero r'.gr, fun _ => ?_⟩
  simp only [barPairing_leftAction]
  exact (r'.barPairing_bij ..).comp (r.bij _)

lemma change_left (r : RepresentsColumn t) (p : CohomologyIso A i i') :
    RepresentsColumn (p.val ▷ t) := by
  refine ⟨zero_add (0 : Degree) ▸ p.degree.leftAction r.gr, fun k => ?_⟩
  simp only [← leftAction_assoc]
  exact (r.bij k).comp (p.rightAction_bijective A.diagonal k)

lemma change_right (r : RepresentsColumn t) (p : CohomologyIso B j' j) :
    RepresentsColumn (t ◁ p.val) := by
  refine ⟨zero_add (0 : Degree) ▸ r.gr.rightAction p.degree, fun _ => ?_⟩
  simp only [← actions_commute]
  exact (p.rightAction_bijective ..).comp (r.bij _)

end Bimodule.RepresentsColumn
end

structure Pointed.PointedCategory where
  category : BundledCategory
  basepoint : category

open Pointed

instance : CoeSort PointedCategory (Type) := ⟨fun X => X.category⟩

abbrev Pointed.PointedCategory.A (X : PointedCategory) : IndexedCategory X := X.category.underlying

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {i : I} {j : J} {f : I → J}

abbrev Pointed.atObject (A : IndexedCategory I) (i : I) : PointedCategory := ⟨A.bundled, i⟩

abbrev Pointed.alg (A : DGAlgebra) : PointedCategory := atObject A ()

abbrev Pointed.atObjectUnit := alg scalarAlgebra

variable {W X Y Z : PointedCategory}

@[elab_as_elim] lemma Pointed.inductionOnBasepoint
    {motive : (Y : PointedCategory) → (a : X → Y) → a X.basepoint = Y.basepoint → Prop}
    (refl : ∀ (T : BundledCategory) (a : X → T), motive ⟨T, a X.basepoint⟩ a rfl)
    {Y : PointedCategory} {a : X → Y} (h : a X.basepoint = Y.basepoint) : motive Y a h := by
  rcases Y with ⟨T, y⟩
  change X → T at a
  change a X.basepoint = y at h
  subst y
  exact refl ..

private def Pointed.pointedSetoid (X Y : PointedCategory) :
    Setoid (PointedBimodule X.A Y.A X.basepoint Y.basepoint) where
  r P Q := Nonempty (PointedEquivalence P Q)
  iseqv := ⟨fun P => ⟨.refl P⟩, fun ⟨p⟩ => ⟨p.symm⟩, fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩⟩

def Pointed.KernelClass (X Y : PointedCategory) := Quotient (pointedSetoid X Y)

def PointedBimodule.kernelClass (P : PointedBimodule A B i j) :
    Pointed.KernelClass (atObject A i) (atObject B j) :=
  Quotient.mk _ P

namespace Pointed.KernelClass

lemma eq_iff {P Q : PointedBimodule A B i j} :
    P.kernelClass = Q.kernelClass ↔ Nonempty (PointedEquivalence P Q) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

lemma eq_of {P Q : PointedBimodule A B i j} (p : PointedEquivalence P Q) :
    P.kernelClass = Q.kernelClass :=
  eq_iff.mpr ⟨p⟩

def rep (c : KernelClass X Y) : PointedBimodule X.A Y.A X.basepoint Y.basepoint := Quotient.out c

lemma rep_eq (c : KernelClass X Y) : c.rep.kernelClass = c := Quotient.out_eq _

@[elab_as_elim] lemma ind {motive : KernelClass X Y → Prop}
    (pt : ∀ P : PointedBimodule X.A Y.A X.basepoint Y.basepoint, motive P.kernelClass) (c) :
      motive c := by
  rw [← c.rep_eq]
  exact pt _

def unit (X : PointedCategory) : KernelClass X X := (X.A.identity.pointedAt X.basepoint).kernelClass

def compose (c : KernelClass X Y) (d : KernelClass Y Z) : KernelClass X Z :=
  Quotient.lift₂ (fun P Q => (P.comp Q).kernelClass)
    (by rintro _ _ _ _ ⟨p⟩ ⟨q⟩; exact eq_of ((p.append _).trans (q.prepend _))) c d

end Pointed.KernelClass

scoped infixr:80 " ≫ᶜ " => Pointed.KernelClass.compose

namespace Pointed.KernelClass

lemma comp_eq {k} (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k) :
    (P.comp Q).kernelClass = P.kernelClass ≫ᶜ Q.kernelClass := rfl

lemma assoc (c : KernelClass W X) (d : KernelClass X Y) (e : KernelClass Y Z) :
    (c ≫ᶜ d) ≫ᶜ e = c ≫ᶜ d ≫ᶜ e := by
  induction c using ind with | pt P =>
  induction d using ind with | pt Q =>
  induction e using ind with | pt R =>
  exact eq_of (PointedZigzag.associator P Q R).symm

lemma unit_compose (c : KernelClass X Y) : unit X ≫ᶜ c = c := by
  induction c using ind with | pt P =>
  rw [unit, ← comp_eq]
  exact eq_of ⟨P.bimodule.leftUnit, (P.bimodule.leftUnit_barPairing ..).trans (one_leftAction _)⟩

lemma compose_unit (c : KernelClass X Y) : c ≫ᶜ unit Y = c := by
  induction c using ind with | pt P =>
  rw [unit, ← comp_eq]
  exact eq_of ⟨P.bimodule.rightUnit, (P.bimodule.rightUnit_barPairing ..).trans (rightAction_one _)⟩

def Represents (c : KernelClass X Y) (x : X) (y : Y) : Prop :=
  ∃ t : c.rep.bimodule.cohomology x y, Bimodule.RepresentsRow t

lemma represents_iff {P : PointedBimodule A B i j} {x y} :
    P.kernelClass.Represents x y ↔ ∃ t : P.bimodule.cohomology x y, Bimodule.RepresentsRow t := by
  obtain ⟨p⟩ := eq_iff.mp P.kernelClass.rep_eq
  exact ⟨fun ⟨_, r⟩ => ⟨_, r.map p.map⟩,
    fun ⟨_, r⟩ => ⟨_, r.map p.symm.map⟩⟩

variable {c : KernelClass X Y} {x x' : X} {y y' : Y}

lemma Represents.iso (r : c.Represents x y) (r' : c.Represents x y') :
    Y.category.Isomorphic y y' := by
  obtain ⟨_, r⟩ := r; obtain ⟨_, r'⟩ := r'
  exact (r'.compare_right r).choose.isIsomorphic

lemma Represents.change_left (r : c.Represents x y) (p : X.category.Isomorphic x x') :
    c.Represents x' y :=
  ⟨_, r.choose_spec.change_left p.some⟩

lemma Represents.change_right (r : c.Represents x y) (p : Y.category.Isomorphic y y') :
    c.Represents x y' :=
  ⟨_, r.choose_spec.change_right p.symm.some⟩

lemma Represents.compose_iff {d : KernelClass Y Z} {z : Z} (r : c.Represents x y) :
    (c ≫ᶜ d).Represents x z ↔ d.Represents y z := by
  induction c using ind with | pt P =>
  induction d using ind with | pt Q =>
  obtain ⟨t, r⟩ := represents_iff.mp r
  rw [← comp_eq, represents_iff, represents_iff]
  refine ⟨?_, fun ⟨_, s⟩ => ⟨_, r.barPairing s⟩⟩
  let g := CohomologyMap.atLeft (P.bimodule.insertPair Q.bimodule x y z) r.gr
  have b : Bijective g := r.barPairing_bij ..
  rintro ⟨u, s⟩
  refine ⟨_, (g.inv b).map_degree s.gr, fun w => ?_⟩
  apply (Bijective.of_comp_iff' (r.barPairing_bij Q.bimodule w) _).mp
  have e : t ⋈ (g.inv b) u = u := g.apply_inv b u
  simp only [Function.comp_def, ← barPairing_rightAction, e]
  exact s.bij w

lemma Represents.compose {d : KernelClass Y Z} {z : Z} (r : c.Represents x y)
    (s : d.Represents y z) :
    (c ≫ᶜ d).Represents x z :=
  r.compose_iff.mpr s

def RepresentsBasepoint (c : KernelClass X Y) := Bimodule.RepresentsRow c.rep.point

lemma representsBasepoint_iff {P : PointedBimodule A B i j} :
    P.kernelClass.RepresentsBasepoint ↔ Bimodule.RepresentsRow P.point := by
  obtain ⟨p⟩ := eq_iff.mp P.kernelClass.rep_eq
  unfold RepresentsBasepoint
  exact ⟨fun r => p.map_point ▸ r.map p.map, fun r => p.symm.map_point ▸ r.map p.symm.map⟩

lemma RepresentsBasepoint.compose_iff {d : KernelClass Y Z} (r : c.RepresentsBasepoint) :
    (c ≫ᶜ d).RepresentsBasepoint ↔ d.RepresentsBasepoint := by
  induction c using ind with | pt P =>
  induction d using ind with | pt Q =>
  replace r := representsBasepoint_iff.mp r
  rw [← comp_eq, representsBasepoint_iff, representsBasepoint_iff]
  refine ⟨fun h => ⟨Q.point_degree, fun z => ?_⟩, fun s => r.barPairing s⟩
  apply (Bijective.of_comp_iff' (r.barPairing_bij Q.bimodule z) _).mp
  simp only [Function.comp_def, ← barPairing_rightAction]
  exact h.bij z

lemma RepresentsBasepoint.compose {d : KernelClass Y Z} (r : c.RepresentsBasepoint)
    (s : d.RepresentsBasepoint) :
    (c ≫ᶜ d).RepresentsBasepoint := r.compose_iff.mpr s

end Pointed.KernelClass

structure Pointed.PointedFunctor (X Y : PointedCategory) where
  kernel : KernelClass X Y
  representsBasepoint : kernel.RepresentsBasepoint
  representable (x : X) : ∃ y, kernel.Represents x y

def QuasiFunctor.pointed (F : QuasiFunctor A B f) (i : I) :
    Pointed.PointedFunctor (atObject A i) (atObject B (f i)) where
  kernel := (F.pointedAt i).kernelClass
  representsBasepoint := Pointed.KernelClass.representsBasepoint_iff.mpr (F.mark_rep _)
  representable _ := ⟨_, Pointed.KernelClass.represents_iff.mpr ⟨_, F.mark_rep _⟩⟩

namespace Pointed.PointedFunctor

lemma ext {v w : PointedFunctor X Y} (h : v.kernel = w.kernel) : v = w := by
  cases v; cases w; cases h; rfl

def unit (X : PointedCategory) : PointedFunctor X X := X.A.identity.pointed X.basepoint

def compose (v : PointedFunctor X Y) (w : PointedFunctor Y Z) : PointedFunctor X Z where
  kernel := v.kernel ≫ᶜ w.kernel
  representsBasepoint := v.representsBasepoint.compose w.representsBasepoint
  representable x := by
    obtain ⟨y, p⟩ := v.representable x
    obtain ⟨z, q⟩ := w.representable y
    exact ⟨_, p.compose q⟩

end Pointed.PointedFunctor

scoped infixr:80 " ≫ᵥ " => Pointed.PointedFunctor.compose

namespace Pointed.PointedFunctor

lemma kernel_unit (X : PointedCategory) : (unit X).kernel = KernelClass.unit X := rfl

lemma kernel_compose (v : PointedFunctor X Y) (w : PointedFunctor Y Z) :
    (v ≫ᵥ w).kernel = v.kernel ≫ᶜ w.kernel := rfl

lemma assoc (u : PointedFunctor W X) (v : PointedFunctor X Y) (w : PointedFunctor Y Z) :
    (u ≫ᵥ v) ≫ᵥ w = u ≫ᵥ v ≫ᵥ w :=
  ext (KernelClass.assoc _ _ _)

lemma unit_compose (v : PointedFunctor X Y) : unit X ≫ᵥ v = v := ext (KernelClass.unit_compose _)

lemma compose_unit (v : PointedFunctor X Y) : v ≫ᵥ unit Y = v := ext (KernelClass.compose_unit _)

abbrev Represents (v : PointedFunctor X Y) := v.kernel.Represents

lemma represents_basepoint (v : PointedFunctor X Y) : v.Represents X.basepoint Y.basepoint :=
  ⟨_, v.representsBasepoint⟩

lemma represents_pointedFunctor (F : QuasiFunctor A B f) (i x : I) :
    (F.pointed i).Represents x (f x) := KernelClass.represents_iff.mpr ⟨_, F.mark_rep _⟩

lemma represents_unit (X : PointedCategory) (x : X) : (unit X).Represents x x :=
  represents_pointedFunctor ..

lemma represents_compose {v : PointedFunctor X Y} {w : PointedFunctor Y Z} {x : X} {y : Y} {z : Z}
    (r : v.Represents x y) (s : w.Represents y z) : (v ≫ᵥ w).Represents x z := r.compose s

lemma kernel_pointedFunctor (F : QuasiFunctor A B f) (i : I) :
    (F.pointed i).kernel = (F.pointedAt i).kernelClass := rfl

lemma then_pointedFunctor {g : J → K} (F : QuasiFunctor A B f) (G : QuasiFunctor B C g) (i) :
    (F.compose G).pointed i = F.pointed i ≫ᵥ G.pointed (f i) := rfl

lemma pointedFunctor_eq {F G : QuasiFunctor A B f} (p : F.MarkedIso G) (i) :
    F.pointed i = G.pointed i :=
  ext (KernelClass.eq_of (p.pointedBimodule i))

def of (X Y : PointedCategory) {f : X → Y} (F : QuasiFunctor X.A Y.A f)
    (h : f X.basepoint = Y.basepoint) :
    PointedFunctor X Y := by
  have v : PointedFunctor X (atObject Y.A (f X.basepoint)) := F.pointed X.basepoint
  rw [h] at v
  exact v

variable {a : X → Y} {b : Y → Z}

lemma represents_of (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint) (x : X) :
    (of X Y F h).Represents x (a x) := by
  induction h using inductionOnBasepoint
  exact represents_pointedFunctor ..

lemma present_pointedFunctor (i : I) (v : PointedFunctor (atObject A i) (atObject B (f i)))
    (p : ∀ x, v.Represents x (f x)) :
    ∃ F : QuasiFunctor A B f, F.pointed i = v := by
  classical
  let P := v.kernel.rep
  have q (x : I) : ∃ t : P.bimodule.cohomology x (f x), Bimodule.RepresentsRow t ∧
      (∀ e : x = i, t = (e.symm ▸ P.point)) := by
    by_cases e : x = i
    · subst x
      exact ⟨P.point, v.representsBasepoint, fun _ => rfl⟩
    · obtain ⟨t, r⟩ := p x
      exact ⟨t, r, fun g => (e g).elim⟩
  choose t r g using q
  refine ⟨⟨P.bimodule, t, fun x => (r x).gr, fun x => (r x).bij⟩, ext ?_⟩
  refine Eq.trans (KernelClass.eq_of ?_) v.kernel.rep_eq
  exact ⟨.refl P.bimodule, (Zigzag.refl_cohomMap _).trans (g i rfl)⟩

lemma present (v : PointedFunctor X Y) (a : X → Y) (h : a X.basepoint = Y.basepoint)
    (p : ∀ x, v.Represents x (a x)) :
    ∃ F : QuasiFunctor X.A Y.A a, of X Y F h = v := by
  induction h using inductionOnBasepoint
  exact present_pointedFunctor X.basepoint v p

lemma exists_present (v : PointedFunctor X Y) :
    ∃ (a : X → Y) (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint), of X Y F h =
      v := by
  classical
  let a (x : X) : Y := if x = X.basepoint then Y.basepoint else (v.representable x).choose
  have h : a X.basepoint = Y.basepoint := ite_eq_left rfl
  have p (x : X) : v.Represents x (a x) := by
    by_cases e : x = X.basepoint
    · rw [e, h]; exact v.represents_basepoint
    · rw [show a x = _ from ite_eq_right e]
      exact (v.representable x).choose_spec
  obtain ⟨F, e⟩ := v.present a h p
  exact ⟨a, F, h, e⟩

@[elab_as_elim] lemma ind
    {motive : (Y : PointedCategory) → PointedFunctor X Y → Prop}
    (ofPointedQuasiFunctor : ∀ (T : BundledCategory) (a : X → T) (F : QuasiFunctor X.A T.underlying a),
      motive _ (F.pointed X.basepoint))
    {Y} (v : PointedFunctor X Y) : motive Y v := by
  obtain ⟨a, F, h, rfl⟩ := v.exists_present
  induction h using inductionOnBasepoint
  exact ofPointedQuasiFunctor _ _ _

lemma of_eq {F G : QuasiFunctor X.A Y.A a} (p : F.MarkedIso G) (h : a X.basepoint = Y.basepoint) :
    of X Y F h = of X Y G h := by
  induction h using inductionOnBasepoint
  exact pointedFunctor_eq p _

lemma of_then (F : QuasiFunctor X.A Y.A a) (G : QuasiFunctor Y.A Z.A b)
    (h : a X.basepoint = Y.basepoint) (k : b Y.basepoint = Z.basepoint) :
    of X Z (F.compose G) ((congrArg b h).trans k) =
      of X Y F h ≫ᵥ of Y Z G k := by
  induction h using inductionOnBasepoint
  induction k using inductionOnBasepoint
  exact then_pointedFunctor ..

end Pointed.PointedFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita
