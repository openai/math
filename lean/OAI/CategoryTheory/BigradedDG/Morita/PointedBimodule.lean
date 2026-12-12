import OAI.CategoryTheory.BigradedDG.Morita.BimoduleComposition

/-!
A degree-zero class marks a bimodule. Pairing with this class gives a map whose cofiber measures a
relative degree bound.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

variable (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (R : Morita.Bimodule C D)
variable {i : I} {j : J} {k : K} {l : L}

def barAssociatorMap : BimoduleMap (P ⊚ Q ⊚ R) ((P ⊚ Q) ⊚ R) :=
  ⟨Bimodule.assoc R.underlying Q.underlying P.underlying⟩

def barAssociator : DerivedEquivalence (P ⊚ Q ⊚ R) ((P ⊚ Q) ⊚ R) :=
  (barAssociatorMap P Q R).toDerivedIso fun _ _ =>
    Bimodule.Map.assoc_quasi (P := R.underlying) (Q := Q.underlying) (R := P.underlying) _ _

private theorem insertPair_eq_emptyWord (x : P.c i j) (y : Q.c j k) :
    (P.insertPair Q i j k).e x y =
      Bimodule.word Q.underlying P.underlying k i (@BarWord.nil B.semicategory j) x y := rfl

private theorem barAssociator_app :
    (barAssociatorMap P Q R).app i l =
    (Bimodule.assoc R.underlying Q.underlying P.underlying).f l i := rfl

attribute [local irreducible] Bimodule.assoc Bimodule.word

lemma barAssociator_insert (x : P.c i j) (y : Q.c j k) (z : R.c k l) :
    (barAssociatorMap P Q R).app i l
        ((P.insertPair _ i j l).e x ((Q.insertPair R j k l).e y z)) =
      ((P ⊚ Q).insertPair R i k l).e ((P.insertPair Q i j k).e x y) z := by
  induction x using (P.c i j).cx.toGrading.induction with
  | A => simp [*]
  | H d x h =>
    have v : (@BarWord.nil B.semicategory j).Homogeneous 0 := by constructor
    have e := Bimodule.Map.assoc_app (P := R.underlying) (Q := Q.underlying) (R := P.underlying)
      (i := l) (d := i) v (@BarWord.nil C.semicategory k) h y z
    rewrite [Bimodule.Map.assocSign, DoubleBar.Double.twist, zero_mul, pow_zero, DoubleComplex.braid_zero, mul_one, one_smul] at e
    rewrite [insertPair_eq_emptyWord, insertPair_eq_emptyWord, insertPair_eq_emptyWord, insertPair_eq_emptyWord, barAssociator_app]
    exact e

variable {P Q R}

lemma barAssociator_pair (x : P.cohomology i j) (y : Q.cohomology j k) (z : R.cohomology k l) :
    (barAssociator P Q R).cohomMap (x ⋈ y ⋈ z) = (x ⋈ y) ⋈ z := by
  obtain ⟨a, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨b, _, rfl⟩ := (Q.c ..).surj y
  obtain ⟨c, _, rfl⟩ := (R.c ..).surj z
  refine (BimoduleMap.toDerivedIso_h (barAssociatorMap P Q R) _ _).trans ?_
  simp only [barPairing, Pairing.H_cl, BimoduleMap.cl]
  exact Cochain.cl_congr _ (barAssociator_insert P Q R a b c)

lemma barAssociator_symm_pair (x : P.cohomology i j) (y : Q.cohomology j k) (z : R.cohomology k l) :
    (barAssociator P Q R).symm.cohomMap ((x ⋈ y) ⋈ z) = x ⋈ y ⋈ z := by
  rw [← barAssociator_pair, Zigzag.symm_apply]

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

structure PointedBimodule (A : IndexedCategory I) (B : IndexedCategory J) (i : I) (j : J) where
  bimodule : Morita.Bimodule A B
  point : bimodule.cohomology i j
  point_degree : Homogeneous 0 point

abbrev PointedLeftModule (A : IndexedCategory I) (i) := PointedBimodule A scalarAlgebra i ()

abbrev PointedRightModule (A : IndexedCategory I) (i) := PointedBimodule scalarAlgebra A () i

variable {i : I} {j : J} {k : K} {l : L} {f : I → J}

abbrev QuasiFunctor.pointedAt (F : QuasiFunctor A B f) (i) : PointedBimodule A B i (f i) :=
  ⟨F.bimodule, F.mark i, F.degree_mark i⟩

abbrev PointedBimodule.comp (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k) :
    PointedBimodule A C i k :=
  ⟨P.bimodule ⊚ Q.bimodule, P.point ⋈ Q.point, P.point_degree.barPairing_zero Q.point_degree⟩

structure PointedZigzag (e : Bool) (P Q : PointedBimodule A B i j) where
  map : Zigzag e P.bimodule Q.bimodule
  map_point : map.cohomMap P.point = Q.point

abbrev PointedMap := @PointedZigzag I J A B i j false

abbrev PointedEquivalence := @PointedZigzag I J A B i j true

namespace PointedZigzag

variable {e : Bool} {P P' P'' : PointedBimodule A B i j} {Q Q' : PointedBimodule B C j k}

def refl (P : PointedBimodule A B i j) : PointedZigzag e P P :=
  ⟨.refl _, by simp⟩

def trans (p : PointedZigzag e P P') (q : PointedZigzag e P' P'') : PointedZigzag e P P'' :=
  ⟨p.map.trans q.map, by rw [Zigzag.trans_cohomMap, p.map_point, q.map_point]⟩

def toPointedMap (p : PointedEquivalence P P') : PointedMap P P' :=
  ⟨p.map.toDerivedMap, by rw [Zigzag.toDerivedMap_cohomMap, p.map_point]⟩

def symm (p : PointedEquivalence P P') : PointedEquivalence P' P :=
  ⟨p.map.symm, by rw [← p.map_point, Zigzag.symm_apply]⟩

def append (p : PointedZigzag e P P') (Q : PointedBimodule B C j k) :
    PointedZigzag e (P.comp Q) (P'.comp Q) :=
  ⟨p.map.append _, by dsimp only [PointedBimodule.comp]; rw [Zigzag.append_barPairing, p.map_point]⟩

def prepend (q : PointedZigzag e Q Q') (P : PointedBimodule A B i j) :
    PointedZigzag e (P.comp Q) (P.comp Q') :=
  ⟨q.map.prepend _, by dsimp only [PointedBimodule.comp]; rw [Zigzag.prepend_barPairing, q.map_point]⟩

def associator (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k)
    (R : PointedBimodule C D k l) :
    PointedEquivalence (P.comp (Q.comp R)) ((P.comp Q).comp R) :=
  ⟨barAssociator P.bimodule Q.bimodule R.bimodule, barAssociator_pair P.point Q.point R.point⟩

end PointedZigzag

def QuasiFunctor.MarkedIso.pointedBimodule {F G : QuasiFunctor A B f} (p : F.MarkedIso G) (i) :
    PointedEquivalence (F.pointedAt i) (G.pointedAt i) := ⟨p.eqv, p.mark i⟩

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Function

def VanishesBelow (X : Cochain) (n : ℤ) :=
  ∀ ⦃g⦄, totalDegree g < n → ∀ ⦃x : Cohomology X⦄, Homogeneous g x → x = 0

structure ConeBound {X Y} (n : ℤ) (f : CohomologyMap X Y) : Prop where
  inj : ∀ ⦃g⦄, totalDegree g ≤ n → ∀ ⦃x⦄, Homogeneous g x → f x = 0 → x = 0
  surj : ∀ ⦃g⦄, totalDegree g < n → ∀ ⦃y⦄, Homogeneous g y → ∃ x, Homogeneous g x ∧ f x = y

variable {m n s : ℤ} {X Y Z : Cochain} {f : CohomologyMap X Y} {g : CohomologyMap Y Z}

lemma ConeBound.comp (hf : ConeBound n f) (hg : ConeBound n g) : ConeBound n (g.comp f) where
  inj _ l _ hx e := hf.inj l hx (hg.inj l (f.map_degree hx) e)
  surj := by
    intro _ l z hz
    obtain ⟨y, hy, rfl⟩ := hg.surj l hz
    obtain ⟨x, hx, rfl⟩ := hf.surj l hy
    exact ⟨x, hx, rfl⟩

lemma ConeBound.mono (h : ConeBound n f) (l : m ≤ n) : ConeBound m f where
  inj _ i := h.inj (i.trans l)
  surj _ i := h.surj (i.trans_le l)

lemma ConeBound.of_bij (hf : Bijective f) : ConeBound n f where
  inj _ _ _ _ e := hf.injective (e.trans (map_zero f).symm)
  surj _ _ _ h := ⟨_, (f.inv hf).map_degree h, f.apply_inv ..⟩

lemma ConeBound.post {p : CohomologyMap X Z} (hf : ConeBound n f) (hg : ConeBound n g)
    (e : ∀ x, g (f x) = p x) : ConeBound n p := by
  rw [← show g.comp f = p from DFunLike.ext _ _ e]
  exact hf.comp hg

lemma ConeBound.vanishesBelow (hf : ConeBound n f) (hx : VanishesBelow X n) :
    VanishesBelow Y n := by
  intro _ l y hy
  obtain ⟨x, h, rfl⟩ := hf.surj l hy
  rw [hx l h, map_zero]

lemma VanishesBelow.of_inj {f : CohomologyMap X Y} (hy : VanishesBelow Y n) (hf : Injective f) :
    VanishesBelow X n := by
  intro _ l x hx
  exact hf ((hy l (f.map_degree hx)).trans (map_zero f).symm)

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

def Bimodule.VanishesBelow (P : Morita.Bimodule A B) (s : ℤ) :=
  ∀ i j, Morita.VanishesBelow (P.c i j) s

def Bimodule.ShiftsBound (P : Morita.Bimodule A B) (n : ℤ) :=
  ∀ ⦃M : Morita.RightModule A⦄ ⦃s⦄, M.VanishesBelow s → (M ⊚ P).VanishesBelow (s+n)

variable {i : I} {j : J} {k : K} {P P' : PointedBimodule A B i j} {Q : PointedBimodule B C j k}

namespace PointedBimodule

def pairRight (P : PointedBimodule A B i j) (M : Morita.RightModule A) :
    CohomologyMap (M.c () i) ((M ⊚ P.bimodule).c () j) :=
  .atRight (M.insertPair P.bimodule () i j) P.point_degree

lemma pairRight_eq (P : PointedBimodule A B i j) (M : Morita.RightModule A) (x) :
    P.pairRight M x = x ⋈ P.point := rfl

def CofiberBound (P : PointedBimodule A B i j) (n : ℤ) :=
  ∀ ⦃M : Morita.RightModule A⦄ ⦃s⦄, M.VanishesBelow s → ConeBound (s+n) (P.pairRight M)

lemma CofiberBound.mono (h : P.CofiberBound n) (l : m ≤ n) : P.CofiberBound m :=
  fun _ _ ht => (h ht).mono (by omega)

lemma CofiberBound.zero {M : Morita.RightModule A} (h : P.CofiberBound 0) (ht : M.VanishesBelow s) :
    ConeBound s (P.pairRight M) := by simpa only [add_zero] using h ht

lemma CofiberBound.relativeBound [Subsingleton J] (h : P.CofiberBound 0) :
    P.bimodule.ShiftsBound 0 := by
  intro M s ht _ j'
  rw [Subsingleton.elim j' j, add_zero]
  exact (h.zero ht).vanishesBelow (ht ..)

lemma CofiberBound.comp_of_relativeBound (hp : P.CofiberBound n) (r : P.bimodule.ShiftsBound 0)
    (hq : Q.CofiberBound n) : (P.comp Q).CofiberBound n := by
  intro M s ht
  let a := barAssociator M P.bimodule Q.bimodule
  have ht' := r ht
  rw [add_zero] at ht'
  apply ((hp ht).comp (hq ht')).post (ConeBound.of_bij (a.symm.bijective () k))
  exact fun x => barAssociator_symm_pair x P.point Q.point

lemma CofiberBound.comp [Subsingleton J] (hp : P.CofiberBound n) (hq : Q.CofiberBound n)
    (l : 0 ≤ n := by decide) : (P.comp Q).CofiberBound n :=
  hp.comp_of_relativeBound (hp.mono l).relativeBound hq

lemma pairRight_natural {b} (e : PointedZigzag b P P') (M : Morita.RightModule A) (x) :
    (e.map.prepend M).cohomMap (P.pairRight M x) = P'.pairRight M x := by
  rw [pairRight_eq, Zigzag.prepend_barPairing, e.map_point, pairRight_eq]

lemma CofiberBound.equiv (hp : P.CofiberBound n) (e : PointedEquivalence P P') :
    P'.CofiberBound n :=
  fun M _ ht => (hp ht).post (ConeBound.of_bij ((e.map.prepend M).bijective () j))
    (pairRight_natural e M)

lemma CofiberBound.of_map (hp : P'.CofiberBound 0) (e : PointedMap P P')
    (hr : P.bimodule.ShiftsBound 0) :
    P.CofiberBound 0 := by
  intro M s ht
  refine ⟨?_, ?_⟩
  · intro g l x hx z
    apply (hp ht).inj l hx
    rw [← pairRight_natural e, z, map_zero]
  · intro g l y hy
    rw [hr ht () j l hy]
    exact ⟨0, Homogeneous.zero, map_zero _⟩

end PointedBimodule

def LeftStrict {A B : DGAlgebra} (F : AlgebraMorphism A B) := (F.pointedAt ()).CofiberBound 1

namespace LeftStrict
variable {U V W : DGAlgebra} {F F' : AlgebraMorphism U V} {G : AlgebraMorphism V W}

lemma relativeBound (h : LeftStrict F) : F.bimodule.ShiftsBound 0 :=
  ((show PointedBimodule.CofiberBound _ 1 from h).mono (by decide)).relativeBound

lemma of_factorization (h : LeftStrict F) {Q : PointedBimodule V W () ()} (hq : Q.CofiberBound 0) :
    ((F.pointedAt ()).comp Q).CofiberBound 0 :=
  ((show PointedBimodule.CofiberBound _ 1 from h).mono (by decide)).comp hq

lemma comp (h : LeftStrict F) (k : LeftStrict G) : LeftStrict (F.compose G) :=
  (show (F.pointedAt ()).CofiberBound 1 from h).comp (Q := G.pointedAt ()) k

lemma path (h : LeftStrict F) (p : F.MarkedIso F') : LeftStrict F' :=
  (show PointedBimodule.CofiberBound _ 1 from h).equiv (p.pointedBimodule ())

end LeftStrict

namespace Bimodule
variable {P P' : Morita.Bimodule A B} {Q : Morita.Bimodule B C}

lemma VanishesBelow.equiv (h : P.VanishesBelow n) (e : DerivedEquivalence P P') :
    P'.VanishesBelow n :=
  fun i j => (ConeBound.of_bij (e.bijective i j)).vanishesBelow (h i j)

lemma ShiftsBound.equiv (h : P.ShiftsBound n) (e : DerivedEquivalence P P') : P'.ShiftsBound n :=
  fun M _ ht => (h ht).equiv (e.prepend M)

lemma ShiftsBound.comp (hp : P.ShiftsBound n) (hq : Q.ShiftsBound m) :
    (P ⊚ Q).ShiftsBound (n+m) := by
  intro M s ht
  rw [← add_assoc]
  exact (hq (hp ht)).equiv (barAssociator M P Q).symm

lemma ShiftsBound.apply_zero {M : Morita.RightModule A} (h : P.ShiftsBound 0)
    (ht : M.VanishesBelow n) :
    (M ⊚ P).VanishesBelow n := by simpa only [add_zero] using h ht

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Function

structure ModuleCounit {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {f} (F : QuasiFunctor A B f) (M : Morita.RightModule B) where
  restriction : Morita.RightModule A
  extension : Morita.RightModule B
  comparison : DerivedEquivalence (restriction ⊚ F.bimodule) extension
  counit : BimoduleMap extension M
  adjunct_bijective : ∀ i, Bijective
    (fun x : restriction.cohomology () i => counit.mapCohomology (comparison.cohomMap (x ⋈ F.mark i)))

def HasModuleCounits := ∀ {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {f} (F : QuasiFunctor A B f) (M : Morita.RightModule B), Nonempty (ModuleCounit F M)

namespace ModuleCounit

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {f} {F : QuasiFunctor A B f} {M : Morita.RightModule B} (d : ModuleCounit F M)

def extend (i) : CohomologyMap (d.restriction.c () i) (d.extension.c () (f i)) :=
  d.comparison.cohomMap.comp ((F.pointedAt i).pairRight d.restriction)

def adjunct (i) := d.counit.mapCohomology.comp (d.extend i)

lemma adjunct_bij (i) : Bijective (d.adjunct i) := d.adjunct_bijective i

lemma restriction_lower {s} (hm : M.VanishesBelow s) : d.restriction.VanishesBelow s :=
  fun _ i => (hm () (f i)).of_inj (d.adjunct_bij i).injective

end ModuleCounit

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Function

variable {X Y : Cochain} {n : ℤ}

lemma vanishesBelow_iff_lower : VanishesBelow X n ↔ X.cx.VanishesBelow n := by
  rw [X.cx.vanishesBelow_iff]
  constructor
  · intro h g l
    exact ⟨fun x y => by
      rw [← X.extract_includeDegree g x, ← X.extract_includeDegree g y,
        h l (X.includeDegree_mem g x), h l (X.includeDegree_mem g y)]⟩
  · intro h g l x hx
    rw [← X.includeDegree_extract hx, (h g l).elim (X.extract g x) 0, map_zero]

namespace Cone
variable (f : Hom X Y)

abbrev chain := Cochain.bundle f.cone

def inc : CohomologyMap Y (chain f) := .ofMap f.coneInclusion

lemma bound_iff : ConeBound n (CohomologyMap.ofMap f) ↔ VanishesBelow (chain f) n := by
  rw [vanishesBelow_iff_lower]
  constructor
  · intro h g l
    refine (f.cone_exact_iff _).mpr ⟨?_, ?_⟩
    · intro y
      obtain ⟨a, ha, e⟩ := h.surj l (Y.includeDegree_mem g y)
      change mapH f a = _ at e
      exact ⟨_, by rw [← mapH_extract f ha, e, Y.extract_includeDegree]⟩
    · intro x y e
      apply sub_eq_zero.mp
      rw [← X.extract_includeDegree _ (x-y),
        h.inj (by rw [totalDegree_add, totalDegree_step]; omega) (X.includeDegree_mem (g+step) (x-y))
          (show mapH f _ = 0 by rw [mapH_degree, map_sub, e, sub_self, map_zero]),
        map_zero]
  · intro h
    constructor
    · intro g l x hx e
      have inj := ((f.cone_exact_iff (g-step)).mp
        (h (by have := totalDegree_add (g-step) step
               rw [sub_add_cancel, totalDegree_step] at this; omega))).2
      rw [sub_add_cancel] at inj
      change mapH f x = 0 at e
      rw [← X.includeDegree_extract hx,
        show X.extract g x = 0 from inj (by rw [← mapH_extract f hx, e, map_zero, map_zero]),
        map_zero]
    · intro g l y hy
      obtain ⟨x, hx⟩ := ((f.cone_exact_iff g).mp (h l)).1 (Y.extract g y)
      exact ⟨_, X.includeDegree_mem g x, (mapH_degree f g x).trans
          (by rw [hx, Y.includeDegree_extract hy])⟩

lemma inc_map (x) : inc f (mapH f x) = 0 := by
  obtain ⟨x, hx, rfl⟩ := X.surj x
  apply ((chain f).cl_eq0 _).mpr
  exact ⟨(x, 0), Prod.ext (neg_eq_zero.mpr hx)
    ((congrArg (f x + ·) (map_zero Y.d)).trans (add_zero _))⟩

lemma inc_inj {g} {y} (d : VanishesBelow X n) (l : totalDegree g < n) (hy : Homogeneous g y)
    (e : inc f y = 0) :
    y = 0 := by
  have p := (mapH_extract (Y := chain f) f.coneInclusion hy).symm
  change _ = (chain f).extract g (inc f y) at p
  rw [e, map_zero] at p
  obtain ⟨x, hx⟩ := (f.coneInclusion_ker_eq_range _).mp p
  rw [← Y.includeDegree_extract hy, ← hx, ← mapH_degree, d l (X.includeDegree_mem g x),
      CochainMap.map_zero]

end Cone

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : DGAlgebra} {F G H : AlgebraMorphism A B}

def pathOfPointedEquiv (p : PointedEquivalence (F.pointedAt ()) (G.pointedAt ())) : F.MarkedIso G :=
  ⟨p.map, fun _ => p.map_point⟩

lemma comp_pointed (f : AlgebraMorphism A B) (g : AlgebraMorphism B C) :
    ((f.compose g).pointedAt () : PointedBimodule A C () ()) =
      (f.pointedAt ()).comp (g.pointedAt ()) := rfl

namespace QuasiFunctor.MarkedIso

def refl (F : AlgebraMorphism A B) : F.MarkedIso F :=
  pathOfPointedEquiv (.refl _)

def trans (p : F.MarkedIso G) (q : G.MarkedIso H) : F.MarkedIso H :=
  pathOfPointedEquiv ((p.pointedBimodule ()).trans (q.pointedBimodule ()))

def assoc (f : AlgebraMorphism A B) (g : AlgebraMorphism B C) (h : AlgebraMorphism C D) :
    (f.compose (g.compose h)).MarkedIso ((f.compose g).compose h) := by
  apply pathOfPointedEquiv
  simp only [comp_pointed]
  exact PointedZigzag.associator _ _ _

def append (p : F.MarkedIso G) (u : AlgebraMorphism B C) :
    (F.compose u).MarkedIso (G.compose u) :=
  pathOfPointedEquiv ((p.pointedBimodule ()).append (u.pointedAt ()))

def prepend (p : F.MarkedIso G) (u : AlgebraMorphism C A) :
    (u.compose F).MarkedIso (u.compose G) :=
  pathOfPointedEquiv ((p.pointedBimodule ()).prepend (u.pointedAt ()))

end QuasiFunctor.MarkedIso

end

end OAI.CategoryTheory.BigradedDG.Morita
