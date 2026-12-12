import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization

/-!
The cross product identifies the cohomology of a tensor product over the complex numbers with the
tensor product of cohomologies.
-/

/-! ## Künneth and Koszul rules for cohomology -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Kunneth

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {X Y : Cochain}

def tensorComparison (X Y : Cochain) : Hom (tensor X.coh Y.coh) (tensor X Y).coh :=
  Tensor.lift (product X Y).H

lemma tensorComparison_prod (x : Cohomology X) (y : Cohomology Y) :
    tensorComparison X Y ((product X.coh Y.coh).e x y) = crossProduct x y := rfl

lemma tensorComparison_bijective : Bijective (tensorComparison X Y) := by
  have quiet : ∀ t, (tensor X.coh Y.coh).d t = 0 := by
    intro t
    induction t using Tensor.induction with
    | _zero => simp
    | _prod x y => rw [Pairing.deriv]; simp
    | _add => simp [*]
  let f := Tensor.map X.liftQ Y.liftQ
  have e : (mapH f).comp ((tensor X.coh Y.coh).toCohomology quiet) =
      tensorComparison X Y := by
    apply CochainMap.eq_of_apply_eq
    intro x
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y =>
      rw [CochainMap.comp_apply, Cochain.toCohomology_cl, mapH_cl, tensorComparison_prod]
      exact Eq.symm ((congrArg₂ (fun a b => (product X Y).H.e a b)
        (X.liftQ_cl x).symm (Y.liftQ_cl y).symm).trans
        ((tensor X Y).cl_congr (Tensor.map_prod ..).symm))
  rw [← e]
  exact (mapH_bijective f (Tensor.quasi _ _ X.liftQ_quasi Y.liftQ_quasi)).comp
    ((tensor X.coh Y.coh).toCohomology_bijective _)

@[elab_as_elim] lemma induction (p : Cohomology (tensor X Y) → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (outer : ∀ x y, p (crossProduct x y))
    (z) : p z := by
  obtain ⟨z, rfl⟩ := tensorComparison_bijective.surjective z
  induction z using Tensor.induction with
  | _zero => simpa
  | _add _ _ a b => rw [CochainMap.map_add]; exact add _ _ a b
  | _prod x y => exact outer x y

@[elab_as_elim] lemma homogeneous_induction (p : Cohomology (tensor X Y) → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (outer : ∀ d e x y, Homogeneous d x → Homogeneous e y → p (crossProduct x y))
    (z) : p z := by
  refine induction p zero add (fun x y => ?_) z
  induction x using X.coh.cx.toGrading.induction with
  | A _ _ a b => rw [map_add,LinearMap.add_apply]; exact add _ _ a b
  | H d x g =>
    induction y using Y.coh.cx.toGrading.induction with
    | A _ _ a b => rw [map_add]; exact add _ _ a b
    | H e y h => exact outer d e x y g h

lemma fixedDegree_induction (p : Cohomology (tensor X Y) → Prop) {g : Degree}
    (zero : p 0) (add : ∀ x y, Homogeneous g x → Homogeneous g y → p x → p y → p (x+y))
    (outer : ∀ d e x y, Homogeneous d x → Homogeneous e y → g = d+e → p (crossProduct x y))
    (z) (gz : Homogeneous g z) : p z := by
  let L := (tensor X Y).coh.cx.toGrading
  rw [←L.mem_component.mp gz]
  clear gz
  induction z using homogeneous_induction with
  | zero => rwa [map_zero]
  | add _ _ a b =>
    rw [map_add]
    exact add _ _ (L.mem_component.mpr (L.proj_idempotent ..)) (L.mem_component.mpr
        (L.proj_idempotent ..)) a b
  | outer d e x y gx gy =>
    by_cases h : g = d+e
    · subst g
      rw [L.mem_component.mp (gx.crossProduct gy)]
      exact outer _ _ _ _ gx gy rfl
    · rwa [L.proj_eq_zero_of_ne h (gx.crossProduct gy)]

variable {Z W X' Y' : Cochain}

lemma tensorComparison_map (f : Hom X X') (g : Hom Y Y') (x y) :
    CohomologyMap.ofMap (Tensor.map f g) (crossProduct x y) =
      crossProduct (CohomologyMap.ofMap f x) (CohomologyMap.ofMap g y) := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  rfl

lemma shuffle (p : Pairing X Z X') (q : Pairing Y W Y') (x) {y z d e}
    (gy : Homogeneous d y) (gz : Homogeneous e z) (w) :
    (Tensor.pair p q).H.e (crossProduct x y) (crossProduct z w) =
      koszulSign d e • crossProduct (p.H.e x z) (q.H.e y w) := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := W.surj w
  rw [←gy.representative.class_eq, ←gz.representative.class_eq]
  simp only [crossProduct, Pairing.H_cl, ←Cochain.cl_smul]
  exact Cochain.cl_congr _ (Tensor.pair_eq p q gy.representative.degree gz.representative.degree _
      _)

lemma shuffle_zero (p : Pairing X Z X') (q : Pairing Y W Y') (x y z w)
    (g : Homogeneous 0 y ∨ Homogeneous 0 z) :
    (Tensor.pair p q).H.e (crossProduct x y) (crossProduct z w) =
      crossProduct (p.H.e x z) (q.H.e y w) := by
  rcases g with g|g
  · induction z using Z.coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [shuffle p q x g h, zero_koszulSign, one_smul]
  · induction y using Y.coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [shuffle p q x h g, koszulSign_zero, one_smul]

section
variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
variable {i i' i'' : I} {j j' j'' : J}

lemma tensor_mul (x : A.cohomHom i' i'') {y : B.cohomHom j' j''} {z : A.cohomHom i i'} {d e}
    (gy : Homogeneous d y) (gz : Homogeneous e z) (w : B.cohomHom j j') :
    (A ⊠ B).mul (i := (i, j)) (j := (i', j')) (k := (i'', j''))
      (crossProduct x y) (crossProduct z w) =
      koszulSign d e • crossProduct (x ⋄ z) (y ⋄ w) :=
  shuffle (A.compPair ..) (B.compPair ..) x gy gz w

lemma crossProduct_h {f : I → K} {g : J → L} (F : QuasiFunctor A C f) (G : QuasiFunctor B D g)
    (x : A.cohomHom i i') (y : B.cohomHom j j') :
    (F.tensor G).mapCohomology (i := (i, j)) (i' := (i', j')) (crossProduct x y) =
      crossProduct (F.mapCohomology x) (G.mapCohomology y) := by
  apply ((F.tensor G).universal ..).injective
  dsimp only
  erw [QuasiFunctor.lift_mark]
  refine (shuffle_zero (F.bimodule.pairLeft ..) (G.bimodule.pairLeft ..) x y _ _
    (.inr (F.degree_mark i))).trans ?_
  exact (congrArg₂ (fun z w => crossProduct z w) (F.lift_mark x).symm
    (G.lift_mark y).symm).trans (shuffle_zero (F.bimodule.pairRight ..) (G.bimodule.pairRight ..)
      _ _ (F.mapCohomology x) (G.mapCohomology y) (.inl (G.degree_mark j'))).symm

end

variable {A B : Morita.DGAlgebra}

lemma tensorClass_mul (x : AlgebraCohomology A) {y : AlgebraCohomology B} {z : AlgebraCohomology A}
    {d e}
    (gy : Homogeneous d y.val) (gz : Homogeneous e z.val) (w : AlgebraCohomology B) :
    tensorClass x y * tensorClass z w = koszulSign d e • tensorClass (x*z) (y*w) :=
  tensor_mul x.val gy gz w.val

lemma tensorClass_eq (x : AlgebraCohomology A) (y : AlgebraCohomology B) :
    tensorClass x y = (includeLeft A B).ring x * (includeRight A B).ring y := by
  rw [includeLeft_apply, includeRight_apply, tensorClass_mul x (y := 1) (z := 1)
    (B.one_degree ()) (A.one_degree ()), zero_koszulSign, one_smul, mul_one, one_mul]

@[elab_as_elim] lemma tensorClass_induction (p : AlgebraCohomology (A ▪ B) → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (duo : ∀ d e x y, Homogeneous d x.val → Homogeneous e y.val → p (tensorClass x y))
    (z) : p z :=
  homogeneous_induction (X := A.homComplex () ()) (Y := B.homComplex () ()) p zero add duo z

end

end OAI.CategoryTheory.BigradedDG.Morita.Kunneth

/-! External tensor products of maps and zigzags. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

namespace Kunneth

variable {A B C D E F X Y Z U V W : Cochain}

lemma tensor_natural
    (a : Pairing A B C) (d : Pairing D E F) (x : Pairing X Y Z) (u : Pairing U V W)
    (p : Hom A X) (q : Hom B Y) (r : Hom C Z)
    (s : Hom D U) (t : Hom E V) (l : Hom F W)
    (h : ∀ i j, r (a.e i j) = x.e (p i) (q j))
    (k : ∀ i j, l (d.e i j) = u.e (s i) (t j))
    (i j) :
    Tensor.map r l ((Tensor.pair a d).e i j) =
      (Tensor.pair x u).e (Tensor.map p s i) (Tensor.map q t j) := by
  induction i using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod ai di =>
  induction j using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod bj ej =>
  induction di using D.cx.toGrading.induction with
  | A => simp [*]
  | H _ di gd =>
  induction bj using B.cx.toGrading.induction with
  | A => simp [*]
  | H _ bj gb =>
  have sm (c : ℂ) (v) : Tensor.map r l (c • v) = c • Tensor.map r l v :=
    map_smul (Tensor.map r l).map _ _
  rw [Tensor.map_prod, Tensor.map_prod, Tensor.pair_eq _ _ gd gb,
      sm, Tensor.map_prod, h, k]
  exact (Tensor.pair_eq x u (s.preservesDegree gd) (q.preservesDegree gb) _ _).symm

lemma map_ids (i : tensor X Y) :
    Tensor.map (CochainMap.id X.cx) (CochainMap.id Y.cx) i = i := by
  induction i using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod => rw [Tensor.map_prod]; rfl

end Kunneth

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {P R : Morita.Bimodule A C} {Q S : Morita.Bimodule B D}
  {i : I} {j : J} {k : K} {l : L}

namespace BimoduleMap

private def tensorMap (f : BimoduleMap P R) (g : BimoduleMap Q S) :
    BimoduleMap (P.tensor Q) (R.tensor S) :=
  ⟨{
    f k i := Tensor.map (f.app i.1 k.1) (g.app i.2 k.2)
    right_natural := by
      intro k k' i z t
      have h := Kunneth.tensor_natural
        (P.pairRight i.1 k'.1 k.1) (Q.pairRight i.2 k'.2 k.2)
        (R.pairRight i.1 k'.1 k.1) (S.pairRight i.2 k'.2 k.2)
        (f.app ..) (CochainMap.id _) (f.app ..)
        (g.app ..) (CochainMap.id _) (g.app ..)
        (fun _ _ => f.underlying.right_natural ..) (fun _ _ => g.underlying.right_natural ..)
        z t
      rw [Kunneth.map_ids] at h
      exact h
    left_natural := by
      intro k i i' z t
      have h := Kunneth.tensor_natural
        (P.pairLeft i.1 i'.1 k.1) (Q.pairLeft i.2 i'.2 k.2)
        (R.pairLeft i.1 i'.1 k.1) (S.pairLeft i.2 i'.2 k.2)
        (CochainMap.id _) (f.app ..) (f.app ..)
        (CochainMap.id _) (g.app ..) (g.app ..)
        (fun _ _ => f.underlying.left_natural ..) (fun _ _ => g.underlying.left_natural ..)
        z t
      rw [Kunneth.map_ids] at h
      exact h
  }⟩

private lemma tensorMap_h (f : BimoduleMap P R) (g : BimoduleMap Q S) (x : P.cohomology i k)
    (y : Q.cohomology j l) :
    (f.tensorMap g).mapCohomology (i := (i, j)) (j := (k, l)) (crossProduct x y) =
      crossProduct (f.mapCohomology x) (g.mapCohomology y) :=
  Kunneth.tensorComparison_map (f.app ..) (g.app ..) x y

private lemma QuasiIso.tensorMap {f : BimoduleMap P R} {g : BimoduleMap Q S} (hf : f.QuasiIso)
    (hg : g.QuasiIso) :
    (f.tensorMap g).QuasiIso :=
  fun _ _ => Tensor.quasi (f.app ..) (g.app ..) (hf _ _) (hg _ _)

end BimoduleMap

namespace Zigzag
variable {e : Bool}

def tensorLeft (P : Morita.Bimodule A C) {Q S : Morita.Bimodule B D} :
    Zigzag e Q S → Zigzag e (P.tensor Q) (P.tensor S)
  | .forward g h => .forward ((BimoduleMap.id P).tensorMap g) (fun p => .tensorMap (BimoduleMap.quasiIso_id _) (h p))
  | .backward g h => .backward ((BimoduleMap.id P).tensorMap g) (.tensorMap (BimoduleMap.quasiIso_id _) h)
  | .trans z w => (z.tensorLeft P).trans (w.tensorLeft P)

lemma tensorLeft_cohomMap (x : P.cohomology i k) (z : Zigzag e Q S) (y : Q.cohomology j l) :
    (z.tensorLeft P).cohomMap (i := (i, j)) (j := (k, l)) (crossProduct x y) =
      crossProduct x (z.cohomMap y) := by
  induction z with
  | forward => rw [tensorLeft, forward_cohomMap, forward_cohomMap, BimoduleMap.tensorMap_h, BimoduleMap.id_h]
  | backward g h =>
    rw [tensorLeft, backward_cohomMap, backward_cohomMap]
    apply (((BimoduleMap.id P).tensorMap g).bij (.tensorMap (BimoduleMap.quasiIso_id _) h) _
        _).injective
    rw [CohomologyMap.apply_inv, BimoduleMap.tensorMap_h, BimoduleMap.id_h, CohomologyMap.apply_inv]
  | trans _ _ iz iw => rw [tensorLeft,trans_cohomMap,trans_cohomMap,iz,iw]

def tensorRight (Q : Morita.Bimodule B D) {P R : Morita.Bimodule A C} :
    Zigzag e P R → Zigzag e (P.tensor Q) (R.tensor Q)
  | .forward f h => .forward (f.tensorMap (BimoduleMap.id Q)) (fun p => .tensorMap (h p) (BimoduleMap.quasiIso_id _))
  | .backward f h => .backward (f.tensorMap (BimoduleMap.id Q)) (.tensorMap h (BimoduleMap.quasiIso_id _))
  | .trans z w => (z.tensorRight Q).trans (w.tensorRight Q)

lemma tensorRight_cohomMap (z : Zigzag e P R) (x : P.cohomology i k) (y : Q.cohomology j l) :
    (z.tensorRight Q).cohomMap (i := (i, j)) (j := (k, l)) (crossProduct x y) =
      crossProduct (z.cohomMap x) y := by
  induction z with
  | forward => rw [tensorRight, forward_cohomMap, forward_cohomMap, BimoduleMap.tensorMap_h, BimoduleMap.id_h]
  | backward f h =>
    rw [tensorRight, backward_cohomMap, backward_cohomMap]
    apply ((f.tensorMap (BimoduleMap.id Q)).bij (.tensorMap h (BimoduleMap.quasiIso_id _)) _
        _).injective
    rw [CohomologyMap.apply_inv, BimoduleMap.tensorMap_h, BimoduleMap.id_h, CohomologyMap.apply_inv]
  | trans _ _ iz iw => rw [tensorRight,trans_cohomMap,trans_cohomMap,iz,iw]

def tensor (z : Zigzag e P R) (w : Zigzag e Q S) : Zigzag e (P.tensor Q) (R.tensor S) :=
  (z.tensorRight Q).trans (w.tensorLeft R)

lemma tensor_cohomMap (z : Zigzag e P R) (w : Zigzag e Q S) (x : P.cohomology i k)
    (y : Q.cohomology j l) :
    (z.tensor w).cohomMap (i := (i, j)) (j := (k, l)) (crossProduct x y) =
      crossProduct (z.cohomMap x) (w.cohomMap y) := by rw [Zigzag.tensor,trans_cohomMap,tensorRight_cohomMap,tensorLeft_cohomMap]

end Zigzag

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {A B : Morita.DGAlgebra} {I : Type}

namespace CentralFractions

section
variable {R : Type*} [Ring R] [_root_.Algebra ℂ R]
variable (x : I → R) (h : ∀ i j, Commute (x i) (x j))

open scoped IsMulCommutative in
include h in
lemma eval_exists : ∃ f : PolynomialRing I →ₐ[ℂ] R, ∀ i, f (MvPolynomial.X i) = x i := by
  let U := Algebra.adjoin ℂ (Set.range x)
  have : IsMulCommutative U := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  let y (i) : U := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨U.val.comp (MvPolynomial.aeval y), fun i => ?_⟩
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl

def eval := Classical.choose (eval_exists x h)

lemma eval_X (i) : eval x h (MvPolynomial.X i) = x i :=
  Classical.choose_spec (eval_exists x h) i

end

lemma polynomial_degree {J : Type} {C : IndexedCategory J} {j : J}
    (f : PolynomialRing I →ₐ[ℂ] CohomologyEnd C j)
    (h : ∀ i, Homogeneous 0 (f (MvPolynomial.X i)).val) (p : PolynomialRing I) :
    Homogeneous 0 (f p).val := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.C (σ := I) c = algebraMap _ _ c from rfl,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (C.one_degree j).smul c
  | add _ _ a b => rw [map_add]; exact a.add b
  | mul_X _ i a => rw [map_mul]; exact zero_add (0 : Degree) ▸ a.mul (h i)

def antidiagonal (n : ℤ) : Degree := (-2*n, 2*n)

lemma antidiagonal_add (n m) : antidiagonal (n+m) = antidiagonal n + antidiagonal m := by
  simp [antidiagonal, mul_add]

lemma antidiagonal_sub (n m) : antidiagonal (n-m) = antidiagonal n - antidiagonal m := by
  simp [antidiagonal, mul_sub]

lemma antidiagonal_rev (n) : (2*n, -(2*n)) = antidiagonal (-n) := by simp [antidiagonal]

lemma antidiagonal_cross (n) (d : Degree) : koszulSign (antidiagonal n) d = 1 := by
  have e : antidiagonal n = (-n, n)+(-n, n) := by
    ext <;> simp [antidiagonal] <;> ring
  rw [e, koszulSign_comm, koszulSign_add, koszulSign_sq]

structure CentralAntidiagonal (x : AlgebraCohomology A) : Prop where
  degree : ∃ n, Homogeneous (antidiagonal n) x.val
  comm (y) : Commute x y

lemma centralAntidiagonal_one : CentralAntidiagonal (1 : AlgebraCohomology A) :=
  ⟨⟨0, A.one_degree ()⟩, Commute.one_left⟩

lemma CentralAntidiagonal.mul {x y : AlgebraCohomology A} (a : CentralAntidiagonal x)
    (b : CentralAntidiagonal y) :
    CentralAntidiagonal (x*y) := by
  obtain ⟨n, gn⟩ := a.degree
  obtain ⟨m, gm⟩ := b.degree
  exact ⟨⟨n+m, (antidiagonal_add n m).symm ▸ gn.mul gm⟩,
    fun z => (a.comm z).mul_left (b.comm z)⟩

lemma centralAntidiagonal_ore {S : Set (AlgebraCohomology A)} (h : ∀ x ∈ S, CentralAntidiagonal x) :
    OreSystem (generatedFamilies S) := by
  have p (x) (hx : x ∈ Submonoid.closure S) : CentralAntidiagonal x :=
    Submonoid.closure_induction h centralAntidiagonal_one (fun _ _ _ _ a b => a.mul b) hx
  refine ⟨Submonoid.one_mem _, fun {_ _} => Submonoid.mul_mem _,
    fun hs _ => funext fun _ => (p _ hs).comm _, ?_, ?_⟩
  · intro s hs
    obtain ⟨n, g⟩ := (p _ hs).degree
    exact ⟨-n, fun _ => by rw [antidiagonal_rev, neg_neg]; exact g⟩
  · intro s hs i j x
    exact ⟨1, sub_eq_zero.mpr ((p _ hs).comm (toEnd x))⟩

variable {S : Set (EndFamily A)} {F : AlgebraMorphism A B}

lemma fraction (l : IsLocalization S F) (y : AlgebraCohomology B) :
    ∃ s ∈ S, ∃ x, F.ring (s ()) * y = F.ring x :=
  (l.post () ()).clearsDenominators y

lemma unit (l : IsLocalization S F) (s) (hs : s ∈ S) :
    IsUnit (F.ring (s ())) := l.inverts s hs ()

lemma central_of_commutes_range (l : IsLocalization S F) {y} (h : ∀ x, Commute y (F.ring x))
    (z) : Commute y z := by
  obtain ⟨s, hs, x, e⟩ := fraction l z
  unfold Commute SemiconjBy
  apply (unit l s hs).mul_left_cancel
  rw [←mul_assoc, ←(h _).eq, mul_assoc, ←mul_assoc _ z y, e]
  exact h _

lemma central (l : IsLocalization S F) {x} (h : ∀ z, Commute x z)
    (z) : Commute (F.ring x) z :=
  central_of_commutes_range l (fun t => (h t).map F.ring) z

lemma CentralAntidiagonal.localize (l : IsLocalization S F) {x} (a : CentralAntidiagonal x) :
    CentralAntidiagonal (F.ring x) := by
  obtain ⟨n, g⟩ := a.degree
  exact ⟨⟨n, F.mapCohomology.map_degree g⟩, central l a.comm⟩

lemma numerator {X Y : Cochain} (f : CohomologyMap X Y) {d x} (g : Homogeneous d (f x)) :
    ∃ a, Homogeneous d a ∧ f a = f x :=
  ⟨_, X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent d x),
    (X.coh.cx.map_proj Y.coh.cx.toGrading f.toLinearMap
      (fun _ _ => f.map_degree) d x).trans (Y.coh.cx.mem_component.mp g)⟩

lemma fraction_degree (l : IsLocalization S F) {y : AlgebraCohomology B} {d}
    (gy : Homogeneous d y.val) :
    ∃ s ∈ S, ∃ n, Homogeneous (antidiagonal n) (s ()).val ∧
    ∃ x : AlgebraCohomology A, Homogeneous (antidiagonal n + d) x.val ∧
      F.ring (s ()) * y = F.ring x := by
  obtain ⟨s, hs, x, e⟩ := fraction l y
  obtain ⟨n, gn⟩ := l.ore.degree hs
  rw [antidiagonal_rev] at gn
  have g : Homogeneous (antidiagonal (-n) + d) (F.ring x).val :=
    e ▸ (F.mapCohomology.map_degree (gn ())).mul gy
  obtain ⟨x', gx, c⟩ := numerator F.mapCohomology (x := x.val) g
  exact ⟨s, hs, -n, gn (), x', gx, e.trans c.symm⟩

lemma ground_scalar (x : AlgebraCohomology scalarAlgebra) :
    ∃ c : ℂ, x = algebraMap _ _ c := by
  change ∃ c : ℂ, x.val = (algebraMap _ _ c : AlgebraCohomology scalarAlgebra).val
  obtain ⟨z, g, e⟩ := (scalarAlgebra.homComplex () ()).surj x.val
  let c : ℂ := z
  refine ⟨c, ?_⟩
  rw [←e, Algebra.algebraMap_eq_smul_one]
  change _ = c • scalarAlgebra.one ()
  rw [IndexedCategory.one, ←Cochain.cl_smul]
  exact Cochain.cl_congr _ (mul_one c).symm

end CentralFractions

open CentralFractions

lemma CommutativeAntidiagonal.centralAntidiagonal (a : CommutativeAntidiagonal A)
    {x : AlgebraCohomology A} {d} (g : Homogeneous d x.val) :
    CentralAntidiagonal x := by
  refine ⟨?_, a.comm x⟩
  by_cases z : x.val = 0
  · exact ⟨0, z.symm ▸ Homogeneous.zero⟩
  obtain ⟨n, rfl⟩ := a.supported g z
  exact ⟨n, g⟩

lemma CommutativeAntidiagonal.localize (a : CommutativeAntidiagonal A) {S : Set (EndFamily A)}
    {F : AlgebraMorphism A B}
    (l : IsLocalization S F) : CommutativeAntidiagonal B where
  comm x := central_of_commutes_range l fun y => (central l (a.comm y) x).symm
  supported := by
    intro d y g nz
    obtain ⟨s, hs, n, _, x, gx, e⟩ := fraction_degree (y := toEnd y) l g
    have nx : x ≠ 0 := by
      intro z
      change toEnd y ≠ 0 at nz
      apply nz
      exact (unit l s hs).mul_left_cancel (by rw [e, z, mul_zero, map_zero])
    obtain ⟨m, r⟩ := a.supported gx nx
    change antidiagonal n + d = antidiagonal m at r
    exact ⟨m-n, by change d = antidiagonal _; rw [antidiagonal_sub, ←r, add_sub_cancel_left]⟩

lemma commutativeAntidiagonal_scalar : CommutativeAntidiagonal scalarAlgebra where
  comm x y := by
    obtain ⟨c, rfl⟩ := ground_scalar x
    exact Algebra.commutes c y
  supported := by
    intro d x g nz
    refine ⟨0, ?_⟩
    change d = 0
    by_contra h
    obtain ⟨c, e⟩ := ground_scalar (toEnd x)
    rw [Algebra.algebraMap_eq_smul_one] at e
    change x = c • scalarAlgebra.one () at e
    let L := (scalarAlgebra.homComplex () ()).coh.cx.toGrading
    have g' : Homogeneous 0 x := e.symm ▸ (scalarAlgebra.one_degree ()).smul c
    exact nz ((L.mem_component.mp g).symm.trans (L.proj_eq_zero_of_ne h g'))

lemma CentralFractions.commutes_tensor (b : CommutativeAntidiagonal B) (x : AlgebraCohomology A)
    {y : AlgebraCohomology B} {z : AlgebraCohomology A} {d e}
    (gy : Homogeneous d y.val) (gz : Homogeneous e z.val) (w : AlgebraCohomology B) :
    tensorClass x y * tensorClass z w = tensorClass (x*z) (y*w) := by
  obtain ⟨n, g⟩ := (b.centralAntidiagonal gy).degree
  rw [Kunneth.tensorClass_mul _ g gz, antidiagonal_cross, one_smul]

lemma CommutativeAntidiagonal.tensor (a : CommutativeAntidiagonal A)
    (b : CommutativeAntidiagonal B) :
    CommutativeAntidiagonal (A ▪ B) where
  comm x y := by
    induction x using Kunneth.tensorClass_induction with
    | zero => simp
    | add => simp [mul_add,add_mul, *]
    | duo d e x y' gx gy =>
      induction y using Kunneth.tensorClass_induction with
      | zero => simp
      | add => simp [mul_add,add_mul, *]
      | duo _ _ z w gz gw =>
        rw [commutes_tensor b _ gy gz, commutes_tensor b _ gw gx, a.comm, b.comm]
  supported := by
    intro d t gt
    by_cases h : ∃ n, d = antidiagonal n
    · exact fun _ => h
    suffices t = 0 from fun n => (n this).elim
    refine Kunneth.fixedDegree_induction (X := A.homComplex () ()) (Y := B.homComplex () ())
      (· = 0) rfl (by rintro _ _ _ _ rfl rfl; exact add_zero _) ?_ t gt
    intro e f x y gx gy r
    by_cases nx : x = 0
    · simp [nx]
    by_cases ny : y = 0
    · simp [ny]
    obtain ⟨n, rfl⟩ := a.supported gx nx
    obtain ⟨m, rfl⟩ := b.supported gy ny
    exact (h ⟨_, r.trans (antidiagonal_add n m).symm⟩).elim

lemma commutativeAntidiagonal_tensor {g : I → Morita.DGAlgebra} [Fintype I]
    (h : ∀ i, CommutativeAntidiagonal (g i)) :
    CommutativeAntidiagonal (tensorFamily g) := by
  suffices ∀ l, CommutativeAntidiagonal (tensorList g l) from this _
  intro l
  induction l with
  | nil => exact commutativeAntidiagonal_scalar
  | cons i _ ih => exact (h i).tensor ih

lemma CommutativeAntidiagonal.tensorPower (a : CommutativeAntidiagonal A) (I : Type) [Fintype I] :
    CommutativeAntidiagonal (tensorPower A I) :=
  commutativeAntidiagonal_tensor fun _ => a

lemma JetEvaluation.constantTerm_degree (x : JetEvaluation A) : Homogeneous 0 x.constantTerm.val :=
  x.degree 0

end

end OAI.CategoryTheory.BigradedDG.Morita
