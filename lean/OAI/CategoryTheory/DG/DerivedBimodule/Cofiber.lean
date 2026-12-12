import OAI.CategoryTheory.BarDegree
import OAI.CategoryTheory.BigradedDG.ConeMap
import OAI.CategoryTheory.BigradedDG.Morita.Transposition

/-!
The cofiber of a module map is functorial in squares and commutes up to quasi-isomorphism with bar
composition on the left.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

section Angled
open BigradedDG.MappingCone
variable {A B C D : Cochain} {f : Hom A B} {g : Hom C D}
variable (u : Hom A C) (v : Hom B D)
variable (e : v.comp f = g.comp u)

def angledMap (e : v.comp f = g.comp u) :
    Hom (Cochain.twistedCone f) (Cochain.twistedCone g) where
  map := u.map.prodMap v.map
  preservesDegree := (coneMap f g u v e).preservesDegree
  comm x := by
    rcases x with ⟨x, y⟩
    refine Prod.ext (u.commute_d _) ?_
    change v (f (A.parity x) + B.cx.d y) = g (C.parity (u x)) + D.cx.d (v y)
    rw [← Cochain.hom_parity, v.map_add, v.commute_d]
    exact congrArg (· + _) (DFunLike.congr_fun e _)

lemma angledMap_quasi (hu : u.QuasiIso) (hv : v.QuasiIso) :
    (angledMap u v e).QuasiIso := by
  have k : angledMap u v e = (Cochain.coneIso g).inv.comp
      ((coneMap f g u v e).comp (Cochain.coneIso f).hom) := by
    refine CochainMap.eq_of_apply_eq ?_
    rintro ⟨x, y⟩
    refine Prod.ext ?_ rfl
    change u x = C.parity (u (A.parity x))
    rw [Cochain.hom_parity, Cochain.parity_twice]
  rw [k]
  exact CochainMap.quasiIso_comp _ _ (CochainMap.quasiIso_comp _ _ (Cochain.coneIso f).quasiIso
    (quasiIso_coneMap _ _ _ _ _ hu hv)) (Cochain.coneIso g).symm.quasiIso

end Angled

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

lemma scalar_rpair (X : Morita.LeftModule A) (i) (x : X.c i ()) (b : ℂ) :
    (X.pairRight i () ()).e x b = b • x := by
  have h : (X.pairRight i () ()).e x (Morita.scalarAlgebra.id ()) = x := X.unital.a _ _ _
  calc
    _ = (X.pairRight i () ()).e x (b • Morita.scalarAlgebra.id ()) :=
      congrArg _ (mul_one b).symm
    _ = _ := by rw [map_smul,h]

def leftHom {X Y : Morita.LeftModule A} (app : ∀ i, Hom (X.c i ()) (Y.c i ()))
    (left : ∀ i i' a x,
      app i' ((X.pairLeft i i' ()).e a x) = (Y.pairLeft i i' ()).e a (app i x)) : X ⟶ Y :=
  ⟨⟨fun _ => app,
    fun _ _ i x b => (congrArg (app i) (scalar_rpair ..)).trans
      (((app i).map_smul x (b : ℂ)).trans (scalar_rpair ..).symm),
    fun _ => left⟩⟩

abbrev leftNT {X Y : Morita.LeftModule A} (f : X ⟶ Y) :
    (X.underlying.left ()).Morphism (Y.underlying.left ()) :=
  f.underlying.asLeft ()

def cofiber {X Y : Morita.LeftModule A} (f : X ⟶ Y) : Morita.LeftModule A :=
  Morita.Bimodule.fromLeft (leftNT f).coneL ((leftNT f).cone_unital (X.unital.b ()) (Y.unital.b ()))

section Functoriality
variable {X Y X' Y' : Morita.LeftModule A} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X ⟶ X'} {v : Y ⟶ Y'}

def cofiberMap (h : f ≫ v = u ≫ g) : cofiber f ⟶ cofiber g :=
  leftHom (fun i => angledMap (u.app i ()) (v.app i ())
      (congrArg (fun k => k.app i ()) h))
    (fun i i' a x => Prod.ext (u.underlying.left_natural () i i' a (Prod.fst x))
      (v.underlying.left_natural () i i' a (Prod.snd x)))

lemma cofiberMap_weakEq (h : f ≫ v = u ≫ g) (hu : WeakEq u) (hv : WeakEq v) :
    WeakEq (cofiberMap h) :=
  fun i _ => angledMap_quasi _ _ (congrArg (fun k => k.app i ()) h) (hu i ()) (hv i ())

end Functoriality

namespace Cofiber

open BarDegree

section Parts
variable {D : Semicategory} {L K : BigradedDG.LeftModule D} (R : BigradedDG.RightModule D)
  (w : L.Morphism K)

def barCofiberIso :
    Iso (R.barData w.coneL).bar.cx (Cochain.twistedCone (w.barMap R).onBar).cx :=
  (barConeIso R w).trans (Cochain.coneIso _).symm

lemma barCofiberIso_eq (x) : (barCofiberIso R w).hom x = w.parts R x :=
  Cochain.coneSign_twice (w.barMap R).onBar (w.parts R x)

private def ofUnderlyingMap {S T : Cochain} (f : Hom S T) (g : S →ₗ[ℂ] T) (e : ∀ x, f x = g x) :
    Hom S T where
  map := g
  comm x := by rw [← e, ← e]; exact f.commute_d _
  preservesDegree _ _ h := by rw [← e]; exact f.preservesDegree h

def barCofiberMap : Hom (R.barData w.coneL).bar (Cochain.twistedCone (w.barMap R).onBar) :=
  ofUnderlyingMap (barCofiberIso R w).hom (w.parts R) (barCofiberIso_eq R w)

lemma barCofiberMap_quasi : (barCofiberMap R w).QuasiIso := by
  have : (barCofiberIso R w).hom = barCofiberMap R w :=
    CochainMap.eq_of_apply_eq (barCofiberIso_eq R w)
  rw [← this]
  exact (barCofiberIso R w).quasiIso

end Parts

variable {X Y : Morita.LeftModule A} (P : Morita.Bimodule B A)

lemma assign_left (t : LeftModule.UngradedMap (X.underlying.left ()) (Y.underlying.left ()))
    (j j' : J) (a : B.homComplex j j') (x : (P ⊚ X).c j ()) :
    t.total (P.underlying.right j') (((P ⊚ X).pairLeft j j' ()).e a x) =
      ((P ⊚ Y).pairLeft j j' ()).e a (t.total (P.underlying.right j) x) := by
  have h {j n i i'} (s : BarWord A.semicategory n i i') (x : P.c j i') (y : X.c i ()) :
      t.total (P.underlying.right j) (word s x y) =
        word (Q := Y) s x (t.f i y) := t.total_word (P.underlying.right j) s x y
  induction a using (B.homComplex j j').cx.toGrading.induction with
  | A => simp [*]
  | H d a ha =>
    induction x using words with
    | zero => simp
    | add => simp [*]
    | raw => rw [word_l _ _ _ ha,map_smul,h,h,word_l _ _ _ ha]

variable (f : X ⟶ Y)

def prepend : P ⊚ cofiber f ⟶ cofiber (Morita.Bimodule.barMap (𝟙 P) f) :=
  leftHom (fun j => barCofiberMap (P.underlying.right j) (leftNT f))
    (fun j j' a x => Prod.ext
      (assign_left (X := cofiber f) (Y := X) P (leftNT f).projectSource j j' a x)
      (assign_left (X := cofiber f) (Y := Y) P (leftNT f).projectTarget j j' a x))

lemma prepend_weakEq : WeakEq (prepend P f) :=
  fun j _ => barCofiberMap_quasi (P.underlying.right j) (leftNT f)

end Cofiber

end

end OAI.CategoryTheory.DG.DerivedBimodule
