module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Eval

/-!
# Upgrade a set-valued representation to an AGp
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over Y)}


/-- Preliminary representation on schemes only. -/
structure Presents (X : SchFT k) (x : star k ⟶ X) (Y : SchFT k)
    (P : Lines X (over Y)) : Prop where
  mem : P ∈ picZero X x _
  lift {T : Over (Sp k)} (L : Lines X T) :
    L ∈ picZero X x T → ∃! f, specializeLine X f P = L

namespace Presents

variable (r : Presents X x Y P)

def equiv (r : Presents X x Y P) (T : Over (Sp k)) :
    (T ⟶ over Y) ≃ picZero X x T :=
  Equiv.ofBijective (fun f => specializeZero X x f ⟨P,r.mem⟩) (by
    constructor
    · intro f g h
      exact (r.lift _ (specializeZero X x f ⟨P,r.mem⟩).property).unique rfl
        (congrArg Subtype.val h.symm)
    · intro L
      obtain ⟨f,hf,_⟩ := r.lift L.val L.property
      exact ⟨f,Subtype.ext hf⟩)

lemma specialize_equiv (f : T ⟶ U) (g : U ⟶ over Y) :
    specializeZero X x f (r.equiv U g) = r.equiv T (f ≫ g) :=
  Subtype.ext (specializeLine_specializeLine f g P)

/-- AGp presentation as in the seed ModuliSpace.present, here directly
using neutral based lines (also works over nonclosed fields). -/
def presentation (r : Presents X x Y P) : Presentation Y where
  fiber s := picZero X x (Over.mk s.hom)
  coord s := (evalOverRaw (over Y) s).symm.trans (r.equiv _)
  act φ h := specializeZero X x (Over.homMk (Sp.map φ) (congrArg Scheme.pt.hom h))
  naturality φ h a := by
    rw [Equiv.trans_apply, Equiv.trans_apply, specialize_equiv]
    apply congrArg
    ext : 1
    rfl

/-- The representing group. -/
def agp (r : Presents X x Y P) : AGp (Sp k) := r.presentation.obj

lemma agp_alg : r.agp.alg = Y := rfl

private def sectionEquiv (r : Presents X x Y P) (T : Over (Sp k)) :
    Sec r.agp T.hom ≃ picZero X x T :=
  (secOver _ _).trans (r.equiv T)

private def pointEquiv (r : Presents X x Y P) {R : Type} [CommRing R] (s : (Sp k).pt R) :
    r.agp.pt s ≃+ picZero X x (Over.mk s.hom) :=
  (r.presentation).equiv s

private lemma point {R : Type} [CommRing R] (t : T.left.pt R) (a : Sec r.agp T.hom) :
    specializeZero X x (Over.homMk t.hom rfl : Over.mk (T.hom.pt t).hom ⟶ T)
        (r.sectionEquiv T a) =
      r.pointEquiv (T.hom.pt t) (Sec.atPt t rfl a) := by
  exact r.specialize_equiv _ (secOver r.agp T a)

private lemma add (T : Over (Sp k)) (a b : Sec r.agp T.hom) :
    r.sectionEquiv T (a + b) = r.sectionEquiv T a + r.sectionEquiv T b := by
  obtain ⟨c,hc⟩ := (r.sectionEquiv T).surjective (r.sectionEquiv T a + r.sectionEquiv T b)
  rw [← hc]
  apply congrArg
  apply Sec.ext_pt
  intro R _ t
  apply (r.pointEquiv _).injective
  rw [map_add, map_add, ← point, ← point, ← point, hc, map_add]

lemma represents : RepresentsZero X x r.agp P :=
  RepresentsZero.of_equiv
    (fun T => { r.sectionEquiv T with map_add' := r.add T }) (fun _ _ => rfl)

end Presents

lemma RepresentsZero.presents {P : Lines X (over D.alg)}
    (r : RepresentsZero X x D P) : Presents X x D.alg P :=
  ⟨⟨r.neutral, r.based⟩, fun L h => r.universal L h.1 h.2⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
