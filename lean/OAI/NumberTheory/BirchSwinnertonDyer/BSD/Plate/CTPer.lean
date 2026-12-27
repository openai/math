module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# From the constant sheaf to singular cohomology

On diagrams of metrizable spaces. Isomorphism if strongly locally contractible.

Via the cubical singular sheaf, using the evaluation on diagrams for
theories and comparison morphisms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open TopologicalSpace Function Sing

variable {S T V : Dia TopCat.{0}} {k l : ℤ}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

namespace Dia

/-- All vertices metrizable. -/
@[expose] def Metrizable (S : Dia TopCat.{0}) : Prop := ∀ i, MetrizableSpace (S.X i)

/-- All vertices strongly locally contractible. -/
@[expose] def SLC (S : Dia TopCat.{0}) : Prop :=
  ∀ i, StronglyLocallyContractibleSpace (S.X i)

lemma metrizable_of (X : TopCat.{0}) [MetrizableSpace X] : (of X).Metrizable :=
  fun _ => ‹MetrizableSpace X›

lemma slc_of (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] : (of X).SLC :=
  fun _ => ‹StronglyLocallyContractibleSpace X›

lemma Metrizable.tensor (hs : S.Metrizable) (ht : T.Metrizable) :
    (S.tensor T).Metrizable := by
  intro i
  let := hs i.1
  let := ht i.2
  exact inferInstanceAs (MetrizableSpace (S.X i.1 × T.X i.2))

lemma Metrizable.fromSing_bijective (hs : S.Metrizable)
    (M : Type) [AddCommGroup M] :
    Bijective ((GS.fromSing M).ev S) := by
  apply Theory.Hom.ev_bijective
  intro i
  let := hs i
  exact GS.fromSing_qi M (S.X i)

lemma SLC.fromCS_bijective (hs : S.SLC)
    (M : Type) [AddCommGroup M] :
    Bijective ((GS.fromCS M).ev S) := by
  apply Theory.Hom.ev_bijective
  intro i
  let := hs i
  exact GS.fromCS_qi M (S.X i)

namespace Metrizable

variable (hs : S.Metrizable) (ht : T.Metrizable)

private noncomputable opaque kit (hs : S.Metrizable)
    (M : Type) [AddCommGroup M] :
    { c : (S.ev (CS M)).Hom (S.B M) //
      ∀ x, (GS.fromSing M).ev S (c x) = (GS.fromCS M).ev S x } :=
  ⟨(((GS.fromSing M).ev S).inverse₀ (hs.fromSing_bijective M)).comp ((GS.fromCS M).ev S),
   fun _ => DG.Hom.apply_inverse₀ ..⟩

/-- The constant sheaf comparison. -/
def ctPer (hs : S.Metrizable) (M : Type) [AddCommGroup M] :
    (S.ev (CS M)).Hom (S.B M) :=
  (kit hs M).1

theorem fromSing_ctPer (x : S.ev (CS M)) :
    (GS.fromSing M).ev S (hs.ctPer M x) = (GS.fromCS M).ev S x :=
  (kit hs M).2 x

theorem ctPer_eq (x : S.ev (CS M)) (y) :
    hs.ctPer M x = y ↔ (GS.fromCS M).ev S x = (GS.fromSing M).ev S y := by
  rw [← (hs.fromSing_bijective M).1.eq_iff, fromSing_ctPer]

theorem ctPer_bijective (lc : S.SLC) (M : Type) [AddCommGroup M] :
    Bijective (hs.ctPer M) := by
  have eq : ((GS.fromSing M).ev S) ∘ hs.ctPer M = (GS.fromCS M).ev S :=
    funext (hs.fromSing_ctPer)
  rw [← (hs.fromSing_bijective M).of_comp_iff', eq]
  exact lc.fromCS_bijective M

theorem ctPer_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (hs.ctPer M).Linear R := by
  intro r x
  apply (hs.fromSing_bijective M).1
  rw [RingHom.id_apply, ((GS.fromSing_linear M R).ev S) r, fromSing_ctPer, fromSing_ctPer]
  exact ((GS.fromCS_linear M R).ev S) r x

theorem ctPer_natural (f : S.Hom T k) (M : Type) [AddCommGroup M] (x) :
    hs.ctPer M (f.ev (CS M) x) = f.B M (ht.ctPer M x) := by
  apply (hs.ctPer_eq _ _).2
  rw [Theory.Hom.ev_natural, Hom.B, Theory.Hom.ev_natural, fromSing_ctPer]

theorem ctPer_coeff (u : M →+ N) (x) :
    hs.ctPer N ((CS.coeff u).ev S x) = S.coeff u (hs.ctPer M x) := by
  apply (hs.ctPer_eq _ _).2
  unfold Dia.coeff
  rw [← DG.Hom.comp_apply, ← Theory.Hom.ev_comp, GS.fromCS_coeff]
  rw [← DG.Hom.comp_apply ((GS.fromSing N).ev S), ← Theory.Hom.ev_comp, GS.fromSing_coeff]
  rw [Theory.Hom.ev_comp, Theory.Hom.ev_comp (GS.coeff u), DG.Hom.comp_apply,
    DG.Hom.comp_apply, fromSing_ctPer]


theorem ctPer_cupWith (p : M →+ N →+ L) (x y) :
    (hs.tensor ht).ctPer L ((CS.cupWith p).ev S T x y) =
      S.cupWith T p (hs.ctPer M x) (ht.ctPer N y) := by
  apply ((hs.tensor ht).ctPer_eq _ _).2
  rw [(GS.fromCS_cupWith p).ev, Dia.cupWith, (GS.fromSing_cupWith p).ev,
    fromSing_ctPer, fromSing_ctPer]

theorem ctPer_cup (R : Type) [CommRing R] (x y) :
    (hs.tensor ht).ctPer R ((CS.cup R).ev S T x y) =
      S.cup T R (hs.ctPer R x) (ht.ctPer R y) :=
  hs.ctPer_cupWith ht (.mul : R →+ R →+ R) x y

end Metrizable
end Dia

namespace CS

open Sheaf

variable (X : Type) [TopologicalSpace X] [MetrizableSpace X]

/-- Constant-sheaf comparison with singular cohomology. -/
@[expose, instance_reducible] def period (M : Type) [AddCommGroup M] :
    (constant X M).RΓ.H.Hom (Betti X M) :=
  (Dia.metrizable_of (.of X)).ctPer M

theorem period_bijective [StronglyLocallyContractibleSpace X]
    (M : Type) [AddCommGroup M] :
    Bijective (period X M) :=
  (Dia.metrizable_of (.of X)).ctPer_bijective (Dia.slc_of _) M

theorem period_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (period X M).Linear R :=
  (Dia.metrizable_of (.of X)).ctPer_linear M R

theorem period_coeff (u : M →+ N) (x) :
    period X N ((constantMap (.id X) u).RΓ.H x) =
      bCoeff X u (period X M x) :=
  (Dia.metrizable_of (.of X)).ctPer_coeff u x

variable {X} {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]

theorem period_pull (f : CMap X Y) (M : Type) [AddCommGroup M] (x) :
    period X M ((constantMove M f).RΓ.H x) =
      bPull f.continuous M (period Y M x) :=
  (Dia.metrizable_of (.of X)).ctPer_natural (Dia.metrizable_of (.of Y))
    (Dia.ofHom (TopCat.ofHom f.toContinuousMap)) M x

variable (X)

theorem period_eq (x : (constant X M).RΓ.H) (y : Betti X M) :
    period X M x = y ↔
      ((GS.fromCS M).app (.of X)).H x =
      ((GS.fromSing M).app (.of X)).H y :=
  (Dia.metrizable_of (.of X)).ctPer_eq x y

theorem period_cnst (a : M) :
    period X M
      ((constant X M).RΓ.cl (CS.cnst M (.of X) a) (CS.cnst_cycle (X:=.of X) a)) =
      bCnst X M a := by
  rw [period_eq, ← Sing.cl_cnst]
  change ((GS.fromCS M).app (.of X)).H (DG.cl ((CS M).obj (.of X)) _ _) =
    ((GS.fromSing M).app (.of X)).H (DG.cl ((Sing M).obj (.of X)) _ _)
  rw [DG.Hom.H_cl, DG.Hom.H_cl]
  exact DG.cl_congr (GS.fromCS_cnst M (.of X) a)

end CS

open Dia

variable {C : Type u} [Category.{v} C]
  (F : C ⥤ TopCat.{0}) (hm : ∀ X, MetrizableSpace (F.obj X))

include hm in
lemma Dia.metrizable_map (D : Dia C) : (D.map F).Metrizable :=
  fun _ => hm _

lemma Dia.slc_map (D : Dia C) (hc : ∀ X, StronglyLocallyContractibleSpace (F.obj X)) :
    (D.map F).SLC :=
  fun _ => hc _

namespace CS

/-- Comparison as a route whenever our spaces are metrizable. -/
@[expose, instance_reducible]
def toBetti (F : C ⥤ TopCat.{0}) (hm : ∀ X, MetrizableSpace (F.obj X))
    (M : Type) [AddCommGroup M] :
    ((CS M).pre F).Route ((Sing M).pre F) where
  ev D := (D.metrizable_map F hm).ctPer M
  natural f := (Dia.metrizable_map F hm _).ctPer_natural
    (Dia.metrizable_map F hm _) (f.map F) M

section
variable (M : Type) [AddCommGroup M]

lemma toBetti_ev (D : Dia C) :
    (toBetti F hm M).ev D = (D.metrizable_map F hm).ctPer M := rfl

theorem toBetti_linear (R : Type) [CommRing R] [Module R M] :
    (toBetti F hm M).Linear R :=
  fun D => (D.metrizable_map F hm).ctPer_linear M R

theorem toBetti_bijective (hc : ∀ X, StronglyLocallyContractibleSpace (F.obj X)) :
    (toBetti F hm M).Bijective :=
  fun D => (D.metrizable_map F hm).ctPer_bijective (D.slc_map F hc) M

end

theorem toBetti_coeff (u : M →+ N) :
    (toBetti F hm M).Square (toBetti F hm N) ((coeff u).pre F) ((tCoeff u).pre F) :=
  fun D => (D.metrizable_map F hm).ctPer_coeff u

theorem toBetti_cupWith [ProdCat C] (p : M →+ N →+ L) :
    ((cupWith p).pre F).Transport ((tCupWith p).pre F)
      (toBetti F hm M) (toBetti F hm N) (toBetti F hm L) := by
  intro D E x y
  let hd := D.metrizable_map F hm
  let he := E.metrizable_map F hm
  rw [Theory.Pair.ev_pre, Theory.Pair.ev_pre, toBetti_ev]
  exact (((D.tensor E).metrizable_map F hm).ctPer_natural (hd.tensor he) (D.tensorCmp E F)
    L ((cupWith p).ev (D.map F) (E.map F) x y)).trans
      (congrArg ((D.tensorCmp E F).B L) (hd.ctPer_cupWith he p x y))

theorem toBetti_cup [ProdCat C] (R : Type) [CommRing R] :
    ((cup R).pre F).Transport ((tCup R).pre F)
      (toBetti F hm R) (toBetti F hm R) (toBetti F hm R) :=
  toBetti_cupWith F hm (.mul : R →+ R →+ R)


variable (X : Type) [TopologicalSpace X] [MetrizableSpace X]

theorem period_cupWith (p : M →+ N →+ L) (x y) :
    period X L (((cupWith p).app (.of X)).H x y) =
      bCupWith X p (period X M x) (period X N y) :=
  (toBetti_cupWith ((Functor.const TopCat.{0}).obj (.of X))
    (fun _ => ‹MetrizableSpace X›) p).vertex (.of X) x y

theorem period_cup (R : Type) [CommRing R] (x y) :
    period X R ((Sheaf.mulPair X R).RΓ.H x y) =
      bCup X R (period X R x) (period X R y) :=
  period_cupWith X (.mul : R →+ R →+ R) x y

end CS
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
