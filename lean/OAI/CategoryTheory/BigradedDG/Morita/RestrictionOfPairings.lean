import OAI.CategoryTheory.DG.Grassmann.BimoduleActions
import OAI.CategoryTheory.DG.MoritaBicategory

/-!
Balanced pairings can be restricted at either outer category or at the intermediate category.
-/

/-! Four associating discharges give a commuting diagram out of an iterated bar. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

noncomputable section

open _root_.CategoryTheory DG DG.Grassmann DG.MoritaObj.Coherence

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule C D}
  {S : Morita.Bimodule A C} {T : Morita.Bimodule B D} {V : Morita.Bimodule A D}
  (f : Morita.BalancedPairing P Q S) (g : Morita.BalancedPairing S R V)
  (u : Morita.BalancedPairing Q R T) (v : Morita.BalancedPairing P T V)

def Associates : Prop :=
  ∀ i j k l x y z,
    (g.pairing i k l).e ((f.pairing i j k).e x y) z =
      (v.pairing i j l).e x ((u.pairing j k l).e y z)

lemma reassociate (e : Associates f g u v) :
    (barAssociatorMap P Q R).asHom ≫ Bimodule.barMap f.barMap.asHom (𝟙 R) ≫ g.barMap.asHom =
      Bimodule.barMap (𝟙 P) u.barMap.asHom ≫ v.barMap.asHom := by
  apply VanishesOnPositiveBars.reassociate (.barAugmentation _) (.barAugmentation _)
    (.barAugmentation _) (.barAugmentation _)
  intro i j k l x y z
  simp only [mapFiber_barAugmentation]
  exact (assoc_iff ..).mpr (e i j k l) x y z

lemma reassociate_derived (e : Associates f g u v) :
    (α P Q R).inv ≫ DerivedHom.append (ho f.barMap.asHom) R ≫ ho g.barMap.asHom =
      DerivedHom.prepend P (ho u.barMap.asHom) ≫ ho v.barMap.asHom := by
  rw [α_inv, DerivedHom.append_ho, DerivedHom.prepend_ho,
      ← ho_comp, ← ho_comp, ← ho_comp, reassociate _ _ _ _ e]

lemma associator_derived (e : Associates f g u v) :
    (α P Q R).hom ≫ DerivedHom.prepend P (ho u.barMap.asHom) ≫ ho v.barMap.asHom =
      DerivedHom.append (ho f.barMap.asHom) R ≫ ho g.barMap.asHom := by
  rw [← reassociate_derived _ _ _ _ e, Iso.hom_inv_id_assoc]

end

end OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

/-! Full subcategory restriction of a bar comparison. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L M : Type}
variable {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

private theorem assoc_quasi (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (R : Morita.Bimodule C D) :
    WeakEq (barAssociatorMap P Q R).asHom :=
  fun _ _ => Bimodule.Map.assoc_quasi (P := R.underlying) (Q := Q.underlying)
    (R := P.underlying) _ _

private theorem exchange {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {R : Morita.Bimodule C D}
    {S : Morita.Bimodule A C} {T : Morita.Bimodule B D} {V : Morita.Bimodule A D}
    (f : BalancedPairing P Q S) (g : BalancedPairing S R V)
    (u : BalancedPairing Q R T) (v : BalancedPairing P T V)
    (e : Associates f g u v) (a : WeakEq f.barMap.asHom) (b : WeakEq u.barMap.asHom) :
    WeakEq g.barMap.asHom ↔ WeakEq v.barMap.asHom := by
  have r := (congrArg WeakEq (reassociate f g u v e)).to_iff
  rwa [WeakEq.right (assoc_quasi P Q R), WeakEq.right (Bimodule.barMap_weakEquiv a
        (WeakEq.iso (𝟙 _))),
    WeakEq.right (Bimodule.barMap_weakEquiv (WeakEq.iso (𝟙 _)) b)] at r

variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {T : Morita.Bimodule A C}

/-- Full subcategory restriction at middle. -/
def restrictMiddle (d : BalancedPairing P Q T) (g : L → J) :
    BalancedPairing (P.resR (B.inclusionFunctor g)) (Q.resL (B.inclusionFunctor g)) T where
  pairing i l k := d.pairing i (g l) k
  balance _ _ _ _ _ _ _ := d.balance ..
  left _ _ _ _ _ _ _ := d.left ..
  right _ _ _ _ _ _ _ := d.right ..

/-- Simultaneous full subcategory restriction at outer indices. -/
def restrictOuter (d : BalancedPairing P Q T) (l : L → I) (m : M → K) :
    BalancedPairing (P.resL (A.inclusionFunctor l)) (Q.resR (C.inclusionFunctor m))
      (T.sub l m) where
  pairing i j k := d.pairing (l i) j (m k)
  balance _ _ _ _ _ _ _ := d.balance ..
  left _ _ _ _ _ _ _ := d.left ..
  right _ _ _ _ _ _ _ := d.right ..

theorem restrictOuter_quasi (d : BalancedPairing P Q T) (h : d.barMap.QuasiIso) (l : L → I)
    (m : M → K) :
    (d.restrictOuter l m).barMap.QuasiIso :=
  fun x y => h (l x) (m y)

abbrev unitRight (P : Morita.Bimodule A B) (g : L → J) :
    BalancedPairing (P.resR (B.inclusionFunctor g)) (B.diagonal.resL (B.inclusionFunctor g)) P :=
  P.rightBalancedPairing.restrictMiddle g

abbrev unitLeft (Q : Morita.Bimodule B C) (g : L → J) :
    BalancedPairing (B.diagonal.resR (B.inclusionFunctor g)) (Q.resL (B.inclusionFunctor g)) Q :=
  Q.leftBalancedPairing.restrictMiddle g

private def yonedaLeft (Q : Morita.Bimodule B C) (g : L → J) :
    BalancedPairing (B.diagonal.resL (B.inclusionFunctor g)) Q (Q.resL (B.inclusionFunctor g)) where
  pairing i j k := Q.leftBalancedPairing.pairing (g i) j k
  balance _ _ _ _ _ _ _ := Q.leftBalancedPairing.balance ..
  left _ _ _ _ _ _ _ := Q.leftBalancedPairing.left ..
  right _ _ _ _ _ _ _ := Q.leftBalancedPairing.right ..

private def yonedaRight (P : Morita.Bimodule A B) (g : L → J) :
    BalancedPairing P (B.diagonal.resR (B.inclusionFunctor g)) (P.resR (B.inclusionFunctor g)) where
  pairing i j k := P.rightBalancedPairing.pairing i j (g k)
  balance _ _ _ _ _ _ _ := P.rightBalancedPairing.balance ..
  left _ _ _ _ _ _ _ := P.rightBalancedPairing.left ..
  right _ _ _ _ _ _ _ := P.rightBalancedPairing.right ..

theorem restrictMiddle_if_right (d : BalancedPairing P Q T) (g : L → J)
    (h : (unitRight P g).barMap.QuasiIso) :
    d.barMap.QuasiIso ↔ (d.restrictMiddle g).barMap.QuasiIso :=
  exchange (unitRight P g) d (yonedaLeft Q g) (d.restrictMiddle g)
    (fun _ _ _ _ _ _ _ => d.balance ..)
    h (fun i k => Q.leftAug_quasi (g i) k)

theorem restrictMiddle_if_left (d : BalancedPairing P Q T) (g : L → J)
    (h : (unitLeft Q g).barMap.QuasiIso) :
    d.barMap.QuasiIso ↔ (d.restrictMiddle g).barMap.QuasiIso :=
  (exchange (yonedaRight P g) (d.restrictMiddle g) (unitLeft Q g) d
    (fun _ _ _ _ _ _ _ => d.balance ..)
    (fun i k => P.rightAug_quasi i (g k)) h).symm

end

end OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing
