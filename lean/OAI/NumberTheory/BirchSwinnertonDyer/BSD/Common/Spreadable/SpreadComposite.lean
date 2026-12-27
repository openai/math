module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadArrow

/-!
# Descending arrows with composite property
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


open Filter

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {X Y : Sch R} {W : Sch S} {a : R →+* S}

namespace Spreadable

def Composite (P : MorphismProperty Scheme.{0}) (f : X ⟶ Y)
    (g : W ⟶ X.bc a) (b : R →+* T) (i : T →+* S) (w : i.comp b = a) : Prop :=
  ∃ (Z : Sch T) (v : Z ⟶ X.bc b), Z.FP ∧ P (v ≫ f.bc b).scheme.left ∧
    ∃ e : Z.bc i ≅ W, e.hom ≫ g = v.bc i ≫ (X.bcEq w).hom

variable {P : MorphismProperty Scheme.{0}}

lemma composite_of_factor (f : X ⟶ Y) (g : W ⟶ X.bc a)
    {b : R →+* T} {i : T →+* S} (w : i.comp b = a)
    {Z : Sch T} (fp : Z.FP) (v : Z ⟶ X.bc b)
    (e : Z.bc i ≅ W) (eq : e.hom ≫ g = v.bc i ≫ (X.bcEq w).hom)
    (j : T →+* U) (k : U →+* S) (h : k.comp j = i)
    (hv : P ((v ≫ f.bc b).bc j).scheme.left)
    {c : R →+* U} (wc : k.comp c = a) (hj : j.comp b = c) :
    Composite P f g c k wc := by
  subst c i
  cases w
  exact ⟨_, v.bc j, fp.bc j, hv, e, eq⟩


variable [P.RespectsIso]

lemma prop_composite (f : X ⟶ Y) (g : W ⟶ X.bc a)
    {b : R →+* T} {i : T →+* S} (w : i.comp b = a)
    {Z : Sch T} (v : Z ⟶ X.bc b)
    (e : Z.bc i ≅ W) (eq : e.hom ≫ g = v.bc i ≫ (X.bcEq w).hom)
    (h : P (g ≫ f.bc a).scheme.left) :
    P ((v ≫ f.bc b).bc i).scheme.left := by
  cases w
  have eq' : e.hom ≫ g = v.bc i := eq
  have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
  change P (v.bc i ≫ f.bc (i.comp b)).scheme.left
  rwa [← eq', Category.assoc, Sch.scheme_comp, Over.comp_left, P.cancel_left_of_respectsIso]

theorem eventually_composite (h : Spreadable P)
    {D : RingNet I S} (b : D.Base a)
    (hX : X.FP) (hY : Y.FP) (hW : W.FP)
    (f : X ⟶ Y) (g : W ⟶ X.bc a) (hg : P (g ≫ f.bc a).scheme.left) :
    ∀ᶠ i in atTop, Composite P f g (b.of i) (D.ι i) (b.ι_of i) := by
  have ht : Spreadable ⊤ := ⟨fun _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial⟩
  obtain ⟨i, Z, v, fp, _, e, eq⟩ := (ht.eventually_arrow b hX hW g trivial).exists
  apply RingNet.Base.eventually_tail (i := i)
  exact (h.holds (D.tailBase i) fp (hY.bc _) _ (prop_composite f g _ v e eq hg)).mono
    fun j hj => composite_of_factor f g _ fp v e eq _ _ (D.ι_map j.le) hj _ (b.map_of j.le)


theorem eventually_source (h : Spreadable P)
    {D : RingNet I S} (b : D.Base a)
    (hX : X.FP) (hW : W.FP) (g : W ⟶ X.bc a) (hg : P W.scheme.hom) :
    ∀ᶠ i in atTop, ∃ (Z : Sch (D.obj i)) (v : Z ⟶ X.bc (b.of i)), Z.FP ∧ P Z.scheme.hom ∧
      ∃ e : Z.bc (D.ι i) ≅ W, e.hom ≫ g = v.bc (D.ι i) ≫ (X.bcEq (b.ι_of i)).hom := by
  let u : X ⟶ Sch.trivial R := ⟨fun _ _ => PUnit.unit, by intros; rfl⟩
  refine (h.eventually_composite b hX (Sch.fp_trivial _) hW u g ((trivial_iff _).mp hg)).mono ?_
  rintro i ⟨Z, v, fp, hp, he⟩
  exact ⟨Z, v, fp, (trivial_iff _).mpr hp, he⟩

end Spreadable
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
