module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding

/-!
# Descending arrows with fixed target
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
namespace Spreadable

variable (P : MorphismProperty Scheme.{0}) {X : Sch R} {Y : Sch S} {a : R →+* S}
def Arrow (f : Y ⟶ X.bc a) (b : R →+* T) (i : T →+* S) (w : i.comp b = a) : Prop :=
  ∃ (Z : Sch T) (g : Z ⟶ X.bc b), Z.FP ∧ P g.scheme.left ∧
    ∃ e : Z.bc i ≅ Y, e.hom ≫ f = g.bc i ≫ (X.bcEq w).hom

variable {P}

lemma arrow_of_factor (f : Y ⟶ X.bc a)
    (b : R →+* T) (i : T →+* S) (w : i.comp b = a)
    {Z : Sch T} (fp : Z.FP) (e : Z.bc i ≅ Y)
    (j : T →+* U) (k : U →+* S) (h : k.comp j = i)
    (g : Z.bc j ⟶ (X.bc b).bc j) (hg : P g.scheme.left)
    (eq : g.bcMap k h = e.hom ≫ f ≫ (X.bcEq w).inv)
    {c : R →+* U} (wc : k.comp c = a) (hj : j.comp b = c) :
    Arrow P f c k wc := by
  subst c
  subst i
  cases w
  exact ⟨_,g,fp.bc j,hg,e,eq.symm⟩

theorem eventually_arrow [P.RespectsIso] (h : Spreadable P)
    {D : RingNet I S} (b : D.Base a)
    (hX : X.FP) (hY : Y.FP) (f : Y ⟶ X.bc a) (hf : P f.scheme.left) :
    ∀ᶠ i in atTop, Arrow P f (b.of i) (D.ι i) (b.ι_of i) := by
  obtain ⟨i,Z,fp,⟨e⟩⟩ := D.descend_obj Y hY
  apply RingNet.Base.eventually_tail (i := i)
  let u : Z.bc (D.ι i) ⟶ (X.bc (b.of i)).bc (D.ι i) :=
    e.hom ≫ f ≫ (X.bcEq (b.ι_of i)).inv

  have hu : P u.scheme.left := by
    have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
    have := (Sch.isIso_scheme_iff (X.bcEq (b.ι_of i)).inv).mpr inferInstance
    dsimp only [u]
    rwa [Sch.scheme_comp, Sch.scheme_comp, Over.comp_left, Over.comp_left,
      P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  filter_upwards [h.eventually_hom (D.tailBase i) fp (hX.bc (b.of i)) u hu] with j hj
  obtain ⟨g,hg,eq⟩ := hj
  exact arrow_of_factor f _ _ (b.ι_of i) fp e _ _ (D.ι_map j.le) g hg eq _ (b.map_of j.le)

end Spreadable

lemma spreadable_finite_etale : Spreadable (@IsFinite ⊓ @Etale) := by
  refine (spreadable_isProper.inf spreadable_etale).congr ?_
  intro X Y f _ _ _
  exact ⟨fun ⟨_,h⟩ => ⟨by
    have := Krull.lqf_unramified f
    exact IsFinite.of_isProper_of_locallyQuasiFinite _, h⟩,
    fun ⟨_,h⟩ => ⟨inferInstance,h⟩⟩

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
