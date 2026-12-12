module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.NumberField
public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-!

We use the `Spread.Unif` calculus; cf. similar spreading
in the period system descent arguments and OAI.NumberTheory.Transcendence.Exponential.Peak.Reach, and complex
number field tower in OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Spread Filter _root_.AlgebraicGeometry CategoryTheory Fieldlet

variable {k l m : Fieldlet} {X Y : SchFT qbar}

@[expose] public def Model.raise (M : Model X k) (h : k ≤ l) : Model X l where
  V := M.V.baseChange (forget h)
  cart := AG.cartTri M.cart (M.V.cart (forget h)) (top_forget h)

@[reassoc] public lemma Model.raise_cart (M : Model X k) (h : k ≤ l) :
    (M.raise h).cart.hom ≫ (M.V.cart (forget h)).hom = M.cart.hom :=
  AG.cartTri_hom M.cart (M.V.cart (forget h)) (top_forget h)

@[implicit_reducible] def ringTower : RingTower (WithTop Fieldlet) :=
  (RingTower.intermediateFieldsStages E (fun _ _ h => h)).withTop
    (A := CommRingCat.of qbar)
    (fun i => CommRingCat.ofHom (inclAlg i.E))
    (fun _ _ _ => by ext; rfl)

instance : ringTower.Good := by
  apply RingTower.good_withTop
  · intro (x : qbar)
    obtain ⟨i,hi⟩ := (mem_eventually x.property).exists
    exact ⟨i,⟨_,hi⟩,rfl⟩
  · intro i a b h
    have e : a = b := (inclAlg i.E).injective h
    subst b
    exact ⟨_,le_rfl,rfl⟩

abbrev S := ringTower.spec

lemma fp {K : Type} [Field K] (Z : SchFT K) : IsFP Z.π := by
  have : LocallyOfFinitePresentation Z.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor

public lemma eventually_model (X : SchFT qbar) :
    ∀ᶠ k : Fieldlet in atTop, Nonempty (Model X k) := by
  filter_upwards [spread_obj S X (fp X)] with k hk
  obtain ⟨B,⟨u⟩⟩ := hk
  exact ⟨⟨B.val ⊥,u.cart (i := ⊥) le_top⟩⟩

namespace Model
variable (M : Model X k)

abbrev sys (i : Scope k) : SFT (S.obj i.idx) :=
  Scope.cases X (fun _ h => (M.raise h).V) i

abbrev down (i : Scope k) : SFT.Cart (S.map i.le) (M.sys i) M.V :=
  Scope.cases M.cart (fun _ h => M.V.cart (forget h)) i

lemma fixed (k : Fieldlet) : FixedBase S (fun i : Scope k => S.map i.le) :=
  fun _ _ _ => S.map_comp ..

def family : Unif S M.sys :=
  (fixed k).unif M.down (fp _)

lemma family_cart (h : k ≤ l) : (M.family.cart (i := Scope.of l h) le_top).hom =
    (M.raise h).cart.hom := by
  apply (M.down (Scope.of l h)).pb.hom_ext
  · exact ((fixed k).unif_comp M.down (fp _) le_top).trans (M.raise_cart h).symm
  · exact (SFT.Cart.over _).trans (M.raise h).cart.over.symm

/-- Given models, a morphism with prescribed property descends after raising
the field enough, retaining the property. -/
public lemma descend (N : Model Y l) (f : X ⟶ Y)
    (P : MorphismProperty Scheme.{0}) [Spreads P] (p : P f.hom) :
    ∀ᶠ m : Fieldlet in atTop, ∀ (a : k ≤ m) (b : l ≤ m),
      ∃ g : (M.raise a).V ⟶ (N.raise b).V,
        (M.raise a).cart.Comm (N.raise b).cart f g ∧ P g.hom := by
  obtain ⟨c,h,i⟩ := exists_ge_ge k l
  obtain ⟨d,j,g,hg⟩ := ((M.family.res h).spread_hom (N.family.res i) f).exists
  refine From.start d ((hg.spread P p).from_scope.mono ?_)
  intro m r hp a b
  refine ⟨g.val (Scope.of m r), ?_, hp ⊥⟩
  unfold SFT.Cart.Comm
  rw [← M.family_cart a, ← N.family_cart b]
  exact hg.comm (i := Scope.of m r) le_top

public lemma descend_map (N : Model Y l) (f : X ⟶ Y) :
    ∀ᶠ m : Fieldlet in atTop, ∀ (a : k ≤ m) (b : l ≤ m),
      ∃ g : (M.raise a).V ⟶ (N.raise b).V,
        (M.raise a).cart.Comm (N.raise b).cart f g := by
  filter_upwards [M.descend N f @QuasiCompact inferInstance] with _ h
  intro a b
  obtain ⟨g,hg,-⟩ := h a b
  exact ⟨g,hg⟩

end Model

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
