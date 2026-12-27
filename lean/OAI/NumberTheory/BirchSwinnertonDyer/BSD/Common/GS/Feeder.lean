module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelBc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Field action on coefficients

Functoriality in fields over the base, in particular deck transformations
over a Galois extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory Function CRep

attribute [local irreducible] galPts

variable {F K L M : Type} [Field F] [Field K] [Field L] [Field M]
    (G : GS F) [G.LocallyFiniteType] (D : Slice)

/-- H¹ of a coefficient slice. -/
abbrev S1 : Type := (D.rep G.galPts).H1

variable {G} {Y Z : GS F} [Y.LocallyFiniteType] [Z.LocallyFiniteType]

/-- Functoriality on H¹ of coefficient slices. -/
def NatHom.s1 (u : G ⟶ Y) : G.S1 D →+ Y.S1 D :=
  (D.repMap u.onGalPts).H1.toAddMonoidHom

lemma s1_id : NatHom.s1 D (𝟙 G) = .id _ := by
  apply DFunLike.ext
  intro x
  cases x using H1.induction_on
  rfl

lemma s1_comp (u : G ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).s1 D = (v.s1 D).comp (u.s1 D) := by
  apply DFunLike.ext
  intro x
  cases x using H1.induction_on
  rfl

lemma bcSlice_s1 (u : G ⟶ Y) (i : F →+* K) (x : G.S1 D) :
    Y.bcSlice D i (u.s1 D x) = (u.bc i).s1 D (G.bcSlice D i x) :=
  G.bcSlice_natural D i u x

lemma s1_mem [NumberField F] [Places F] (u : G ⟶ Y) {x : G.S1 D}
    (hx : x ∈ G.selSlice D) : u.s1 D x ∈ Y.selSlice D :=
  maps_selSlice D u hx

lemma s1_val [NumberField F] [Places F] (u : G ⟶ Y) (x : G.SelSlice D) :
    u.s1 D x.val = (u.onSel D x).val := rfl

variable (G)

/-- Map to H¹ without the coefficient slice restriction. -/
def coast : G.S1 D →+ G.galPts.H1 :=
  (D.incl G.galPts).H1.toAddMonoidHom

lemma coast_s1 (u : G ⟶ Y) (x : G.S1 D) :
    Y.coast D (u.s1 D x) = u.onGalPts.H1 (G.coast D x) :=
  D.incl_H1_repMap ..

lemma sel_coast [NumberField F] [Places F] (x : G.S1 D) :
    x ∈ G.selSlice D ↔ G.coast D x ∈ G.sha := Iff.rfl

section
variable {a : F →+* K} {b : F →+* L} {c : F →+* M}

/-- Restriction over the base. -/
def feed (f : K →+* L) (h : f.comp a = b) :
    (G.bc a).S1 D →+ (G.bc b).S1 D :=
  h ▸ (G.bc a).bcSlice D f

lemma feed_id : G.feed D (.id K) (a := a) rfl = .id _ :=
  DFunLike.ext _ _ ((G.bc a).bcSlice_id D)

lemma feed_comp (f : K →+* L) (h : f.comp a = b) (g : L →+* M) (k : g.comp b = c)
    (x : (G.bc a).S1 D) :
    G.feed D (g.comp f) (by rw [RingHom.comp_assoc,h,k]) x =
      G.feed D g k (G.feed D f h x) := by
  subst b
  subst c
  exact (G.bc a).bcSlice_comp D f g x

lemma feed_bcSlice (f : K →+* L) (h : f.comp a = b) (x : G.S1 D) :
    G.feed D f h (G.bcSlice D a x) = G.bcSlice D b x := by
  subst b
  exact (G.bcSlice_comp D a f x).symm

lemma feed_natural (u : G.bc a ⟶ Y.bc a) (f : K →+* L) (h : f.comp a = b)
    (x : (G.bc a).S1 D) :
    Y.feed D f h (u.s1 D x) = (u.bcMap f h).s1 D (G.feed D f h x) := by
  subst b
  exact bcSlice_s1 D u f x

lemma feed_mem [NumberField K] [Places K] [NumberField L] [Places L]
    (f : K →+* L) (h : f.comp a = b) {x : (G.bc a).S1 D} (hx : x ∈ (G.bc a).selSlice D) :
    G.feed D f h x ∈ (G.bc b).selSlice D := by
  subst b
  exact (G.bc a).maps_bcSlice D f hx

lemma feed_bc (i : F →+* K) {e : K →+* L} {e' : K →+* M}
    (f : L →+* M) (h : f.comp e = e') :
    (G.bc i).feed D f h =
      G.feed D f (a := e.comp i) (b := e'.comp i) (by subst e'; rfl) := by
  subst e'
  rfl

end

variable [Algebra F K] [Algebra F L] [Algebra F M]

/-- Functoriality over the base. -/
def deck (f : K →ₐ[F] L) :
    (G.bc (algebraMap F K)).S1 D →+ (G.bc (algebraMap F L)).S1 D :=
  G.feed D f.toRingHom f.comp_algebraMap

lemma deck_id : G.deck D (.id F K) = .id _ := G.feed_id D

lemma deck_comp (f : K →ₐ[F] L) (g : L →ₐ[F] M) (x) :
    G.deck D (g.comp f) x = G.deck D g (G.deck D f x) :=
  G.feed_comp D f.toRingHom f.comp_algebraMap g.toRingHom g.comp_algebraMap x

lemma deck_bcSlice (f : K →ₐ[F] L) (x : G.S1 D) :
    G.deck D f (G.bcSlice D (algebraMap F K) x) = G.bcSlice D (algebraMap F L) x :=
  G.feed_bcSlice D f.toRingHom f.comp_algebraMap x

lemma deck_natural (u : G.HomOver Y K) (f : K →ₐ[F] L) (x) :
    Y.deck D f (u.s1 D x) = (u.mapOver f).s1 D (G.deck D f x) :=
  G.feed_natural D u f.toRingHom f.comp_algebraMap x

variable [NumberField K] [Places K] [NumberField L] [Places L]
    [NumberField M] [Places M]

/-- Functoriality for Selmer groups under field extensions. -/
def deckSel (f : K →ₐ[F] L) :
    (G.bc (algebraMap F K)).SelSlice D →+ (G.bc (algebraMap F L)).SelSlice D :=
  ((G.deck D f).domRestrict ((G.bc (algebraMap F K)).selSlice D)).codRestrict
    ((G.bc (algebraMap F L)).selSlice D) fun x => G.feed_mem D _ _ x.property

lemma val_deckSel (f : K →ₐ[F] L) (x) : (G.deckSel D f x).val = G.deck D f x.val := rfl

lemma deckSel_id : G.deckSel D (.id F K) = .id _ :=
  DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun (G.deck_id D) x.val)

lemma deckSel_comp (f : K →ₐ[F] L) (g : L →ₐ[F] M) (x) :
    G.deckSel D (g.comp f) x = G.deckSel D g (G.deckSel D f x) :=
  Subtype.ext (G.deck_comp D f g x.val)

lemma deckSel_selBc [NumberField F] [Places F] (f : K →ₐ[F] L) (x) :
    G.deckSel D f (G.selBc D (algebraMap F K) x) = G.selBc D (algebraMap F L) x :=
  Subtype.ext (G.deck_bcSlice D f x.val)

lemma deckSel_natural (u : G.HomOver Y K) (f : K →ₐ[F] L) (x) :
    Y.deckSel D f (u.onSel D x) = (u.mapOver f).onSel D (G.deckSel D f x) :=
  Subtype.ext (G.deck_natural D u f x.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
