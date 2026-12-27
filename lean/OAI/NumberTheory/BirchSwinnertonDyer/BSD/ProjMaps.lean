module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.ProjFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along

/-! # Maps of projective bundles

Maps between projective bundles induced by surjections of bundles.
Includes use on families obtained by base-change to a smooth affine
base; then the surjection may involve coefficients in this affine ring.
We get the corresponding morphism on the family *as a relative morphism*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

/-! ### Restricting base -/
namespace BSD.Plate.QP

variable {k R : Type} [CommRing k] [CommRing R] (a : k →+* R) (ha : a.Smooth)
variable {X Y : QP k}

theorem restrictCounit_nat (f : X ⟶ Y) :
    (f.bc a).restrict a ha ≫ Y.restrictCounit a ha = X.restrictCounit a ha ≫ f :=
  (restrictCounitNat a ha).naturality f

lemma isIso_restrictProd (X : QP k) :
    IsIso (prodLift ((X.bc a).projRestrict a ha) (X.restrictCounit a ha)) := by
  rw [isIso_iff,Sch.isIso_iff_app]
  intro S _ f
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ h
    obtain rfl : b = c := congrArg Prod.fst h
    rcases b with ⟨b,rfl⟩
    have g : X.space.map (.id _) rfl x = X.space.map (.id _) rfl y := congrArg Prod.snd h
    rw [Sch.map_id,Sch.map_id] at g
    subst y
    rfl
  · rintro ⟨⟨b,rfl⟩,x⟩
    exact ⟨⟨⟨b,rfl⟩, x⟩,Prod.ext rfl (X.space.map_id x)⟩

/-- Absolute space of the constant family is a product. -/
def restrictProd (X : QP k) :
    (X.bc a).restrict a ha ≅ (spec a ha).prod X :=
  letI := X.isIso_restrictProd a ha
  asIso (prodLift ((X.bc a).projRestrict a ha) (X.restrictCounit a ha))

lemma restrictCounit_ps (I : Type) [Finite I] :
    (ps k I).restrictCounit a ha =
      (alongBase (spec a ha) (ps k I)).hom ≫ prodSnd _ _ :=
  hom_ext <| Sch.hom_ext <| by
    rintro S _ f ⟨⟨b,rfl⟩,x⟩
    exact (ps k I).space.map_id x

lemma restrictCounit_ext {T : QP k} {u v : T ⟶ (X.bc a).restrict a ha}
    (h : u ≫ (X.bc a).projRestrict a ha = v ≫ (X.bc a).projRestrict a ha)
    (g : u ≫ X.restrictCounit a ha = v ≫ X.restrictCounit a ha) :
    u = v :=
  (cancel_mono (X.restrictProd a ha).hom).mp (prod_ext h g)

lemma restrictCounit_lift {T : QP k} (s : T ⟶ spec a ha) (t : T ⟶ X) :
    ∃ u, u ≫ (X.bc a).projRestrict a ha = s ∧ u ≫ X.restrictCounit a ha = t :=
  let h := (X.restrictProd a ha).inv_hom_id
  ⟨prodLift s t ≫ (X.restrictProd a ha).inv,
    congrArg (prodLift s t ≫ · ≫ prodFst _ _) h,
    congrArg (prodLift s t ≫ · ≫ prodSnd _ _) h⟩

lemma restrictCounit_cartesian (f : X ⟶ Y) :
    IsPullback ((f.bc a).restrict a ha) (X.restrictCounit a ha)
      (Y.restrictCounit a ha) f := by
  refine .mk' (restrictCounit_nat ..)
    (fun _ _ _ h => restrictCounit_ext a ha (congrArg (· ≫ (Y.bc a).projRestrict a ha) h)) ?_
  intro T s t w
  obtain ⟨u,h,rfl⟩ := restrictCounit_lift a ha (s ≫ (Y.bc a).projRestrict a ha) t
  exact ⟨u,restrictCounit_ext _ _ h (by rw [Category.assoc, restrictCounit_nat, w]; rfl), rfl⟩

lemma restrict_injective_to_bc {T : QP R} {u v : T ⟶ X.bc a}
    (h : u.restrict a ha = v.restrict a ha) : u = v := by
  apply ((restrictAdj a ha).homEquiv T X).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact congrArg (· ≫ X.restrictCounit a ha) h

lemma lift_restrict_to_bc {T : QP R} (f : T.restrict a ha ⟶ (X.bc a).restrict a ha)
    (h : f ≫ (X.bc a).projRestrict a ha = T.projRestrict a ha) :
    ∃ u : T ⟶ X.bc a, u.restrict a ha = f := by
  obtain ⟨u,hu⟩ := ((restrictAdj a ha).homEquiv T X).symm.surjective (f ≫ X.restrictCounit a ha)
  rw [Adjunction.homEquiv_counit] at hu
  exact ⟨u,restrictCounit_ext _ _ h.symm hu⟩

end BSD.Plate.QP

namespace BSD.P6.PathMark
namespace VB

variable {X Y Z : QP ℚ} {E F G : VB X}

/-- Replace a quotient by an isomorphic one. -/
lemma Shows.ofIso {π : Y ⟶ X} {H : VB Y} {p : E.pull π ⟶ H}
    {u : Z ⟶ X} {L M : VB Z} {q : E.pull u ⟶ L} {r : E.pull u ⟶ M}
    {v : Z ⟶ Y}
    (h : Shows E π p u q v) (e : M ≅ L) (he : r ≫ e.hom = q) :
    Shows E π p u r v :=
  ⟨h.base.symm,e ≪≫ h.iso, by rw [Iso.trans_hom, ← Category.assoc, he, h.iso_comm]⟩

namespace Proj
variable (P : E.Proj) (Q : F.Proj)

abbrev Displays (u : Y ⟶ X) {L : VB Y} (q : E.pull u ⟶ L) (v : Y ⟶ P.space) : Prop :=
  Shows E P.π P.quotient u q v

lemma displays_id : P.Displays P.π P.quotient (𝟙 _) :=
  ⟨rfl,Carries.refl _⟩

/-- Map is projectivization of t. -/
def Along (t : F ⟶ E) (f : P.space ⟶ Q.space) : Prop :=
  ∀ ⦃Y : QP ℚ⦄ ⦃u : Y ⟶ X⦄ ⦃L : VB Y⦄ ⦃q : E.pull u ⟶ L⦄ ⦃v : Y ⟶ P.space⦄,
    P.Displays u q v → Q.Displays u (t.pull u ≫ q) (v ≫ f)

lemma along_id : P.Along P (𝟙 _) (𝟙 _) :=
  fun _ _ _ _ _ h => h

namespace Along
variable {P Q} {t : F ⟶ E} {f : P.space ⟶ Q.space}

lemma comp {S : G.Proj} {s : G ⟶ F} {g}
    (h : P.Along Q t f) (k : Q.Along S s g) :
    P.Along S (s ≫ t) (f ≫ g) :=
  fun _ _ _ _ _ l => k (h l)

lemma shows (h : P.Along Q t f) :
    Q.Displays P.π (t.pull P.π ≫ P.quotient) f :=
  h P.displays_id

lemma base (h : P.Along Q t f) : f ≫ Q.π = P.π :=
  h.shows.base

lemma unique (h : P.Along Q t f) {g} (k : P.Along Q t g) : f = g :=
  h.shows.unique Q.universal k.shows

lemma ofShows (h : Q.Displays P.π (t.pull P.π ≫ P.quotient) f) :
    P.Along Q t f := by
  rintro Y u L q v ⟨rfl,e,k⟩
  refine (h.pull v).ofIso e ?_
  rw [Category.assoc,k]
  rfl
end Along

lemma exists_along {t : F ⟶ E} (s : Surj t) : ∃ f, P.Along Q t f :=
  (Q.universal.lift P.π (t.pull _ ≫ _) P.line ((s.pull _).comp P.surj)).imp fun _ => Along.ofShows

def along {t : F ⟶ E} (s : Surj t) : P.space ⟶ Q.space :=
  (P.exists_along Q s).choose

lemma along_spec {t : F ⟶ E} (s : Surj t) : P.Along Q t (P.along Q s) :=
  (P.exists_along Q s).choose_spec

/-- A rank-one bundle projectivizes to the base. -/
@[instance_reducible]
def refl (r : E.Rank 1) : E.Proj where
  space := X
  π := 𝟙 X
  hyper := E
  quotient := 𝟙 E
  universal := {
    line := r
    surj := VB.surj _
    ext := fun h _ => h
    lift := fun u q l s => by
      have : IsIso q := isIso_of_bijective fun x =>
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          ((r.pull u x).trans (l x).symm)).mpr (s x),s x⟩
      exact ⟨u,rfl,(asIso q).symm,IsIso.hom_inv_id q⟩ }

/-! ### Over an affine base -/
variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

def overQuotient :
    (E.pull (X.restrictCounit a ha)).pull ((P.π.bc a).restrict a ha) ⟶
      P.hyper.pull (P.space.restrictCounit a ha) :=
  E.move (QP.restrictCounit_nat a ha P.π) ≫ P.quotient.pull (P.space.restrictCounit a ha)

lemma overShows :
    P.Displays ((P.π.bc a).restrict a ha ≫ X.restrictCounit a ha)
      (P.overQuotient a ha) (P.space.restrictCounit a ha) :=
  ⟨QP.restrictCounit_nat .., .refl _, rfl⟩

/-- Base-changed classifier on total spaces over the smooth affine. -/
@[instance_reducible]
def over : (E.pull (X.restrictCounit a ha)).Proj where
  space := (P.space.bc a).restrict a ha
  π := (P.π.bc a).restrict a ha
  hyper := P.hyper.pull (P.space.restrictCounit a ha)
  quotient := P.overQuotient a ha
  universal := P.universal.changeBase (𝟙 _) (P.overShows a ha) (QP.restrictCounit_cartesian ..)

lemma displays_over (u : Y ⟶ (X.bc a).restrict a ha) {L : VB Y}
    (q : E.pull (u ≫ X.restrictCounit a ha) ⟶ L)
    (v : Y ⟶ (P.space.bc a).restrict a ha) :
    (P.over a ha).Displays u q v ↔
      v ≫ (P.π.bc a).restrict a ha = u ∧ P.Displays (u ≫ X.restrictCounit a ha) q
        (v ≫ P.space.restrictCounit a ha) :=
  Via.shows_iff (a := 𝟙 _) (P.overShows a ha) u v q

/-- Map between constant families given by a surjection on the new base. -/
def Above (t : F.pull (X.restrictCounit a ha) ⟶ E.pull (X.restrictCounit a ha))
    (f : P.space.bc a ⟶ Q.space.bc a) : Prop :=
  (P.over a ha).Along (Q.over a ha) t (f.restrict a ha)

variable {t : F.pull (X.restrictCounit a ha) ⟶ E.pull (X.restrictCounit a ha)}

lemma above_id : P.Above P a ha (𝟙 _) (𝟙 _) :=
  (P.over a ha).along_id

lemma exists_above (s : Surj t) : ∃ f, P.Above Q a ha t f := by
  obtain ⟨f,h⟩ := (P.over a ha).exists_along (Q.over a ha) s
  obtain ⟨g,rfl⟩ := QP.lift_restrict_to_bc a ha f
    (congrArg (· ≫ (X.bc a).projRestrict a ha) h.base)
  exact ⟨g,h⟩

def above (s : Surj t) : P.space.bc a ⟶ Q.space.bc a :=
  (P.exists_above Q a ha s).choose

lemma above_spec (s : Surj t) : P.Above Q a ha t (P.above Q a ha s) :=
  (P.exists_above Q a ha s).choose_spec

variable {P Q} in
lemma Along.above {t : F ⟶ E} {f} (h : P.Along Q t f) :
    P.Above Q a ha (t.pull _) (f.bc a) := by
  intro Y u L q v d
  obtain ⟨rfl,d'⟩ := (P.displays_over ..).mp d
  apply (Q.displays_over ..).mpr
  exact ⟨congrArg (fun k => v ≫ (k.bc a).restrict a ha) h.base,
    by rw [Category.assoc _ _ (Q.space.restrictCounit a ha), QP.restrictCounit_nat]; exact h d'⟩

namespace Above
variable {P Q a ha} {f : P.space.bc a ⟶ Q.space.bc a}

lemma along (h : P.Above Q a ha t f) :
    (P.over a ha).Along (Q.over a ha) t (f.restrict a ha) := h

lemma base (h : P.Above Q a ha t f) : f ≫ Q.π.bc a = P.π.bc a :=
  QP.restrict_injective_to_bc a ha h.along.base

lemma unique (h : P.Above Q a ha t f) {g} (k : P.Above Q a ha t g) : f = g :=
  QP.restrict_injective_to_bc a ha (h.along.unique k.along)

lemma comp {S : G.Proj} {s g} (h : P.Above Q a ha t f) (k : Q.Above S a ha s g) :
    P.Above S a ha (s ≫ t) (f ≫ g) :=
  h.along.comp k.along

end Above
end Proj
end VB

/-! ### Criterion for a projective bundle presentation on a diagram -/

namespace VRep

universe v u
open Functor

/-- Classifying quotients objectwise. -/
structure Models {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ}
    (E : VRep X) (π : Y ⟶ X) where
  line (i) : VB (Y.obj i)
  q (i) : (E.obj i).pull (π.app i) ⟶ line i
  classifies (i) : VB.Classifies (E.obj i) (π.app i) (q i)

namespace Models

variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ}
    {E : VRep X} {π : Y ⟶ X} (M : Models E π)

@[instance_reducible]
def obj (i) : VB.Proj (E.obj i) :=
  ⟨_, _, _, _, M.classifies i⟩

def Compatible : Prop :=
  ∀ ⦃i j T⦄ (f : i ⟶ j) (s : T ⟶ Y.obj i) (t : T ⟶ Y.obj j) (w : s ≫ Y.map f = t),
    VB.Carries ((M.q i).pull s) ((E.pull π).map f s t w) ((M.q j).pull t)

/-- From compatible classifying quotients, get projective bundle for the family. -/
@[instance_reducible]
def hyper (h : M.Compatible) : VRep Y :=
  (E.pull π).quotient M.q (fun i => (M.obj i).surj) (fun f => h f)

def taut (h : M.Compatible) : E.pull π ⟶ M.hyper h :=
  ⟨M.q, fun f s t w => (h f s t w).iso_comm.symm⟩

lemma classifies_taut (h : M.Compatible) : Classifies E π (M.taut h) :=
  M.classifies

lemma compatible_of_along {X : QP ℚ} {E : VRep ((const C).obj X)}
    {π : Y ⟶ (const C).obj X} (M : Models E π)
    (h : ∀ {i j} (f : i ⟶ j), ∃ t : E.obj j ⟶ E.obj i,
      E.arrow f ≫ t = 𝟙 _ ∧ (M.obj i).Along (M.obj j) t (Y.map f)) :
    M.Compatible := by
  rintro i j T f s _ rfl
  obtain ⟨t,e,g⟩ := h f
  have hs : VB.Carries ((M.q i).pull s) ((E.arrow f).pull (s ≫ π.app i))
      (t.pull (s ≫ π.app i) ≫ (M.q i).pull s) := by
    refine ⟨.refl _, ?_⟩
    exact (congrArg (fun u => u.pull (s ≫ π.app i) ≫ (M.q i).pull s) e).symm
  have := hs.trans (g.shows.pull s).carries
  rw [pull_arrow] at this
  erw [map_move_right] at this
  exact this

end Models
end VRep

end BSD.P6.PathMark

end OAI.NumberTheory.BirchSwinnertonDyer
