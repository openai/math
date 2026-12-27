module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ret

/-! # Generators of a family of lines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

universe v u v' u'

namespace BSD.P6.PathMark.VRep

namespace Ret
variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ}
    {E L : VRep X} {I : Type} [Finite I]

theorem lift_ps (a : L ⟶ E) (b : free X I ⟶ E)
    {c : space a b ⟶ psBase C I} (hc : PsShows (second a b) c)
    (u : Y ⟶ X) {M : VRep Y} (t : E.pull u ⟶ M)
    (m : M.Rank 1) (ha : Surj (a.pull u ≫ t)) (hb : Surj (b.pull u ≫ t))
    {v : Y ⟶ psBase C I} (k : PsShows (b.pull u ≫ t) v) :
    ∃ g, g ≫ π a b = u ∧ g ≫ c = v := by
  obtain ⟨g,h⟩ := lift a b u t m ha hb
  have w := h.base
  subst u
  refine ⟨g,rfl,(hc.pull g).unique (fun i => ?_)⟩
  refine VB.Carries.cancel (a := 𝟙 _) ?_ (k i)
  obtain ⟨_,d,hd⟩ := h i
  exact ⟨d, by erw [comp_app,Category.assoc,hd]; rfl⟩

end Ret

/-- Compose a chain of bundle identifications over maps. Using the lemma
rather than its body can save costly defeq for iterated pull. -/
def chainIso {C : Type u} [Category.{v} C] {X Y Z : C ⥤ QP ℚ}
    {E : VRep X} {F : VRep Y} {G : VRep Z} (u : X ⟶ Y) (v : Y ⟶ Z)
    (e : E ≅ F.pull u) (f : F ≅ G.pull v) :
    E ≅ G.pull (u ≫ v) :=
  e ≪≫ pullIso f u

namespace Gen

/-!
The spaces `space L I` over X classify generating tuples of L indexed by I.
Really we only need existence of lifts. This is in a family;
for example over the entire category of lines via `VR.taut`.

We give the construction for arbitrary bundles L where possible,
requiring rank one for some properties. Strict with pre.
-/

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X Y : C ⥤ QP ℚ} (L : VRep X) (I : Type) [Finite I]

open Functor
namespace Concrete
abbrev pair := (free X I).prod L
abbrev left := inl (free X I) L
abbrev right := inr (free X I) L

/-- This chooses a generating tuple of a line L. -/
@[instance_reducible]
def space : C ⥤ QP ℚ := Ret.space (right L I) (left L I)

def ι : space L I ⟶ (pair L I).P :=
  Ret.ι _ _

def π : space L I ⟶ X :=
  Ret.π _ _

abbrev line : VRep (space L I) :=
  (pair L I).hyper.pull (ι L I)

def tuple : free (space L I) I ⟶ line L I :=
  Ret.second _ _

def normalize : L.pull (π L I) ⟶ line L I :=
  Ret.first _ _

theorem line_rank : (line L I).Rank 1 :=
  (pair L I).hyper_rank.pull _

theorem tuple_surj : Surj (tuple L I) :=
  fun i => (Ret.surj _ _ i).2

/-- Map to projective space. -/
def classify : space L I ⟶ psBase C I :=
  psLift (line_rank L I) (tuple_surj L I)

theorem shows : PsShows (tuple L I) (classify L I) :=
  psLift_shows _ _

theorem iso_normalize (l : L.Rank 1) : IsIso (normalize L I) :=
  Ret.iso_first _ _ l

/-- L identifies with the pulled hyperplane. -/
def iso (l : L.Rank 1) :
    L.pull (π L I) ≅ (psHyper C I).pull (classify L I) :=
  letI := iso_normalize L I l
  asIso (normalize L I) ≪≫ (shows L I).iso (tuple_surj L I)

theorem locallyProd (l : L.Rank 1) (i) :
    QP.LocallyProd ((π L I).app i) (VB.punctured I) :=
  VB.Ret.gen_locallyProd (l i) ((pair L I).classifies i)


/-- A projective presentation of the line gives a map to Gen.
(The iso hypothesis implies rank one on the source;
no global rank hypothesis needed.) -/
theorem lift (u : Y ⟶ X) (v : Y ⟶ psBase C I)
    (e : L.pull u ≅ (psHyper C I).pull v) :
    ∃ g, g ≫ π L I = u ∧ g ≫ classify L I = v := by
  let q := (psQuot C I).pull v
  let t : (pair L I).pull u ⟶ _ := prodDesc q e.hom
  have ta : (right L I).pull u ≫ t = e.hom := inr_prodDesc ..
  have tb : (left L I).pull u ≫ t = q := inl_prodDesc ..
  refine Ret.lift_ps (right L I) (left L I) (shows L I) u t
    ((ps_rank C I).pull v) (ta.symm ▸ surj _) (tb.symm ▸ (ps_surj C I).pull v) ?_
  rw [tb]
  exact fun _ => VB.Carries.refl _

end Concrete

/-! Freeze the atlas over the category of all lines. Thus the exported
functor and natural transformations compare cheaply with pre. -/

variable {B Z : QP ℚ}

structure Blueprint (L : VRep X) (H : VB B) (Z : QP ℚ) where
  space : C ⥤ QP ℚ
  π : space ⟶ X
  classify : space ⟶ (const C).obj B
  iso : L.pull π ≅ (fixed C H).pull classify
  loc (i) : QP.LocallyProd (π.app i) Z

@[instance_reducible]
def Blueprint.pre {L : VRep X} {H : VB B} (T : Blueprint L H Z)
    (K : D ⥤ C) : Blueprint (L.pre K) H Z where
  space := K ⋙ T.space
  π := whiskerLeft K T.π
  classify := whiskerLeft K T.classify
  iso := preIso T.iso K
  loc i := T.loc (K.obj i)

abbrev Template := Blueprint L (VB.psHyper I) (VB.punctured I)

def concrete : Template (VR.taut 1) I where
  space := Concrete.space (VR.taut 1) I
  π := Concrete.π _ _
  classify := Concrete.classify _ _
  iso := Concrete.iso _ _ (VR.rank_taut 1)
  loc := Concrete.locallyProd _ _ (VR.rank_taut 1)

opaque sealedGen : {T // T = concrete I} := ⟨_,rfl⟩

namespace Template

def Lifts (T : Template L I) : Prop :=
  ∀ {Y} (u : Y ⟶ X) (v : Y ⟶ psBase C I)
    (_ : L.pull u ≅ (psHyper C I).pull v),
    ∃ g, g ≫ T.π = u ∧ g ≫ T.classify = v

theorem lifts_sealedGen (K : C ⥤ VR 1) :
    Lifts _ I ((sealedGen I).val.pre K) := by
  rw [(sealedGen I).property]
  intro Y u v e
  exact Concrete.lift _ I u v e

end Template

end Gen
namespace Gen

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X Y : C ⥤ QP ℚ} (L : VRep X) (l : L.Rank 1) (I : Type) [Finite I]

def template (L : VRep X) (l : L.Rank 1) (I : Type) [Finite I] :
    Template L I :=
  (sealedGen I).val.pre (L.lift l)

/-- Family of generating tuples of the line. -/
@[instance_reducible]
def space (L : VRep X) (l : L.Rank 1) (I : Type) [Finite I] : C ⥤ QP ℚ :=
  (template L l I).space

def π : space L l I ⟶ X :=
  (template L l I).π

def classify : space L l I ⟶ psBase C I :=
  (template L l I).classify

def iso :
    L.pull (π L l I) ≅ (psHyper C I).pull (classify L l I) :=
  (template L l I).iso

theorem locallyProd (i) : QP.LocallyProd ((π L l I).app i) (VB.punctured I) :=
  (template L l I).loc i

theorem lift (u : Y ⟶ X) (v : Y ⟶ psBase C I)
    (e : L.pull u ≅ (psHyper C I).pull v) :
    ∃ g, g ≫ π L l I = u ∧ g ≫ classify L l I = v :=
  Template.lifts_sealedGen I (L.lift l) u v e

variable (J : Type) [Finite J]

theorem extend (e : I ↪ J) :
    ∃ g : space L l I ⟶ space L l J,
      g ≫ π L l J = π L l I ∧
      g ≫ classify L l J = classify L l I ≫ (Functor.const C).map (QP.psExtend ℚ e) :=
  lift L l J (π L l I) (classify L l I ≫ (Functor.const C).map (QP.psExtend ℚ e))
    (chainIso (classify L l I) ((Functor.const C).map (QP.psExtend ℚ e))
      (iso L l I) (psExtendIso e).symm)

variable (K : D ⥤ C)
open Functor

theorem pre_space :
    space (L.pre K) (l.pre K) I = K ⋙ space L l I := rfl

theorem pre_π :
    π (L.pre K) (l.pre K) I = whiskerLeft K (π L l I) := rfl

theorem pre_classify :
    classify (L.pre K) (l.pre K) I = whiskerLeft K (classify L l I) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Gen
