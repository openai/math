module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base

/-!
# Invariance under change of recurrence window

Work in an additive category with complex scalars, then pass through
any additive realization in an abelian category with limits. Given:

* a functor with values in paired complexes;
* recurrence data implementing this on lanes (in fixed window),
  satisfying the algebraic laws and split shrinking;
* coefficient maps witnessing naturality;

we may compute paired cohomology instead from formal faces of the
restricted system, at any common smaller positive span.
This is natural (also with complex scalars).

This will be used to compare fleets with different spans.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory Limits P3.Paired P3.Stars SharedCat

namespace Slice.Completion

variable {C : Type*} [Category* C] [Preadditive C]
variable {ι : Type} {B : Base ι Unit} {p q : Aster ι Unit → Prop}
variable {X Y : Slice p C} {l : X.Laws} {m : Y.Laws}
variable (F : Completion l) (G : Completion m)
variable (dp : Domain B p) (dq : Domain B q) (le : q ≤ p)

lemma restrict_morph (f : X ⟶ Y) :
    (F.restrict dp dq le).morph (G.restrict dp dq le) (f.restrict le) =
      F.morph G f := by
  ext I
  refine (G.restrict dp dq le).eval_ext fun a h => ?_
  rw [morph_eval]
  exact (F.morph_eval G f (a.incl le) h.ge).symm

@[instance_reducible]
def shift (F' : Completion l) : F.diagram ≅ F'.diagram where
  hom := F.morph F' (𝟙 _)
  inv := F'.morph F (𝟙 _)
  hom_inv_id := by rw [← morph_comp,Category.id_comp,morph_id]
  inv_hom_id := by rw [← morph_comp,Category.id_comp,morph_id]

@[reassoc]
lemma shift_naturality (F' : Completion l) (G' : Completion m) (f : X ⟶ Y) :
    F.morph G f ≫ (G.shift G').hom = (F.shift F').hom ≫ F'.morph G' f := by
  dsimp only [shift]
  rw [← morph_comp,← morph_comp,Category.id_comp,Category.comp_id]

end Slice.Completion

namespace Rope

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
    {P : Config} {X Y : Sys P C} {R S : ℤ → C}
    {L : Lines X R} {M : Lines Y S}
    {f : X ⟶ Y} {g : ∀ n, R n ⟶ S n}

lemma Lines.Inter.after (h : L.Inter M f g) (H : C ⥤ D) :
    (L.map H).Inter (M.map H) (f.map H) (fun n => H.map (g n)) where
  give n i := by
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp,← H.map_comp,h.give]
  take n i := by
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp,← H.map_comp,h.take]

variable [Preadditive C] [Linear ℂ C]

@[instance_reducible]
def Sys.Hom.scale (f : X ⟶ Y) (z : ℂ) : X ⟶ Y where
  app a := z • f.app a
  naturality e := by rw [Linear.comp_smul,Linear.smul_comp,f.naturality]

lemma Lines.Inter.scale (h : L.Inter M f g) (z : ℂ) :
    L.Inter M (f.scale z) (fun n => z • g n) where
  give n i := by
    change _ = (z • _) ≫ _
    rw [Linear.comp_smul,Linear.smul_comp,h.give]
  take n i := by
    change _ ≫ (z • _) = _
    rw [Linear.comp_smul,Linear.smul_comp,h.take]

end Rope
open Rope
namespace OpenPort

variable {p : Aster ℕ Unit → Prop} {A : Type*} [Category* A]
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]

/-- Underlying small-span system and coefficient arrows (in the realization). -/
structure Wake (p : Aster ℕ Unit → Prop) (A D : Type*) [Category* A]
    [Category* D] [Preadditive D] where
  system : A → Slice p D
  laws (x) : (system x).Laws
  way {x y} (z : ℂ) (f : x ⟶ y) : system x ⟶ system y

abbrev Wake.Face (W : Wake p A D) (x : A) := Slice.Completion (W.laws x)

abbrev cubeHV (D : Type*) [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D] (n : ℤ) :
    (Finset ℕ ⥤ D) ⥤ D :=
  (cube ℕ).cochainFunctor ⋙ HomologicalComplex.homologyFunctor D _ n

/-- Natural comparison of one recurrence with the cube model. -/
structure FromFace (W : Wake p A D) (M : A ⥤ Pair C ℤ) (H : C ⥤ D) [H.Additive] (n : ℤ) where
  iso (x : A) (F : W.Face x) : (cubeHV D n).obj F.diagram ≅ (coho H n).obj (M.obj x)
  natural {x y} (F : W.Face x) (G : W.Face y) (z : ℂ) (f : x ⟶ y) :
    (cubeHV D n).map (F.morph G (W.way z f)) ≫ (iso y G).hom =
      (iso x F).hom ≫ (coho H n).map (z • M.map f)

def FromFace.compare {W : Wake p A D} (d : Domain base p) {M N : A ⥤ Pair C ℤ}
    {H : C ⥤ D} [H.Additive] {n : ℤ} (h : FromFace W M H n) (k : FromFace W N H n) :
    View (coho H n) M N := by
  let F (x : A) : W.Face x := FaceLimit.chosen d (W.laws x).subdivision
  refine ⟨fun x => (h.iso x (F x)).symm ≪≫ k.iso x (F x), ?_⟩
  intro x y z f
  apply (cancel_epi (h.iso x (F x)).hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,← h.natural (F x) (F y),Category.assoc,Iso.hom_inv_id_assoc,k.natural]

section
variable {q : Aster ℕ Unit → Prop} {W : Wake p A D}
    (dp : Domain base p) (dq : Domain base q) (le : q ≤ p)

/-- Underlying system restricted. -/
@[instance_reducible]
def Wake.restrict (W : Wake p A D) (le : q ≤ p) : Wake q A D where
  system x := (W.system x).restrict le
  laws x := (W.laws x).restrict le
  way z f := (W.way z f).restrict le

variable {M : A ⥤ Pair C ℤ} {H : C ⥤ D} [H.Additive] {n : ℤ}

def FromFace.restrict (h : FromFace W M H n) : FromFace (W.restrict le) M H n := by
  let U (x : A) : W.Face x := FaceLimit.chosen dp (W.laws x).subdivision
  let V (x : A) : (W.restrict le).Face x := (U x).restrict dp dq le
  refine ⟨fun x F => (cubeHV D n).mapIso (F.shift (V x)) ≪≫ h.iso x (U x), ?_⟩
  intro x y F G z f
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  have e : (V x).morph (V y) ((W.restrict le).way z f) = (U x).morph (U y) (W.way z f) :=
    Slice.Completion.restrict_morph ..
  rw [← Category.assoc,← Functor.map_comp,F.shift_naturality _ (V x) (V y),
    Functor.map_comp,Category.assoc,e]
  exact congrArg ((cubeHV D n).map (F.shift (V x)).hom ≫ ·)
    (h.natural (U x) (U y) z f)

end

/-- A paired functor is implemented by recurrence. -/
structure Muster (P : Config) (M : A ⥤ Pair C ℤ) where
  sys : A → Sys P C
  laws (x) : (sys x).Laws
  split (x) : (sys x).Split
  lines (x) : Lines (sys x) (M.obj x).R
  realizes (x) : (program P).Realizes (M.obj x) (lines x)
  op {x y} (f : x ⟶ y) : sys x ⟶ sys y
  inter {x y} (f : x ⟶ y) : (lines x).Inter (lines y) (op f) (M.map f).f

namespace Muster
variable {P : Config} {M : A ⥤ Pair C ℤ}
    (m : Muster P M) (H : C ⥤ D) [H.Additive]

@[instance_reducible]
def wake : Wake (short P) A D where
  system x := ((m.sys x).map H).toSlice
  laws x := ((m.laws x).map H).toLaws
  way z f := (((m.op f).scale z).map H).slice

omit [Linear ℂ C] in
lemma prediction {x} (F : Expansion ((m.laws x).map H)) :
    (program P).Prediction F ((M.obj x).map H) ((m.lines x).map H) (std _) :=
  (program_correct F (F.epic_of_split ((m.split x).map H))).prediction ((m.realizes x).map H) _

open HomologicalComplex

def fromFace (n : ℤ) : FromFace (m.wake H) M H n where
  iso _ F := by
    let e := asIso (homologyMap (m.prediction H F).projection n)
    exact e
  natural F G z f := by
    have e := congrArg (fun r => homologyMap r n)
      ((m.prediction H F).naturality (m.prediction H G) (Pair.mapHom H (z • M.map f))
        (((m.inter f).scale z).after H))
    rw [homologyMap_comp,homologyMap_comp] at e
    exact e.symm

end Muster
end OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
