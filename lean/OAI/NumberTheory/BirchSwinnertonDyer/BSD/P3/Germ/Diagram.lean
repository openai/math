module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Taking germs of diagrams on disks

For a diagram on all charts, take its "germ" on a closed disk as the
filtered colimit over all sufficiently enlarged charts.
These colimits are exact when the target has exact filtered colimits.
-/

@[expose] public section
noncomputable section
universe u v

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Germ
variable {C : Type u} [Category.{v} C]
  {B D E : Disk} {P Q : Idx}

namespace Idx

theorem cases_hom {motive : (P Q : Idx) → (P ⟶ Q) → Prop}
    (refl : ∀ P, motive P P (𝟙 P))
    (step : ∀ P Q (h : P.Steps Q), motive P Q (homOfLE h.le))
    (P Q : Idx) (f : P ⟶ Q) : motive P Q f :=
  match le_iff.mp f.le with
  | .inl e => by subst Q; exact refl _
  | .inr h => step _ _ h

section
variable (V : Idx → C) (step : ∀ {P Q : Idx}, P.Steps Q → (V P ⟶ V Q))

open Classical in
def map {P Q : Idx} (f : P ⟶ Q) : V P ⟶ V Q :=
  if e : P = Q then eqToHom (congrArg _ e) else step ((le_iff.mp f.le).resolve_left e)

private lemma map_step (h : P.Steps Q) : map V step (homOfLE h.le) = step h := by
  have ne : P ≠ Q := fun e => by subst Q; exact not_over P h.1
  simp [map, ne]

variable (comp : ∀ {P Q R : Idx} (h : P.Steps Q) (k : Q.Steps R),
    step h ≫ step k = step (h.trans k))

/-- Build a diagram by supplying the map only for strict transitions. -/
@[instance_reducible]
def diagram : Idx ⥤ C where
  obj := V
  map := map V step
  map_id := by simp [map]
  map_comp := by
    intro P Q R f g
    have mid A : map V step (𝟙 A) = 𝟙 _ := by simp [map]
    rcases le_iff.mp f.le with rfl|h
    · rw [show f = 𝟙 P from rfl, mid]; simp
    rcases le_iff.mp g.le with rfl|k
    · rw [show g = 𝟙 Q from rfl, mid]; simp
    exact Eq.trans (map_step V step (h.trans k)) (by
      rw [← comp h k, ← map_step V step h, ← map_step V step k]
      rfl)

@[simp] lemma diagram_obj (P : Idx) : (diagram V step comp).obj P = V P := rfl
lemma diagram_map (h : P.Steps Q) :
    (diagram V step comp).map (homOfLE h.le) = step h := map_step V step h

end

lemma naturality {F H : Idx ⥤ C} (a : ∀ P, F.obj P ⟶ H.obj P)
    (h : ∀ P Q (s : P.Steps Q),
      F.map (homOfLE s.le) ≫ a Q = a P ≫ H.map (homOfLE s.le)) :
    ∀ P Q (f : P ⟶ Q), F.map f ≫ a Q = a P ≫ H.map f :=
  cases_hom (by simp) h

end Idx

abbrev Charts.incl (B : Disk) : Charts B ⥤ Idx where
  obj P := P.1
  map f := homOfLE f.le

variable [HasColimitsOfSize.{0,0} C] {F H : Idx ⥤ C} {X : C}

/-- The germ of a diagram. -/
@[instance_reducible]
def Germs (B : Disk) : (Idx ⥤ C) ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (Charts.incl B) ⋙ colim

namespace Germs

instance : PreservesFiniteColimits (Germs B (C := C)) := by
  unfold Germs
  infer_instance

instance [HasFiniteLimits C] [AB5OfSize.{0,0} C] :
    PreservesFiniteLimits (Germs B (C := C)) := by
  unfold Germs
  infer_instance

def cocone (B : Disk) (F : Idx ⥤ C) : Cocone (Charts.incl B ⋙ F) :=
  colimit.cocone _

def isColimit (B : Disk) (F : Idx ⥤ C) : IsColimit (cocone B F) := colimit.isColimit _

/-- Inclusion to germs. -/
def ι (h : P.Over B) (F : Idx ⥤ C) : F.obj P ⟶ (Germs B).obj F :=
  colimit.ι (Charts.incl B ⋙ F) ⟨P,h⟩

@[reassoc] lemma ι_map (h : P.Over B) (a : F ⟶ H) :
    ι h F ≫ (Germs B).map a = a.app P ≫ ι h H := by
  exact colimit.ι_map (Functor.whiskerLeft (Charts.incl B) a) ⟨P,h⟩

@[reassoc] lemma w (F : Idx ⥤ C) (hP : P.Over B) (hQ : Q.Over B) (f : P ⟶ Q) :
    F.map f ≫ ι hQ F = ι hP F :=
  colimit.w (Charts.incl B ⋙ F) (show (⟨P,hP⟩ : Charts B) ⟶ ⟨Q,hQ⟩ from homOfLE f.le)

lemma hom_ext {f g : (Germs B).obj F ⟶ X}
    (h : ∀ (P : Idx) (hp : P.Over B), ι hp F ≫ f = ι hp F ≫ g) :
    f = g :=
  (isColimit B F).hom_ext fun P => h _ P.2

instance [Preadditive C] : (Germs B (C := C)).Additive where
  map_add := by intros; apply hom_ext; simp [ι_map]

section
variable (f : ∀ (P : Idx), P.Over B → (F.obj P ⟶ X))
  (hf : ∀ P Q hp hq (r : P ⟶ Q), F.map r ≫ f Q hq = f P hp)
include hf

def mkCocone : Cocone (Charts.incl B ⋙ F) where
  pt := X
  ι := {
    app P := f _ P.2
    naturality P Q r :=
      (hf P Q P.2 Q.2 ((Charts.incl B).map r)).trans (Category.comp_id _).symm
  }

def desc : (Germs B).obj F ⟶ X := (isColimit B F).desc (mkCocone f hf)

@[reassoc] lemma ι_desc (hp : P.Over B) : ι hp F ≫ desc f hf = f P hp :=
  (isColimit B F).fac (mkCocone f hf) ⟨P,hp⟩

end

def resMap (h : B ≤ D) (F : Idx ⥤ C) : (Germs D).obj F ⟶ (Germs B).obj F :=
  desc (fun _ hp => ι (hp.mono h) F) (fun _ _ _ _ r => w F _ _ r)

@[reassoc] lemma ι_resMap (hp : P.Over D) (h : B ≤ D) (F : Idx ⥤ C) :
    ι hp F ≫ resMap h F = ι (hp.mono h) F := ι_desc ..

/-- Restrict germs. -/
def res (h : B ≤ D) : Germs D ⟶ Germs B (C := C) where
  app F := resMap h F
  naturality _ _ _ := by
    apply hom_ext
    simp [ι_map_assoc, ι_resMap, ι_resMap_assoc, ι_map]

@[reassoc] lemma ι_res (hp : P.Over D) (h : B ≤ D) (F : Idx ⥤ C) :
    ι hp F ≫ (res h).app F = ι (hp.mono h) F := ι_resMap hp h F

@[simp] lemma res_refl (B : Disk) : res (B := B) le_rfl = 𝟙 (Germs B (C := C)) := by
  ext F; apply hom_ext; simp [ι_res]

@[reassoc] lemma res_res (h : B ≤ D) (k : D ≤ E) :
    res k ≫ res h = res (h.trans k) (C := C) := by
  ext F; apply hom_ext; simp [ι_res_assoc, ι_res]

/-- Make an arrow to germs via any enlarged disk. -/
def glue (B : Disk) (f : ∀ P, X ⟶ F.obj P) : X ⟶ (Germs B).obj F :=
  let P := Classical.arbitrary (Charts B)
  f P ≫ ι P.2 F

lemma glue_eq (hp : P.Over B) (f : ∀ P, X ⟶ F.obj P)
    (h : ∀ P Q (r : P ⟶ Q), f P ≫ F.map r = f Q) :
    glue B f = f P ≫ ι hp F := by
  let Q := Classical.arbitrary (Charts B)
  change f Q ≫ ι Q.2 F = _
  obtain ⟨R,h₁,h₂⟩ := exists_ge_ge Q ⟨P,hp⟩
  rw [← w F Q.2 R.2 (homOfLE h₁), ← w F hp R.2 (homOfLE h₂),
    ← Category.assoc, h, ← Category.assoc (f P), h]

lemma mono_map [Abelian C] [AB5OfSize.{0,0} C] (a : F ⟶ H)
    (h : ∀ P (hp : P.Over B), ∃ b, a.app P ≫ b = ι hp F) :
    Mono ((Germs B).map a) := by
  apply Preadditive.mono_of_kernel_zero
  rw [← cancel_epi (kernelComparison a (Germs B)), kernelComparison_comp_ι, comp_zero]
  apply hom_ext
  intro P hp
  obtain ⟨b,hb⟩ := h P hp
  rw [ι_map, ← hb, comp_zero, ← Category.assoc, ← NatTrans.comp_app, kernel.condition]
  simp

/-- To check a map is invertible on germs, we can give a stage-by-stage inverse
with values in the final germ. -/
lemma iso_map [Abelian C] [AB5OfSize.{0,0} C] (a : F ⟶ H)
    (h : ∀ P (hp : P.Over B),
        ∃ b, a.app P ≫ b = ι hp F ∧ b ≫ (Germs B).map a = ι hp H) :
    IsIso ((Germs B).map a) := by
  rw [isIso_iff_mono_and_epi]
  constructor
  · apply mono_map
    intro P hp
    obtain ⟨b,hb,_⟩ := h P hp
    exact ⟨b,hb⟩
  · constructor
    intro Y f g eq
    apply hom_ext
    intro P hp
    obtain ⟨b,_,hb⟩ := h P hp
    rw [← hb, Category.assoc, Category.assoc, eq]

end Germs
end BSD.P3.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
