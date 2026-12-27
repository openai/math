module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-! # Rigs on the abelian envelope -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4

open P2

universe h

variable {P Q C D : Type*} [Category.{h} P] [Category.{h} Q]
variable [Category* C] [Category* D] [Preadditive P] [Preadditive Q]
variable {F : Obj P ⥤ C}

lemma injective_map_represented [(reps P ⋙ F).Faithful]
    {X Y : Obj P} (hx : (reps P).essImage X) (hy : (reps P).essImage Y) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  obtain ⟨X', ⟨e⟩⟩ := hx
  obtain ⟨Y', ⟨e'⟩⟩ := hy
  intro f g h
  obtain ⟨k, hk⟩ := (reps P).map_surjective (e.hom ≫ f ≫ e'.inv)
  obtain ⟨l, hl⟩ := (reps P).map_surjective (e.hom ≫ g ≫ e'.inv)
  rw [← cancel_mono e'.inv, ← cancel_epi e.hom, ← hk, ← hl]
  exact congrArg _ ((reps P ⋙ F).map_injective (by simp [hk, hl, h]))

namespace Rig

variable {a b : C} {u : Rig F a} {v : Rig F b} {f : a ⟶ b}

/-- The source representative of a sensed object is representable. -/
abbrev Represented (u : Rig F a) : Prop := (reps P).essImage u.rep

lemma represented_post (x : Rig (reps P ⋙ F) a) : x.post.Represented :=
  ⟨_, ⟨.refl _⟩⟩

/-- Choose an actual representative in the ground category. -/
def extract (u : Rig F a) (h : u.Represented) : Rig (reps P ⋙ F) a :=
  u.pre (Classical.choice h.choose_spec)

def extractIso (u : Rig F a) (h : u.Represented) :
    (reps P).obj (u.extract h).rep ≅ u.rep :=
  Classical.choice h.choose_spec

variable (hu : u.Represented) (hv : v.Represented)

lemma lIso_extract : (u.extract hu).post.LIso u (.refl _) :=
  u.lIso_pre_post _

lemma lift_extract_iff :
    (u.extract hu).Lift (v.extract hv) f ↔ u.Lift v f := by
  rw [← lift_post_iff]
  exact ⟨fun h => h.replace (lIso_extract hu) (lIso_extract hv),
    fun h => h.replace (lIso_extract hu).symm (lIso_extract hv).symm⟩

lemma lsm_extract_iff :
    (u.extract hu).LSM (v.extract hv) f ↔ u.LSM v f := by
  rw [← lsm_post_iff]
  exact ⟨fun h => h.replace (lIso_extract hu) (lIso_extract hv),
    fun h => h.replace (lIso_extract hu).symm (lIso_extract hv).symm⟩

lemma lse_extract_iff :
    (u.extract hu).LSE (v.extract hv) f ↔ u.LSE v f := by
  rw [← lse_post_iff]
  exact ⟨fun h => h.replace (lIso_extract hu) (lIso_extract hv),
    fun h => h.replace (lIso_extract hu).symm (lIso_extract hv).symm⟩

include hu hv in lemma Represented.ap_injective [(reps P ⋙ F).Faithful] :
    Function.Injective (u.ap v) :=
  u.ap_injective_of _ (injective_map_represented hu hv)

section change
variable {F' : Obj Q ⥤ D} {G : P ⥤ Q} [G.Additive] {H : C ⥤ D}
    (sq : Obj.change G ⋙ F' ≅ F ⋙ H)

lemma Represented.push (h : u.Represented) : (u.push sq).Represented := by
  obtain ⟨x, ⟨e⟩⟩ := h
  exact ⟨G.obj x, ⟨(Obj.change G).mapIso e⟩⟩

/-- The same comparison square on the ground categories. -/
def repSquare : G ⋙ reps Q ⋙ F' ≅ (reps P ⋙ F) ⋙ H :=
  Functor.isoWhiskerLeft (reps P) sq

lemma push_post (x : Rig (reps P ⋙ F) a) :
    (x.post.push sq) = (x.push (repSquare sq)).post := rfl

lemma lIso_push_extract :
    ((u.extract hu).push (repSquare sq)).LIso
      ((u.push sq).extract (hu.push sq)) (.refl _) := by
  rw [← lIso_post_iff, ← push_post]
  have h := (lIso_extract hu).push sq
  rw [Functor.mapIso_refl] at h
  simpa using h.trans (lIso_extract (hu.push sq)).symm

end change

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
