module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoundPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Elements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMap
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Sound of literal depth matrices; Laurent spaces

The actual object (in an abelian category) associated to a depth sequence
is characterized by all its literal columns (bounded generalized elements).
In particular, this identifies the sound of Band.LA with Band.L via
a choice of coordinates.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.Depth DSeq BSD.SharedCat
open scoped ERankMetric
namespace BSD.P4.Sound
open Wide

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]
  {U U' : C}

section
variable {X Y Z : DSeq C}

omit [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C] in
lemma quiet_literal (f : X ⟶ Y) : Quiet f.mat where
  low k _ _ :=
    let ⟨_,h⟩ := f.literal.fwd k
    ⟨_, soft_zero _ fun _ _ => h.eq_zero⟩
  high l _ _ :=
    let ⟨_,h⟩ := f.literal.bwd l
    ⟨_, soft_zero _ fun _ _ => h.eq_zero⟩

def drum (f : X ⟶ Y) : tape X ⟶ tape Y :=
  play _ (quiet_literal f)

lemma plays_drum (f : X ⟶ Y) : Plays f.mat (drum f) := plays_play ..

@[simp] lemma drum_id (X : DSeq C) : drum (𝟙 X) = 𝟙 _ :=
  (plays_drum _).unique (.id X)

@[reassoc (attr := simp)] lemma drum_drum (f : X ⟶ Y) (g : Y ⟶ Z) :
    drum f ≫ drum g = drum (f ≫ g) :=
  play_play _ _ _ (f.hasSum g)

lemma drum_add (f g : X ⟶ Y) : drum (f+g) = drum f + drum g :=
  (plays_drum _).unique ((plays_drum f).add (plays_drum g))

@[reassoc] lemma drum_diag {S : Shape} {a b : S.ι → C} (u : ∀ i, a i ⟶ b i) :
    drum (DSeq.diag u) = scale u := by
  refine (plays_drum _).unique ⟨sane_scale u,?_⟩
  intro i j
  rw [scale_pin]
  by_cases h : i = j
  · subst i; simp
  · rw [pin_pin_ne_assoc ⟨S,a⟩ (Ne.symm h), diag_ne u h, zero_comp]

/-- Realization of literal columns. -/
def beat (x : core U ⟶ X) : U ⟶ tape X :=
  inPin (core U) () ≫ drum x

@[reassoc (attr := simp)] lemma beat_pin (x : core U ⟶ X) (i : X.ι) :
    beat x ≫ outPin X i = x i () := by
  rw [beat, Category.assoc, (plays_drum x).entry]

@[reassoc (attr := simp)] lemma beat_pre (u : U' ⟶ U) (x : core U ⟶ X) :
    beat (coreMap u ≫ x) = u ≫ beat x := by apply pin_ext; simp

@[reassoc (attr := simp)] lemma beat_drum (x : core U ⟶ X) (f : X ⟶ Y) :
    beat x ≫ drum f = beat (x ≫ f) := by rw [beat, Category.assoc, drum_drum, beat]

@[reassoc (attr := simp)] lemma beat_id (U : C) :
    beat (𝟙 (core U)) = inPin (core U) () := by rw [beat, drum_id, Category.comp_id]

lemma beat_injective : Function.Injective (beat (U := U) (X := X)) := by
  intro x y h
  apply col_ext
  intro i
  rw [← beat_pin, ← beat_pin, h]

/-- The universal column of depth k. -/
def baton (X : DSeq C) (k : ℤ) : core (comb X k) ⟶ X :=
  X.col (tooth X k) ⟨k,fun _ h => not_lt.mp (fun l => h (tooth_zero _ l))⟩

-- Keep section hypotheses here for API uniformity and stability.
omit [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C] in
lemma baton_allows [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]
    (X : DSeq C) (k : ℤ) : (baton X k).Allows 0 k :=
  fun _ _ h _ => not_lt.mp fun l => h (tooth_zero _ l)

@[reassoc (attr := simp)] lemma beat_baton (X : DSeq C) (k : ℤ) :
    beat (baton X k) = combι X k := by apply pin_ext; simp [baton]

lemma beat_ext {f g : tape X ⟶ U'} (h : ∀ {U : C} (x : core U ⟶ X),
    beat x ≫ f = beat x ≫ g) : f = g :=
  tape_ext X fun k => by rw [← beat_baton, h]

@[reassoc] lemma beat_above {x : core U ⟶ X} {k : ℤ} (hx : x.Allows 0 k) :
    beat x ≫ above X k = beat x := by
  apply pin_ext; intro i
  rw [Category.assoc, above_pin]
  split
  · rfl
  · rw [comp_zero, beat_pin, hx.eq_zero le_rfl (not_le.mp ‹_›)]

lemma exists_baton (x : core U ⟶ X) :
    ∃ k, ∃ u : U ⟶ comb X k, coreMap u ≫ baton X k = x := by
  obtain ⟨k,h⟩ := x.literal.fwd 0
  refine ⟨k, beat x ≫ combπ X k, beat_injective ?_⟩
  rw [beat_pre, beat_baton, Category.assoc, ← above, beat_above h]

lemma beat_desc {T : C} (s : ∀ {U : C}, (core U ⟶ X) → (U ⟶ T))
    (h : ∀ {U U' : C} (x : core U ⟶ X) (u : U' ⟶ U), s (coreMap u ≫ x) = u ≫ s x) :
    ∃ f : tape X ⟶ T, ∀ {U : C} (x : core U ⟶ X), beat x ≫ f = s x := by
  refine ⟨tapeDesc X (fun k => s (baton X k)) ?_, ?_⟩
  · intro _ _ e
    rw [← h]; congr 1
    apply beat_injective
    simp
  intro U x
  obtain ⟨_,u,rfl⟩ := exists_baton x
  rw [h, beat_pre, beat_baton, Category.assoc, combι_desc]

attribute [local instance] IsFiltered.isConnected in
lemma beat_mono {T : C} (f : tape X ⟶ T)
    (h : ∀ {U : C} {x y : core U ⟶ X}, beat x ≫ f = beat y ≫ f → x = y) : Mono f := by
  refine (tapeColimit X).mono_of_mono_comp f (fun k => ?_)
  change Mono (combι X k.unop ≫ f)
  constructor
  intro _ u v e
  rw [← beat_baton, ← beat_pre_assoc, ← beat_pre_assoc] at e
  simpa using congrArg (fun z => beat z ≫ combπ X k.unop) (h e)

end

open Band

variable {X Y : Band C} (c : X.Coords) (d : Y.Coords)

private lemma la_exists :
    ∃ f : tape X.LA ⟶ X.L, ∀ {U : C} (x : core U ⟶ X.LA),
      beat x ≫ f = (c.col.symm x).toLaurent :=
  beat_desc _ (fun _ _ => by rw [c.col_symm_comp, Local.pre_toLaurent])

private def laMap : tape X.LA ⟶ X.L := (la_exists c).choose

@[reassoc] private lemma la_map (x : core U ⟶ X.LA) :
    beat x ≫ laMap c = (c.col.symm x).toLaurent := (la_exists c).choose_spec _

private lemma la_iso : IsIso (laMap c) := by
  have m : Mono (laMap c) := by
    refine beat_mono _ ?_
    intro _ x y h
    rw [la_map, la_map] at h
    exact c.col.symm.injective (Local.toLaurent_injective h)
  have e : Epi (laMap c) := by
    constructor; intro _ f g h
    apply laur_ext; intro k
    simpa [la_map_assoc] using beat (c.col (Local.ofJet (𝟙 (X.J k)))) ≫= h
  exact isIso_of_mono_of_epi _

/-- Identification of Laurent spaces. -/
def la : tape X.LA ≅ X.L :=
  letI := la_iso c
  asIso (laMap c)

@[reassoc] lemma beat_la (x : core U ⟶ X.LA) :
    beat x ≫ (la c).hom = (c.col.symm x).toLaurent := la_map ..

@[reassoc] lemma col_la (x : X.Local U) :
    beat (c.col x) ≫ (la c).hom = x.toLaurent := by
  rw [beat_la, AddEquiv.symm_apply_apply]

@[reassoc] lemma drum_la (m : X ⟶ Y) :
    drum (m.laurent c d) ≫ (la d).hom = (la c).hom ≫ m.mapL := by
  apply beat_ext
  intro _ x
  rw [beat_drum_assoc, beat_la, Hom.col_symm_laurent, Local.map_toLaurent, beat_la_assoc]

lemma above_la (k : ℤ) :
    imageSubobject (above X.LA k ≫ (la c).hom) = X.depth k := by
  apply le_antisymm
  · rw [Subobject.image_le_iff, above, Category.assoc]
    apply Subobject.factors_of_factors_right
    rw [← beat_baton, beat_la, ← Local.depth_iff,
      c.col_symm_depth]
    exact baton_allows ..
  · have h := imageSubobject_comp_le (beat (c.col (Local.ofJet (𝟙 (X.J k)))))
      (above X.LA k ≫ (la c).hom)
    rw [beat_above_assoc (c.col_allows.mpr (Local.ofJet_depth _)), col_la,
      Local.ofJet_toLaurent, Category.id_comp] at h
    exact h

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
