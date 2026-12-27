module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory

variable {s : Setting} {q : Motif} {X Z : Scene s} {B : Chest s}
  {U : Set s.Cloud} {V : Set s.k.Sky} {i j c d : ℝ}

/-- Arrangement for a reading. -/
structure Passage (Z X : Scene s) (B : Chest s) (U : Set s.Cloud) : Prop where
  v : Z.Inc X
  b : Z.Inc B.scene
  face : Z.face = X.face
  meas : MeasurableSet U
  redundant : Redundant X B U

lemma Redundant.passage (r : Redundant X B U) (u : MeasurableSet U) :
    ∃ D : Chest s, D ≤ B ∧ Passage D.scene X B U := by
  obtain ⟨D,f,i,p⟩ := X.deeper_pair r.face.symm
  exact ⟨D,i,p,Chest.inc i,f,u,r⟩

namespace Passage

variable (t : Passage Z X B U) (A : Blank X q) (C : Blank B.scene q)

include t in
lemma box : Z.face = B.face := t.face.trans t.redundant.face

abbrev top (t : Passage Z X B U) (A : Blank X q) : Blank Z q :=
  Z.pick q (A.fits.mono t.face.ge)

/-- Read through X on this phase set. -/
def read (t : Passage Z X B U) (A : Blank X q) (C : Blank B.scene q) : A.metal ⟶ C.metal :=
  (t.redundant.factor t.meas t.v t.b (t.top A) A C).choose

@[reassoc]
lemma law (D : Blank Z q) :
    D.give A ≫ t.read A C = D.give C ≫ C.rain.cut U := by
  rw [← (Scene.Inc.refl Z).give t.v D (t.top A) A,Category.assoc,read,
    (t.redundant.factor t.meas t.v t.b (t.top A) A C).choose_spec,
    (Scene.Inc.refl Z).give_assoc t.b]

@[reassoc]
lemma time (t : Passage Z X B (s.time ⁻¹' V)) (D : Blank Z q) :
    D.give A ≫ t.read A C = D.give C ≫ C.mask.cut V :=
  t.law A C D

lemma unique (D : Blank Z q) {f : A.metal ⟶ C.metal}
    (h : D.give A ≫ f = D.give C ≫ C.rain.cut U) :
    f = t.read A C := by
  have := (t.v.hasLift t.face D A).epi
  rwa [← cancel_epi (D.give A), t.law]

lemma rain : A.rain.Twine C.rain (t.read A C) := by
  have := (t.v.hasLift t.face (t.top A) A).epi
  apply (t.v.rain_twine (t.top A) A t.face).of_epi
  rw [t.law]
  exact (t.b.rain_twine _ _ t.box).comp (C.rain.twine_cut t.meas)

lemma mask : A.mask.Twine C.mask (t.read A C) := (t.rain A C).push _

@[reassoc]
lemma lands : t.read A C ≫ C.rain.cut U = t.read A C := by
  apply t.unique A C (t.top A)
  rw [t.law_assoc,C.rain.idem t.meas]

@[reassoc]
lemma timed (t : Passage Z X B (s.time ⁻¹' V)) :
    t.read A C ≫ C.mask.cut V = t.read A C := t.lands A C

/-- If projection is arithmetic so is the reading. -/
lemma earns (h : s.Earns B.face (C.rain.cut U)) :
    s.Earns B.face (t.read A C) := by
  have l : s.HasLift B.face ((t.top A).res A) := by
    rw [← t.redundant.face]
    exact t.v.hasLift t.face _ _
  apply l.ofEarns
  rw [t.law]
  exact (t.b.over _ _).earns.comp h

lemma qEarns (h : s.QEarns B.face (C.rain.cut U)) :
    s.QEarns B.face (t.read A C) := by
  have l : s.HasLift B.face ((t.top A).res A) := by
    rw [← t.redundant.face]
    exact t.v.hasLift t.face _ _
  apply l.ofQEarns
  rw [t.law]
  exact (t.b.over _ _).qEarns.comp h

@[reassoc]
lemma col (A₀ : Blank X .stripe) (C₀ : Blank B.scene .stripe)
    (A : Blank X (.lead i c)) (C : Blank B.scene (.lead i c)) (v) :
    A₀.col A v ≫ t.read A C = t.read A₀ C₀ ≫ C₀.col C v := by
  have := (t.v.hasLift t.face Z.stripe A₀).epi
  rw [← cancel_epi (Z.stripe.give A₀), ← t.v.col_assoc Z.stripe A₀ (t.top A), t.law,
    t.law_assoc, t.b.col_assoc Z.stripe C₀, (C₀.col_rain C v).comm t.meas]

@[reassoc]
lemma turn
    (A : Blank X (.lead i c)) (A' : Blank X (.lead j d))
    (C : Blank B.scene (.lead i c)) (C' : Blank B.scene (.lead j d)) (p) :
    A.turn A' p ≫ t.read A' C' = t.read A C ≫ C.turn C' p := by
  have := (t.v.hasLift t.face (t.top A) A).epi
  rw [← cancel_epi ((t.top A).give A),
    ← t.v.turn_any_assoc _ (t.top A') A A' p t.face, t.law,
    t.law_assoc, t.b.turn_any_assoc _ _ C C' p t.box, (C.turn_rain C' p).comm t.meas]

end Passage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
