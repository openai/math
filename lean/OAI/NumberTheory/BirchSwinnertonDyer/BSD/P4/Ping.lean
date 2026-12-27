module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RecWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flange

/-! # Pilots in IP and their flange calibration -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec

open Rect Shore SharedCat

variable {R : P2.Realization}
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C) (S : Set Nat.Primes)
variable {i j : Slab}

attribute [local instance_reducible] IP.const PIP.const

section
variable {X : Shore R} (p : X.QPilot)

def channel (i : Slab) : Ear X ((sheet p).K i) where
  ear := glance p i
  raise h := raise_glance p i h

def beep (i : Slab) : X.mer J S ⟶ (mist J).obj ((sheet p).K i) :=
  (channel p i).hear J S

@[reassoc] lemma ι_beep (q i) {a} (ha : Support S a) :
    X.ι J q ha ≫ beep J S p i = (mist J).map (glance p i q a) :=
  (channel p i).ι_hear ..

@[reassoc] lemma beep_proj (h : i ≤ j) :
    beep J S p i ≫ (mist J).map ((sheet p).proj h) = beep J S p j :=
  (channel p i).post J S _ _ (glance_proj p h)

lemma glance_split' (i : Slab) (a) :
    ∃ f, f ≫ glance p i i.hi a = 𝟙 _ := by
  rcases le_total i.lo i.hi with h | h
  · exact glance_split p h a
  · exact ⟨0, ((sheet p).empty h).eq_of_src ..⟩

variable [J.Additive]

lemma beep_sparse {Z} (z : Ind.yoneda.obj Z ⟶ X.mer J S) :
    ∃ b, ∀ i : Slab, b ≤ i.lo → z ≫ beep J S p i = 0 := by
  obtain ⟨q,_,_,_,rfl⟩ := Ear.piece J S z
  exact ⟨q,fun i h => by rw [assoc, ι_beep, glance_low p h, Functor.map_zero, comp_zero]⟩

lemma beep_bare (i) :
    ∃ z, z ≫ beep J S p i = 𝟙 _ ∧
      ∀ k : Slab, i.hi ≤ k.lo → z ≫ beep J S p k = 0 := by
  obtain ⟨g,e⟩ := glance_split' p i 0
  refine ⟨(mist J).map g ≫ X.ι J _ .zero, ?_, ?_⟩
  · rw [assoc, ι_beep, ← Functor.map_comp, e, (mist J).map_id]
  · intro k h
    rw [assoc, ι_beep, glance_low p h, Functor.map_zero, comp_zero]

/-- Mer flange at a pilot. -/
@[instance_reducible] def sonar : Flange (X.mer J S) where
  panel := (sheet p).post J
  read := beep J S p
  proj := beep_proj J S p
  sparse := beep_sparse J S p
  bare := beep_bare J S p

end

section

variable {X Y : Calm R} {p : X.QPilot} {t : Y.QPilot}
variable {f : X ⟶ Y} (h : Calm.Legal p t f)

def seam (i : Slab) : (sheet p).K i ⟶ (sheet t).K i :=
  if e : i.lo ≤ i.hi then (cabin R).map (h.dmap e) else 0

lemma seam_eq (e : i.lo ≤ i.hi) :
    seam h i = (cabin R).map (h.dmap e) :=
  dite_eq_left e

@[reassoc] lemma glance_seam {q r a b} (k : f.carry.Pays q a r b) (i) :
    glance p i q a ≫ seam h i = (fog R).map k.sectionMap ≫ glance t i r b := by
  rcases le_total i.lo i.hi with e | e
  · rw [seam_eq h e, glance_eq p e, glance_eq t e]
    exact (Chart.natural e (h.deck e) k).symm
  · exact ((sheet t).empty e).eq_of_tgt ..

@[reassoc] lemma beep_seam (k : f.carry.In S) (i) :
    beep J S p i ≫ (mist J).map (seam h i) =
      k.merMap J ≫ beep J S t i :=
  (channel p i).square (channel t i) J S _ k (fun l => glance_seam h l i)

end

section
variable {J S}

/-- Gauge certificate. -/
def Calibrated {X : Shore R} (F : Flange (X.mer J S)) (p : X.QPilot) : Prop :=
  ∀ i, ∃ e : F.panel.ip.K i ≅ (mist J).obj ((sheet p).K i),
    F.read i ≫ e.hom = beep J S p i

variable (J S) in
lemma sonar_calibrated {X : Shore R} [J.Additive] (p : X.QPilot) :
    Calibrated (sonar J S p) p :=
  fun _ => ⟨Iso.refl _, comp_id _⟩

variable {X Y : Calm R} {p : X.QPilot} {t : Y.QPilot}
variable {F : Flange (X.mer J S)} {G : Flange (Y.mer J S)}

lemma Calibrated.gain (x : Calibrated F p) (y : Calibrated G t)
    {f : X ⟶ Y} (h : Calm.Legal p t f) (k : f.carry.In S)
    {a b o : ℝ} (ha : a ≤ o) (hb : b ≤ o) :
    (F.scan a).Gain (G.scan b) (Pro.const.map (k.merMap J)) o 0 0 := by
  refine F.gain G le_rfl (by rwa [sub_zero]) hb _ (fun i _ _ => ?_)
  rw [sub_zero, sub_zero]
  obtain ⟨e,xi⟩ := x i
  obtain ⟨d,yi⟩ := y i
  refine ⟨e.hom ≫ (mist J).map (seam h i) ≫ d.inv, ?_⟩
  change _ = F.read i ≫ _
  rw [reassoc_of% xi, beep_seam_assoc J S h k, ← yi, assoc, Iso.hom_inv_id, comp_id]

end

end BSD.P4.Rec
namespace BSD.P4.Rect.Backdrop

open Shore Rec SharedCat

variable {C : Context} {A : Type*} [Category* A] [Abelian A]
variable (D : Backdrop C)
variable (J : Fog C.R ⥤ A) (S : Set Nat.Primes)
variable (Y : Primary)
variable {s : Scene} (hs : Here C s.face)

@[reassoc] lemma wave_mic (i : Slab) :
    D.wave J S Y hs i ≫ (mist J).map (D.mic Y hs i).hom =
      beep J S (D.pilot Y hs) i :=
  (D.radio Y hs i).post J S _ _ (D.listen_mic Y hs i)

lemma wave_bare [J.Additive] (i : Slab) :
    ∃ z, z ≫ D.wave J S Y hs i = 𝟙 _ ∧
      ∀ k : Slab, i.hi ≤ k.lo → z ≫ D.wave J S Y hs k = 0 := by
  obtain ⟨g,e⟩ := D.listen_split Y hs i 0
  refine ⟨(mist J).map g ≫ (D.road Y hs).ι J _ .zero, ?_, ?_⟩
  · rw [assoc, ι_wave, ← Functor.map_comp, e, (mist J).map_id]
  · intro k h
    rw [assoc, ι_wave, D.listen_low Y hs h, Functor.map_zero, comp_zero]

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
