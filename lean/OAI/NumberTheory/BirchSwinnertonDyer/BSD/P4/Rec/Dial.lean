module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Glyph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Rank

/-! # Readings on finite intervals -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec

open P3.Paired Depth Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore

variable {R : P2.Realization}

open Rect

variable {t u v s : ℝ}

/-! ## Read all intervals -/

section
variable {Y : Shore R} (p : Y.QPilot)

abbrev sheet : Panel (Fog R) :=
  (deckWing p).panel.post (small R)

def glance (i : Slab) (t : ℝ) (a : Caps) : (fog R).obj (Y.Γ t a) ⟶ (sheet p).K i :=
  if h : i.lo ≤ i.hi then p.chart.board h t a else 0

variable {i j : Slab}

lemma glance_eq (h : i.lo ≤ i.hi) (t a) :
    glance p i t a = p.chart.board h t a :=
  _root_.dite_eq_left h

lemma glance_low (h : t ≤ i.lo) (a) :
    glance p i t a = 0 := by
  unfold glance
  split
  · exact Chart.board_zero _ _ h a
  · rfl

@[reassoc] lemma glance_proj (e : i ≤ j) (t a) :
    glance p i t a ≫ (sheet p).proj e = glance p j t a := by
  rcases le_total j.lo j.hi with h | h
  · have eg : (sheet p).proj e =
        (cabin R).map (p.chart.proj (Wing.back e h) h e.1 e.2) :=
      congrArg (small R).map ((deckWing p).proj_eq e h)
    rw [eg, glance_eq p (Wing.back e h), glance_eq p h]
    exact Chart.board_proj ..
  · exact ((sheet p).empty h).eq_of_tgt ..

@[reassoc] lemma raise_glance (i) (l : t ≤ u) {a b} (k : Shore.Below a b) :
    (fog R).map (Y.raise l k) ≫ glance p i u b = glance p i t a := by
  rcases le_total i.lo i.hi with h | h
  · rw [glance_eq p h, glance_eq p h]
    exact Chart.raise_board ..
  · exact ((sheet p).empty h).eq_of_tgt ..

lemma glance_split (h : s ≤ t) (a) :
    ∃ f : (sheet p).K ⟨s,t⟩ ⟶ (fog R).obj (Y.Γ t a),
      f ≫ glance p ⟨s,t⟩ t a = 𝟙 _ := by
  rw [glance_eq p h]
  exact ⟨_, (p.chart.stage h a).inr_snd⟩

end

section
variable {I : Type} {z : I → ℝ} {A : I → Shore R} {g : ∀ i, (A i).QPilot}
  (h : Fair z g)
include h

lemma good_panel : GoodBand R.W.tameΛ.strong z (fun i => (deckWing (g i)).panel) :=
  good_band_pilot (fun i => XTide.Pilot.iter (Log.Raw.baseChange R.W.aqΛ) (g i)) h.service

lemma easy_sheet (j) : EasyAt z (fun i => (sheet (g i)).K j) :=
  .core ((good_panel h).K _)

lemma easy_stage (l : t ≤ u) {a} (m : TightPole z a) :
    EasyFrameAt z (fun i => (g i).chart.stage l (a i)) where
  fst := .safe (h.stage_fst _ m)
  snd := .safe (h.stage_snd _ m)
  inl := .safe (h.stage_inl _ m)
  inr := .safe (h.stage_inr _ m)

lemma charge_glance (j : Slab) (t : ℝ) {a} (m : TightPole z a) :
    ChargeAt z 0 (fun i => glance (g i) j t (a i)) := by
  rcases le_total j.lo j.hi with l | l
  · exact (ChargeAt.safe (h.board l m t)).congr fun _ => (glance_eq _ l _ _).symm
  · exact (ChargeAt.zero (easy_portFrame h.fleet t m).left (easy_sheet h j)).congr
      fun i => ((sheet (g i)).empty l).eq_of_tgt ..

end

/-! ## Readings and frames -/

lemma Slots.dia_congr {C : Type*} [Category C] [Preadditive C]
    {A B : Slots C} {f g : ∀ n, A.lane n ⟶ B.lane n} {i}
    (e : ∀ n, f n = g n) :
    A.dia B f i = A.dia B g i :=
  congrArg (A.dia B · i) (funext e)

namespace Loom

variable {X : ℤ → Shore R} {r : Radii} (L : Loom r X)
  {p q : Profile}

def see (s t u : ℝ) (p : Profile) (i : ℤ) :
    (waves X u p).term i ⟶ (strips X s t).term i :=
  (waves X u p).dia _ (fun n => glance (L.pilot n) ⟨s,t⟩ u (p n)) i

@[reassoc] lemma feed_see (s t u p b i) :
    (waves X u p).feed b i ≫ L.see s t u p i =
      glance (L.pilot _) ⟨s,t⟩ u (p _) ≫ (strips X s t).feed b i :=
  Slots.feed_dia ..

@[reassoc] lemma see_tap (s t u p b i) :
    L.see s t u p i ≫ (strips X s t).tap b i =
      (waves X u p).tap b i ≫ glance (L.pilot _) ⟨s,t⟩ u (p _) :=
  Slots.dia_tap ..

@[reassoc] lemma accrue_see (h : u ≤ v) (k : Profile.Below p q) (s t i) :
    accrue X h k i ≫ L.see s t v q i = L.see s t u p i := by
  unfold accrue see
  rw [Slots.dia_dia]
  exact Slots.dia_congr fun n => raise_glance (L.pilot n) _ _ _

lemma see_zero (l : u ≤ s) (t p i) :
    L.see s t u p i = 0 := by
  have h : u ≤ (⟨s,t⟩ : Slab).lo := l
  rw [see, ← Slots.dia_zero]
  exact Slots.dia_congr fun n => glance_low (L.pilot n) h _

section
variable (l : s ≤ t) (p : Profile)

/-- Cutoff step. -/
def rig :
    Layers (waves X s p) (strips X s t) (waves X t p) where
  lane n := (L.pilot n).chart.stage l (p n)

lemma rig_lane (n) :
    (L.rig l p).lane n = (L.pilot n).chart.stage l (p n) := rfl

lemma rig_seat_inl (i) :
    ((L.rig l p).seat i).inl = accrue X l (.refl p) i := rfl

lemma rig_seat_snd (i) :
    ((L.rig l p).seat i).snd = L.see s t t p i := by
  unfold see
  refine (L.rig l p).seat_snd_dia (fun n => ?_) i
  rw [rig_lane, Chart.stage_snd]
  exact (glance_eq (L.pilot n) (i := ⟨s,t⟩) l t (p n)).symm

@[reassoc] lemma rig_bord (n) :
    ((L.rig l p).lane n).inl ≫ ((bord X t p).lane n).inl =
      ((bord X s p).lane n).inl := by
  rw [rig_lane, Chart.stage_inl, bord_lane, bord_lane, portFrame_inl, portFrame_inl,
    ← Functor.map_comp, raise_β]

end

variable (hx : Weather X)
include hx

lemma fair : Fair intParam L.pilot :=
  ⟨hx.fleet, L.service⟩

lemma charge_see (s t u) (hp : Profile.Tidy p) :
    ChargedLo 0 (L.see s t u p) := by
  unfold see
  refine (hx.waves u hp).easy.dia (L.weft s t).easy ?_
  exact charge_glance (L.fair hx) ⟨s,t⟩ u hp

lemma easy_rig (l : s ≤ t) (hp : Profile.Tidy p) :
    EasyFrame (L.rig l p).lane :=
  easy_stage (L.fair hx) l hp

lemma easy_rig_term (l : s ≤ t) (hp : Profile.Tidy p) :
    EasyFrame (L.rig l p).seat :=
  (hx.waves s hp).easy.seat (L.weft s t).easy (hx.waves t hp).easy _ (L.easy_rig hx l hp)

end Loom

lemma potent_glance {I : Type} {z : I → ℝ} {A : I → Shore R} {g : ∀ i, (A i).QPilot}
    (h : Fair z g) (i j t a) :
    (glance (g i) j t a).Potent :=
  (charge_glance h j t (TightPole.const _ a)).potent i

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
