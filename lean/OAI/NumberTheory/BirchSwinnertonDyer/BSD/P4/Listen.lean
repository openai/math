module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreFerry

/-! # Arithmetic step readings at all caps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Shore

open Wide

variable {R : P2.Realization}
variable {X Y : Shore R} {f : X ⟶ Y} {q r : ℝ}
  {m : X.X q ⟶ Y.X r} {a b : Caps}

/-- A column after a smooth map. -/
lemma Hom.Dry.column (h : f.Dry m) (p : f.Pays q a r b)
    {c} (hc : (X.X q).High c) (e : Below c a) :
    ∃ d, ∃ hd : (Y.X r).High d, ∃ g : Below d b, ∃ k : m.Allows c d,
      X.embed q a hc e ≫ p.sectionMap =
        (heart R).map (m.onE hc hd k) ≫ Y.embed r b hd g := by
  have hm : m.AllowsOff sky a b :=
    (Atlantic.ofSmooth_allows_iff (X.sea q) (Y.sea r) _ _ arch_mem).mp
      (h.rep.spends.mp p.spends)
  obtain ⟨d,hd,g,k⟩ := hm.extend ⟨_,arch_mem⟩ e.covers
  exact ⟨d,hd, below_of_covers g,k,p.embed_sectionMap h.rep hc hd e _ k⟩

end BSD.P4.Shore

namespace BSD.P4.Rect.Backdrop

open Rec Wide Shore

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s : Scene} (hs : Here C s.face)
variable {I J : Slab} {q r : ℝ} {a b : Caps}

local notation "φ" => cabinAQ C.R
local notation "ψ" => fog C.R

def mic (I : Slab) :
    (φ).obj (D.step Y s I) ≅ (sheet (D.pilot Y hs)).K I :=
  (cabin _).mapIso (D.gauge Y hs I)

/-- Physical step reading lifted to the arch-open global sections Γ. -/
def listen (I : Slab) (q : ℝ) (a : Caps) :
    (ψ).obj ((D.road Y hs).Γ q a) ⟶ (φ).obj (D.step Y s I) :=
  glance (D.pilot Y hs) I q a ≫ (D.mic Y hs I).inv

@[reassoc] lemma listen_mic (I q a) :
    D.listen Y hs I q a ≫ (D.mic Y hs I).hom =
      glance (D.pilot Y hs) I q a := by
  rw [listen, assoc, Iso.inv_hom_id, comp_id]

@[reassoc] lemma raise_listen (I) (h : q ≤ r) (k : Shore.Below a b) :
    (ψ).map ((D.road Y hs).raise h k) ≫ D.listen Y hs I r b = D.listen Y hs I q a :=
  raise_glance_assoc (D.pilot Y hs) I h k _

lemma listen_low (h : q ≤ I.lo) (a) :
    D.listen Y hs I q a = 0 := by
  rw [listen, glance_low _ h, zero_comp]

private lemma see_mic (h : I.lo ≤ I.hi)
    (hc : (D.wide Y s q).High b) :
    (φ).map (D.see Y s I q hc) ≫ (D.mic Y hs I).hom =
      (cabin _).map (((D.pilot Y hs).chart.read h).atE q hc) := by
  rw [← D.see_gauge Y hs I h]
  exact ((cabin C.R).map_comp _ _).symm

@[reassoc] lemma embed_listen (I q)
    (hc : (D.wide Y s q).High b) (k : Shore.Below b a) :
    (ψ).map ((D.road Y hs).embed q a hc k) ≫ D.listen Y hs I q a =
      passage _ ≫ (φ).map (D.see Y s I q hc) := by
  rw [← cancel_mono (D.mic Y hs I).hom, assoc, assoc, listen_mic]
  rcases le_total I.lo I.hi with h | h
  · rw [D.see_mic Y hs h, glance_eq _ h, Chart.embed_board]
    exact (id_comp _).symm
  · exact ((sheet (D.pilot Y hs)).empty h).eq_of_tgt ..

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.transposeRight {W : Type*} [Category W] [Preadditive W]
    {X Y Z Y' : W} (s : SumFrame X Y Z) (i : Y' ≅ Y) :
    SumFrame X Y' Z where
  inl := s.inl
  fst := s.fst
  inr := i.hom ≫ s.inr
  snd := s.snd ≫ i.inv
  inl_fst := s.inl_fst
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by simp

/-- Arithmetic layer splitting in Fog. -/
def octave (h : I.lo ≤ I.hi) (a : Caps) :
    SumFrame ((ψ).obj ((D.road Y hs).Γ I.lo a))
      ((φ).obj (D.step Y s I))
      ((ψ).obj ((D.road Y hs).Γ I.hi a)) :=
  transposeRight ((D.pilot Y hs).chart.stage h a) (D.mic Y hs I)

lemma octave_inl (h : I.lo ≤ I.hi) (a) :
    (D.octave Y hs h a).inl = (ψ).map ((D.road Y hs).raise h (.refl a)) := rfl

lemma octave_snd (h : I.lo ≤ I.hi) (a) :
    (D.octave Y hs h a).snd = D.listen Y hs I I.hi a := by
  rw [listen, glance_eq _ h]
  rfl

lemma listen_split (I a) : ∃ g, g ≫ D.listen Y hs I I.hi a = 𝟙 _ := by
  rcases le_total I.lo I.hi with h | h
  · rw [← octave_snd _ _ _ h]
    exact ⟨_, SumFrame.inr_snd _⟩
  refine ⟨0, ?_⟩
  rw [← cancel_mono (D.mic Y hs I).hom]
  exact ((sheet (D.pilot Y hs)).empty h).eq_of_tgt ..

instance (I a) : Epi (D.listen Y hs I I.hi a) := by
  obtain ⟨_,e⟩ := D.listen_split Y hs I a
  exact epi_of_epi_fac e

variable {Y D}
variable {Z : Primary} {E : Backdrop C} {t : Scene} (ht : Here C t.face)

private lemma listen_aux {U : _} (u : D.step Y s I ⟶ U) (v : E.step Z t J ⟶ U)
    {f : (D.road Y hs).toShore ⟶ (E.road Z ht).toShore} (p : f.Pays q a r b)
    {m : D.wide Y s q ⟶ E.wide Z t r} (hm : f.Dry m)
    (h : ∀ {c d} hc hd (g : m.Allows c d),
      D.see Y s I q hc ≫ u = (payQ C).map (m.onE hc hd g) ≫ E.see Z t J r hd ≫ v) :
    D.listen Y hs I q a ≫ (φ).map u =
      (ψ).map p.sectionMap ≫ E.listen Z ht J r b ≫ (φ).map v := by
  refine pier_ext (fun {_} hc k => ?_)
  obtain ⟨_,hd,l,g,e⟩ := hm.column p hc k
  rw [embed_listen_assoc, ← assoc _ ((ψ).map _), ← (ψ).map_comp, e, Functor.map_comp,
    assoc, embed_listen_assoc, passage_naturality_assoc (m.onE hc hd g), ← Functor.map_comp, h hc hd g,
    Functor.map_comp, Functor.map_comp]


@[reassoc] lemma listen_section {X : Shore C.R}
    {f : X ⟶ (D.road Y hs).toShore} (I)
    {r' b'} (p : f.Pays q a r b) (p' : f.Pays q a r' b') :
    (ψ).map p.sectionMap ≫ D.listen Y hs I r b =
      (ψ).map p'.sectionMap ≫ D.listen Y hs I r' b' := by
  rw [← D.raise_listen Y hs I (le_max_left r r') (.of_le (le_sup_left (b := b'))),
    ← D.raise_listen Y hs I (le_max_right r r') (.of_le (le_sup_right (a := b)))]
  simp only [← assoc, ← Functor.map_comp, Hom.Pays.sectionMap_raise]

lemma road_via (d : D ≤ E) (st : s ≤ t) :
    (D.ribbon s).Via (E.ribbon t) :=
  ⟨(P3.Stars.Aster.uniform_le ..).mpr st,d⟩

variable (Y) in
/-- Meromorphic crossing over a star inequality. -/
abbrev crossing (d : D ≤ E) (st : s ≤ t) :
    (D.road Y hs).toShore ⟶ (E.road Y ht).toShore :=
  (D.ribbon_valid hs).ferry (E.ribbon_valid ht) (road_via d st) Y

variable (Y) in
@[reassoc] lemma listen_switch {G : Backdrop C} (d : D ≤ E) (st : s ≤ t)
    (p : (crossing Y hs ht d st).Pays q a r b) (e : E ≤ G)
    {w} (h : Contact Y.height (.step s I) w) (j : Contact Y.height (.step t J) w) :
    D.listen Y hs I q a ≫ (φ).map (fly (d.trans e) Y h) =
      (ψ).map p.sectionMap ≫ E.listen Y ht J r b ≫
        (φ).map (fly e Y j) := by
  obtain ⟨r',can⟩ := ((E.ribbon_valid ht).arithmetic.switch_eventually
    (road_via d st).star q).exists
  have dry := (D.ribbon_valid hs).dry_ferry (A := Y) (E.ribbon_valid ht) (road_via d st) (.inl can)
  have p' : (crossing Y hs ht d st).Pays q a r' b := ⟨dry.rep.reaches,p.spends⟩
  rw [listen_section_assoc ht J p p']
  exact listen_aux hs ht _ _ p' dry (fun ha hb g => see_switch Y d st can ha hb g e h j)

variable (D Y)

abbrev crossWater (st : s ≤ t) :=
  crossing Y hs ht (le_refl D) st

@[reassoc] lemma listen_turn (h : Pass s t I J)
    (p : (D.crossWater Y hs ht h.le).Pays q a r b) :
    D.listen Y hs I q a ≫ (φ).map (D.turn Y h) =
      (ψ).map p.sectionMap ≫ D.listen Y ht J r b := by
  refine (listen_switch Y hs ht le_rfl h.le p le_rfl (.turn h) (.refl _)).trans ?_
  rw [fly_id, (φ).map_id, comp_id]

@[reassoc] lemma listen_thick (st : s ≤ t) (p : (D.crossWater Y hs ht st).Pays q a r b)
    {A B} (e : A ≤ B) (f : Thick Y.height s A) (g : Thick Y.height t B) :
    D.listen Y hs _ q a ≫ (φ).map (D.showCell Y f ≫ D.act Y e) =
      (ψ).map p.sectionMap ≫ D.listen Y ht _ r b ≫ (φ).map (D.showCell Y g) := by
  unfold showCell act
  rw [go_go]
  exact listen_switch Y hs ht le_rfl st p le_rfl (.trans (.showCell f) (.act e)) (.showCell g)

@[reassoc] lemma listen_narrow (h : I ≤ J) (q a) :
    D.listen Y hs I q a ≫ (φ).map (D.turn Y (.self s h)) =
      D.listen Y hs J q a := by
  refine pier_ext fun hc e => ?_
  rw [embed_listen_assoc, embed_listen, ← Functor.map_comp, see_narrow D Y h]

variable {Y}

@[reassoc] lemma listen_send (f : Y ⟶ Z)
    (p : ((D.ribbon_valid hs).coeff f).carry.Pays q a r b) (I) :
    D.listen Y hs I q a ≫ (φ).map (D.send f (.step s I)) =
      (ψ).map p.sectionMap ≫ D.listen Z hs I r b := by
  have dry := ((D.ribbon_valid hs).coeff f).dry q
  have p' : ((D.ribbon_valid hs).coeff f).carry.Pays q a q b := ⟨dry.rep.reaches,p.spends⟩
  rw [listen_section hs I p p']
  refine (listen_aux hs hs _ (𝟙 _) p' dry ?_).trans ?_
  · intro c d hc hd g
    rw [comp_id]
    exact D.see_send f s I q hc hd g
  · rw [(φ).map_id, comp_id]

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
