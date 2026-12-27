module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SoundPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog

/-!
# Boarding the vessel
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open Docks

/-- Compact port in integral coordinates. -/
abbrev pierY (X : Shore R) (q : ℝ) (a : Caps) :=
  (X.sea q).Y sky a arch_mem

/-- Betti port. First, integrally in regime H. -/
def pierBasis (X : Shore R) (q : ℝ) (a : Caps) :
    SumFrame
      ((RCat.up _ (Regime.L_le .H)).obj (X.Γ q a))
      ((RCat.up _ (Regime.L_le .H)).obj (X.pierY q a))
      ((RCat.up _ (Regime.L_le .H)).obj X.B) :=
  (X.single.docked q (Raw.pack _) a).frame

/-- Betti port over Λ. -/
def portFrame (X : Shore R) (q : ℝ) (a : Caps) :
    SumFrame
      ((fog R).obj (X.Γ q a))
      ((fog R).obj (X.pierY q a))
      ((fog R).obj X.B) :=
  (X.pierBasis q a).image (fogBase R)

theorem portFrame_inl (X : Shore R) (q : ℝ) (a : Caps) :
    (X.portFrame q a).inl = (fog R).map (X.β q a) := rfl

variable {q r t : ℝ} {a b c : Caps} {X : Shore R}

theorem below_of_covers (h : Covers sky b a) : Below a b :=
  fun p => h (finite_closed p)

theorem pier_ext {Z : Fog R} {f g : (fog R).obj (X.Γ t a) ⟶ Z}
    (e : ∀ {b} hb (p : Below b a),
      (fog R).map (X.embed t a hb p) ≫ f = (fog R).map (X.embed t a hb p) ≫ g) : f = g :=
  fog_embed_ext (fun hb p => e hb (below_of_covers p))

namespace Chart
variable (A : X.Chart) (h : q ≤ r)

/-- Board at any stage; raw projection. -/
def board (t : ℝ) (a : Caps) : (fog R).obj (X.Γ t a) ⟶ (cabin R).obj (A.K h) :=
  (X.single.sound R.W.extend_rembed.toRTransport (Raw.pack _) (A.read h) (A.step h).read_lo t a).toHom

lemma board_mat (t : ℝ) (a : Caps) :
    (A.board h t a).mat = (X.sound (Raw.pack _) (A.read h) t a).mat := rfl

@[reassoc] lemma embed_board (hb : (X.X t).High b) (p : Below b a) :
    (fog R).map (X.embed t a hb p) ≫ A.board h t a =
      (cabin R).map ((A.read h).atE t hb) :=
  byLiteral (X.embed_sound _ _ _ _ hb p.covers)

lemma board_zero (l : t ≤ q) (a : Caps) :
    A.board h t a = 0 :=
  byLiteral (X.sound_zero _ (A.read h) _ _
    (Tide.Form.Vanishes.mono (A.step h).read_lo l))

@[reassoc] lemma board_proj {q' r'} (k : q' ≤ r') (l : q ≤ q') (u : r' ≤ r) (t) (a) :
    A.board h t a ≫ (cabin R).map (A.proj h k l u) = A.board k t a :=
  pier_ext (fun hb p => by
    rw [embed_board_assoc,embed_board, ← Functor.map_comp,A.read_proj])


variable {Y : Shore R}

theorem action (C : Y.Chart) {q' r'} (k : q' ≤ r') {f : X ⟶ Y} {t'}
    (p : f.Pays t a t' b)
    {s : X.X t ⟶ Y.X t'} {w : Wet s} (e : f.Rep (smooth s w))
    (u : A.K h ⟶ C.K k)
    (hu : ∀ {c d} (hc : (X.X t).High c) (hd : (Y.X t').High d) (H : s.Allows c d),
      R.W.extend.map (s.onE hc hd H) ≫ (C.read k).atE t' hd =
      (A.read h).atE t hc ≫ u) :
    (fog R).map p.sectionMap ≫ C.board k t' b = A.board h t a ≫ (cabin R).map u := by
  refine pier_ext (fun {c} hc ca => ?_)
  have hs : s.AllowsOff sky a b :=
    (Atlantic.ofSmooth_allows_iff (X.sea t) (Y.sea t') _ _ arch_mem).mp
      (e.spends.mp p.spends)
  obtain ⟨d,hd,db,H⟩ := hs.extend ⟨_,arch_mem⟩ ca.covers
  rw [embed_board_assoc, ← Category.assoc, ← Functor.map_comp,
    p.embed_sectionMap e hc hd ca (below_of_covers db) H, Functor.map_comp,
    Category.assoc, embed_board, fog_core, ← Functor.map_comp, hu hc hd H, Functor.map_comp]

@[reassoc]
theorem raise_board {t'} (l : t ≤ t') (ab : Below a b) :
    (fog R).map (X.raise l ab) ≫ A.board h t' b = A.board h t a := by
  have e : (𝟙 X : X ⟶ X).Rep (smooth (X.inc l) (X.wet_inc l)) := .rise X l
  rw [raise,A.action h A h _ e (𝟙 _)]
  · rw [CategoryTheory.Functor.map_id,Category.comp_id]
  · intro c d hc hd H
    rw [Category.comp_id,
      ← Wide.Hom.push_onE _ (X.canPush R.W.extend t) (X.canPush R.W.extend t') _ hc hd H]
    exact (A.read h).inc_onE_atE l hc hd _

end Chart

namespace Chart
variable {Z W : Calm R} {f : Z ⟶ W} {A : Z.Chart} {C : W.Chart}
variable (h : q ≤ r)
variable (l : (A.step h).Respects (C.step h) (f.tide.push R.W.extend))

lemma natural_same (p : f.carry.Pays t a t b) :
    (fog R).map p.sectionMap ≫ C.board h t b =
      A.board h t a ≫ (cabin R).map l.map := by
  have e : f.carry.Rep (smooth (f.app t) (f.wet t)) := f.rep t
  refine A.action h C h p e _ ?_
  intro c d hc hd H
  rw [← f.tide.push_onE _ t hc hd H]
  exact (l.atE_map _ hc hd _).symm

@[reassoc]
lemma natural {t'} (p : f.carry.Pays t a t' b) :
    (fog R).map p.sectionMap ≫ C.board h t' b =
      A.board h t a ≫ (cabin R).map l.map := by
  have p₀ : f.carry.Pays t a t b := ⟨f.reaches t,p.spends⟩
  rw [← natural_same h l p₀, ← C.raise_board h (le_max_left t t') (.refl b),
    ← C.raise_board h (le_max_right t t') (.refl b)]
  simp only [← Category.assoc, ← Functor.map_comp, Hom.Pays.sectionMap_raise]

end Chart

def kickBack (X : Shore R) (q r : ℝ) (a : Caps) :
    (fog R).obj (X.Γ r a) ⟶ (fog R).obj (X.Γ q a) :=
  (fogBase R).map ((X.pierBasis r a).inl ≫ (X.pierBasis q a).fst)

lemma kickBack_eq (X : Shore R) (q r : ℝ) (a : Caps) :
    X.kickBack q r a = (X.portFrame r a).inl ≫ (X.portFrame q a).fst :=
  (fogBase R).map_comp ..

namespace Chart

variable (A : X.Chart) (h : q ≤ r) (a : Caps)

/-- Split the globals by a step. -/
def stage :
    SumFrame ((fog R).obj (X.Γ q a)) ((cabin R).obj (A.K h)) ((fog R).obj (X.Γ r a)) where
  inl := (fog R).map (X.raise h (.refl a))
  fst := X.kickBack q r a
  snd := A.board h r a
  inr := (X.single.soundSplit_s R.W.extend_rembed.toRTransport (Raw.pack _) (A.step h) a).toHom
  inl_fst := by rw [X.raise_eq]; exact byLiteral (X.soundSplit _ _ (A.step h)).i_r
  inl_snd := by rw [raise_board]; exact board_zero A h le_rfl a
  inr_fst := byLiteral (X.soundSplit _ _ (A.step h)).s_r
  inr_snd := byLiteral (X.soundSplit _ _ (A.step h)).s_p
  total := by rw [X.raise_eq]; exact byLiteral (X.soundSplit _ _ (A.step h)).total

lemma stage_inl : (A.stage h a).inl = (fog R).map (X.raise h (.refl a)) := rfl
lemma stage_snd : (A.stage h a).snd = A.board h r a := rfl
lemma stage_fst : (A.stage h a).fst = (X.portFrame r a).inl ≫ (X.portFrame q a).fst :=
  X.kickBack_eq ..

end Chart

open Limits

private lemma reflectZero {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Faithful] {M : C}
    (e : IsZero (F.obj M)) : IsZero M :=
  (IsZero.iff_id_eq_zero _).mpr <| F.map_injective (e.eq_of_src _ _)

private lemma secondZero {C : Type*} [Category* C] [Preadditive C] {U V W : C}
    (s : SumFrame U V W) (e : IsZero W) : IsZero V := by
  rw [IsZero.iff_id_eq_zero, ← s.inr_snd,e.eq_of_src s.snd 0]
  simp

lemma zeroΓ (e : IsZero X) (q : ℝ) (a : Caps) : IsZero (X.Γ q a) :=
  .of_mono (X.β q a) ((betti R).map_isZero e)

lemma zeroY (e : IsZero X) (q : ℝ) (a : Caps) : IsZero (X.pierY q a) :=
  reflectZero (fog R) (secondZero (X.portFrame q a)
    ((fog R).map_isZero ((betti R).map_isZero e)))

lemma QPilot.zeroStep (p : X.QPilot) (e : IsZero X) (q r : ℝ) :
    IsZero (X.step q r) := by
  rcases le_total r q with h|h
  · exact X.isZero_layer _ h
  exact reflectZero R.W.extend (reflectZero (cabin R)
    (secondZero (p.chart.stage h 0) ((fog R).map_isZero (zeroΓ e _ _))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
