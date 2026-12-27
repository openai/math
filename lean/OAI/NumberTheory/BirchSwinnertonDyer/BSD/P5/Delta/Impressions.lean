module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Imprint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Buff.Buff

/-!
# Pin masks and columns

Weather at each precision; impression in the tower test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3 Stars P4 SharedCat Filter _root_.MeasureTheory MeasureTheory

variable {s : Setting} {X Y : Scene s} {q : Motif} {i c : ℝ}

namespace Blank
variable (A : Blank X q)

lemma gives_spray (r : Radio s) (h : r.P.Has X.face) {U} (u : MeasurableSet U) :
    (r.hears h A).Gives (r.hears h A)
      ((r.screen h q r.t).cut (s.event _ U)) ((A.spray r.n).cut U) := by
  exact Buff.gives_spray A r h u

lemma spray_sync {U} (u : MeasurableSet U) :
    s.Sync (fun n => (A.spray n).cut U) := by
  exact Buff.spray_sync A u

lemma spray_null {U} (u : MeasurableSet U) (h : volume (s.event X.face U) = 0) (n) :
    (A.spray n).cut U = 0 := by
  exact Buff.spray_null A u h n

variable (D : Blank X .stripe) (B : Blank X (.lead i c))

lemma gives_beam (r : Radio s) (h : r.P.Has X.face) {v} (g : X.Clear c v) :
    (r.hears h D).Gives (r.hears h B)
      (r.beam X i c v r.t) (D.beam B v r.n) := by
  exact Buff.gives_beam D B r h g

lemma beam_sync {v} (g : X.Clear c v) : s.Sync (D.beam B v) := by
  exact Buff.beam_sync D B g

end Blank

/-! ### Ordinary restrictions -/

namespace Scene.Inc

variable (e : X.Inc Y) (A : Blank X q) (B : Blank Y q)
include e

lemma gives_res (r : Radio s) (h : r.P.Has Y.face) :
    (r.hears (h.mono e.sub) A).Gives (r.hears h B)
      (r.res (r.P.word q) (e.restr h) r.t) ((s.chip r.n).map (A.res B)) :=
  r.gives_pass (e.pass A B h)

/-- Whenever the event agrees on retained coordinates. -/
lemma spray {U} (u : MeasurableSet U)
    (link : (fun z : s.Range Y.face => z ∘ Setting.subIndex e.sub) ⁻¹' s.event X.face U
      = s.event Y.face U)
    (n : ℕ) :
    (A.spray n).cut U ≫ (s.chip n).map (A.res B) =
      (s.chip n).map (A.res B) ≫ (B.spray n).cut U := by
  let r := Y.localRadio n
  have h : r.P.Has Y.face := Y.has_table
  have g := e.gives_res A B r h
  refine ((A.gives_spray r _ u).comp g).same (g.comp (B.gives_spray r h u)) ?_
  have m := s.expandMeas X.face u
  rw [← link, Radio.screen,
    Radio.screen, (r.tint q).sub (r.lit h B.fits) r.t_leg (Setting.subIndex e.sub) m]
  exact (r.tint q).restrict (r.lit (h.mono e.sub) A.fits)
    (r.bare (Y.safe h)) r.t_leg (e.restr h r.p) m

private lemma rain_link {U} (u : MeasurableSet U)
    (link : (fun z : s.Range Y.face => z ∘ Setting.subIndex e.sub) ⁻¹' s.event X.face U
      = s.event Y.face U) :
    A.rain.cut U ≫ A.give B = A.give B ≫ B.rain.cut U := by
  rw [Blank.rain, Blank.rain, Visa.mask_cut, Visa.mask_cut,
    Blank.give, s.peek_lift, Visa.comp, Visa.comp]
  exact s.visa.congr (Eventually.of_forall (e.spray A B u link))

@[reassoc] lemma rain {U} (h : s.Local X.face U) :
    A.rain.cut U ≫ A.give B = A.give B ≫ B.rain.cut U :=
  e.rain_link A B h.meas (h.sub e.sub)

lemma rain_twine (f : X.face = Y.face) : A.rain.Twine B.rain (A.give B) := by
  intro U u
  refine e.rain_link A B u ?_
  suffices ∀ (I J : Finset ℝ) (h : I ⊆ J), I = J →
      (fun z : s.Range J => z ∘ Setting.subIndex h) ⁻¹' s.event I U = s.event J U from
    this X.face Y.face e.sub f
  rintro _ _ _ rfl; rfl

@[reassoc] lemma mask {U} (h : s.k.On X.face U) :
    A.mask.cut U ≫ A.give B = A.give B ≫ B.mask.cut U :=
  e.rain A B (Setting.local_time h)

lemma mask_twine (f : X.face = Y.face) : A.mask.Twine B.mask (A.give B) :=
  (e.rain_twine A B f).push _

lemma beam (D : Blank X .stripe) (G : Blank Y .stripe)
    (A : Blank X (.lead i c)) (B : Blank Y (.lead i c))
    {v} (x : X.Clear c v) (y : Y.Clear c v) (n : ℕ) :
    D.beam A v n ≫ (s.chip n).map (A.res B) =
      (s.chip n).map (D.res G) ≫ G.beam B v n := by
  let r := Y.localRadio n
  have h : r.P.Has Y.face := Y.has_table
  have k := h.mono e.sub
  exact ((D.gives_beam A r k x).comp (e.gives_res A B r h)).same
    ((e.gives_res D G r h).comp (G.gives_beam B r h y))
    (r.y.res_flash_app (e.restr h r.p) (X.flood r k A.mem) x r.t).symm

@[reassoc] lemma col (D : Blank X .stripe) (G : Blank Y .stripe)
    (A : Blank X (.lead i c)) (B : Blank Y (.lead i c)) (v) :
    D.col A v ≫ A.give B = D.give G ≫ G.col B v := by
  rw [Blank.give, Blank.give, s.peek_lift, s.peek_lift]
  exact s.visa.square_left ((X.clear c v).and (Y.clear c v) |>.mono fun _ h =>
    Eventually.of_forall (e.beam D G A B h.1 h.2))

end Scene.Inc

/-! ### Edge cuts -/

namespace Radio

variable {j t : ℝ} {w : Window} (r : Radio s)

abbrev rib (i j : ℝ) (w : Window) : Cut r.Tz :=
  LegTwist.edgeCut (r.P.a i) (r.P.a j) (monochrome w).seamCut

lemma rib_eq (i j w) : r.tw.cut (r.P.edge i j w) = r.rib i j w := by
  rw [tw, Platform.edge, WX.tw_edgeCut]
  rfl

lemma rib_mem (e : X.Edge i j w) : r.rib i j w ∈ r.cuts (r.P.cuts X) :=
  List.mem_map.mpr ⟨_, r.P.edge_cuts e, r.rib_eq ..⟩

lemma rib_killed (e : X.Edge i j w) :
    r.y.Killed (r.cuts (r.P.cuts X)) (r.rib i j w) :=
  r.y.killed (r.rib_mem e)

lemma bar_mem (p : X.Pin i t) : r.bar i t ∈ r.cuts (r.P.cuts X) :=
  List.mem_map.mpr ⟨_, r.P.pin_cuts p, r.pin ..⟩

lemma every_cut {q} (m : q ∈ r.cuts (r.P.cuts X)) :
    (∃ i t, X.Pin i t ∧ r.bar i t = q) ∨
      ∃ i j w, X.Edge i j w ∧ r.rib i j w = q := by
  obtain ⟨p, c, rfl⟩ := List.mem_map.mp m
  rw [Platform.mem_cuts] at c
  obtain ⟨(⟨i, t⟩|⟨i,j,w⟩), a, rfl⟩ := c
  · exact .inl ⟨i, t, a, (r.pin ..).symm⟩
  · exact .inr ⟨i,j,w,a,(r.rib_eq ..).symm⟩

private lemma supported_iInter {C : Type*} [Category* C] [Preadditive C]
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
    {X : C} (m : MCut Ω X) (f : ι → Set Ω)
    (e : ∀ i, MeasurableSet (f i)) (h : ∀ i, m.Supported (f i)) :
    m.Supported (⋂ i, f i) := by
  classical
  let := Fintype.ofFinite ι
  rw [m.supported_iff (.iInter e)]
  suffices ∀ s : Finset ι, m.cut (⋂ i ∈ s, f i) = 𝟙 _ by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.set_biInter_insert,m.inter (e _) (.iInter fun j => .iInter fun _ => e j),
      (m.supported_iff (e i)).mp (h i), ih,Category.id_comp]

private def possible (s : Setting) : SpanCut → Set s.k.Sky
  | .pin .. => Set.univ
  | .edge i j w => {r | ∃ h, s.Match i j w r h}

private lemma possible_meas (s : Setting) (c : SpanCut) : MeasurableSet (possible s c) := by
  cases c with
  | pin => exact .univ
  | edge i j w =>
    rw [possible, _root_.Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      (Setting.on_match (I := {i,j}) (by simp) (by simp) w n).meas

private lemma fair (X : Scene s) : X.fair = ⋂ c : {c // c ∈ X.cuts}, possible s c := by
  ext t
  rw [Set.mem_iInter]
  constructor
  · rintro h ⟨(_|_), c⟩
    · trivial
    · exact h c
  · intro h i j w e
    exact h ⟨_,e⟩

end Radio

lemma Scene.fair_meas (X : Scene s) : MeasurableSet X.fair := by
  have : Finite {c // c ∈ X.cuts} := (List.finite_toSet X.cuts)
  rw [Radio.fair]
  exact MeasurableSet.iInter fun _ => Radio.possible_meas ..

namespace Radio
variable (r : Radio s)

lemma screen_support (h : r.P.Has X.face) (f : q.Fits X.face)
    {z : r.Tz} (hz : z.leg = 0) :
    (r.screen h q z).Supported (s.event _ (s.time ⁻¹' X.fair)) := by
  have : Finite {c // c ∈ X.cuts} := (List.finite_toSet X.cuts)
  rw [fair, Set.preimage_iInter, Setting.event, Set.preimage_iInter]
  refine supported_iInter _ _ (fun _ =>
    s.expandMeas _ (s.readable (possible_meas ..))) ?_
  rintro ⟨(_|⟨i,j,w⟩), e⟩
  · exact MCut.supported_univ _
  · change X.Edge i j w at e
    have ne : (⟨i,e.left⟩ : X.face) ≠ ⟨j,e.right⟩ :=
      fun g => e.ne (congrArg Subtype.val g)
    refine ((r.tint q).matches_support (r.lit h f) hz ne (mono_compact w)
      (r.rib_killed e)).mono ?_
    rintro v ⟨n, m⟩
    exact ⟨n, mono_match e v m⟩

end Radio

namespace Blank

variable (A : Blank X q)

lemma spray_supported (n) : (A.spray n).Supported (s.time ⁻¹' X.fair) := by
  intro U u e
  let r := X.localRadio n
  exact (A.gives_spray r X.has_table u).symm.trans
    ((congrArg _ ((r.screen_support X.has_table A.fits r.t_leg) (s.expandMeas _ u)
      (e.preimage _))).trans (map_zero _))

lemma rain_supported : A.rain.Supported (s.time ⁻¹' X.fair) := by
  intro U u e
  rw [rain, Visa.mask_cut, s.visa.zero]
  exact s.visa.congr (Eventually.of_forall fun n => A.spray_supported n u e)

lemma supported : A.mask.Supported X.fair :=
  A.rain_supported.push _ (fun _ m => m)

end Blank

/-! ### Redundancy on a phase event -/

namespace Radio
variable (r : Radio s) {B : Chest s} {U} (a : Redundant X B U)
  (u : MeasurableSet U) (h : r.P.Has B.face)

lemma bar_mono (i) : Monotone (r.bar i) := by
  intro a b e
  rw [bar,bar,← r.pin,← r.pin]
  exact r.tw.monotone (r.P.pin_mono i e)

lemma pin_killed (m : i ∈ B.face) :
    r.y.Killed (r.cuts (r.P.cuts B.scene)) (r.bar i (B.time i)) :=
  r.y.killed (r.bar_mem (B.pin_iff.mpr ⟨m,rfl⟩))

include a u in
lemma heavy_kills (f : q.Fits B.face) {z : r.Tz} (hz : z.leg = 0) :
    QSlot.Kills (r.slot (r.P.word q) (r.P.cuts B.scene)) (r.cuts (r.P.cuts X))
      ((r.screen (X := B.scene) h q z).cut (s.event _ U)) := by
  intro c mc
  rcases r.every_cut mc with ⟨i, t, p, rfl⟩ | ⟨i, j, v, e, rfl⟩
  · rw [(r.pin_killed (a.face.le p.mem)).mono (r.bar_mono _ (a.longer p)) _ _, Limits.zero_comp]
  · have hi := a.face.le e.left
    have hj := a.face.le e.right
    have ne : (⟨i,hi⟩ : B.scene.face) ≠ ⟨j,hj⟩ := fun g => e.ne (congrArg Subtype.val g)
    refine (r.tint q).redundant (r.lit h f) hz ne (mono_compact v)
      (r.pin_killed hi) (r.pin_killed hj) (s.expandMeas _ u) ?_
    rw [Real.coe_toNNReal _ (B.pos i hi).le, Real.coe_toNNReal _ (B.pos j hj).le]
    exact a.heavy e

variable {ps qs : r.P.Cuts} {w : r.P.Word} {z : r.Tz}

lemma factors {as' : r.P.Cuts} (l : r.P.Restr as' ps) (k : r.P.Restr as' qs)
    {Y : r.Sheet} {f : r.bit w ps z ⟶ Y}
    (h : QSlot.Kills (r.slot w ps) (r.cuts qs) f) :
    ∃ g, r.res w k z ≫ g = r.res w l z ≫ f := by
  have kill : QSlot.Kills (r.y.X w) (r.cuts qs) ((r.y.π w (r.cuts ps)).app z ≫ f) := by
    intro p hp
    rw [QSlot.inc,NatTrans.naturality_assoc,h p hp,Limits.comp_zero]
  refine ⟨QSlot.desc _ _ _ kill, ?_⟩
  rw [← cancel_epi ((r.y.π w (r.cuts as')).app z),res,res,
    Sense.π_res_app_assoc,Sense.π_res_app_assoc]
  exact QSlot.π_desc ..

end Radio

namespace Redundant

variable {B : Chest s} {U} (r : Redundant X B U)
    (u : MeasurableSet U) (p : Y.Inc X) (q' : Y.Inc B.scene)
    (D : Blank Y q) (A : Blank X q) (C : Blank B.scene q)

include r u p q'

lemma finite (n : ℕ) :
    ∃ f, (s.chip n).map (D.res A) ≫ f =
      (s.chip n).map (D.res C) ≫ (C.spray n).cut U := by
  let t := B.scene.localRadio n
  have h : t.P.Has B.scene.face := B.scene.has_table
  have k := h.mono r.face.le
  obtain ⟨g, w⟩ := t.factors (q'.restr h) (p.restr k)
    (t.heavy_kills r u h C.fits t.t_leg)
  exact ⟨_, ((p.gives_res D A t k).comp (Radio.Scope.gives _ _ g)).same
    ((q'.gives_res D C t h).comp (C.gives_spray t h u)) w⟩

lemma factor :
    ∃ f, D.give A ≫ f = D.give C ≫ C.rain.cut U := by
  choose g w using r.finite u p q' D A C
  refine ⟨s.visa.lift g, ?_⟩
  rw [Blank.give, Blank.give, s.peek_lift, s.peek_lift, Blank.rain, Visa.mask_cut, Visa.comp, Visa.comp]
  exact s.visa.congr (Eventually.of_forall w)

end Redundant
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
