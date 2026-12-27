module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Melody
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Currents on Shore

Integral realization in precision towers at a fixed prime. This file
builds the `wave` functors from the definition by representatives. It
also identifies the Betti realization as the archimedean wave.

The bay and reef functors in `Tidal` are effectively subfunctors
(after restriction).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Shore
open P2 Wide SharedCat Sound

variable {R : Realization} (X : Shore R) (p : Nat.Primes)

open Depth

section
variable (R)

/-- Integral realization of matrix objects. -/
@[instance_reducible, expose]
def currents : L R ⥤ ℕᵒᵖ ⥤ R.sat.RAb :=
  RCat.up _ (Regime.L_le _) ⋙ streamTower R p

instance : (currents R p).Additive := by unfold currents; infer_instance

lemma flat_currents (S : L R) : Adic.FlatTower p.val ((currents R p).obj S) :=
  flat_streamTower _ _ _

abbrev current (n : ℕᵒᵖ) : L R ⥤ R.sat.RAb :=
  (currents R p).flip.obj n

instance (n) : (current R p n).Additive :=
  inferInstanceAs (currents R p ⋙ (evaluation _ _).obj n).Additive

abbrev music (n) : Acoustic ((powerEval R p).obj n) (current R p n) :=
  (streamAcoustic R p n).down _

lemma music_square {i j} (u : i ⟶ j) :
    (music R p i).Square (music R p j) ((powerEval R p).map u)
      ((currents R p).flip.map u) :=
  (stream_square R p u).down _

/-- Singleton comparison in precision towers. -/
@[instance_reducible, expose]
def heartCurrents :
    (powerEval R p).flip ≅ heart R ⋙ currents R p :=
  streamCore R p

lemma heartCurrents_hom (A : Log.Raw R.A) (n) :
    ((heartCurrents R p).hom.app A).app n = (music R p n).core.hom.app A :=
  (streamCore_hom R p A n).trans ((streamAcoustic R p n).core_down (Regime.L_le _) A).symm

end

lemma canHear (q : ℝ) (n) :
    (X.sea q).wide.CanPush ((powerEval R p).obj n) :=
  X.toTide.canPush _ q

variable {X} {Y Z : Shore R} {q r s : ℝ}

abbrev hear (n) (g : X.X q ⟶ Y.X r) :
    (X.test p n).X q ⟶ (Y.test p n).X r :=
  g.push _ (X.canHear p q n) (Y.canHear p r n)

variable (X) (v : Place ℚ)

/-- Realized matrix-space Laurent currents are actual Laurent objects
in evaluated Shore. -/
def trim (q : ℝ) : (currents R p).obj (X.LA q v) ≅ X.swell p v q :=
  NatIso.ofComponents (fun n => (music R p n).tune (X.sea q) (X.canHear p q n) v)
    (fun u => (music_square R p u).tune ..)

lemma trim_hom (q : ℝ) (n) :
    (X.trim p v q).hom.app n =
      ((music R p n).tune (X.sea q) (X.canHear p q n) v).hom := by rfl

variable {X} (m : X.sea q ⟶ Y.sea r) (l : Y.sea r ⟶ Z.sea s)

/-- Laurent action of an Atlantic arrow. -/
def lilt : X.swell p v q ⟶ Y.swell p v r where
  app n := (music R p n).melody (X.canHear ..) (Y.canHear ..) v m
  naturality _ _ u := ((music_square R p u).melody (X.canHear ..) (Y.canHear ..)
    v m (X.canHear ..) (Y.canHear ..)).symm

lemma lilt_app (n) :
    (lilt p v m).app n =
      (music R p n).melody (X.canHear ..) (Y.canHear ..) v m := by rfl

@[reassoc] lemma trim_lilt :
    (X.trim p v q).hom ≫ lilt p v m =
      (currents R p).map (m.localMap v) ≫ (Y.trim p v r).hom :=
  NatTrans.ext (funext fun n => (music R p n).tune_melody (X.canHear ..) (Y.canHear ..) v m)

lemma lilt_id (X : Shore R) (q) :
    lilt p v (𝟙 (X.sea q)) = 𝟙 _ :=
  NatTrans.ext (funext fun n => (music R p n).melody_id (X.canHear p q n) v)

@[reassoc] lemma lilt_comp :
    lilt p v (m ≫ l) = lilt p v m ≫ lilt p v l :=
  NatTrans.ext (funext fun n => (music R p n).melody_comp (X.canHear ..)
    (Y.canHear ..) (Z.canHear ..) v m l)

lemma lilt_add (m' : X.sea q ⟶ Y.sea r) :
    lilt p v (m+m') = lilt p v m + lilt p v m' :=
  NatTrans.ext (funext fun n =>
    (music R p n).melody_add (X.canHear ..) (Y.canHear ..) v m m')

lemma lilt_smooth (g : X.X q ⟶ Y.X r) (h : Wet g) (n) :
    (lilt p v (smooth g h)).app n = ((hear p n g).localMap v).mapL :=
  (music R p n).melody_band (X.canHear ..) (Y.canHear ..)
    v (smooth g h) (g.localMap v) (by rfl)

abbrev floorHear (w : Nat.Primes) (n) :
    ((X.test p n).X q).band (.finite w) ⟶ ((Y.test p n).X r).band (.finite w) :=
  (floorMap m w).push _ ((X.canHear ..).band _) ((Y.canHear ..).band _)

lemma lilt_finite (w : Nat.Primes) (n) :
    (lilt p (.finite w) m).app n = (floorHear p m w n).mapL :=
  (music R p n).melody_finite (X.canHear ..) (Y.canHear ..)
    _ m (finite_ne_arch w)

variable (X) in
lemma lilt_rise (h : q ≤ r) :
    lilt p v (X.rise h) = (X.waveNet p v).map (homOfLE h) :=
  NatTrans.ext (funext fun n => lilt_smooth p v (X.inc h) (X.wet_inc h) n)

variable (X) in
@[reassoc] lemma lilt_rise_waveι (h : q ≤ r) :
    lilt p v (X.rise h) ≫ X.waveι p v r = X.waveι p v q := by
  rw [lilt_rise]
  exact NatTrans.ext (funext fun n => X.waveι_comm p v n h)

lemma wave_lift {U : ℕᵒᵖ ⥤ R.sat.RAb}
    (a : ∀ t, X.swell p v t ⟶ U)
    (h : ∀ {q r} (e : q ≤ r), lilt p v (X.rise e) ≫ a r = a q) :
    ∃ f : X.wave p v ⟶ U, ∀ t, X.waveι p v t ≫ f = a t := by
  obtain ⟨f,k⟩ := pool_lift (X.waveNet p v) a (fun e i => by
    have := h e
    rw [lilt_rise] at this
    exact NatTrans.congr_app this i)
  exact ⟨f,fun t => NatTrans.ext (funext (k t))⟩

variable {p v} in
lemma wave_ext' {U : ℕᵒᵖ ⥤ R.sat.RAb} {f g : X.wave p v ⟶ U}
    (h : ∀ t, X.waveι p v t ≫ f = X.waveι p v t ≫ g) : f = g :=
  NatTrans.ext (funext fun n => X.wave_ext p (fun t => NatTrans.congr_app (h t) n))

namespace Hom
variable {m} (f : X ⟶ Y)

variable {f} in
lemma Rep.lilt_waveι (h : f.Rep m) {m' : X.sea q ⟶ Y.sea s} (h' : f.Rep m') :
    lilt p v m ≫ Y.waveι p v r = lilt p v m' ≫ Y.waveι p v s := by
  rw [← Y.lilt_rise_waveι p v (le_max_left r s),
    ← Y.lilt_rise_waveι p v (le_max_right r s),
    ← lilt_comp_assoc, ← lilt_comp_assoc,
    (h.post _).unique (h'.post _)]

private lemma exists_mapWave :
    ∃ a : X.wave p v ⟶ Y.wave p v, ∀ {q r} {m : X.sea q ⟶ Y.sea r}, f.Rep m →
      X.waveι p v q ≫ a = lilt p v m ≫ Y.waveι p v r := by
  choose t h using f.reaches
  obtain ⟨a,u⟩ := wave_lift p v (fun q => lilt p v (h q).rep ≫ Y.waveι p v (t q))
    (fun {q r} e => by rw [← lilt_comp_assoc]; exact
      ((h r).spec.pre e).lilt_waveι p v (h q).spec)
  exact ⟨a, fun {q _ _} e => (u q).trans ((h q).spec.lilt_waveι p v e)⟩

/-- Local wave action. -/
def mapWave : X.wave p v ⟶ Y.wave p v :=
  (exists_mapWave p v f).choose

namespace Rep
variable {f} (h : f.Rep m)
include h

@[reassoc] lemma waveι_mapWave :
    X.waveι p v q ≫ f.mapWave p v = lilt p v m ≫ Y.waveι p v r :=
  (exists_mapWave p v f).choose_spec h

@[reassoc] lemma waveι_mapWave_app (n) :
    (X.waveι p v q).app n ≫ (f.mapWave p v).app n =
      (lilt p v m).app n ≫ (Y.waveι p v r).app n :=
  NatTrans.congr_app (h.waveι_mapWave p v) n

@[reassoc] lemma waveι_finite (w : Nat.Primes) (n) :
    (X.waveι p (.finite w) q).app n ≫ (f.mapWave p (.finite w)).app n =
      (floorHear p m w n).mapL ≫ (Y.waveι p (.finite w) r).app n := by
  rw [h.waveι_mapWave_app, lilt_finite]

omit h in
@[reassoc] lemma waveι_smooth {g : X.X q ⟶ Y.X r} {w : Wet g}
    (k : f.Rep (smooth g w)) (n) :
    (X.waveι p v q).app n ≫ (f.mapWave p v).app n =
      ((hear p n g).localMap v).mapL ≫ (Y.waveι p v r).app n := by
  rw [k.waveι_mapWave_app, lilt_smooth]

lemma floorHear_allows {w i j} (e : f.Allows w i j) (n) :
    (floorHear p m w n).Allows i j :=
  (h.allows.mp e).push ..

end Rep

variable {f} in
open Subobject in
lemma Reaches.shingle {w i j} (h : f.Reaches q r) (e : f.Allows w i j) (n) :
    (X.shingle p (.finite w) q i n).push ((f.mapWave p (.finite w)).app n) ≤
      Y.shingle p (.finite w) r j n := by
  rw [Shore.shingle, Shore.shingle, ← push_comp, h.spec.waveι_finite, push_comp]
  exact push_mono _ <| push_le_iff_le_pull.mpr
    ((floorHear p h.rep w n).mapL_depth (h.spec.floorHear_allows p e n))

lemma mapWave_id (X : Shore R) :
    mapWave p v (𝟙 X) = 𝟙 _ := by
  refine wave_ext' fun q => ?_
  rw [(Rep.id X q).waveι_mapWave, lilt_id, Category.id_comp, Category.comp_id]

@[reassoc] lemma mapWave_comp (g : Y ⟶ Z) :
    (f ≫ g).mapWave p v = f.mapWave p v ≫ g.mapWave p v := by
  refine wave_ext' fun q => ?_
  obtain ⟨r,h⟩ := f.reaches q
  obtain ⟨_,k⟩ := g.reaches r
  rw [(h.spec.comp k.spec).waveι_mapWave, h.spec.waveι_mapWave_assoc,
    k.spec.waveι_mapWave, lilt_comp_assoc]

lemma mapWave_add (f' : X ⟶ Y) :
    (f+f').mapWave p v = f.mapWave p v + f'.mapWave p v := by
  refine wave_ext' fun q => ?_
  obtain ⟨r,h⟩ := f.reaches q
  obtain ⟨s,k⟩ := f'.reaches q
  have a := (h.post (le_max_left r s)).spec
  have b := (k.post (le_max_right r s)).spec
  rw [(a.add b).waveι_mapWave, lilt_add, Preadditive.comp_add, a.waveι_mapWave,
    b.waveι_mapWave, Preadditive.add_comp]

end Hom

/-- Realization at one Laurent slot. -/
abbrev waves (R : Realization) (p : Nat.Primes) (v : Place ℚ) :
    Shore R ⥤ ℕᵒᵖ ⥤ R.sat.RAb where
  obj X := X.wave p v
  map f := f.mapWave p v
  map_id := Hom.mapWave_id p v
  map_comp := Hom.mapWave_comp p v

instance : (waves R p v).Additive where
  map_add := Hom.mapWave_add ..

variable (X)

/-- Archimedean Laurent currents computed on the Betti band. -/
def bettiTrim (n) : ((currents R p).obj X.B).obj n ≅ (X.portTest p n).B.L :=
  (music R p n).lead X.basis.coords _ (X.basis.canPush _)

@[reassoc] lemma beta_bettiTrim (q) (n) :
    ((currents R p).map (X.beta q)).app n ≫ (X.bettiTrim p n).hom =
      (X.trim p arch q).hom.app n ≫ ((X.portTest p n).beta q).mapL :=
  (music R p n).map_lead _ _ _ _ _ _ (X.port.beta q) (X.beta q) (by rfl)

instance (q) : IsIso ((currents R p).map (X.beta q)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  suffices IsIso (((currents R p).map (X.beta q)).app n ≫ (X.bettiTrim p n).hom) from
    IsIso.of_isIso_comp_right _ (X.bettiTrim p n).hom
  rw [beta_bettiTrim]
  have := (Tide.port_beta_strict (X.portTest p n) q).isIso
  have : IsIso ((X.portTest p n).beta q).mapL :=
    inferInstanceAs (IsIso ((Band.laurent _).map ((X.portTest p n).beta q)))
  infer_instance

private lemma exists_waveToBetti :
    ∃ f : X.wave p arch ⟶ (currents R p).obj X.B,
      ∀ q, (X.trim p arch q).hom ≫ X.waveι p arch q ≫ f =
        (currents R p).map (X.beta q) := by
  obtain ⟨f,u⟩ := wave_lift p arch
    (fun q => (X.trim p arch q).inv ≫ (currents R p).map (X.beta q))
    (fun {q _} h => by
      rw [← cancel_epi (X.trim p arch q).hom, Iso.hom_inv_id_assoc, trim_lilt_assoc,
        Iso.hom_inv_id_assoc, ← (currents R p).map_comp, rise_beta])
  exact ⟨f,fun q => by rw [u, Iso.hom_inv_id_assoc]⟩

def waveToBetti : X.wave p arch ⟶ (currents R p).obj X.B :=
  (exists_waveToBetti X p).choose

@[reassoc] lemma trim_waveToBetti (q) :
    (X.trim p arch q).hom ≫ X.waveι p arch q ≫ X.waveToBetti p =
      (currents R p).map (X.beta q) :=
  (exists_waveToBetti X p).choose_spec q

instance : IsIso (X.waveToBetti p) := by
  have := X.waveι_arch p 0
  have : IsIso (((X.trim p arch 0).hom ≫ X.waveι p arch 0) ≫ X.waveToBetti p) := by
    rw [Category.assoc, trim_waveToBetti]; infer_instance
  exact IsIso.of_isIso_comp_left ((X.trim p arch 0).hom ≫ X.waveι p arch 0) _

@[reassoc] lemma waveι_waveToBetti (q) (n) :
    (X.waveι p arch q).app n ≫ (X.waveToBetti p).app n ≫ (X.bettiTrim p n).hom =
      ((X.portTest p n).beta q).mapL := by
  rw [← cancel_epi ((X.trim p arch q).hom.app n), ← beta_bettiTrim]
  have u : (X.trim p arch q).hom.app n ≫
      (X.waveι p arch q).app n ≫ (X.waveToBetti p).app n =
        ((currents R p).map (X.beta q)).app n :=
    NatTrans.congr_app (X.trim_waveToBetti p q) n
  rw [← u, Category.assoc, Category.assoc]

variable {X} in
@[reassoc] lemma Hom.mapWave_waveToBetti (f : X ⟶ Y) :
    f.mapWave p arch ≫ Y.waveToBetti p =
      X.waveToBetti p ≫ (currents R p).map f.betti := by
  refine wave_ext' fun q => ?_
  obtain ⟨_,h⟩ := f.reaches q
  rw [← cancel_epi (X.trim p arch q).hom, h.spec.waveι_mapWave_assoc,
    trim_lilt_assoc, trim_waveToBetti, trim_waveToBetti_assoc, ← (currents R p).map_comp,
    ← h.beta, (currents R p).map_comp]


open Log

@[reassoc] lemma heart_trim {A : Raw R.A} (x : ((X.X q).band v).Local A)
    (f : (heart R).obj A ⟶ X.LA q v)
    (h : f.mat = (((X.frame q).band v).coords.col x).mat) (n) :
    ((heartCurrents R p).hom.app A).app n ≫
      ((currents R p).map f).app n ≫ (X.trim p v q).hom.app n =
      (x.push _ ((X.canHear p q n).band v)).toLaurent := by
  rw [heartCurrents_hom]
  exact (music R p n).core_tune (X.sea q) (X.canHear ..) v x f h

@[reassoc] lemma heart_bettiTrim {A : Raw R.A} (x : X.port.B.Local A)
    (f : (heart R).obj A ⟶ X.B)
    (h : f.mat = (X.basis.coords.col x).mat) (n) :
    ((heartCurrents R p).hom.app A).app n ≫
      ((currents R p).map f).app n ≫ (X.bettiTrim p n).hom =
      (x.push ((powerEval R p).obj n) (X.basis.canPush _)).toLaurent := by
  rw [heartCurrents_hom]
  exact (music R p n).core_lead _ _ _ x f h

end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
