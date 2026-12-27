module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Tidal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Seabed
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Diving into finite local slots

Evaluate arithmetic-section objects in currents. At the global bay
under buoyancy for openings including p,
these realize the absolute-depth windows, hence also their limit
versions via the Splice formalism.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Shore
open P2 Wide SharedCat Sound

variable {R : Realization} (X : Shore R) (p : Nat.Primes)

open Common Subobject

variable {Y : Shore R} (v : Place ℚ) (S : Finset Nat.Primes)
  (q : ℝ) (a : Caps) {r : ℝ} {b : Caps}

/-- Arithmetic sections expand at each place of a meromorphic system. -/
def swim : (currents R p).obj (X.Γ q a) ⟶ X.wave p v :=
  (currents R p).map (X.unfoldAt q a v) ≫
    (X.trim p v q).hom ≫ X.waveι p v q

@[reassoc] lemma swim_waveToBetti :
    X.swim p arch q a ≫ X.waveToBetti p = (currents R p).map (X.β q a) := by
  rw [swim, β_eq, (currents R p).map_comp, Category.assoc, Category.assoc, trim_waveToBetti]

instance (n) : Mono (((currents R p).map (X.unfoldAt q a v)).app n) :=
  (music R p n).exp_mono' (X.sea q) (X.canHear ..) v arch_mem

instance (n) : Mono (((currents R p).map (X.β q a)).app n) := by
  rw [β_eq, (currents R p).map_comp, NatTrans.comp_app]
  infer_instance

variable {X q a} in
@[reassoc] lemma Hom.Pays.sectionMap_swim {f : X ⟶ Y} (h : f.Pays q a r b) :
    (currents R p).map h.sectionMap ≫ Y.swim p v r b =
      X.swim p v q a ≫ f.mapWave p v := by
  rw [swim, ← (currents R p).map_comp_assoc, h.sectionMap_unfoldAt h.reaches.spec,
    (currents R p).map_comp_assoc, swim, Category.assoc, Category.assoc,
    h.reaches.spec.waveι_mapWave, trim_lilt_assoc]

variable {q a} in
@[reassoc] lemma raise_swim (h : q ≤ r) (k : Below a b) :
    (currents R p).map (X.raise h k) ≫ X.swim p v r b =
      X.swim p v q a := by
  rw [raise, Hom.Pays.sectionMap_swim, Hom.mapWave_id, Category.comp_id]

lemma swim_depth (w : Nat.Primes) (n) :
    imageSubobject ((X.swim p (.finite w) q a).app n) ≤
      X.shingle p (.finite w) q (-a (.finite w)) n := by
  rw [swim, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, image_comp, shingle,
    trim_hom]
  exact push_mono _ <|
    (music R p n).exp_depth (X.sea q) (X.canHear ..) _ arch_mem (finite_closed w)

@[reassoc] lemma embed_swim (hb : (X.X q).High b) (h : Below b a) (n) :
    ((heartCurrents R p).hom.app ((X.X q).E b)).app n ≫
      ((currents R p).map (X.embed q a hb h)).app n ≫ (X.swim p v q a).app n =
    ((X.test p n).X q).intoTotal hb ≫
      ((X.test p n).X q).expand v ≫ (X.waveι p v q).app n := by
  rw [heartCurrents_hom, swim, NatTrans.comp_app, NatTrans.comp_app, trim_hom]
  exact (music R p n).embed_tune_assoc (X.sea q) (X.canHear ..) v arch_mem hb h.covers _

lemma sky_subset_Splaces : (sky : Set (Place ℚ)) ⊆ Splaces ℚ S := by
  intro z hz
  rw [show z = arch from Finset.mem_singleton.mp hz]
  trivial

variable (ha : Supported (Splaces ℚ S) a)

private def diveApp (n) :
    ((currents R p).obj (X.Γ q a)).obj n ⟶ (X.bay p (Splaces ℚ S)).obj n :=
  (music R p n).hearth (X.sea q) (X.canHear ..) arch_mem (sky_subset_Splaces S) ha ≫
    (X.bayι p (Splaces ℚ S) q).app n

private lemma diveApp_loc (n) :
    diveApp X p S q a ha n ≫ (X.loc p (Splaces ℚ S) v).app n =
      (X.swim p v q a).app n := by
  rw [diveApp, Category.assoc, bayι_loc, swim, NatTrans.comp_app,
    NatTrans.comp_app, trim_hom]
  exact (music R p n).hearth_loc_assoc
    (X.sea q) (X.canHear ..) v arch_mem (sky_subset_Splaces S) ha _

/-- Arithmetic sections located globally, when finite caps sit in S. -/
def dive : (currents R p).obj (X.Γ q a) ⟶ X.bay p (Splaces ℚ S) where
  app := diveApp X p S q a ha
  naturality _ j f := by
    rw [← cancel_mono ((X.loc p (Splaces ℚ S) arch).app j), Category.assoc,
      diveApp_loc, NatTrans.naturality, Category.assoc, NatTrans.naturality,
      ← Category.assoc, diveApp_loc]

@[reassoc] lemma dive_loc :
    X.dive p S q a ha ≫ X.loc p (Splaces ℚ S) v = X.swim p v q a :=
  NatTrans.ext (funext (diveApp_loc X p v S q a ha))

@[reassoc] lemma dive_bayToBetti :
    X.dive p S q a ha ≫ X.bayToBetti p (Splaces ℚ S) =
      (currents R p).map (X.β q a) := by
  rw [bayToBetti_eq, dive_loc_assoc, swim_waveToBetti]

instance (n) : Mono ((X.dive p S q a ha).app n) := by
  have h : Mono (((currents R p).map (X.β q a)).app n) := inferInstance
  rw [← X.dive_bayToBetti p S q a ha, NatTrans.comp_app] at h
  exact mono_of_mono _ ((X.bayToBetti p (Splaces ℚ S)).app n)

lemma dive_image (n) :
    imageSubobject ((X.dive p S q a ha).app n) =
      (((X.test p n).X q).window (Splaces ℚ S) (Splaces ℚ S \ sky) (depths _ a)).push
        ((X.bayι p (Splaces ℚ S) q).app n) :=
  (image_comp _ _).trans (congrArg (Subobject.push _)
    ((music R p n).hearth_image (X.sea q) (X.canHear ..)
      arch_mem (sky_subset_Splaces S) ha))

variable {S} in
@[reassoc] lemma dive_bayGrow {T : Finset Nat.Primes} (e : S ⊆ T)
    (k : Supported (Splaces ℚ T) a) :
    X.dive p S q a ha ≫ X.bayGrow p (Splaces_mono e) =
      X.dive p T q a k := by
  rw [← cancel_mono (X.loc p (Splaces ℚ T) arch), Category.assoc, bayGrow_loc',
    dive_loc, dive_loc]

variable {X S q a} in
@[reassoc] lemma Hom.Pays.sectionMap_dive {f : X ⟶ Y} (h : f.Pays q a r b)
    (k : f.In S) (hb : Supported (Splaces ℚ S) b) :
    (currents R p).map h.sectionMap ≫ Y.dive p S r b hb =
      X.dive p S q a ha ≫ f.mapBay p S k := by
  rw [← cancel_mono (Y.loc p (Splaces ℚ S) arch), Category.assoc, Category.assoc,
    dive_loc, Hom.mapBay_loc, dive_loc_assoc, h.sectionMap_swim]

variable {q a} in
@[reassoc] lemma raise_dive (h : q ≤ r) (k : Below a b)
    (hb : Supported (Splaces ℚ S) b) :
    (currents R p).map (X.raise h k) ≫ X.dive p S r b hb =
      X.dive p S q a ha := by
  rw [← cancel_mono (X.loc p (Splaces ℚ S) arch), Category.assoc, dive_loc,
    raise_swim, dive_loc]

@[reassoc] lemma swim_eq :
    X.swim p v q a = (currents R p).map (X.unfoldAt q a v) ≫
      (X.trim p v q).hom ≫ X.waveι p v q := by rfl

@[reassoc] lemma dive_loc_app (n) :
    (X.dive p S q a ha).app n ≫ (X.loc p (Splaces ℚ S) v).app n =
      (X.swim p v q a).app n :=
  diveApp_loc ..

@[reassoc] lemma embed_dive (hb : (X.X q).High b) (h : Below b a)
    (k : Allowed (Splaces ℚ S) b) (n) :
    ((heartCurrents R p).hom.app ((X.X q).E b)).app n ≫
      ((currents R p).map (X.embed q a hb h)).app n ≫ (X.dive p S q a ha).app n =
    ((X.test p n).X q).ofE (Splaces ℚ S) hb k ≫ (X.bayι p (Splaces ℚ S) q).app n := by
  rw [← cancel_mono ((X.loc p (Splaces ℚ S) arch).app n), Category.assoc, Category.assoc,
    dive_loc_app, embed_swim]
  erw [Category.assoc, bayι_loc, Wide.loc, Category.assoc,
    ofE_arrow_assoc]

namespace Buoyant
open Splice

variable {X p S} (u : X.Buoyant p)
include u

include ha in
lemma dive_displays (hp : p ∈ S) (n) :
    Displays (fun w : S => (X.loc p (Splaces ℚ S) (.finite w)).app n)
      (fun w => X.shingle p (.finite w) q (-a (.finite w)) n)
      ((X.bayToBetti p (Splaces ℚ S)).app n)
      (((currents R p).map (X.β q a)).app n) := by
  let t : S → (Splaces ℚ S \ sky : Set (Place ℚ)) :=
    fun w => ⟨.finite w,w.property,finite_closed w⟩
  refine u.displays (S := Splaces ℚ S) hp q (depths _ a) n
    ((X.bayToBetti p _).app n) (((currents R p).map (X.β q a)).app n) ?_ t ?_
  · rw [← X.dive_bayToBetti p S q a ha, NatTrans.comp_app, image_comp, dive_image, push_comp]
  · rintro ⟨w|z, hw, hs⟩
    · exact ⟨⟨w,hw⟩,rfl⟩
    · cases z; exact (hs arch_mem).elim

lemma bay_ferries (d : S → ℝ) (n) :
    Ferries (fun w : S => (X.loc p (Splaces ℚ S) (.finite w)).app n)
      (fun w => X.shingle p (.finite w) q (d w) n) := by
  refine u.ferries _ (fun _ _ e => Subtype.ext (Place.finite.inj e))
    ⟨?_,?_⟩ q d n
  · rintro _ ⟨w,rfl⟩
    exact w.property
  · intro g
    obtain ⟨_,e⟩ := g (show arch ∈ Splaces ℚ S from trivial)
    cases e

end Buoyant
end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
