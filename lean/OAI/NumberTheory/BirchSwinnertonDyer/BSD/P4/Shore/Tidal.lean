module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Currents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace

/-!
# Restricted functors at finite precision

Global meromorphic and closed-disc maps, and their formulas in case
of a smooth representative.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Shore
open P2 Wide SharedCat Sound

variable {R : Realization} (X : Shore R) (p : Nat.Primes)

open Common

section

variable {C : Type*} [Category* C] {X Y Z : ℕᵒᵖ ⥤ C}

/-- Factorization through a mono can be levelwise. -/
lemma factor_apps (f : X ⟶ Z) (j : Y ⟶ Z) [∀ n, Mono (j.app n)]
    (h : ∀ n, ∃ a, a ≫ j.app n = f.app n) :
    ∃ a, a ≫ j = f := by
  choose a ha using h
  exact ⟨⟨a,fun n m g => by rw [← cancel_mono (j.app m), Category.assoc,
    ha, Category.assoc, j.naturality, ← Category.assoc, ha, f.naturality]⟩,
    NatTrans.ext (funext ha)⟩

private lemma pool_factor [HasColimitsOfSize.{0,0} C]
    (S : Net C) (f : pool S ⟶ Z) (j : Y ⟶ Z) [∀ n, Mono (j.app n)]
    (h : ∀ q n, ∃ a, a ≫ j.app n = (poolι S q).app n ≫ f.app n) :
    ∃ a, a ≫ j = f := by
  refine factor_apps f j fun n => ?_
  choose a ha using fun q => h q n
  obtain ⟨b,hb⟩ := pool_desc S a (fun e => by
    rw [← cancel_mono (j.app n), Category.assoc, ha, ha, pool_compat_assoc])
  exact ⟨b,pool_ext S fun q => by rw [← Category.assoc, hb, ha]⟩

end

variable {X} {Y Z : Shore R}
  {S T : Finset Nat.Primes} {q r : ℝ} (v : Place ℚ)
  {m : X.sea q ⟶ Y.sea r} {f f' : X ⟶ Y} {g : Y ⟶ Z} {w : Nat.Primes}

instance (X : Shore R) (U : Set (Place ℚ)) : Mono (X.loc p U v) :=
  NatTrans.mono_of_mono_app _

instance (X : Shore R) : Mono (X.submerge p v) :=
  NatTrans.mono_of_mono_app _

variable (X) in
@[reassoc] lemma bayGrow_loc' {U W : Set (Place ℚ)} (e : U ⊆ W) :
    X.bayGrow p e ≫ X.loc p W v = X.loc p U v :=
  NatTrans.ext (funext (X.bayGrow_loc p v e))

def bayToBetti (X : Shore R) (p : Nat.Primes) (U : Set (Place ℚ)) :
    X.bay p U ⟶ (currents R p).obj X.B :=
  X.loc p U arch ≫ X.waveToBetti p

instance (U : Set (Place ℚ)) (n) : Mono ((X.bayToBetti p U).app n) :=
  inferInstanceAs (Mono ((X.loc p U arch).app n ≫ (X.waveToBetti p).app n))

instance (U : Set (Place ℚ)) : Mono (X.bayToBetti p U) :=
  NatTrans.mono_of_mono_app _

variable (X) in
@[reassoc] lemma bayToBetti_eq (U : Set (Place ℚ)) :
    X.bayToBetti p U = X.loc p U arch ≫ X.waveToBetti p := by rfl

variable (X) in
@[reassoc] lemma bayGrow_bayToBetti {U W : Set (Place ℚ)} (e : U ⊆ W) :
    X.bayGrow p e ≫ X.bayToBetti p W = X.bayToBetti p U := by
  rw [bayToBetti_eq, bayGrow_loc'_assoc, ← bayToBetti_eq]

namespace Hom

section
variable (S) (h : f.In S)

include h in
private lemma rep_bay (e : f.Rep m) (n) :
    ∃ a : ((X.test p n).X q).M (Splaces ℚ S) ⟶ ((Y.test p n).X r).M (Splaces ℚ S),
      ∀ z, a ≫ ((Y.test p n).X r).loc (Splaces ℚ S) z =
        ((X.test p n).X q).loc (Splaces ℚ S) z ≫ (lilt p z m).app n := by
  have fs : (Splaces ℚ S).Finite := Set.toFinite _
  have hs : arch ∈ fs.toFinset := fs.mem_toFinset.mpr trivial
  rw [← fs.coe_toFinset]
  simp only [lilt_app]
  refine (music R p n).rhyme (X.canHear ..) (Y.canHear ..) m hs ?_
  intro z hz _
  cases z with
  | finite w =>
    have hw : (w : Nat.Primes) ∉ (S : Set Nat.Primes) :=
      fun j => hz (fs.mem_toFinset.mpr j)
    simpa only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] using e.allows.mp (h _ hw)
  | infinite u => cases u; exact (hz hs).elim

include h in
private lemma exists_mapBay :
    ∃ a : X.bay p (Splaces ℚ S) ⟶ Y.bay p (Splaces ℚ S), ∀ z,
      a ≫ Y.loc p (Splaces ℚ S) z = X.loc p (Splaces ℚ S) z ≫ f.mapWave p z := by
  have leg (q n) :
      ∃ b, ∀ z, b ≫ (Y.loc p (Splaces ℚ S) z).app n =
        (X.bayι p (Splaces ℚ S) q).app n ≫
        (X.loc p (Splaces ℚ S) z).app n ≫ (f.mapWave p z).app n := by
    obtain ⟨r,e⟩ := f.reaches q
    obtain ⟨a,ha⟩ := rep_bay p S h e.spec n
    exact ⟨a ≫ (Y.bayι p (Splaces ℚ S) r).app n,fun z => by
      rw [Category.assoc, bayι_loc, bayι_loc_assoc, e.spec.waveι_mapWave_app,
        ← Category.assoc, ha, Category.assoc]⟩
  choose b hb using leg
  obtain ⟨a,ha⟩ := pool_factor _ (X.loc p (Splaces ℚ S) arch ≫ f.mapWave p arch)
    (Y.loc p (Splaces ℚ S) arch) (fun q n => ⟨b q n,hb q n arch⟩)
  refine ⟨a,fun z => NatTrans.ext <| funext fun n => ?_⟩
  simp only [NatTrans.comp_app]
  refine bay_ext _ _ fun q => ?_
  rw [← hb, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((Y.loc p (Splaces ℚ S) arch).app n), Category.assoc, hb]
  exact congrArg (_ ≫ ·) (NatTrans.congr_app ha n)

/-- Action on meromorphic globals. -/
def mapBay (f : X ⟶ Y) (h : f.In S) :
    X.bay p (Splaces ℚ S) ⟶ Y.bay p (Splaces ℚ S) :=
  (exists_mapBay p S h).choose

variable {S}

@[reassoc] lemma mapBay_loc :
    f.mapBay p S h ≫ Y.loc p (Splaces ℚ S) v =
      X.loc p (Splaces ℚ S) v ≫ f.mapWave p v :=
  (exists_mapBay p S h).choose_spec v

@[reassoc] lemma mapBay_bayToBetti :
    f.mapBay p S h ≫ Y.bayToBetti p (Splaces ℚ S) =
      X.bayToBetti p (Splaces ℚ S) ≫ (currents R p).map f.betti := by
  rw [bayToBetti_eq, mapBay_loc_assoc, mapWave_waveToBetti, bayToBetti_eq_assoc]

@[reassoc] lemma mapBay_bayGrow (e : S ⊆ T) :
    f.mapBay p S h ≫ Y.bayGrow p (Splaces_mono e) =
      X.bayGrow p (Splaces_mono e) ≫ f.mapBay p T (h.mono e) := by
  rw [← cancel_mono (Y.loc p (Splaces ℚ T) arch), Category.assoc, bayGrow_loc',
    mapBay_loc, Category.assoc, mapBay_loc, bayGrow_loc'_assoc]

@[reassoc] lemma mapBay_loc_app (n) :
    (f.mapBay p S h).app n ≫ (Y.loc p (Splaces ℚ S) v).app n =
      (X.loc p (Splaces ℚ S) v).app n ≫ (f.mapWave p v).app n :=
  NatTrans.congr_app (mapBay_loc p v h) n

lemma mapBay_id (X : Shore R) (S) :
    mapBay p S (𝟙 X) .id = 𝟙 _ := by
  rw [← cancel_mono (X.loc p (Splaces ℚ S) arch), mapBay_loc, mapWave_id,
    Category.comp_id, Category.id_comp]

@[reassoc] lemma mapBay_comp (k : g.In S) :
    (f ≫ g).mapBay p S (h.comp k) = f.mapBay p S h ≫ g.mapBay p S k := by
  rw [← cancel_mono (Z.loc p (Splaces ℚ S) arch), mapBay_loc, mapWave_comp,
    Category.assoc, mapBay_loc, mapBay_loc_assoc]

lemma mapBay_add (k : f'.In S) :
    (f+f').mapBay p S (h.add k) = f.mapBay p S h + f'.mapBay p S k := by
  rw [← cancel_mono (Y.loc p (Splaces ℚ S) arch), mapBay_loc, mapWave_add,
    Preadditive.comp_add, Preadditive.add_comp, mapBay_loc, mapBay_loc]

end

namespace Rep
variable {s : X.X q ⟶ Y.X r} {a : Wet s} (e : f.Rep (smooth s a))
include e

lemma smooth_allows {i j} (k : f.Allows w i j) (n) :
    ((hear p n s).localMap (.finite w)).Allows i j :=
  e.floorHear_allows p k n

lemma smooth_integral (h : f.In S) (n) :
    (hear p n s).Integral (Splaces ℚ S) := by
  intro z hz
  cases z with
  | infinite _ => exact (hz trivial).elim
  | finite _ => exact e.smooth_allows p (h _ hz) n

@[reassoc] lemma bayι_smooth (h : f.In S) (n) :
    (X.bayι p (Splaces ℚ S) q).app n ≫ (f.mapBay p S h).app n =
      (hear p n s).mapM (e.smooth_integral p h n) ≫
        (Y.bayι p (Splaces ℚ S) r).app n := by
  rw [← cancel_mono ((Y.loc p (Splaces ℚ S) arch).app n), Category.assoc,
    mapBay_loc_app, bayι_loc_assoc, e.waveι_smooth, Category.assoc, bayι_loc,
    Wide.Hom.mapM_loc_assoc]

end Rep

section
variable (w) (h : f.Allows w 0 0)

include h in
private lemma exists_mapReef :
    ∃ a : X.reef p (.finite w) ⟶ Y.reef p (.finite w),
      a ≫ Y.submerge p (.finite w) =
        X.submerge p (.finite w) ≫ f.mapWave p (.finite w) := by
  refine pool_factor _ _ _ (fun q n => ?_)
  obtain ⟨r,k⟩ := f.reaches q
  refine ⟨(floorHear p k.rep w n).mapJ (k.spec.floorHear_allows p h n) ≫
    (Y.reefι p (.finite w) r).app n,?_⟩
  change _ = (X.reefι p (.finite w) q).app n ≫ _
  rw [NatTrans.comp_app, Category.assoc, reefι_submerge, reefι_submerge_assoc,
    k.spec.waveι_finite]
  exact ((floorHear p k.rep w n).jetι_mapL_assoc (k.spec.floorHear_allows p h n) _).symm

/-- Action on the closed-disc tower. -/
def mapReef (f : X ⟶ Y) (h : f.Allows w 0 0) :
    X.reef p (.finite w) ⟶ Y.reef p (.finite w) :=
  (exists_mapReef p w h).choose

variable {w}

@[reassoc] lemma mapReef_submerge :
    f.mapReef p w h ≫ Y.submerge p (.finite w) =
      X.submerge p (.finite w) ≫ f.mapWave p (.finite w) :=
  (exists_mapReef p w h).choose_spec

@[reassoc] lemma mapReef_submerge_app (n) :
    (f.mapReef p w h).app n ≫ (Y.submerge p (.finite w)).app n =
      (X.submerge p (.finite w)).app n ≫ (f.mapWave p (.finite w)).app n :=
  NatTrans.congr_app (mapReef_submerge p h) n

@[reassoc] lemma Rep.reefι_mapReef (e : f.Rep m) (n) :
    (X.reefι p (.finite w) q).app n ≫ (f.mapReef p w h).app n =
      (floorHear p m w n).mapJ (e.floorHear_allows p h n) ≫
        (Y.reefι p (.finite w) r).app n := by
  rw [← cancel_mono ((Y.submerge p (.finite w)).app n), Category.assoc,
    mapReef_submerge_app, reefι_submerge_assoc, e.waveι_finite, Category.assoc,
    reefι_submerge, ← Band.Hom.jetι_mapL_assoc]

@[reassoc] lemma Rep.reefι_smooth {s : X.X q ⟶ Y.X r} {a : Wet s}
    (e : f.Rep (smooth s a)) (n) :
    (X.reefι p (.finite w) q).app n ≫ (f.mapReef p w h).app n =
      ((hear p n s).localMap (.finite w)).mapJ (e.smooth_allows p h n) ≫
        (Y.reefι p (.finite w) r).app n :=
  e.reefι_mapReef p h n

lemma mapReef_id (X : Shore R) (w) :
    mapReef p w (𝟙 X) (.id le_rfl) = 𝟙 _ := by
  rw [← cancel_mono (X.submerge p (.finite w)), mapReef_submerge, mapWave_id,
    Category.comp_id, Category.id_comp]

@[reassoc] lemma mapReef_comp (k : g.Allows w 0 0) :
    (f ≫ g).mapReef p w (h.comp k) = f.mapReef p w h ≫ g.mapReef p w k := by
  rw [← cancel_mono (Z.submerge p (.finite w)), mapReef_submerge, mapWave_comp,
    Category.assoc, mapReef_submerge, mapReef_submerge_assoc]

lemma mapReef_add (k : f'.Allows w 0 0) :
    (f+f').mapReef p w (h.add k) = f.mapReef p w h + f'.mapReef p w k := by
  rw [← cancel_mono (Y.submerge p (.finite w)), mapReef_submerge, mapWave_add,
    Preadditive.comp_add, Preadditive.add_comp, mapReef_submerge, mapReef_submerge]

end
end Hom

variable (R)

abbrev bays (S : Finset Nat.Primes) : Restrict R S ⥤ ℕᵒᵖ ⥤ R.sat.RAb where
  obj A := A.bay p (Splaces ℚ S)
  map f := f.under.mapBay p S f.mem
  map_id A := Hom.mapBay_id p A.toShore S
  map_comp f g := Hom.mapBay_comp p f.mem g.mem

instance : (bays R p S).Additive where
  map_add {_ _ f g} := Hom.mapBay_add p f.mem g.mem

abbrev reefs {U : Set Nat.Primes} (hw : w ∉ U) :
    Restrict R U ⥤ ℕᵒᵖ ⥤ R.sat.RAb where
  obj A := A.reef p (.finite w)
  map f := f.under.mapReef p w (f.mem _ hw)
  map_id A := Hom.mapReef_id p A.toShore w
  map_comp f g := Hom.mapReef_comp p (f.mem _ hw) (g.mem _ hw)

instance {U : Set Nat.Primes} (hw : w ∉ U) : (reefs R p hw).Additive where
  map_add {_ _ f g} := Hom.mapReef_add p (f.mem _ hw) (g.mem _ hw)

abbrev reefsι {U : Set Nat.Primes} (hw : w ∉ U) :
    reefs R p hw ⟶ Restrict.forget R U ⋙ waves R p (.finite w) where
  app A := A.submerge p (.finite w)
  naturality _ _ f := Hom.mapReef_submerge p (f.mem _ hw)

end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
