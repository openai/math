module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Stow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic

/-!
# Calibrated realization on arithmetic depth

`Fleet` packages the realization on Lat-depth, and makes available
its pullback to Raw. The interface goes from the axioms
`Outfit` for an *integral* evaluation to a Fleet and a mooring
relating the rational realization to that evaluation. The axioms
used here are natural core isomorphisms and completeness and
torsion-freeness at integral level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
open _root_.CategoryTheory CategoryTheory Limits Category Depth SharedCat

namespace Keel

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℕ C]
variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
  [RankCat D] [RankCat E] [IntegralCat D] [IntegralCat E]
  {T : TameSys D} {S : TameSys E}
  [T.Law] [S.Law] [T.RankComplete] [S.RankComplete]
  [T.integral.RankComplete] [S.integral.RankComplete]
  {r : Regime} {p : ℕ} {F : E ⥤ D} [F.Additive]
  {K : Keel C (SCat T r) p}

lemma Obeys.pull (h : K.Obeys) (i : IEmbed S T F) : (K.pull (i.strong r)).Obeys where
  prime := h.prime
  integral {X Y f} hf := h.integral (f := (i.strong r).map f) (fun y x =>
    (i.intMap_iff (X.iseq.int () x) (Y.iseq.int () y)).mpr (hf y x))

def Calibration.pull {R : D ⥤ C} {U : D → C} {u : ∀ X, U X ⟶ R.obj X}
    (c : K.Calibration R u) (i : IEmbed S T F) :
    (K.pull (i.strong r)).Calibration (F ⋙ R) (fun X => u (F.obj X)) where
  iso X h :=
    c.iso (F.obj X) (i.integral.rtame h)
  tie X h := by
    have k := c.tie (F.obj X) (i.integral.rtame h)
    exact ⟨k.mono,k.wt_eq⟩
  naturality {X Y hX hY} f :=
    c.naturality (X := F.obj X) (Y := F.obj Y)
      (hX := i.integral.rtame hX) (hY := i.integral.rtame hY) ((i.strong r).map f)

end Keel

open P3.Vol Keel

universe u
variable {P : Probe.{u}} [P.Saturated]
variable {W : Lat P}

/-- Calibrated keel on strong Lat-depth. -/
structure Fleet (P : Probe.{u}) [P.Saturated] (p : Nat.Primes) (r : Regime) extends
    Keel P.RAb (SCat (Lat.tameSys P) r) p where
  obeys : toKeel.Obeys
  calibration : toKeel.Calibration (Lat.adicFunctor P p) (fun X => X.unitι p)

/-- Base change to lattice-depth. -/
abbrev ballast (h : W.IsControlled) (r : Regime) :=
  (W.eval_iembed (b := true) (fun _ => h)).strong r

variable {p : Nat.Primes} {r : Regime}

namespace Fleet
variable (K : Fleet P p r) (h : W.IsControlled)

/-- Restriction of realization to strong raw-depth. -/
abbrev raw : Keel P.RAb (SCat W.tameΛ r) p :=
  K.toKeel.pull (ballast h r)

lemma obeys_raw : (K.raw h).Obeys :=
  K.obeys.pull _

def calibration_raw :
    (K.raw h).Calibration (W.eval ⋙ Lat.adicFunctor P p)
      (fun X => (W.eval.obj X).unitι p) :=
  K.calibration.pull _

end Fleet

/-- Strong incarnation of integral raw-depth. -/
abbrev hoist (W : Lat P) (r : Regime) :=
  W.extendRCat r ⋙ ICat.strong W.tameΛ r

/-- Lattice base change on integral depth. -/
abbrev ballastA (h : W.IsControlled) (r : Regime) :=
  (W.evalA_rembed (b := true) (fun _ => h)).functor r

lemma solo_entry_int {X Y : Lat P} {hX hY}
    (f : Stow.lower (solo r (T := Lat.tameSys P) X hX) ⟶ Stow.lower (solo r Y hY)) :
    (f.mat () ()).Integral :=
  let ⟨_,h⟩ := f.rbound
  h.int () () ()

/-- Input axioms for the evaluation on integral lattice depth. -/
structure Outfit (p : Nat.Primes) (F : ICat (Lat.tameSys P) r ⥤ P.RAb) where
  stow : Stow p F
  unit (X : Lat P) (h : FitsCore (Lat.tameSys P) X) :
    X.unit p ≅ F.obj (Stow.lower (solo r X h))
  naturality {X Y : Lat P} {hX hY}
    (f : Stow.lower (solo r X hX) ⟶ Stow.lower (solo r Y hY)) :
    Adic.Hat.map p ((f.mat () ()).disc (solo_entry_int f)) ≫ (unit Y hY).hom =
      (unit X hX).hom ≫ F.map f

attribute [reassoc] Outfit.naturality

namespace Outfit
variable {F : ICat (Lat.tameSys P) r ⥤ P.RAb} [F.Additive] (o : Outfit p F)

def sample :
    o.stow.keel.Sample (Lat.adicFunctor P p) (fun X => X.unitι p) where
  tie X h := (o.unit X h).hom ≫ o.stow.pole _
  tied X h := (o.stow.pole_tie _).pre (o.unit X h)
  hull X := Frac.hull_ι _ _
  natural {X Y hX hY} f hf := by
    obtain ⟨g,rfl⟩ := Stow.lifts f hf
    refine ⟨_, ?_, (Lat.unitι_adic p _ (solo_entry_int g)).symm⟩
    erw [o.naturality_assoc g]
    erw [assoc]
    exact (o.unit X hX).hom ≫= o.stow.moor.naturality g

def fleet : Fleet P p r where
  toKeel := o.stow.keel
  obeys := o.stow.obeys
  calibration := o.sample.calibration o.stow.obeys

def moor (h : W.IsControlled) :
    (o.fleet.raw h).Moor (hoist W r) (ballastA h r ⋙ F) where
  tie := (o.stow.moor.pre (ballastA h r)).tie
  tied X := by
    have k := (o.stow.moor.pre (ballastA h r)).tied X
    exact ⟨k.mono,k.wt_eq⟩

end Outfit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
