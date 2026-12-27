module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Boost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Outfit

/-!
# Realization on a shore
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

variable (R p)

/-- Integral low regime and rational strong arithmetic regime. -/
abbrev SeaL := RCat R.W.tameA .L
abbrev Current := SCat R.W.tameΛ .H
abbrev weakens : Current R ⥤ Fog R := SCat.forget _ _
abbrev ballastR := ballast R.W_isControlled .H

abbrev hullCore (X : Raw R.A) : RawDepth R := (RCat.core _ _).obj X

lemma fitEval (X : Raw R.A) : Keel.FitsCore (P3.Vol.Lat.tameSys R.sat) (R.evalLat.obj X) :=
  ((ferry R).obj (hullCore R X)).out.property

abbrev starSolo (X : Raw R.A) :
    (R.evalLat.obj X).unit p ≅ (ocean R p).obj (hullCore R X) :=
  seaSolo p (Stow.lower (Keel.solo .H _ (fitEval R X))) ()

/-- On cores, after passing through the sea solo, the mooring is given by
the unit arrow followed by calibration. -/
def TieSolo (K : Fleet R.sat p .H)
    (moor : (K.raw R.W_isControlled).Moor (hoist R.W .H) (ocean R p)) : Prop :=
  ∀ X : Raw R.A,
    (R.evalLat.obj X).unitι p ≫ (K.calibration.iso _ (fitEval R X)).hom =
    (starSolo R p X).hom ≫ moor.tie.app (hullCore R X)

structure Dolphin where
  K : Fleet R.sat p .H
  moor : (K.raw R.W_isControlled).Moor (hoist R.W .H) (ocean R p)
  solo : TieSolo R p K moor

opaque dolphin : Dolphin R p := {
  K := (seaOutfit R.sat p).fleet
  moor := (seaOutfit R.sat p).moor _
  solo := fun X => ((seaOutfit R.sat p).sample.iso_tie _ (fitEval R X)).trans <|
    congrArg (fun g => g.hom ≫ ((seaOutfit R.sat p).moor R.W_isControlled).tie.app (hullCore R X))
      (show (seaOutfit R.sat p).unit _ (fitEval R X) = starSolo R p X from
        seaOutfit_unit _ p _ (fitEval R X))
}

abbrev flotilla : Fleet R.sat p .H := (dolphin R p).K
abbrev keel : Keel R.sat.RAb (Current R) p := (flotilla R p).raw R.W_isControlled

lemma obeys : (keel R p).Obeys := (flotilla R p).obeys_raw _

abbrev spinlow := RCat.up R.W.tameA (Regime.L_le .H)

@[instance_reducible]
def shoaling : SeaL R ⥤ Current R where
  obj X := ((fog R).obj X).raiseStrong (potent_forget (𝟙 ((spinlow R ⋙ hoist R.W .H).obj X))).source
  map f := ((fog R).map f).raiseStrong (potent_forget ((spinlow R ⋙ hoist R.W .H).map f))
  map_id X := viaForget ((fog R).map_id X)
  map_comp f g := viaForget ((fog R).map_comp f g)

instance : (shoaling R).Additive :=
  inferInstanceAs ((spinlow R ⋙ hoist R.W .H).Additive)

def atoll : (keel R p).Moor (shoaling R) (surfaced R p) :=
  (dolphin R p).moor.pre (spinlow R)

abbrev Knots := Knot (weakens R) (keel R p).rev

variable {R}

abbrev coral (X : SeaL R) : Knots R p :=
  (atoll R p).knot _ X

abbrev line (X : SeaL R) : (surfaced R p).obj X ⟶ (keel R p).rev.obj ((shoaling R).obj X) :=
  (coral p X).i

lemma coral_tie (X : SeaL R) :
    (keel R p).Tie (line p X) :=
  (atoll R p).hooked X

lemma coral_map {X Y : SeaL R} (f : X ⟶ Y) :
    (coral p X).Lash (coral p Y) ((fog R).map f) ((surfaced R p).map f) :=
  (atoll R p).lash _ f

variable (R)

abbrev coreLow : Raw R.A ⥤ SeaL R := RCat.core _ _

abbrev gem := coreLow R ⋙ shoaling R

def shellMoor : (keel R p).Moor (gem R) (power R p) :=
  ((atoll R p).pre _).along (opening R p)

variable {R}

abbrev shell (X : Raw R.A) : Knots R p :=
  (shellMoor R p).knot _ X

lemma shell_tie (X : Raw R.A) : (keel R p).Tie (shell p X).i :=
  (shellMoor R p).hooked _

lemma shell_map {X Y : Raw R.A} (f : X ⟶ Y) :
    (shell p X).Lash (shell p Y) ((cabin R).map (R.W.extend.map f)) ((power R p).map f) :=
  (shellMoor R p).lash _ f

lemma shell_open (X : Raw R.A) :
    (shell p X).Lash (coral p ((coreLow R).obj X)) (𝟙 _) ((opening R p).hom.app X) :=
  ⟨𝟙 _, (weakens R).map_id _, by erw [(keel R p).rev.map_id, comp_id]⟩


/-! ## Standard ocean slots via basket -/

open Rec P3.Paired

variable (X : ℤ → SeaL R)

abbrev kelp : Slots (Fog R) :=
  weave (fun n => (fog R).obj (X n))

lemma whole_kelp : IntSlots (kelp X) :=
  .weave fun n => (potent_forget (𝟙 ((shoaling R).obj (X n)))).source

lemma potent_kelp : (kelp X).Potent where
  sum i := {
    fst := ((whole_kelp X).fst i).potent
    snd := ((whole_kelp X).snd i).potent
    inl := ((whole_kelp X).inl i).potent
    inr := ((whole_kelp X).inr i).potent
  }

abbrev floorKelp := (kelp X).raiseStrong (potent_kelp X)

abbrev reefSlots : Hawser (weakens R) (keel R p).rev where
  X := floorKelp X
  A := ⟨_, std (fun n => (surfaced R p).obj (X n))⟩
  i n := line p (X n)
  mono n := (coral_tie p (X n)).mono

lemma reefSlots_tie (i : ℤ) : (keel R p).Tie ((reefSlots p X).hook i) :=
  (reefSlots p X).tie (fun n => coral_tie p (X n)) i {
    fst := (obeys R p).integral ((whole_kelp X).sum i).fst
    snd := (obeys R p).integral ((whole_kelp X).sum i).snd
    inl := (obeys R p).integral ((whole_kelp X).sum i).inl
    inr := (obeys R p).integral ((whole_kelp X).sum i).inr
  }

/-! ## Singleton power equations -/

variable {Y Z : Raw R.A}

/-- Equation between two columns in the realized arithmetic singleton,
tested after clearing denominators at all finite precisions. -/
lemma sample_eq {W : R.sat.RAb} {U : Raw R.A}
    (f : (gem R).obj Y ⟶ (gem R).obj U) (g : (gem R).obj Z ⟶ (gem R).obj U)
    (u : W ⟶ (power R p).obj Y) (v : W ⟶ (power R p).obj Z)
    {d : ℕ} (pos : 0 < d) {a : Y ⟶ U} {b : Z ⟶ U}
    (ha : (gem R).map a = d • f) (hb : (gem R).map b = d • g)
    (e : ∀ n,
      u ≫ sampleπ p Y n ≫ (sampleAt R p n).map a =
      v ≫ sampleπ p Z n ≫ (sampleAt R p n).map b) :
    u ≫ (shell p Y).i ≫ (keel R p).rev.map f =
      v ≫ (shell p Z).i ≫ (keel R p).rev.map g := by
  have k : u ≫ (power R p).map a = v ≫ (power R p).map b :=
    sample_ext p fun n => by rw [assoc,assoc,sample_natural,sample_natural,e]
  have := (SharedCat.Frac.isLocal_none_iff _).mp ((obeys R p).rational ((gem R).obj U)) d pos
  rw [← cancel_mono (d • 𝟙 ((keel R p).rev.obj ((gem R).obj U))), assoc, assoc]
  have hit {Y : Raw R.A} (f : (gem R).obj Y ⟶ (gem R).obj U) (a : Y ⟶ U)
      (ha : (gem R).map a = d • f) :
      (shell p Y).i ≫ (keel R p).rev.map f ≫ (d • 𝟙 _) =
      (power R p).map a ≫ (shell p U).i := by
    rw [Preadditive.comp_nsmul, comp_id, ← Functor.map_nsmul, ← ha]
    exact ((shellMoor R p).naturality a).symm
  rw [assoc,assoc,hit f a ha,hit g b hb,← assoc,k,assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
