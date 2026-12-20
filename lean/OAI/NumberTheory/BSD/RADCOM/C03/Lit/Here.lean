module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector

/-!
# Here systems: arithmetic systems viewed only through places

`W : Coh`, `[W.Here]`: includes Core. `W.place r` for all rational
places including infinity, weight one, extended.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

class Here (W : Coh) extends W.Core where
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

variable (W : Coh) [W.Here]

abbrev place (r : RP) : W.Place := Here.places r

@[simp] lemma place_weight (r) : (W.place r).weight = 1 := Here.weight _
lemma extended (r) : (W.place r).Extended := Here.extended _
lemma coprime {r q} (h : r ≠ q) : (W.place r).Coprime (W.place q) :=
  Here.coprime h

namespace Map

variable {W} {V : Coh} [V.Here]

class Here (F : W.Map V) : Prop where
  places (r) : F.SpecPlaces (W.place r) (V.place r)

lemma place (F : W.Map V) [F.Here] (r) :
    F.SpecPlaces (W.place r) (V.place r) :=
  Here.places _

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
