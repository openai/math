module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Block

/-!
# The canonical signal for compact comparison

* `signal D e S` for actual Rational atlas on axis prefixes.
* `coil` axis tower, `coilMap` route map.
* `play` evaluation into axis limit, `play_read`.
* `discCoil` for the matching disc dial.

The output theorem `pact` (and disc comparison) is elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb

open Common SharedCat Opposite P3.Raw Spiral Strict

variable {C : Context} (D : Sheet C) (e : ℕ ↪o ℝ)


section

variable {n m k : Node} (X : Station n) {Y : Station m} {Z : Station k}

/-- Axis-ordered tower at a station. -/
abbrev coil : ℕᵒᵖ ⥤ CochainComplex (Book C) ℤ :=
  (tower e (-1)).obj (X.faces D)

abbrev coilMap {X : Station n} (r : Route X Y) :
    coil D e X ⟶ coil D e Y :=
  (tower e (-1)).map (r.faceMap D)

lemma coilMap_trans {X : Station n} (r : Route X Y) (s : Route Y Z) :
    coilMap D e (r.trans s) = coilMap D e r ≫ coilMap D e s := by
  unfold coilMap
  rw [Route.trans_faceMap, Functor.map_comp]

lemma coilMap_refl : coilMap D e (Route.refl X) = 𝟙 _ := by
  unfold coilMap
  rw [Route.refl_faceMap, CategoryTheory.Functor.map_id]

lemma coilMap_square {n' : Node} {X : Station n} {W : Station n'}
    (r : Route X Y) (s : Route Y Z) (r' : Route X W) (s' : Route W Z)
    (h : r.trans s = r'.trans s') :
    coilMap D e r ≫ coilMap D e s = coilMap D e r' ≫ coilMap D e s' := by
  rw [← coilMap_trans, ← coilMap_trans, h]

def playCone : Cone (coil D e X) where
  pt := D.CW.obj X.ambient
  π :=
    { app := fun a => X.eval D (block e a.unop)
      naturality := fun _ _ f =>
        (Category.id_comp _).trans (X.eval_omit D (block_mono e f.unop.le)).symm }

/-- Evaluation into the limit of formal prefixes. -/
def play : D.CW.obj X.ambient ⟶ limit (coil D e X) :=
  limit.lift _ (playCone D e X)

lemma play_π (a : ℕᵒᵖ) :
    play D e X ≫ limit.π _ a = X.eval D (block e a.unop) :=
  limit.lift_π (playCone D e X) a

lemma play_read {j : ℕ} (s : Finset ℝ) (v : Visible e s) (h : s.card = j+1)
    (a : Wheel C n) (ha : s ⊆ a.val.face) :
    (play D e X).f j ≫ Spiral.read e (-1) (X.faces D) j s ≫ X.proj D a ha =
      Pro.const.map (X.read D a (FaceRead.vertices s h)
        (fun k => ha (FaceRead.mem _ _ k))) := by
  obtain ⟨b, hb, hne⟩ := v
  erw [read_eq _ _ _ _ _ b hb hne, Category.assoc, ← Category.assoc, ← comp_f]
  erw [show play D e X ≫ project e (-1) _ b = _ from play_π D e X (op b)]
  exact X.eval_proj D _ _ h a ha

end

variable {S : Finset Nat.Primes}


abbrev gRoute {N N' : FRep (GalS ℚ S)} (f : N ⟶ N') :
    Route ((rational S).M N) ((rational S).M N') :=
  (rational S).glob.coeff (Atlas.globDial ℚ S) f

abbrev lRoute {N N' : FRep (GalS ℚ S)} (f : N ⟶ N') (v : Place ℚ) :
    Route ((rational S).L N v) ((rational S).L N' v) :=
  ((rational S).laur v).coeff ((rational S).locDial v) f

lemma coilMap_loc {N N' : FRep (GalS ℚ S)} (f : N ⟶ N') (v : Place ℚ) :
    coilMap D e (gRoute f) ≫ coilMap D e ((rational S).locRoute N' v) =
    coilMap D e ((rational S).locRoute N v) ≫ coilMap D e (lRoute f v) :=
  coilMap_square D e _ _ _ _ rfl

abbrev score (N : FRep (GalS ℚ S)) : Score S (Book C) where
  G := coil D e ((rational S).M N)
  B := coil D e ((rational S).L N (SPlace.arch S))
  L q := coil D e ((rational S).L N (SPlace.rat q q.prop))
  arch := coilMap D e ((rational S).locRoute N (SPlace.arch S))
  fin q := coilMap D e ((rational S).locRoute N (SPlace.rat q q.prop))

abbrev scoreMap {N N' : FRep (GalS ℚ S)} (f : N ⟶ N') :
    (score D e N).Map (score D e N') where
  G := coilMap D e (gRoute f)
  B := coilMap D e (lRoute f (SPlace.arch S))
  L q := coilMap D e (lRoute f (SPlace.rat q q.prop))
  arch := coilMap_loc D e f (SPlace.arch S)
  fin q := coilMap_loc D e f (SPlace.rat q q.prop)

/-- The canonical rational signal. -/
abbrev signal (S : Finset Nat.Primes) : Signal S D.W Pro.const where
  score := score D e
  map := scoreMap D e
  evalG N := play D e ((rational S).M N)
  evalB N := play D e ((rational S).L N (SPlace.arch S))
  evalL N q := play D e ((rational S).L N (SPlace.rat q q.prop))

/-- Separate disc axis tower with matched dial. -/
abbrev discCoil {q : Nat.Primes} (h : q ∉ S) :
    FRep (GalS ℚ S) ⥤ ℕᵒᵖ ⥤ CochainComplex (Book C) ℤ :=
  (ratDisc q).faces D (rational.discDial h) ⋙ tower e (-1)

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
