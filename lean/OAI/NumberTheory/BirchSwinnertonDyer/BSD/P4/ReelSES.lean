module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand

/-!
# Exactness at finite reels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4
open SharedCat Wide Shore

variable {C : Type*} [Category* C] [Abelian C]

namespace Calm
variable {R : P2.Realization} (J : Fog R ⥤ C) [J.Additive]
variable {X Y : Calm R} (f : X ⟶ Y)
variable {p : Nat.Primes} {k l k' l' : ℝ}

lemma carry_band_app (u : f.carry.Allows p k k') (v : f.carry.Allows p l l') :
    (f.carry.band p).app u v =
      (rat R).map (((f.app 0).localMap (.finite p)).app
        ((carry_allows f _).mp u) ((carry_allows f _).mp v)) := by
  have h := (f.rep 0).drift_band u v
  erw [drift_zero, drift_zero, id_comp, comp_id] at h
  exact h

lemma carry_reel_app (u : f.carry.Allows p k k') (v : f.carry.Allows p l l') :
    (f.carry.reel J p).app (u.reel J) (v.reel J) =
      (floorJ J).map ((rat R).map (((f.app 0).localMap (.finite p)).app
        ((carry_allows f _).mp u) ((carry_allows f _).mp v))) := by
  rw [reel_app J u v, carry_band_app]

end Calm
namespace Ribbon.Valid

variable {D : Context} {X : Ribbon} (hx : X.Valid D)
variable (J : Fog D.R ⥤ C) [J.Additive]
variable {Y Z U : Primary} {f : Y ⟶ Z} {g : Z ⟶ U}

lemma coeff_carry_allows (f : Y ⟶ Z) (p : Nat.Primes) (k : ℝ) :
    (hx.coeff f).carry.Allows p k k :=
  (Calm.carry_allows _ 0).mpr ((hx.coeff_free f 0 _).refl k)

lemma coeff_reel_fits (f : Y ⟶ Z) (p : Nat.Primes) :
    ((hx.coeff f).carry.reel J p).Fits 1 := by
  intro k
  simpa using (hx.coeff_carry_allows f p k).reel J


lemma coeff_reel_app_ses (h : Coeff.Designated f.hom g.hom) (p) (k l) :
    IsSES
      (((hx.coeff f).carry.reel J p).app ((hx.coeff_carry_allows f p k).reel J)
        ((hx.coeff_carry_allows f p l).reel J))
      (((hx.coeff g).carry.reel J p).app ((hx.coeff_carry_allows g p k).reel J)
        ((hx.coeff_carry_allows g p l).reel J)) := by
  rw [Calm.carry_reel_app J _ (hx.coeff_carry_allows f p k) (hx.coeff_carry_allows f p l),
      Calm.carry_reel_app J _ (hx.coeff_carry_allows g p k) (hx.coeff_carry_allows g p l)]
  let S := (primary_eses hx h 0).band ((hx.shore Y).frame 0)
    ((hx.shore Z).frame 0) ((hx.shore U).frame 0) (.finite p) k l
  exact ((S.map (rat D.R)).map (floorJ J)).ses.isSES


lemma coeff_head_ses (h : Coeff.Designated f.hom g.hom) (p l) :
    IsSES
      (((hx.coeff f).carry.reel J p).headMap ((hx.coeff_carry_allows f p l).reel J))
      (((hx.coeff g).carry.reel J p).headMap ((hx.coeff_carry_allows g p l).reel J)) :=
  Band.Hom.isSES_headMap (hx.coeff_reel_fits J f p) (hx.coeff_reel_fits J g p)
    l fun k => hx.coeff_reel_app_ses J h p k l

end Ribbon.Valid
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
