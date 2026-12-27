module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Smudge

/-!
# Contact readings in Laurent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4

open SharedCat P3.Raw Shore

variable {D : Context} {Y : Primary} {X : Ribbon}
variable (m : Marking Y) (S : Sheet D) (hx : X.Valid D)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Fog D.R ⥤ C) [J.Additive]
variable (p : Nat.Primes)
namespace Marking


lemma floor0 : (0 : ℝ) ≤ -(0 : Caps) (.finite p) := by simp

lemma glossQ_app (l) :
    (glossQ hx S p).app (glossQ_depth hx S p) l =
      (rat D.R).map (((S.white X 0).view (.finite p)).app (S.white_depth hx 0 _) l) :=
  Wide.Band.Local.push_app (rat D.R) ((hx.shore .unit).can p 0) _ l

lemma white_lip (l) :
    (fog D.R).map (S.whiteΓ hx 0) ≫ (hx.shore .unit).lip 0 0 p l (floor0 p) =
      passage S.lamp ≫ (cabinAQ D.R).map
        ((glossQ hx S p).app (glossQ_depth hx S p) l) := by
  rw [lip, bendBand_zero, ← assoc, ← Functor.map_comp, Sheet.whiteΓ_residue, glossQ_app]
  exact passage_naturality _

private lemma mist_passage {R : P2.Realization} {U V : Log.Raw R.A}
    (f : U.rational ⟶ V.rational) :
    Log.Proj.Hom.mist f ≫ passage V = passage U ≫ (cabinAQ R).map f := by
  erw [passage_eq, passage_eq, comp_id]
  exact (id_comp _).symm

variable {m S hx} in
lemma Contact.y_lip (t : m.Contact S hx) (l) (h : t.Matches p l) :
    t.y ≫ (hx.shore m.E).lip 0 0 p l (floor0 p) =
      passage S.lamp ≫ (cabinAQ D.R).map
        ((m.smudgeQ hx S p).app (m.smudgeQ_depth hx S p) l) := by
  rw [lip, bendBand_zero, ← assoc, h l le_rfl]
  exact mist_passage _


@[instance_reducible] def glossPath :
    (flash J).obj S.candle ⟶ IP.const.obj ((floorJ J).obj S.lamp.rational) :=
  (mist J).map (passage S.lamp)

instance : IsIso (glossPath S J) :=
  inferInstanceAs (IsIso ((mist J).map (passage S.lamp)))

lemma white_piece (l) :
    (flash J).map (S.whiteΓ hx 0) ≫ (hx.shore .unit).piece J 0 0 p l (floor0 p) =
      glossPath S J ≫ IP.const.map ((gloss hx S p J).app (gloss_depth hx S p J) l) := by
  rw [gloss_app]
  exact ((mist J).map_comp _ _).symm.trans
    ((congrArg ((mist J).map) (white_lip S hx p l)).trans ((mist J).map_comp ..))

variable {m S hx} in
lemma Contact.y_piece (t : m.Contact S hx) (l) (h : t.Matches p l) :
    (mist J).map t.y ≫ (hx.shore m.E).piece J 0 0 p l (floor0 p) =
      glossPath S J ≫ IP.const.map ((m.smudge hx S p J).app (m.smudge_depth hx S p J) l) := by
  rw [smudge_app]
  exact ((mist J).map_comp _ _).symm.trans
    ((congrArg ((mist J).map) (t.y_lip p l h)).trans ((mist J).map_comp ..))

lemma white_strand :
    (flash J).map (S.whiteΓ hx 0) ≫ (hx.shore .unit).strand J 0 0 p (floor0 p) =
      glossPath S J ≫ (gloss hx S p J).flow (gloss_depth hx S p J) :=
  Wide.Band.tail_ext _ fun l => by rw [assoc, strand_π, white_piece, assoc, Wide.Band.Local.flow_π]


variable (T : Set Nat.Primes)

/-- White meromorphic section. -/
def whiteMer : (flash J).obj S.candle ⟶ (hx.shore .unit).mer J T :=
  (flash J).map (S.whiteΓ hx 0) ≫ (hx.shore .unit).ι J 0 Support.zero

@[reassoc]
lemma whiteMer_local :
    whiteMer S hx J T ≫ (hx.shore .unit).merLocal J T p =
      glossPath S J ≫ (gloss hx S p J).pour := by
  rw [whiteMer,assoc,ι_merLocal _ _ _ _ (floor0 p), ← assoc, white_strand, assoc, Wide.Band.Local.flow_ι]

omit [J.Additive] in
@[reassoc] lemma whiteMer_betti :
    whiteMer S hx J T ≫ (hx.shore .unit).merBetti J T =
      (flash J).map (S.whiteΓ hx 0 ≫ (hx.shore .unit).β 0 0) := by
  rw [whiteMer,assoc,ι_merBetti,Functor.map_comp]


namespace Contact
variable {m S hx} (t : m.Contact S hx)

/-- Meromorphic lift. -/
def mer : (flash J).obj S.candle ⟶ (hx.shore m.E).mer J T :=
  (mist J).map t.y ≫ (hx.shore m.E).ι J 0 Support.zero

lemma mer_head (l) (h : t.Matches p l) :
    t.mer J T ≫ (hx.shore m.E).merLocal J T p ≫ ((hx.shore m.E).reel J p).headπ l =
      glossPath S J ≫ (m.smudge hx S p J).pour ≫ ((hx.shore m.E).reel J p).headπ l := by
  rw [mer, assoc, ι_merLocal_head _ _ _ _ (floor0 p), ← assoc, t.y_piece J p l h, assoc,
    Wide.Band.Local.pour_head _ (m.smudge_depth ..)]


omit [J.Additive] in
lemma mer_pi (h : (hx.coeff m.π).carry.In T) :
    t.mer J T ≫ h.merMap J = whiteMer S hx J T := by
  rw [mer, assoc, h.ι_merMap J ((hx.fits_coeff m.π).pays_zero 0 0) Support.zero Support.zero,
    ← assoc, whiteMer]
  congr 1
  exact ((mist J).map_comp _ _).symm.trans (congrArg ((mist J).map) t.y_pi)

lemma mer_sub :
    t.mer J T ≫ (hx.shore m.E).merBetti J T - (flash J).map (m.inkB S hx) =
      (mist J).map (t.b ≫ (fog D.R).map (hx.coeff m.ι).carry.betti) := by
  rw [mer, assoc, ι_merBetti, t.b_i, Functor.map_sub, Functor.map_comp]
  rfl

end Contact
end Marking
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
