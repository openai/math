module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Local.LocalPour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crest

/-!
# Finite Laurent markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4
open P3.Raw Wide Shore SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {D : Context} {Y : Primary} (m : Marking Y)
variable {X X' : Ribbon} (hx : X.Valid D) (hx' : X'.Valid D)
variable (S : Sheet D)

namespace Marking

variable (p : Nat.Primes)

/-- Finite stroke column on the rational reference band. -/
@[instance_reducible] def smudgeQ :
    ((hx.shore m.E).band p).Local S.lamp.rational :=
  m.stroke S X 0 (.finite p)

lemma smudgeQ_depth : (m.smudgeQ hx S p).Depth 0 :=
  m.stroke_depth S hx 0 (.finite p)

/-- The unit local expansion at cutoff zero, finite place. -/
@[instance_reducible] def glossQ :
    ((hx.shore .unit).band p).Local S.lamp.rational :=
  (S.white X 0).toQ.view (.finite p)

lemma glossQ_depth : (glossQ hx S p).Depth 0 :=
  (S.white_depth hx 0 (.finite p)).toQ

lemma smudgeQ_pi (e : X.base = S) :
    (m.smudgeQ hx S p).map ((hx.coeff m.π).carry.band p) = glossQ hx S p := by
  rw [((hx.coeff m.π).rep 0).band_zero]
  exact m.stroke_pi S hx e 0 _

private lemma moveQ (e : X.base = S) (e' : X'.base = S) (h : X.Via X')
    {q} (s : X.star.CanSwitch X'.star 0 q) :
    (m.smudgeQ hx S p).map ((hx.ferry hx' h m.E).band p) =
      (m.stroke S X' q (.finite p)).map ((hx'.shore m.E).slide p q 0) := by
  have t := (hx.rep_ferry hx' h (A := m.E) (.inl s)).slide_band p
  rw [slide_refl,id_comp] at t
  rw [t,← Band.Local.map_map]
  exact congrArg (Band.Local.map · _) (m.stroke_same S hx hx' e e' h.star s _)

lemma smudgeQ_ferry (e : X.base = S) (e' : X'.base = S) (h : X.Via X') :
    (m.smudgeQ hx S p).map ((hx.ferry hx' h m.E).band p) = m.smudgeQ hx' S p := by
  obtain ⟨q,s,t⟩ := ((hx'.arithmetic.switch_eventually h.star 0).and
    (hx'.arithmetic.switch_eventually le_rfl 0)).exists
  rw [m.moveQ hx hx' S p e e' h s,
      ← m.moveQ hx' hx' S p e' e' (.refl _) t, hx'.ferry_refl,
      id_band, Band.Local.map_id]


variable (J : Fog D.R ⥤ C) [J.Additive]

@[instance_reducible] def smudge :
    ((hx.shore m.E).reel J p).Local ((floorJ J).obj S.lamp.rational) :=
  (m.smudgeQ hx S p).push (floorJ J) _

@[instance_reducible] def gloss :
    ((hx.shore .unit).reel J p).Local ((floorJ J).obj S.lamp.rational) :=
  (glossQ hx S p).push (floorJ J) _

lemma smudge_depth : (m.smudge hx S p J).Depth 0 :=
  (m.smudgeQ_depth hx S p).push (floorJ J) _

lemma gloss_depth : (gloss hx S p J).Depth 0 :=
  (glossQ_depth hx S p).push (floorJ J) _

lemma smudge_pi (e : X.base = S) :
    (m.smudge hx S p J).map ((hx.coeff m.π).carry.reel J p) = gloss hx S p J := by
  unfold smudge gloss Hom.reel
  rw [← Band.Local.map_push, smudgeQ_pi _ _ _ _ e]

lemma smudge_ferry (e : X.base = S) (e' : X'.base = S) (h : X.Via X') :
    (m.smudge hx S p J).map ((hx.ferry hx' h m.E).reel J p) =
      m.smudge hx' S p J := by
  unfold smudge Hom.reel
  rw [← Band.Local.map_push, smudgeQ_ferry _ _ _ _ _ e e']

lemma smudge_app (l) :
    (m.smudge hx S p J).app (m.smudge_depth hx S p J) l =
      (floorJ J).map ((m.smudgeQ hx S p).app (m.smudgeQ_depth hx S p) l) :=
  Band.Local.push_app ..

lemma gloss_app (l) :
    (gloss hx S p J).app (gloss_depth hx S p J) l =
      (floorJ J).map ((glossQ hx S p).app (glossQ_depth hx S p) l) :=
  Band.Local.push_app ..

end Marking
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
