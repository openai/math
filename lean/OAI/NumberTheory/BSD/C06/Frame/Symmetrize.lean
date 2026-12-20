module

public import OAI.NumberTheory.BSD.C06.Frame.Input
public import OAI.NumberTheory.BSD.C06.Frame.Model
public import OAI.NumberTheory.BSD.C06.Forge.Lim
public import OAI.NumberTheory.BSD.C06.Orient.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Frame

open RankCircuits.EC (Geo)
open Edge

def Packed (E : Geo) (R : RankStage) : Prop :=
  ∃ (A : R.C.Obj) (T : Tape E R Unit A),
    A.vol = 1 ∧ T.Strong ∧
    ∀ c : Color,
      (let u := Pattern.dbl c () ()
       ∃ m : Model E R u.scope A,
         T.Fits u m ∧
         testPair (base c) (twin c) (EP.shift (dflt u.scope) • m.euler) = 1 ∧
         (c = .M → testPhase (base c) (twin c) (EP.shift (dflt u.scope) • m.euler) < 1))

class Formation : Prop where
  form {E : Geo} {R} {P : RankStage → Prop} :
    RankStage.UltraClosed P → Input E R → P R → ∃ S, P S ∧ Packed E S

open ShaFiniteness ShaFiniteness.Stage

/-- Model construction API for Formation. -/
class Maker : Prop where
  default_val {E : Geo} {R : RankStage} {A : R.C.Obj} {s} (m : Model E R s A) :
    m.euler (dflt s) = A.vol
  place {E : Geo} {R : RankStage} {A : R.C.Obj} {u v : Pattern Unit} {f}
      (m : Model E R v.scope A) :
    Tape.Diagonal v m → Renames u.scope f → u.rename f ≤ v →
    ∃ p : Model E R u.scope A,
      Tape.Diagonal u p ∧
      EP.shift (dflt u.scope) • p.euler =
        EP.pre (graphW u.scope f) (EP.shift (dflt v.scope) • m.euler) ∧
      ∀ e : Edge, e.scope ⊆ u.scope → p.profile e = m.profile (e.rename f)
  pair {E : Geo} {R : RankStage} {A B : R.C.Obj} {u v : Pattern Unit}
      (m : Model E R u.scope A) (n : Model E R v.scope B) :
    Tape.Diagonal u m → Tape.Diagonal v n → Disjoint u.scope v.scope →
    ∃ p : Model E R (u ∪ v).scope (A ⊗ₒ B),
      Tape.Diagonal (u ∪ v) p ∧ EP.Split u.scope v.scope p.euler m.euler n.euler
  scale {E : Geo} {R : RankStage} {A : R.C.Obj} {s}
      (m : Model E R s A) (c : ℝ) :
    0 < c → ∃ (B : R.C.Obj) (p : Model E R s B),
      B.vol = c * A.vol ∧ p.euler = c • m.euler

end OAI.NumberTheory.BSD.C06.Frame
