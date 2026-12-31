module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Employ
import OAI.NumberTheory.Langlands.ChargePull

/-!
# Agreement at an origin (e.g. thin comparison), expanded to a two-spark palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open _root_.CategoryTheory
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {x : Years L (G.script.theme I)} {b : U.Branch V}
variable {d : J → Multiplier} {k : Shift x b (v.years d)}
variable {B C : Bonus D v}

namespace Bonus

/-- Agreement from an origin via one particular boarding. -/
def Accord (B C : Bonus D v) (p : Spark g) (A : Face) (ν : J → Multiplier)
    (k : Shift x b (v.years d)) (i : G.Pad U) (n : (G.script.theme J).Records) :
    Prop :=
  (D.emit k p.face i.data n).pull (B.read d ν p A (i.roll b n)) =
  (D.emit k p.face i.data n).pull (C.read d ν p A (i.roll b n))

abbrev Boards (k : Shift x b (v.years d)) (p : Spark g) (A : Face) (i : G.Pad U)
    (n : (G.script.theme J).Records) :=
  k.Boarded (G.workPatch p A) i n

abbrev Channel (D : Depot L) (k : Shift x b (v.years d)) (p : Spark g)
    (A : Face) :=
  D.Channel k ⊤ ⊤ (G.workPatch p A) (G.workPatch p A) p.face A

variable {i j : G.Pad U} {n m : (G.script.theme J).Records}
  {ν : J → Multiplier}

omit [Serre.Available] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Works.rise (hi : G.Works p A i) (b : U.Branch V) :
    OnRamp b ⊤ ⊤ (G.workPatch p A) p.face A i :=
  ⟨hi,hi.in_time.play b.playback⟩

variable (ch : Channel D k p A)
include ch

lemma Regular.carry (hb : B.Regular p A) (ν : J → Multiplier)
    (hi : G.Works p A i) (u : Boards k p A i n) (hj : G.Works p A j)
    (w : Boards k p A j m) (t : i.tempo = j.tempo) :
    (D.walk x (G.workPatch p A) p.face A i j).pull
      ((D.emit k p.face j.data m).pull (B.read d ν p A (j.roll b m))) =
    (D.emit k p.face i.data n).pull (B.read d ν p A (i.roll b n)) := by
  have sq :
      D.walk x (G.workPatch p A) p.face A i j ≫ D.emit k p.face j.data m =
      D.emit k p.face i.data n ≫ D.walk (v.years d) (G.workPatch p A)
        p.face A (i.roll b n) (j.roll b m) :=
    (ch.square (hi.rise b) (hj.rise b) u w t.le).w
  have u' := u.fits (hi.rise b)
  have w' := w.fits (hj.rise b)
  have z := hb.honest.choose_spec.charge d ν w'
  have t' : (i.roll b n).tempo ≤ (j.roll b m).tempo := by
    change i.tempo.roll b ≤ j.tempo.roll b
    exact (congrArg (·.roll b) t).le
  rw [← z.pull_comp, sq, z.pull_comp, hb.walk d ν u' w' t']

variable (hb : B.Regular p A) (hc : C.Regular p A)
include hb hc

/-- Suppose at the single-spark surface we can start at any pad and get
agreement via *some* boarding. Then even in a larger campaign, every
boarding gives agreement. -/
lemma of_origin {s : Stage g.d.N}
    (w : G.bureau.GCharter s) (hp : p.Short)
    (orig : ∀ j, G.Works p p.face j →
      ∃ m, Boards k p p.face j m ∧ B.Accord C p p.face ν k j m)
    (hi : G.Works p A i) (u : Boards k p A i n) :
    B.Accord C p A ν k i n := by
  let j := G.seat p p.face i.tempo
  have hj : G.Works p p.face j := Gov.employ w hp le_rfl hi.in_time
  obtain ⟨m, hm, ac⟩ := orig j hj
  have le := hi.pal.1.trans hi.pal.2
  have um : G.Works p p.face (j.roll b m) := hm.fits (hj.rise b)
  have hj' := hj.expand w hp le
  have um' := um.expand w hp le
  have hm' : Boards k p A j m := ⟨um'.works,hm.links⟩
  unfold Accord at *
  rw [← hb.carry ch ν hi u hj' hm' rfl, ← hc.carry ch ν hi u hj' hm' rfl,
    hb.base d ν um um', hc.base d ν um um', ac]

end Bonus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
