module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Braid

/-! Square through contact and pure hitches. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F : Face} {m : S.Records} {n : T.Records}
open Bench
namespace Rod
variable {v : Net U x F m} {w : Net V y F n}
  {Z : (hall U x F m).Obj} {W : (hall V y F n).Obj}

abbrev Strum (v : Net U x F m) (Z : (hall U x F m).Obj) := (gen U x F m).obj v ⟶ Z

def Chord {θ : hall U x F m ⟶ hall V y F n} (R : Rule θ)
    (t : Strum v Z) (u : Strum w W) : Prop :=
  ∃ v' w', ∃ i : Spoke θ v' w', ∃ (p : iso U x F m v' v) (q : iso V y F n w' w)
    (z : θ.h.obj Z ≅ W),
    R v' w' i ∧ Braid v' v p ∧ Braid w' w q ∧
      θ.h.map (p.hom ≫ t) ≫ z.hom = i.hom ≫ q.hom ≫ u

theorem Chord.tgt {θ : hall U x F m ⟶ hall V y F n} {R : Rule θ}
    {t : Strum v Z} {u : Strum w W} (g : Chord R t u) :
    Nonempty (θ.h.obj Z ≅ W) :=
  let ⟨_, _, _, _, _, z, _⟩ := g; ⟨z⟩


section grip

variable {m' : S.Records} {Z' : (hall U x F m').Obj}
  {a : Aglet I}
  (h : Live U x F m a) (k : Live U x F m' a)
  {X Y : Cord U x}

/-- The square through a lee ticket on the entire port side. -/
def Grip (θ : hall U x F m ⟶ hall U x F m')
    (t : Strum (seed h X) Z) (u : Strum (seed k Y) Z') : Prop :=
  ∃ B, ∃ (p : iso U x F m (seed h B) (seed h X))
    (q : iso U x F m' (seed k B) (seed k Y))
    (e : (h.lee .direct).post θ.h ≅ k.lee .direct) (z : θ.h.obj Z ≅ Z'),
    knot h B X p ∧ knot k B Y q ∧
      θ.h.map (p.hom ≫ t) ≫ z.hom = e.hom.app B ≫ q.hom ≫ u

end grip

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
