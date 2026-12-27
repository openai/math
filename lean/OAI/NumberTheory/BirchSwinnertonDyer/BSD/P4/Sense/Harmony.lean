module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Dial

/-!
# Voice operations

Transferring squares between sensor steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open SharedCat P2 Log LegTwist

namespace Sense
variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {p : Nat.Primes} (S : Sense R p I)

abbrev tenor (x : Wrd I) (ps : List (Cut (STw p I))) :=
  (LegTwist.slice 0).functor ⋙ S.slot x ps

abbrev Aria (x y : Wrd I) (ps) :=
  Sat (S.tenor x ps) (S.tenor y ps)

variable {S} {x y : Wrd I} {ps qs : List (Cut (STw p I))} {d : SBase p I}

/-- Commutes with restriction square. -/
def Harmonize (f : S.Aria x y ps d) (g : S.Aria x y qs d) : Prop :=
  ∀ (r : S.Restr ps qs) (a b h),
    (S.res x r).app (plain a) ≫ g.app a b h = f.app a b h ≫ (S.res y r).app (plain b)

lemma Step.tenor {a b : SBase p I} (h : S.Step ps (plain a) qs (plain b))
    (r : S.Restr ps qs) (x) :
    h.hom x = (S.res x r).app (plain a) ≫ (S.tenor x qs).map (homOfLE (show a ≤ b from h.le.1)) :=
  h.hom_res_map r x

lemma Harmonize.square {f : S.Aria x y ps d} {g : S.Aria x y qs d} (h : Harmonize f g)
    {a b a' b' : SBase p I} (p₁ : S.Step ps (plain a) qs (plain a'))
    (p₂ : S.Step ps (plain b) qs (plain b'))
    (ab : a + d ≤ b) (e : a' + d ≤ b') (r : S.Restr ps qs) :
    p₁.hom x ≫ g.app a' b' e = f.app a b ab ≫ p₂.hom y := by
  erw [p₁.tenor r, p₂.tenor r, Category.assoc, Sat.pre,
    ← Category.assoc (f.app a b ab), ← h r a b ab, Category.assoc, Sat.post]

end Sense

namespace Sense.Harmonize
open Pin
variable {α I : Type} {R : Realization} [R.World] {u : Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R u B}
variable {ps qs : List (Cut (STw s.p I))}
variable {d a b a' b' : SBase s.p I} {x y : Wrd I}
variable {X Y X' Y' : R.sat.RAb}
variable {m : Tape s ((s.sense.slot x ps).obj (plain a)) X}
variable {n : Tape s ((s.sense.slot y ps).obj (plain b)) Y}
variable {m' : Tape s ((s.sense.slot x qs).obj (plain a')) X'}
variable {n' : Tape s ((s.sense.slot y qs).obj (plain b')) Y'}

lemma sing {f : s.sense.Aria x y ps d} {g : s.sense.Aria x y qs d} (h : Harmonize f g)
    (r : s.sense.Restr ps qs)
    {l l'} (v : m.Recites m' l) (w : n.Recites n' l')
    {ab : a + d ≤ b} {e : a' + d ≤ b'}
    {i j} (si : m.Says n (f.app a b ab) i) (sj : m'.Says n' (g.app a' b' e) j) :
    l ≫ j = i ≫ l' :=
  (v.says_hom.comp sj).unique (si.comp w.says_hom) (h.square v.step w.step ab e r)

end Sense.Harmonize
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
