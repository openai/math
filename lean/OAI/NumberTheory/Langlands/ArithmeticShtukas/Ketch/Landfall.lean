module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pay
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt

/-!
# Payout calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} [Serre.Available.{0}]
  {q : Film l K S} {D : Depot K} {a : q.Tariff D}
  {F : Supply.Face} {T : J → Terrain l y} {W : J → ℝ}

theorem pay_pre [Lab.BookLaw] {n : (S.theme (StageIdx J)).Pad (stage V)}
    {A B : Lab.Venue (orth F)} (f : A.C ⟶ B.C)
    (G : B.C ⟶ (D.hub (q.finalYears W) F n).C)
    (h : Lab.Venue.Solvent V (Film.Tariff.terminals q D F F T W) (a.fees F F T W)) :
    f.pull (pay V a F T W n G) = pay V a F T W n (f ≫ G) :=
  h.bill_comp (F := f) (G := G ≫ tail V q D F T W n) (Category.assoc ..).symm

variable {R : Theme I} {x : Years K R} {s : ℕ → ℕ} {e : x.Buttons}
variable {b : U.Branch (stage V)} {d : q.Dials}
variable {k : Shift x b (q.finalYears W)} {r : ℝ} {i : R.Pad U}

variable [Theme.GrowLaw] [CableKit]

theorem pay_emit (w : D.Law) (h : q.Shot e d s F F T W k i r)
    {m} (hm : k.Boarded (q.finalPatch T) i m) :
    a.collect F F T W k i =
      pay V a F T W (i.roll b m) (A := D.hub x F i) (D.emit k F i.data m) := by
  have ht : q.direct D F F T W k i =
      D.emit k F i.data m ≫ tail V q D F T W (i.roll b m) := by
    unfold Film.direct Depot.sendOff tail
    rw [h.delivers.eq w hm, Category.assoc]
    rfl
  exact congrArg (fun f => Lab.Venue.bill V (Film.Tariff.terminals q D F F T W)
    (A := D.hub x F i) f (a.fees F F T W)) ht

theorem prefix_collect [Lab.BookLaw] {A : Lab.Venue (orth F)}
    (w : D.Law) (h : a.Receipt e d s F F T W k i r)
    {m} (hm : k.Boarded (q.finalPatch T) i m)
    (f : A.C ⟶ (D.hub x F i).C) :
    f.pull (a.collect F F T W k i) =
      pay V a F T W (i.roll b m) (f ≫ D.emit k F i.data m) := by
  rw [pay_emit w h.shot hm]
  exact pay_pre f _ (h.solvent w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
