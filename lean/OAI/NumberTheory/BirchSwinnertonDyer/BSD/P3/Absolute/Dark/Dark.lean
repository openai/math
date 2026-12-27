module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Ready


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Dark

open Common _root_.CategoryTheory CategoryTheory Raw

variable {C : P4.Context} {J : Finset ℝ} {i : ℤ} {p q : Nat.Primes}
    {T : Type} [Group T] [TopologicalSpace T]

theorem laur (D : Sheet C)
    (live : (J : Set ℝ) ⊆ C.model.axes) (size : 7 ≤ J.card) (hi : i ≤ J.card - 2)
    {v : FPlace ℚ} (hne : v.p ≠ p)
    (γ : Dial (Place.finite v).loc T) (M : FRep T) (hm : Admissible {p} M.obj) :
    QuasiIsoAt (((ratLaur (.finite v)).station γ M).evalC .f D J) i := by
  exact Flash.laur D live size hi hne γ M hm

theorem disc (D : Sheet C)
    (live : (J : Set ℝ) ⊆ C.model.axes) (size : 7 ≤ J.card) (hi : i ≤ J.card - 2) (hne : q ≠ p)
    (γ : Dial (discι q) T) (M : FRep T) (hm : Admissible {p} M.obj) :
    QuasiIsoAt (((ratDisc q).station γ M).evalC .f D J) i := by
  exact Flash.disc D live size hi hne γ M hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Dark
