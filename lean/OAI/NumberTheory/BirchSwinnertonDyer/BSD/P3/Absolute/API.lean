module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Parameters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Dark.Dark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Crush


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute

open Common _root_.CategoryTheory CategoryTheory Raw

variable {C : P4.Context} {J : Finset ℝ} {i : ℤ} {p q : Nat.Primes}
    {T : Type} [Group T] [TopologicalSpace T]

theorem laur (D : Sheet C) (h : Stable.Room C J i)
    {v : FPlace ℚ} (hne : v.p ≠ p)
    (γ : Dial (Place.finite v).loc T) (M : FRep T) (hm : Admissible {p} M.obj) :
    QuasiIsoAt (((ratLaur (.finite v)).station γ M).eval D J) i := by
  exact Night.actual_laur γ M D h.live
    (Finset.card_pos.mp (by have := h.ten; omega)) i (by have := h.le; omega)
    (Dark.laur D h.live (by have := h.ten; omega) (by have := h.le; omega) hne γ M hm)

theorem disc (D : Sheet C) (h : Stable.Room C J i) (hne : q ≠ p)
    (γ : Dial (discι q) T) (M : FRep T) (hm : Admissible {p} M.obj) :
    QuasiIsoAt (((ratDisc q).station γ M).eval D J) i := by
  exact Night.actual_disc γ M D h.live
    (Finset.card_pos.mp (by have := h.ten; omega)) i (by have := h.le; omega)
    (Dark.disc D h.live (by have := h.ten; omega) (by have := h.le; omega) hne γ M hm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute
