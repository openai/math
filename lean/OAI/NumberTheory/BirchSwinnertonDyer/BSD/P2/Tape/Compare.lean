module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CompareProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open H SharedCat

local infixr:70 " ⊗ₛ " => Subobject.tensor

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {F : Level}

theorem wild_comparison {p a b r α β : Profile} {w : ℝ} (v : ℝ)
    (hp : p.Regular F) (ha : a.Regular F) (hb : b.Regular F) (hr : r.Regular F)
    (hα : α.Regular F) (hβ : β.Regular F)
    (hw : (p+a+b).mu < w) (hu : r.TestPair a α)
    (hl : ∀ x y : TimeAxis, 0 < b x → 0 < r (y * x⁻¹) →
      x.R * b x + y.R * r (y * x⁻¹) ≤ y.R * β y) :
    sat (T.kernel w p) ⊗ₛ sat (T.kernel v β) ≤
      sat (T.kernel w (p+a)) ⊗ₛ ⊤ ⊔ sat (T.kernel w (p+b)) ⊗ₛ ⊤ ⊔
      sat (T.kernel w p) ⊗ₛ sat (T.kernel v α) := by
  exact Compare.wild_comparison T v hp ha hb hr hα hβ hw hu hl

theorem wild_pressure {a b : Profile} {v : ℝ}
    (ha : a.Regular F) (hb : b.Regular F) (hab : a ⊓ b = 0) (hv : (a+b).mu < v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in atTop, ∃ L : Subobject (T.obj w ⊗ T.obj v),
      Saturated L ∧ mass (T.obj w ⊗ T.obj v) - size (liftCut L) < a.contact b + ε ∧
      ∀ f u t : Profile, f.Regular F → u.Regular F → t.Regular F →
        a.TestPair f u → b.TestPair f t →
        L ≤ sat (T.kernel w f) ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ sat (T.kernel v u) ⊔ ⊤ ⊗ₛ sat (T.kernel v t) := by
  exact Compare.wild_pressure T ha hb hab hv hε

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
