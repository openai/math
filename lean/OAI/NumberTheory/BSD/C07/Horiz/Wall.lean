module

public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C07.OK.Tors
public import OAI.NumberTheory.BSD.C14.DCut

/-!
# Horizontal wall packets

For a row, dyadic label, rational depth: shortening arrows as
literal multipliers; wall packet as their dual kernel. We also
specify shortening on the fixed unary bundles and state the
interface there. The budget on a unary left inverse lets clients
deduce split mono on good specialization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage Lit FMat

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)

/-- Shorten (thinking dually), i.e. multiply by the wall section.
Use with U the residual width V − h·outer(v). -/
def shorten (J : Scope) (U V : Width) (c : Color) (v : MarkRow) (g : Dyad) (h : ℚ) :
    (obj C E J U).fiber ⟶ₒ (obj C E J V).fiber :=
  mul C E J U V (tors E c v g h)

/-- Dual wall packet. -/
def wall (J : Scope) (W : Width) (c : Color) (v : MarkRow) (g : Dyad) (h : ℚ) :
    (obj C E J W).fiber.DCut :=
  (shorten C E J (W - h • outer v) W c v g h).dker

theorem wall_eq_dker {J : Scope} {U W : Width} {c : Color} {v : MarkRow}
    {g : Dyad} {h : ℚ} (e : W - h • outer v = U) :
    wall C E J W c v g h = (shorten C E J U W c v g h).dker := by
  subst e; rfl

/-- Shorten in unary width (depth b−a). -/
def Zshorten (i : Axis) (a b : ℚ) (g : Dyad) :
    (Z C a).fiber ⟶ₒ (Z C b).fiber :=
  Zmul C E i a b (tors E i.color i.row g (b - a))

class ZshortAPI : Prop where
  dker_Zshorten {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {i : Axis} (hi : i.div = true) {a b : ℚ} (hle : a ≤ b) (g : Dyad) :
    (Zshorten C E i a b g).dker = pkt C (i.color.geo E) b g ((b : ℝ) - a)
  Zshorten_leftInverse {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {i : Axis} (hi : i.div = true) {a b : ℚ} (hle : a ≤ b) (g : Dyad) :
    ∃ (k : (Z C b).fiber ⟶ₒ (Z C a).fiber) (d : Budget ⊤),
      (Z C b).Integral (C.tw d (Z C a)) k ∧
      (∀ p, (i.color.geo E).Good p → ∀ w : World, w.base = some p → d w = 0) ∧
      k ∘ₒ Zshorten C E i a b g = (Z C a).fiber.id

export ZshortAPI (dker_Zshorten Zshorten_leftInverse)

end OAI.NumberTheory.BSD.Horiz
