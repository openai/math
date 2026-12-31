module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired
public import OAI.NumberTheory.Langlands.BlochKato.Spring.Book.Witness
import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired.Center

/-!
# From paired prices to exact prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

def book (M : F.Model) (R : F.Generic → Prop) (B : Weight → Degree F.Generic)
    (c : F.Generic → F.Generic → ℝ) : Book F.Generic :=
  ⟨M.axis false, M.axis true, B, R, c⟩

namespace Paired

variable {M : F.Model} {R : F.Generic → Prop} {B : Weight → Degree F.Generic}
  (h : Paired M R B)
  {x y z : F.Generic}
include h
variable [Degree.EnergyAPI.{0}]

variable [F.Sound] [AxisAPI]

/-- Turn a paired system into a book to which the wedge argument applies,
given a budget and centering inequalities. -/
lemma witness (c)
    (split : ∀ {x y z}, R x → R y → R z → x ≤ y → y ≤ z →
      c x z ≤ c x y + c y z)
    (center : ∀ {x y}, R x → R y → ∀ (xy : x ≤ y) (p : Weight) (s : ℝ),
      4 * p.a * p.b * c x y +
        2 * s * (p.a * M.chargesOn x y false - p.b * M.chargesOn x y true) -
        s ^ 2 * (rk y - rk x) ≤ ((B p).sliceEnergy xy).toReal) :
    (book M R B c).Witness F.Good (Raw.axis M false).bill (Raw.axis M true).bill where
  bot := h.bot
  top := h.top
  hor := h.axis _
  ver := h.axis _
  reg := h.reg
  price p x hx := by
    dsimp only [book]
    rw [(h.stamp _ hx).real,(h.stamp _ hx).real,
      ((h.price p).stamp (h.regular p hx)).real]
    rfl
  split := split
  center {x y} xy hx hy p s := by
    dsimp only [book]
    rw [(h.stamp _ hx).real, (h.stamp _ hy).real,
      (h.stamp _ hx).real, (h.stamp _ hy).real]
    exact center hx hy xy p s
  dh := ⟨fits_axis M _, h.stamp _ h.bot, h.stamp _ h.top⟩
  ev := ⟨fits_axis M _, h.stamp _ h.bot, h.stamp _ h.top⟩
  dh_ok := h.stamp _
  ev_ok := h.stamp _
  under p _ hx := (h.price p).fits.le hx

lemma identify [Degree.GridAPI.{0}] (fin : M.FiniteChi) (p) :
    B p = M.mix p.an p.bn := by
  refine (h.witness (fun x y => (M.chiOn x y).toReal) ?_ (fun hx hy => h.center fin hx hy)).identify p
  intro x y z hx hy hz xy yz
  rw [← EReal.coe_le_coe_iff, EReal.coe_add,
    h.exact_chi fin hx hy xy, h.exact_chi fin hy hz yz, h.exact_chi fin hx hz (xy.trans yz)]
  exact h.split hx hy hz xy yz

end Paired

end OAI.NumberTheory.Langlands.BlochKato.Spring
