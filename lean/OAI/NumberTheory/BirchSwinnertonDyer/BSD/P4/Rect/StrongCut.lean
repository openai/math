module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GuardSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc

/-!
# Separation in finite subdivision squares
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars Tail SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section
variable {ι G : Type} [Group G] [LinearOrder ι]

theorem epic_cut {p : Aster ι G → Prop} {X : Subtype p ⥤ C}
    (h : AcyclicShrink X) (b : BinaryCut ι G) (w : b.Within p) :
    Epi (cutSquare b w X).f₁₂ ∧ Epi (cutSquare b w X).f₃₄ :=
  ⟨h.epi_single (cut b w).f₁₂ b.single_toLeft,
    h.epi_single (cut b w).f₃₄ b.single_rightMeet⟩

end

variable {p : Cfg} {X : Raw p C} {r : Rate p}

theorem FrameLaw.mono_inc (h : FrameLaw X r) {s c a b} (ha : r.High s c a) (ab : a ≤ b) :
    Mono (X.carry (le_refl s) c a c b) :=
  (h.wide s c).mono_inc ha ab

theorem Strong.mono_k (s : Strong X r) (q : Spot p) [Finite q.Stars]
    {c a} (ha : q.Paid r c a) (b : BinaryCut ℝ Unit) (w : b.Within q.locus) :
    Mono (Guard.k (cutSquare b w (s.toFrameLaw.upper ha))) :=
  (s.guard q ha b w).mono_k (s.toFrameLaw.mono_inc (ha _) (le_add_of_nonneg_right (r.nonneg b)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
