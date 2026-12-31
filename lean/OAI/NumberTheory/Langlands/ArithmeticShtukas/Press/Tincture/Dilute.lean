module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Wash
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Substitution through probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture

open Filter
open scoped Ac

open _root_.CategoryTheory DG

variable {K K' : Ac} [Tensor K] [Tensor K'] {S S' : Store} {W : Stock K S}
  {V : Stock K' S'} {T T' : DGCat.{0}} [Stable T] [Stable T']
  (R : Tincture W T) (R' : Tincture V T')

/-- A substitution respecting wire colors. -/
structure Dilute (w : Recipe W V) (F : Enh T T') where
  cmp (X) : R'.coat (w.obj X) ≅ F.h.obj (R.coat X)
  comm {X Y} (f : W.arr X Y) :
    R'.dye (w.map f) ≫ (cmp Y).hom = (cmp X).hom ≫ F.h.map (R.dye f)

variable {R R'} {w : Recipe W V} {F : Enh T T'}

namespace Dilute

variable (m : Dilute R R' w F) {ι : Type} (d : ι → ℕ)

/-- Change coefficients after probing. -/
def wash : (R.probed d).Wash (R'.probed d) w (F.post (Probe.shape ℚ d)).h where
  post := F.h
  pour := m.cmp
  pours := m.comm
  path i := NatIso.ofComponents
    (fun X => Iso.refl (F.h.obj (X.ob (Probe.corner d i)))) (by
      intro X Y f
      exact (Category.comp_id _).trans
        ((atV_post_enh F f (Probe.corner d i)).symm.trans (Category.id_comp _).symm))


theorem wash_set : (m.wash d).Set (R.time d) (R'.time d) := by
  intro X i j r
  have step {P Q : Probe.Line ℚ d ⥤ T'.Obj} (e : P = Q) : P.map r ≍ Q.map r :=
    by cases e; rfl
  have e : F.h.map ((Probe.lines X).map r) = (Probe.lines (F.comp X)).map r :=
    eq_of_heq (step (Probe.lines_comp F X).symm)
  exact (Category.comp_id _).trans (e.trans (Category.id_comp _).symm)

end Dilute
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture
