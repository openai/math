module
public import OAI.NumberTheory.EllipticRank.Oscillator.Forge
public import OAI.NumberTheory.EllipticRank.Oscillator.Layer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

namespace Wing
variable [Testable (Dice n)] [z.C.FullStock]

theorem has_press (w : Wing p n) : Nonempty (Press w) := by
  choose u h using fun A => Rig.print_one (w.ink A)
  refine ⟨u,legal_fun fun I F l => ?_,h⟩
  have lf := plot_iff_legal.mp l
  obtain ⟨v,m,g⟩ := w.rig.print_family (I:=I) (A:=fun i => (F i).val) (by legal) (fun i => w.ink _)
  rw [show (fun i => u (F i)) = v from funext fun i => (h _).unique (g i)]
  exact plot_iff_legal.mpr m

end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
