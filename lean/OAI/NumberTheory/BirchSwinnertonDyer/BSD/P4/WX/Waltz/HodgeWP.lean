module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.LegWP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Melody

/-!

# Polarization and archimedean periods

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

open scoped ComplexConjugate _root_.Matrix

variable {C : Context} {W : WX C}
variable (w : W.Waltz) (X Y Z : Primary) (j : w.Ticket X) (f : X.obj.tensor Y.obj ⟶ Z.obj)
variable (i : W.α)
local notation "A" => w.a.bead i
local notation "B" => w.b.bead i

/-- Compatibility of mixed polarization with periods. -/
theorem wp_arch (ha : w.a.n = 1 ∨ w.a.n = 2) (hb : w.b.n = 1 ∨ w.b.n = 2)
    (x : X.obj.ι → ℂ) (y : Y.obj.ι → ℂ) (z : Z.obj.ι → ℂ)
    (hx : X.obj.conj.castInt ℂ *ᵥ x = fun i => conj (x i))
    (eq : f.matrix.castInt ℂ *ᵥ (fun i => x i.1 * y i.2) = z) :
    ((w.wpMatrix X Y Z j f i).map C.R.W.archAQ) *
      mkron ((A).cCol X x w.a.n).matrix ((B).cCol Y y w.b.n).matrix =
      mkron ((A).S w.a.n).real.proj ((B).cCol Z z w.b.n).matrix := by
  exact (w.twin i).polar_test ha hb X Y Z f _
    (w.polarHop_tgt i Y Z j f) (w.pitch_polarHop i Y Z j f) hx eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
