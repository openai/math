module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Pre
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Travel
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip.Arithmetic

/-! # Pre-join compilation -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open ED Poles ArithmeticGeometry.Langlands.Script Compiler.Mount

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ} {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  {b : Board C (Fin n) P V} {D : Desk b}

private theorem moves (i) (c : D.Carriage i) (p) (hp : offset p = p) :
    Moves D.act.toRingHom (c.t p) (Pi.single i p) := by
  rw [← axial_eq]
  refine ⟨?_,_,Units.mul_inv (c.u p),?_⟩
  · simpa only [hp] using! c.shift p
  · simpa only [hp] using! c.shift_inverse p

public theorem pre [IsOrderedAddMonoid P] [Measured C] [AddCommGroup V] [Module Torsion.P V]
    [TorsionLaws] [Code.Phases] [Code.InfiniteLaws]
    {s : Setup P V} (hs : s.Regulated)
    {pin : Pin →+ P} (hp : ∀ a r, pin (r • Pin.log a) = (r : ℝ) • s.principal a)
    (hn : 0 < n) (sc : Scales s.h)
    (hb : b.Valid s.h) (hw : b.Witnessed)
    (book : ∀ e c, s.Triggered (up e) c → Bookable b e c)
    (N : ℕ) (hN : 0 < N) :
    Pre (s.plan n) (fee s.h n) (s.eqnAt n) pin b.grid N 2 := by
  obtain ⟨D⟩ := hw.desk
  let m : Motor D s.h n :=
    ⟨fun i => (D.carriage hb i).some, fun i => (D.evaluator hb sc i hn).some⟩
  obtain ⟨r,tr⟩ := travel hb hn book m (Ruler.stage hN)
  refine ⟨D.R,D.ring,D.act.toRingHom,r,D.bounded,tr.arithmetic,?_,?_⟩
  · exact fun i d hd => ⟨_,moves i (m.mv i) d (by simp [offset_eq,hd])⟩
  · intro i a _ _ t _
    change Moves _ (r (.move i ((t : ℝ) • s.principal a))).total _
    rw [hp, tr.move i i.isLt]
    exact moves i (m.mv i) _ (hs.offset a _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
