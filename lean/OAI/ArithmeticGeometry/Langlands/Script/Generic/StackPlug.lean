module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Plug
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack

/-!
# Stacking and operator specialization
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {d : Type} [Fintype d]
open Torsion

variable {W : Width d} {V : Submodule K0 (Param d → K0)}

theorem plug_post (r : Rep R Y) (s : Rep R Z) (x : Seat d R) (W : Width d)
    {p : Param d → Mor X Y} (hp : Based V p) {g : Mor Y Z} (hg : r.Over s g) :
    plug r x W p ≫ₐ g = plug s x W (fun c => p c ≫ₐ g) := by
  obtain ⟨_,_,f,c,_,e⟩ := hp.display
  rw [e]
  simp only [Mor.sum_seq, Scalar.smul_seq, plug_sum, Mor.seq_assoc, hg _]

namespace Stack

variable [Tensor C] [TensorScalar C] {B : C} (r : Rep R B) (x : Seat d R)
variable {p : Param d → Leg B X Y}

omit [Division] [TorsionData] [Fintype d] in
theorem based (Z : C) (n : ℕ) (hp : Based V p) :
    Based V (fun c => run Z n (p c)) :=
  hp.map (linear Z n)

theorem central_plug (hp : Based V p) (hc : ∀ t, r.Central (p t)) :
    r.Central (plug (r.left Y) x W p) := by
  obtain ⟨_,_,f,c,_,e⟩ := hp.display
  rw [e, plug_sum]
  exact Rep.Central.sum (fun _ => (hc _).seq (r.central ..))

theorem plug_run (Z : C) (n : ℕ) (W : Width d) (hp : Based V p) :
    plug (r.left _) x W (fun c => run Z n (p c)) =
      run Z n (plug (r.left Y) x W p) := by
  change plug _ _ _ (fun c => linear Z n (p c)) = linear Z n _
  obtain ⟨_,_,f,c,_,e⟩ := hp.display
  rw [e]
  simp only [map_sum, map_smul, plug_sum, Rep.left_apply]
  exact Finset.sum_congr rfl (fun _ _ => (run_post ..).symm)

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
