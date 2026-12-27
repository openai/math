module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.DepthTime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Assemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Horizon


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Bound

namespace BSD.P3.Vol.Bit

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {I : Type*} {X : I → PropCat C}
    {u : I → ℝ} {l : I → Label} {ε : ℝ} {B : ∀ i, Bit (X i)}

theorem Propagation.exp_touch (h : Propagation u l ε B)
    {a b lo hi : I → ℝ} (hw : ∀ i, lo i < hi i)
    (hw' : Moderate u (fun i => (hi i - lo i)⁻¹)) (hb : Moderate u b)
    (ht : ∀ i, (B i).Touch (a i) (b i) (lo i) (hi i)) :
    PMWt u l (fun i => (lo i,hi i)) (fun _ => 0)
      (fun i => assemble (Formal.Exp (a i • 1 + b i • (B i).dtime))) := by
  exact Vane.touch h hw hw' hb ht

namespace Propagation

theorem exp (h : Propagation u l ε B) :
    PMWt u l (fun _ => (0,1)) (fun _ => 0)
      (fun i => assemble (Formal.Exp (B i).dtime)) := by
  simpa only [zero_smul, one_smul, zero_add] using!
    h.exp_touch (lo := fun _ => 0) (hi := fun _ => 1)
      (a := fun _ => 0) (b := fun _ => 1)
      (fun _ => zero_lt_one) (.const ..) (.const ..) (fun i => (B i).touch_unit)

theorem exp_pref (h : Propagation u l ε B) (n : I → ℕ) :
    PMWt u l (fun _ => (0,1)) (fun _ => 0)
      (fun i => assemble (Formal.Exp ((B i).pref (n i)))) := by
  simpa only [dtime_trunc] using (h.trunc n).exp

theorem exp_tail (h : Propagation u l ε B) {n : I → ℕ}
    (hn : Moderate u (fun i => n i)) :
    PMWt u l (fun _ => (0,1)) (fun i => -((Real.log 2 - ε)*n i))
      (fun i => assemble (Formal.Exp (B i).dtime - Formal.Exp ((B i).pref (n i)))) := by
  exact Vane.tail h hn

end Propagation

end BSD.P3.Vol.Bit

end OAI.NumberTheory.BirchSwinnertonDyer
