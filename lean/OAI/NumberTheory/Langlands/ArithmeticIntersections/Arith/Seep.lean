module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Seep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI

/-!
# Transfer of a tint inclusion at recovered cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac Topology

open Tint

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

private theorem range_test (K Q : S.Bundle) (f : Mor K.obj Q.obj)
    {d : S.UnitForm} (hd : d ≤ 0) :
    f.range ≤ d.eclipse ⊤ ↔ K.form.Integral (d +ᵥ Q.form) (K.map Q f) := by
  have h : d +ᵥ Q.form ≤ Q.form := by
    simpa using Form.vadd_mono hd (le_refl Q.form)
  rw [Q.eclipse_top hd, Bundle.dark, Q.range_le_shadow_iff h K f]
  rw [← Bundle.integral_form, Form.form_rep]

namespace Bridge.Recover

variable {b : Bridge p A B} {X Y : ∀ i, (A i).Cut} {x y : B.Cut}

private theorem sats (hx : b.Recover X x) :
    ∃ (c : Bridge p (fun i => Bundle.of ((A i).sat (X i)).obj) (.of (B.sat x).obj))
      (e : Bridge p (fun i => (A i).drop (X i)) (B.drop x)),
      c.mor b (fun i => ((A i).sat (X i)).incl) = (B.sat x).incl ∧
      b.mor e (fun i => ((A i).sat (X i)).proj) = (B.sat x).proj := by
  refine sat ?_ (Sb.short _)
  rw [← Bundle.fiber_ker, Sb.ker_proj,hx.rat.fiber_sat]
  exact hx

theorem seep (hx : b.Recover X x) (hy : b.Recover Y y)
    {a : ∀ i, (R i).UnitForm} {d : S.UnitForm}
    (hd : p.unit.FormPair a d)
    (h : ∀ᶠ i in U.f, a i ≤ 0 ∧ Seeps (a i) ((A i).sat (X i)) ((A i).sat (Y i))) :
    Seeps d (B.sat x) (B.sat y) := by
  obtain ⟨-,e,-,he⟩ := hx.sats
  obtain ⟨c,-,hc,-⟩ := hy.sats
  have hd' : d ≤ 0 := hd.mono p.unit.formPair (h.mono fun _ hi => hi.1)
  rw [seeps_iff, ← hc, ← he, ← mor_seq,
    range_test (.of (B.sat y).obj) (B.drop x) _ hd']
  refine (c.GenMor_mor e _).through_forms c.formPair (hd.vadd e.formPair) ?_
  filter_upwards [h] with i hi
  exact (range_test _ _ _ hi.1).mp ((seeps_iff ..).mp hi.2)

end Bridge.Recover

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
