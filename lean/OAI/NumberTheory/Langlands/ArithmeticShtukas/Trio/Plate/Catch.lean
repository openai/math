module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate

/-!
# Catching a kernel crossing
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

namespace Plate
variable {c} {w : NNReal}

/-- Crossing compatibility as a width-`t` observation. -/
structure Catch (P Q : c.Plate) (z y : c.Pt) (t : ℝ) : Prop where
  le : Q ≤ P
  proj_cut {w : NNReal} (hw : P.size ≤ w) :
    (c.EV t).map (P.proj w z ≫ₐ P.cut Q y) = (c.EV t).map (Q.proj w y)

variable [HaveTight] {P Q : c.Plate} {z y : c.Pt} {t : ℝ}
  (h : P.Catch Q z y t)

lemma catch_same (le : Q ≤ P) (z t) : P.Catch Q z z t :=
  ⟨le,fun hw => congrArg _ (P.cut_proj Q hw le z)⟩

include h in
lemma Catch.ker (ht : 0 < t) (hw : P.size ≤ w) :
    c.sp z ht (P.kernel w) ≤ c.sp y ht (Q.kernel w) := by
  rw [← P.ker_proj _ _ hw, ← Q.ker_proj _ _ ((size_le h.le).trans hw),
    ← h.proj_cut hw, AF.map_seq]
  exact Mor.ker_le_seq ..

include h in
lemma Catch.shift {s} (hs : 0 ≤ s) :
    (c.EV t).map (P.cut Q y ≫ₐ Q.shift s y) =
      (c.EV t).map (P.shift s z ≫ₐ P.cut Q y) := by
  calc
    _ = (c.EV t).map (c.pShift P.size (P.size+s.toNNReal) ≫ₐ Q.proj _ y) :=
      congrArg _ (Q.proj_shift (size_le h.le) hs y)
    _ = _ := by
      rw [AF.map_seq, ← h.proj_cut le_self_add, ← AF.map_seq, ← Mor.seq_assoc,
        ← P.proj_shift le_rfl hs z]
      rw [show P.proj P.size z = aid _ from P.cut_self z, Mor.aid_seq]

omit [GenericKit] [Wires.ExtensionKit] [HaveTight] in
private lemma thru {D : Ac} [Abel D] {A B C : D} (f : Mor A B) (g : Mor A C) (s : Mor B A)
    (hs : s ≫ₐ f = aid _) (hg : f.ker ≤ g.ker) :
    f ≫ₐ s ≫ₐ g = g := by
  refine Mor.ext fun x => ?_
  rw [Mor.seq_apply,Mor.seq_apply]
  have i : s (f x) - x ∈ f.ker := by simp [← Mor.seq_apply,hs]
  simpa [sub_eq_zero] using hg i

lemma catch_of_ker (ht : 0 < t) (le : Q ≤ P)
    (hk : ∃ᶠ w in atTop, c.sp z ht (P.kernel w) ≤ c.sp y ht (Q.kernel w)) :
    P.Catch Q z y t := by
  refine ⟨le,fun {w} hw => ?_⟩
  obtain ⟨v,hv,hk⟩ := hk.forall_exists_of_atTop w
  have hp := hw.trans hv
  have hq := size_le le
  rw [← P.ker_proj _ _ hp, ← Q.ker_proj _ _ (hq.trans hp)] at hk
  have e := thru _ _ ((c.EV t).map (c.up _ _))
    (by rw [← AF.map_seq,P.cancel hp,AF.map_aid]) hk
  rw [← AF.map_seq _ (c.up _ _), Q.travel hq hp] at e
  rw [← P.travel hw hv, ← Q.travel (hq.trans hw) hv, Mor.seq_assoc, AF.map_seq, AF.map_seq]
  exact Eq.trans (congrArg _ e) (AF.map_seq ..).symm

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
