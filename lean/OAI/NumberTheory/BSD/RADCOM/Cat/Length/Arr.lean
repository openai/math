module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-! # Length, sums and graphs -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr}

namespace Charge
variable (q : C.Charge)

@[simp] theorem arr_neg (f : C.Arr) : q.arr (-f) = q.arr f :=
  congrArg q (Arr.im_neg f)

theorem graph_inf (p : f.Par g) : q (f.graph ⊓ g.graph) = q (f - g).ker := by
  rw [Arr.ker_sub_eq p, q.comap_mono_arr (f.src.mono_id.pair_left f)]
  rfl

theorem gap_graph (p : f.Par g) : q.gap f.graph g.graph = q.arr (f - g) := by
  rw [gap, q.graph_inf p, q.graph]
  exact (eq_sub_of_add_eq (q.arr_add_ker (f - g))).symm

theorem arr_sub_comm (p : f.Par g) : q.arr (f - g) = q.arr (g - f) := by
  rw [← q.gap_graph p, ← q.gap_graph p.symm, gap, gap, inf_comm, q.graph, q.graph, p.src]

end Charge

namespace Arr
variable [C.Length]

@[simp] theorem len_neg (f : C.Arr) : len (-f) = len f :=
  (Length.charge C).arr_neg f

theorem len_sub_comm (p : f.Par g) : len (f - g) = len (g - f) :=
  (Length.charge C).arr_sub_comm p

theorem len_add_le (f g : C.Arr) : len (f + g) ≤ len f + len g :=
  (len_mono (im_add_le ..)).trans (Cut.len_sup_le ..)

theorem len_sub_le (f g : C.Arr) : len (f - g) ≤ len f + len g :=
  (len_mono (im_sub_le ..)).trans (Cut.len_sup_le ..)

theorem len_graph_inf (p : f.Par g) : len (f.graph ⊓ g.graph) = len (f - g).ker :=
  (Length.charge C).graph_inf p

theorem gap_graph (p : f.Par g) : gap f.graph g.graph = len (f - g) :=
  (Length.charge C).gap_graph p

theorem dist_graph (p : f.Par g) : dist f.graph g.graph = 2 * len (f - g) := by
  rw [Cut.dist_eq, d1_eq, gap_graph p, gap_graph p.symm, len_sub_comm p, two_mul]

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
