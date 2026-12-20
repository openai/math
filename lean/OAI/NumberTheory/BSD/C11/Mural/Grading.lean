module
public import OAI.NumberTheory.BSD.C05.Flags.Grading
public import OAI.NumberTheory.BSD.C11.Mural.Linearize
import OAI.NumberTheory.BSD.C11.C.GrLim.Telescope

/-! # Bridge to finite gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace Grading

variable (g : Grading L)

theorem sup_hi_top_aux :
    (⊤ : LowerSet g.I).cells.sup g.hi = ⊤ := by
  rcases g.vertex_top with h|⟨i,e⟩
  · exact top_unique (h.le.trans bot_le)
  · exact top_unique (e.le.trans (Finset.le_sup (by simp)))

/-- Net of a linear filtration. -/
def toNet : Net g.I L := Net.chain g.hi g.sup_hi_top_aux

@[simp] theorem hi_toNet (i) : g.toNet.hi i = g.hi i :=
  Net.chain_hi g.hi g.mono_hi _ i

@[simp] theorem lo_toNet (i) : g.toNet.lo i = g.lo i := by
  apply le_antisymm
  · refine (g.toNet.le_iff _ _).mpr fun j hj => ?_
    rw [hi_toNet]; exact g.before (LowerSet.mem_Iio_iff.mp hj)
  · by_cases h : g.lo i = ⊥
    · exact h.le.trans bot_le
    obtain ⟨j,hj,e⟩ := g.exists_prev i h
    rw [← e, ← hi_toNet]
    exact g.toNet.hi_le_lo hj

end Grading

namespace Net

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] (N : Net ι L)

theorem real_tele (f : L → ℝ) :
    ∑ i, (f (N.hi i) - f (N.lo i)) = f ⊤ - f ⊥ :=
  N.sum_hi_sub_lo f

/-- Linear-order net as a grading, using the order as is. -/
@[implicit_reducible] def asGrading : Grading L where
  I := ι
  lo := N.lo
  hi := N.hi
  le := N.lo_le_hi
  before := N.hi_le_lo
  tele := N.real_tele

@[simp] theorem toNet_asGrading : N.asGrading.toNet = N :=
  Net.hi_ext fun i => N.asGrading.hi_toNet i

theorem grade_asGrading (x) : N.asGrading.grade x = N.linear x := by
  refine WProd.ext fun i => Subtype.ext ?_
  rw [Grading.grade_apply']
  change N.hi i ⊓ (x ⊔ N.lo i) = (N (prior i) ⊔ x) ⊓ N.hi i
  rw [inf_comm, sup_comm, prior_eq_Iio]; rfl

end
end Net

theorem Grading.asGrading_toNet (g : Grading L) : g.toNet.asGrading = g := by
  have eq {lo hi lo' hi' : g.I → L} {a b c a' b' c'}
      (hl : lo = lo') (hu : hi = hi') :
      Grading.mk g.I lo hi a b c = Grading.mk g.I lo' hi' a' b' c' := by
    cases hl; cases hu; rfl
  exact eq (funext g.lo_toNet) (funext g.hi_toNet)

namespace Net

variable {ι : Type} [PartialOrder ι] (N : Net ι L)

/-- Linear-order net after choosing the linear extension. -/
def chainNet : Net (LinearExtension ι) L := N.push order order_mono

/-- Chosen grading via the linear extension. -/
@[implicit_reducible] def grading [Fintype ι] : Grading L := N.chainNet.asGrading

theorem lo_chainNet (i : ι) : N.chainNet.lo (order i) = N (prior i) := rfl

theorem hi_chainNet (i : ι) :
    N.chainNet.hi (order i) = N (prior i) ⊔ N.hi i := by
  have h := Mural.single_pull order order_mono (order i)
  rw [Equiv.symm_apply_apply] at h
  exact (N.sup_hi h).symm

theorem lo_grading [Fintype ι] (i : ι) : N.grading.lo (order i) = N (prior i) := rfl

theorem hi_grading [Fintype ι] (i : ι) :
    N.grading.hi (order i) = N (prior i) ⊔ N.hi i :=
  N.hi_chainNet i

end Net

namespace Mural

variable {C : Stage} [C.Full] {X Y : C.Obj}

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] (m : Mural ι X Y)

theorem pack_grade (U) :
    m.pack (m.net.asGrading.grade U) = m.linear U := by
  rw [Net.grade_asGrading]; rfl

end

variable {ι : Type} [PartialOrder ι]

section
variable [Fintype ι] (m : Mural ι X Y)

/-- Pack from cells of the linearized grading. -/
abbrev linearEmb : m.net.grading.Gr → Y.Cut := m.toLinear.pack

theorem linearEmb_embed : Embed 1 m.linearEmb := m.toLinear.pack_embed

theorem linearEmb_grade (U) : m.linearEmb (m.net.grading.grade U) = m.linear U :=
  (m.toLinear.pack_grade U).trans (m.linear_toLinear U)

theorem split_linearEmb (x) : m.Split (m.linearEmb x) :=
  (m.split_linearize ..).mp (m.toLinear.split_pack x)

set_option backward.isDefEq.respectTransparency false in
theorem back_linearEmb (i : ι) (x) :
    m.back i (m.linearEmb x) = m.net.hi i ⊓ (x (Net.order i)).val := by
  have h := (m.tracks_linearize Net.order Net.order_mono).back_comap i (m.toLinear.pack x)
  change m.back i (Y.id.comap _) = _ ⊓ X.id.comap (m.toLinear.back _ (m.toLinear.pack x)) at h
  rwa [Hom.id_comap, Hom.id_comap, back_pack] at h

end

variable [Finite ι] (m : Mural ι X Y)

theorem grade_linear : ShaFiniteness.Grade 1 m.linear := by
  let := Fintype.ofFinite ι
  have he : m.linearEmb ∘ m.net.grading.grade = m.linear := funext (m.linearEmb_grade)
  simpa only [one_mul, he] using m.linearEmb_embed.toGrade.comp m.net.grading.grade_grade

@[simp] theorem len_linear (U) : len (m.linear U) = len U := by
  rw [m.grade_linear.len_eq, one_mul]

@[simp] theorem linear_top : m.linear ⊤ = ⊤ := m.grade_linear.top

@[simp] theorem linear_bot : m.linear ⊥ = ⊥ := m.grade_linear.bot

end Mural

namespace Net

variable {ι : Type} [PartialOrder ι] (N : Net ι L)

/-- Lengths are preserved by cell transposition. -/
theorem len_cell_sup {i s t} (h : LowerSet.Single i s t) {x : L}
    (lo : N.lo i ≤ x) (hi : x ≤ N.hi i) :
    len (N s ⊔ x) - len (N s) = len x - len (N.lo i) := by
  have hh : N s ⊓ x = N.lo i :=
    le_antisymm ((inf_le_inf le_rfl hi).trans_eq (N.inf_hi h))
      (le_inf (N.mono h.Iio_le) lo)
  have e := len_val (N s) x
  rw [hh] at e
  linarith only [e]

theorem len_cell_inf {i s t} (h : LowerSet.Single i s t) {x : L}
    (lo : N s ≤ x) (hi : x ≤ N t) :
    len (N.hi i ⊓ x) - len (N.lo i) = len x - len (N s) := by
  rw [← N.len_cell_sup h (le_inf (N.lo_le_hi i) ((N.mono h.Iio_le).trans lo)) inf_le_left,
      ← sup_inf_assoc_of_le _ lo, N.sup_hi h, inf_eq_right.mpr hi]

open LowerSet

theorem single_grading (i : ι) :
    Single i (prior i) (pullAlong order order_mono (Iic (order i))) :=
  Mural.single_pull order order_mono (order i)

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- Cell transposition from canonical to linearized cell. -/
def cellEquiv (i : ι) : RIso (N.Cell i) (N.grading.Cell (order i)) where
  toOrderIso :=
    (Set.orderIsoOfEq _ _ (by rw [inf_comm, N.inf_hi (single_grading i)])).trans <|
      (infIccOrderIsoIccSup (N.hi i) (N (prior i))).trans
        (Set.orderIsoOfEq _ _ (by rw [sup_comm, hi_grading, lo_grading]))
  len_eq x := by
    rw [len_Icc, len_Icc]
    change len (x.val ⊔ N (prior i)) - _ = _
    rw [sup_comm]
    exact N.len_cell_sup (single_grading i) x.2.1 x.2.2

set_option backward.isDefEq.respectTransparency false in
theorem cellEquiv_val (i : ι) (x) :
    (N.cellEquiv i x).val = N (prior i) ⊔ x.val := sup_comm ..

set_option backward.isDefEq.respectTransparency false in
theorem cellEquiv_symm_val (i : ι) (x) :
    ((N.cellEquiv i).symm x).val = N.hi i ⊓ x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Graded lattice bridge. -/
def grEquiv : RIso N.Gr N.grading.Gr where
  toOrderIso := {
    toFun x := WProd.mk fun i => N.cellEquiv i (x i)
    invFun y := WProd.mk fun i => (N.cellEquiv i).symm (y i)
    left_inv x := WProd.ext fun i => (N.cellEquiv i).symm_apply_apply _
    right_inv y := WProd.ext fun i => (N.cellEquiv i).apply_symm_apply _
    map_rel_iff' {x y} := forall_congr' fun i => (N.cellEquiv i).toOrderIso.le_iff_le
  }
  len_eq x := by
    rw [WProd.len_eq, WProd.len_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ((N.cellEquiv i).len_eq _)

set_option backward.isDefEq.respectTransparency false in
theorem grEquiv_apply (x) (i : ι) :
    N.grEquiv x (order i) = N.cellEquiv i (x i) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem grEquiv_symm_apply (x) (i : ι) :
    N.grEquiv.symm x i = (N.cellEquiv i).symm (x (order i)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem grEquiv_symm_grade (x) : N.grEquiv.symm (N.grading.grade x) = N.linear x := by
  refine WProd.ext fun i => Subtype.ext ?_
  rw [grEquiv_symm_apply, cellEquiv_symm_val, Grading.grade_apply', hi_grading,
      lo_grading, ← inf_assoc, inf_eq_left.mpr (le_sup_right : N.hi i ≤ _), sup_comm, inf_comm]
  rfl

theorem grEquiv_linear (x) : N.grEquiv (N.linear x) = N.grading.grade x := by
  rw [← grEquiv_symm_grade, RIso.apply_symm_apply]

end Net

namespace Mural

variable {ι : Type} [PartialOrder ι] [Fintype ι] {C : Stage} [C.Full] {X Y : C.Obj}
  (m : Mural ι X Y)

set_option backward.isDefEq.respectTransparency false in
theorem pack_grEquiv_symm (x) : m.pack (m.net.grEquiv.symm x) = m.linearEmb x := by
  have h : m.unpack (m.linearEmb x) = m.net.grEquiv.symm x :=
    WProd.ext fun i => Subtype.ext (m.back_linearEmb i x)
  rw [← h, (m.split_linearEmb x).pack_unpack]

theorem linearEmb_grEquiv (x) : m.linearEmb (m.net.grEquiv x) = m.pack x := by
  rw [← pack_grEquiv_symm, RIso.symm_apply_apply]

end Mural
end OAI.NumberTheory.BSD
