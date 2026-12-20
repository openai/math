module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Scope
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Shear
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Graded presentations and chart laws

Compatibility of all structural maps in `GradeScope` gives chart laws
and grading of integral arrows.

The latter is proved via shears: an integral arrow yields an integral shear,
hence the latter is a degree-preserving isomorphism. This property is easy
to transport through grading. In particular one can compute the graded graph
degree by shearing the first summand.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ}
    {x y : C.Arr} {S T : Shell C} {A A' : S.F}

namespace Sheet.Fil.Over

theorem shear (h : f.Over g x y) :
    (f ⊞ g).Over (f ⊞ g) x.shear y.shear := by
  rw [Arr.shear, Arr.shear, h.arr.src, h.arr.tgt, h.gr.src, h.gr.tgt]
  exact (h.src.over_fst h.tgt).pair (h.copair h.tgt.over_id)

theorem equiv_of_inv {x' y' : C.Arr} (h : f.Over g x y) (h' : g.Over f x' y')
    (iso : x.Iso) (e : x ⊚ x' = g.base.id) : f.EquivOver g x y := by
  have inv {U V} (hv : V ≤ g.base.full) (le : x'.map V ≤ U) : V ≤ x.map U := by
    have hr := x.map_mono le
    rwa [← Arr.map_comp, e, Ob.map_id, inf_eq_left.mpr hv] at hr
  exact ⟨h, iso,
    fun i => le_antisymm (h.lo i) (inv (h.tgt.lo_le i) (h'.lo i)),
    fun i => le_antisymm (h.hi i) (inv (h.tgt.hi_le i) (h'.hi i))⟩

theorem equiv_shear (h : f.Over g x y) :
    (f ⊞ g).EquivOver (f ⊞ g) x.shear y.shear :=
  h.shear.equiv_of_inv h.neg.shear x.iso_shear
    (by rw [x.shear_neg, h.arr.src, h.arr.tgt, plus_base])

end Sheet.Fil.Over

namespace Chart
variable {d : Chart S ℝ}

variable [C.Length] {s : γ → ℝ} {c : Chart T ℝ} {B B' : T.F}

theorem GradeFrame.integral
    (h : d.GradeFrame s c f A B)
    (h' : d.GradeFrame s c g A' B')
    (kp : d.GradeFrame s c (f ⊞ g) (S.plus A A') (T.plus B B'))
    (hd : d.Law) (hx : d.Integral A A' x) (ho : f.Over g x y) :
    c.Integral B B' y := by
  have hy : y :ₒ T.η B ⟶ T.η B' := by
    rw [← h.gr, ← h'.gr]
    exact ho.gr
  have hs := kp.corr kp ((hx.shear hd).toMatch hd) ho.equiv_shear
  have hr := (h.reg_box_iff h' kp hd le_rfl bot_le).mpr ⟨h.full, (h'.law hd).bot⟩
  have he : y.shear.map ((T.η B).box (T.η B') (T.η B).full ⊥) = y.graph := hy.map_shear
  refine ⟨⟨h.ok_gr, h'.ok_gr, hy, ?_⟩, ?_⟩
  · rw [← he]
    exact (hs.iff (kp.le hr)).mp hr
  · rw [pole, ← he, hs.eq hr, h.deg_box h' kp hd h.full (h'.law hd).bot]
    have hz : c.deg B' ⊥ = 0 := (h'.law hd).deg_bot
    rw [hz, add_zero, Chart.d, sub_self]

namespace GradeScope

variable {P : C.Fil γ → S.F → T.F → Prop} (h : d.GradeScope s c P) (hd : d.Law)
include h hd

theorem integral (a : P f A B) (b : P g A' B')
    (hx : d.Integral A A' x) (ho : f.Over g x y) :
    c.Integral B B' y :=
  (h.frame a).integral (h.frame b) (h.frame (h.plus a b)) hd hx ho

theorem law : c.Law where
  ok := h.ok
  le hx := by
    obtain ⟨_,_,a⟩ := h.repr (h.ok hx)
    exact (h.frame a).le hx
  full ok := by
    obtain ⟨_,_,a⟩ := h.repr ok
    exact (h.frame a).full
  law ok := by
    obtain ⟨_,_,a⟩ := h.repr ok
    exact (h.frame a).law hd
  reg_box_iff oa ob := by
    obtain ⟨_,_,a⟩ := h.repr oa
    obtain ⟨_,_,b⟩ := h.repr ob
    exact (h.frame a).reg_box_iff (h.frame b) (h.frame (h.plus a b)) hd
  deg_box hx hy := by
    obtain ⟨_,_,a⟩ := h.repr (h.ok hx)
    obtain ⟨_,_,b⟩ := h.repr (h.ok hy)
    exact (h.frame a).deg_box (h.frame b) (h.frame (h.plus a b)) hd hx hy
  integral_id oa := by
    obtain ⟨_,_,a⟩ := h.repr oa
    apply h.integral hd a a (hd.integral_id (h.frame a).ok_base)
    rw [← (h.frame a).base, ← (h.frame a).gr]
    exact (h.frame a).valid.over_id
  match_swap oa ob := by
    obtain ⟨_,_,a⟩ := h.repr oa
    have ha := h.frame a
    obtain ⟨_,_,b⟩ := h.repr ob
    have hb := h.frame b
    apply (h.frame (h.plus a b)).corr (h.frame (h.plus b a))
      (hd.match_swap ha.ok_base hb.ok_base)
    rw [← ha.base, ← ha.gr, ← hb.base, ← hb.gr]
    exact ha.valid.equiv_plusSwap hb.valid
  match_assoc oa ob oz := by
    obtain ⟨_,_,a⟩ := h.repr oa
    have ha := h.frame a
    obtain ⟨_,_,b⟩ := h.repr ob
    have hb := h.frame b
    obtain ⟨_,_,z⟩ := h.repr oz
    have hz := h.frame z
    apply (h.frame (h.plus (h.plus a b) z)).corr (h.frame (h.plus a (h.plus b z)))
      (hd.match_assoc ha.ok_base hb.ok_base hz.ok_base)
    rw [← ha.base, ← ha.gr, ← hb.base, ← hb.gr, ← hz.base, ← hz.gr]
    exact ha.valid.equiv_plusAssoc hb.valid hz.valid
  match_swap23 oa ob oz := by
    obtain ⟨_,_,a⟩ := h.repr oa
    have ha := h.frame a
    obtain ⟨_,_,b⟩ := h.repr ob
    have hb := h.frame b
    obtain ⟨_,_,z⟩ := h.repr oz
    have hz := h.frame z
    apply (h.frame (h.plus a (h.plus b z))).corr (h.frame (h.plus a (h.plus z b)))
      (hd.match_swap23 ha.ok_base hb.ok_base hz.ok_base)
    rw [← ha.base, ← ha.gr, ← hb.base, ← hb.gr, ← hz.base, ← hz.gr]
    exact ha.valid.equiv_id.plus (hb.valid.equiv_plusSwap hz.valid)

end GradeScope

end Chart
end OAI.NumberTheory.BSD.RADCOM
