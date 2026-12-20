module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus

/-!
# Changing a frame on the same carrier

Identity isometry need not imply equality of frames, but we
can substitute in most facts about frames.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Chart

open Sheet

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ}
variable {A B D A' B' : S.F} {X Y : G.Ob} {f : G.Arr}

theorem Isom.src_eq (h : c.Isom A B X.id) : S.η A = X :=
  h.on.src.symm

theorem Isom.tgt_eq (h : c.Isom A B X.id) : S.η B = X :=
  h.on.tgt.symm

theorem Isom.symm_id (h : c.Isom A B X.id) (hc : c.Law) : c.Isom B A X.id := by
  have hi : X.id.inv = X.id := h.iso.inv_eq_of_right rfl (by simp)
  simpa only [hi] using h.inv hc

theorem Integral.reframe_src (h : c.Integral A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Integral A' B f := by
  simpa [h.on.src, i.src_eq] using h.comp hc (i.symm_id hc).toIntegral

theorem Integral.reframe_tgt (h : c.Integral A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Integral A B' f := by
  simpa [h.on.tgt, i.src_eq] using i.toIntegral.comp hc h

theorem Rational.reframe_src (h : c.Rational A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Rational A' B f := by
  simpa [h.on.src, i.src_eq] using h.comp hc (i.symm_id hc).toRational

theorem Rational.reframe_tgt (h : c.Rational A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Rational A B' f := by
  simpa [h.on.tgt, i.src_eq] using i.toRational.comp hc h

theorem Tight.reframe_src (h : c.Tight A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Tight A' B f := by
  refine ⟨h.toIntegral.reframe_src hc i, ?_⟩
  have : c.deg A f.ker = c.deg A' f.ker := (i.same hc).eq (h.toRational.ker hc)
  rw [← this, h.deg_ker_im, i.d_eq hc]

theorem Tight.reframe_tgt (h : c.Tight A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Tight A B' f := by
  refine ⟨h.toIntegral.reframe_tgt hc i, ?_⟩
  have : c.deg B f.im = c.deg B' f.im := (i.same hc).eq (h.toRational.im hc)
  rw [← this, h.deg_ker_im]

theorem Isom.reframe_src (h : c.Isom A B f) (hc : c.Law) (i : c.Isom A A' X.id) :
    c.Isom A' B f :=
  ⟨h.toTight.reframe_src hc i, h.iso⟩

theorem Isom.reframe_tgt (h : c.Isom A B f) (hc : c.Law) (i : c.Isom B B' Y.id) :
    c.Isom A B' f :=
  ⟨h.toTight.reframe_tgt hc i, h.iso⟩

theorem Isom.trans_id (h : c.Isom A B X.id) (hc : c.Law) (i : c.Isom B D Y.id) :
    c.Isom A D X.id :=
  h.reframe_tgt hc i

variable {ι : Type*} [Finite ι] {s : G.Stack ι} {a b : ι → S.F}

theorem Stable.reframe (h : c.Stable s a A) (hc : c.Law) (i : c.Isom A B X.id) :
    c.Stable s a B where
  ok := i.ok_tgt
  total := by rw [h.total, i.src_eq, i.tgt_eq]
  inc j := (h.inc j).reframe_tgt hc i
  pr j := (h.pr j).reframe_src hc i

theorem Stable.rebase (h : c.Stable s a A) (hc : c.Law) {w : ι → G.Ob}
    (i : ∀ j, c.Isom (a j) (b j) (w j).id) :
    c.Stable s b A where
  ok := h.ok
  total := h.total
  inc j := (h.inc j).reframe_src hc (i j)
  pr j := (h.pr j).reframe_tgt hc (i j)

theorem Stable.isom_id (h : c.Stable s a A) (hc : c.Law) (h' : c.Stable s a B) :
    c.Isom A B s.total.id := by
  simpa only [Stack.compare_self] using h.isom_compare hc h'

end OAI.NumberTheory.BSD.RADCOM.Chart
