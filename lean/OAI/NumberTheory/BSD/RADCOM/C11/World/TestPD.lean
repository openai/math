module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Transfer from positive definite tests

* `MatrixLaw.of_pd`: matrix lawfulness follows from lawfulness on
  all PD tests. Proof by the inequalities, which are closed,
  and equalities, which extend by spanning.
* `MatrixLaw.integral_of_pd` etc.: assuming lawful, integrality
  (or tightness, or fullness etc.) passes from one PD test to any test.
  For instance integrality follows since the graph pole is a PSD
  form and has zero dot product with a PD test.

We don't assert lawfulness for indefinite tests.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy Filter Topology

variable {Bs : Blocks} {v : Dims Bs}

namespace Energy.Form

variable {a b : Form v}

theorem le_of_dot_pd (h : ∀ X : Form v, X.PD → X.dot a ≤ X.dot b) : a ≤ b := by
  refine sub_nonneg.mp (nonneg_iff_dot.mpr ?_)
  intro X hX
  rw [map_sub, sub_nonneg]
  have ht : Tendsto (fun t : ℝ => t • (1 : Form v) + X) (𝓝[>] 0) (𝓝 X) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_smul, zero_add] using
      (h0.smul_const (1 : Form v)).add_const X
  refine le_of_tendsto_of_tendsto (tendsto_dot ht tendsto_const_nhds)
    (tendsto_dot ht tendsto_const_nhds) ?_
  exact (eventually_mem_nhdsWithin.mono fun _ ht' => h _ ((pd_one.smul ht').add hX))

theorem ext_dot_pd (h : ∀ X : Form v, X.PD → X.dot a = X.dot b) : a = b :=
  le_antisymm (le_of_dot_pd fun X hx => (h X hx).le) (le_of_dot_pd fun X hx => (h X hx).ge)

end Energy.Form

namespace Chart

variable {C : Sheet} {S T : Shell C} {c : Chart S (Form v)}
variable {X : Form v} {A B : S.F} {f : C.Arr}

theorem Rational.test (h : (c.test X).Rational A B f) (Y) :
    (c.test Y).Rational A B f :=
  ⟨h.ok_src, h.ok_tgt, h.on, h.reg⟩

theorem test_integral_of_graph (h : (c.test X).Rational A B f)
    (he : c.deg (S.plus A B) f.graph = c.d A) (Y) :
    (c.test Y).Integral A B f :=
  ⟨h.test Y, by rw [pole, deg_test, d_test, he, sub_self]⟩

/-- Correspondence at all PD tests suffices for all tests. -/
theorem test_corr_of_forall_pd {d : Chart T (Form v)} {B : T.F}
    (h : ∀ X : Form v, X.PD → (c.test X).Corr (d.test X) A B f)
    (Y) : (c.test Y).Corr (d.test Y) A B f := by
  obtain ⟨_, h1⟩ : ∃ X : Form v, (c.test X).Corr (d.test X) A B f := ⟨1, h 1 Form.pd_one⟩
  refine ⟨h1.ok_src, h1.ok_tgt, h1.on, h1.iso, h1.iff, ?_⟩
  intro x hx
  rw [deg_test, deg_test]
  exact congrArg Y.dot (Form.ext_dot_pd fun X hX => (h X hX).eq hx)

namespace MatrixLaw

theorem of_pd (h : ∀ X : Form v, X.PD → (c.test X).Law) : c.MatrixLaw := by
  intro p
  rw [← Chart.test_sq]
  suffices ∀ Y : Form v, 0 ≤ Y → (c.test Y).Law from this _ p.sq_nonneg
  intro Y hY
  obtain ⟨_, h1⟩ : ∃ X : Form v, (c.test X).Law := ⟨1, h 1 Form.pd_one⟩
  refine ⟨h1.ok, h1.le, h1.full, ?_, h1.reg_box_iff, ?_,
    fun a b => test_corr_of_forall_pd (fun X hX => (h X hX).match_swap a b) _,
    fun a b d => test_corr_of_forall_pd (fun X hX => (h X hX).match_assoc a b d) _,
    fun a b d => test_corr_of_forall_pd (fun X hX => (h X hX).match_swap23 a b d) _, ?_⟩
  · intro A a
    refine ⟨h1.sup, h1.inf, h1.bot a, ?_, ?_⟩
    · have hb : c.deg A ⊥ = 0 := by
        refine Form.ext_dot_pd fun X hX => ?_
        rw [map_zero]
        exact (h X hX).deg_bot a
      change (c.test _).deg _ _ = _
      rw [deg_test, hb, map_zero]
    · intro x y hx hy
      have hs : c.deg A x + c.deg A y ≤ c.deg A (x ⊓ y) + c.deg A (x ⊔ y) := by
        refine Form.le_of_dot_pd fun X hX => ?_
        rw [map_add, map_add]
        exact (h X hX).supermod hx hy
      have ht := Form.monotone_dot hY hs
      rw [map_add, map_add] at ht
      exact ht
  · intro A B x y hx hy
    rw [deg_test, deg_test, deg_test, ← map_add]
    apply congrArg
    refine Form.ext_dot_pd fun X hX => ?_
    rw [map_add]
    exact (h X hX).deg_box hx hy
  · intro A a
    refine test_integral_of_graph (h1.integral_id a).toRational ?_ _
    exact Form.ext_dot_pd fun X hX => ((h X hX).integral_id a).deg_graph

section
variable (hc : c.MatrixLaw)
include hc

theorem deg_graph_le (h : (c.test X).Rational A B f) :
    c.deg (S.plus A B) f.graph ≤ c.d A :=
  Form.le_of_dot_pd fun Y hY => (h.test Y).deg_graph_le (hc.test hY.nonneg)

theorem deg_graph_of_pd (hX : X.PD) (h : (c.test X).Integral A B f) :
    c.deg (S.plus A B) f.graph = c.d A :=
  hX.eq_of_le_of_dot (hc.deg_graph_le h.toRational) h.deg_graph.ge

theorem integral_of_pd (hX : X.PD) (h : (c.test X).Integral A B f) (Y) :
    (c.test Y).Integral A B f :=
  test_integral_of_graph h.toRational (hc.deg_graph_of_pd hX h) Y

theorem deg_ker_im_of_pd (hX : X.PD) (h : (c.test X).Tight A B f) :
    c.deg A f.ker + c.deg B f.im = c.d A := by
  symm
  apply hX.eq_of_le_of_dot
  · refine Form.le_of_dot_pd fun Y hY => ?_
    rw [map_add]
    exact (hc.integral_of_pd hX h.toIntegral Y).deg_ker_im_ge (hc.test hY.nonneg)
  · rw [map_add]
    exact h.deg_ker_im.le

theorem tight_of_pd (hX : X.PD) (h : (c.test X).Tight A B f) (Y) :
    (c.test Y).Tight A B f :=
  ⟨hc.integral_of_pd hX h.toIntegral Y, by
    rw [deg_test, deg_test, d_test, ← map_add, hc.deg_ker_im_of_pd hX h]⟩

theorem isom_of_pd (hX : X.PD) (h : (c.test X).Isom A B f) (Y) :
    (c.test Y).Isom A B f :=
  ⟨hc.tight_of_pd hX h.toTight Y, h.iso⟩

theorem full_of_pd [C.Ab] {q} (hX : X.PD) (h : (c.test X).Full q) (Y) :
    (c.test Y).Full q where
  incl hx := hc.tight_of_pd hX (h.incl hx) Y
  proj hx := hc.tight_of_pd hX (h.proj hx) Y
  move a e hi := hc.isom_of_pd hX (h.move a e hi) Y

end

theorem columns_of_pd {W : C.Ob} {c : Chart W.columnShell (Form v)} (hc : c.MatrixLaw)
    (hX : X.PD) (h : (c.test X).Columns) (Y) :
    (c.test Y).Columns where
  inc A i := hc.integral_of_pd hX (h.inc A i) Y
  pr A i := hc.integral_of_pd hX (h.pr A i) Y

end MatrixLaw
end Chart
end OAI.NumberTheory.BSD.RADCOM
