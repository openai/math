module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Reading
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Perfect
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Curve
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet

/-!
# Reading the affine coordinates and path transport

Assuming detection and matching, and that grSec has degree zero
on a neutral transverse column system, we derive:

* Degree zero also for actual target gauged sections of high twists
  (recombine projected cuts, adjusting the input twist by bin).
* The perfect-interpolation matrix has integral coefficients.
* Hence coordinate and transport integrality by ReadingService.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC AG Filter

variable {D : Sheet} [D.Linear KB] {W : D.Ob}

structure TransverseChart (c : Chart W.columnShell ℝ) : Prop where
  law : c.Law
  cols : c.Columns
  scalars : c.Scalars KB
  total (A) : c.d A = 0
  nonpos {A X} : c.Reg A X → c.deg A X ≤ 0

namespace TransverseChart
variable {c : Chart W.columnShell ℝ} (h : TransverseChart c)

include h

def algebra : Subalgebra KB W.End where
  carrier := {p | c.Integral W.oneCol W.oneCol p.arr}
  add_mem' := fun ha hb => Chart.Integral.add ha h.law hb
  mul_mem' := fun ha hb => Chart.Integral.comp ha h.law hb
  algebraMap_mem' := h.scalars trivial

theorem integral_of_mem {p} (hp : p ∈ h.algebra) :
    c.Integral W.oneCol W.oneCol p.arr := hp

section
variable {A B : W.Col} {X Y : D.Cut}

omit h [D.Linear KB] in
private def Neutral (c : Chart W.columnShell ℝ) (A : W.Col) (X : D.Cut) : Prop :=
  c.Reg A X ∧ c.deg A X = 0

private theorem finish {t} (hx : c.Reg A X) (ht : t ≤ 0)
    (le : 0 ≤ t + c.deg A X) : Neutral c A X :=
  ⟨hx, le_antisymm (h.nonpos hx) (le.trans (add_le_of_nonpos_left ht))⟩

private theorem map {f} (i : c.Integral A B f) (x : Neutral c A X) :
    Neutral c B (f.map X) :=
  h.finish (i.map h.law x.1) (h.nonpos (h.law.inf x.1 (i.ker h.law)))
    (x.2 ▸ (i.deg_map h.law x.1))

private theorem sup (x : Neutral c A X) (y : Neutral c A Y) : Neutral c A (X ⊔ Y) := by
  apply h.finish (h.law.sup x.1 y.1) (h.nonpos (h.law.inf x.1 y.1))
  simpa only [x.2, y.2, add_zero] using h.law.supermod x.1 y.1

private theorem sup_finset {ι : Type} {x : ι → D.Cut}
    (s : Finset ι) (hx : ∀ i, Neutral c A (x i)) :
    Neutral c A (s.sup x) :=
  Finset.sup_induction ⟨h.law.bot trivial, h.law.deg_bot trivial⟩
    (fun _ a _ b => h.sup a b) (fun i _ => hx i)

/-- Section of integral arrow with neutral image is integral. -/
private theorem section_integral {f g} (on : f :ₒ A.total ⟶ B.total)
    (i : c.Integral B A g) (inv : g ⊚ f = A.total.id) (x : Neutral c B f.im) :
    c.Integral A B f := by
  have graph : Neutral c (A.plus B) f.graph := by
    have iso := h.law.isom_id B.ok
    have n := h.map (i.pair h.law iso.toIntegral) x
    rw [← Arr.im_comp, Arr.pair_comp i.on.src, inv, Arr.id_comp on.tgt] at n
    rw [Arr.graph, on.src]
    exact n
  exact Chart.Rational.integral_of_le ⟨trivial,trivial,on,graph.1⟩ h.law
    ((h.total A).trans graph.2.symm).le

end

private theorem select {ι κ : Type} [Finite ι] [Finite κ] (s : κ → ι) :
    c.Integral (W.colsCol ι) (W.colsCol κ) (W.sel s) := by
  classical
  rw [W.sel_eq_mtrx KB]
  exact h.cols.integral_mtrx h.law (h.scalars W.oneCol.ok) _

private theorem matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : Matrix Γ ι W.End)
    (z : ∀ V : Finset Γ,
      Neutral c (W.colsCol V) (W.opMat (m.submatrix (fun i : V => i.val) id)).im)
    (R : Finset Γ) (iso : (W.opMat (m.submatrix (fun i : R => i.val) id)).Iso) :
    ∃ n : Matrix ι R W.End,
      n * m.submatrix (fun i : R => i.val) id = 1 ∧ ∀ t j, (m * n) t j ∈ h.algebra := by
  classical
  obtain ⟨n,rt,lt⟩ := ((W.colsStack ι).iso_opMat_iff (W.colsStack R)
    (fun _ => rfl) (fun _ => rfl) _).mp iso
  refine ⟨n,lt, fun t j => ?_⟩
  let V := insert t R
  let s : R → V := fun i => ⟨i, Finset.mem_insert_of_mem i.prop⟩
  let k := (m.submatrix (fun i : V => i.val) id) * n
  have integral : c.Integral (W.colsCol R) (W.colsCol V) (W.opMat k) := by
    apply h.section_integral (W.opMat_on k) (h.select s)
    · rw [W.sel_opMat]
      exact (congrArg W.opMat rt).trans W.opMat_one
    · have epi := W.epi_opMat n _ lt
      rw [W.opMat_mul, epi.im_comp (by rfl)]
      exact z V
  let i : V := ⟨t,Finset.mem_insert_self ..⟩
  change c.Integral W.oneCol W.oneCol (k i j).arr
  rw [← W.pr_opMat_inc]
  exact (h.cols.pr (W.colsCol V) i).comp h.law
    (integral.comp h.law (h.cols.inc (W.colsCol R) j))

variable {Ω : Type} {C : Ω → Sheet} [∀ n, (C n).Linear KB] {X : ∀ n, (C n).Ob}
variable [∀ n, (C n).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {P : ∀ n, GaugeOp (X n) (Fin 2)} {Q : GaugeOp W (Fin 2)} {gr : GrAssign X W}
variable (hs : gr.Setup sel T) (comm : ∀ E, Q.Comm (sel E))
  (proj : ∀ E, c.Integral W.oneCol W.oneCol (sel E).arr)
  {a v} (m : gr.MatchAt P sel T Q v)
  (zero : ∀ B d V, IsTwist B d → Large T v d V →
    c.Reg (W.colsCol V) (gr.grSec P a v B d V) ∧ c.deg (W.colsCol V) (gr.grSec P a v B d V) = 0)
include hs comm proj m zero

private theorem neutral {B d} (ht : IsTwist B d)
    (p : ∀ t, XY.Positive T v (d - qval (T t) v))
    (S : Finset Γ) :
    Neutral c (W.colsCol S) (Q.sec a v B d S) := by
  have ev : ∀ᶠ V in atTop, ∀ t, Large T v (d - qval (T t) v) V :=
    eventually_all.mpr (fun t => (p t).eventually)
  obtain ⟨V,hSV,hV⟩ := ((eventually_ge_atTop S).and ev).exists
  rw [← Q.res_sec a v B d hSV]
  apply h.map (h.select _)
  have stable := GaugeOp.stable_sec comm a v B d V
  rw [← stable.recompose]
  apply h.sup_finset
  intro t
  have j := ht.sub (isTwist_adj (hs.symm t) a v)
  have eq := m a j (hV t) t
  rw [sub_add_cancel, sub_add_cancel] at eq
  rw [← stable.map_eq]
  change Neutral _ _ (((sel {t}).cols V).arr.map _)
  rw [← eq]
  exact h.map (h.cols.integral_colsMap h.law V (proj _)) (zero _ _ _ j (hV t))

theorem reading [D.Ranked] [GaugeOp.SecService] [XY.ReadingService]
    (detect : gr.Detect P sel T) (refl : Q.Reflects)
    (hv : IsCoprime (v 0) (v 1)) :
    XY.Reading Q a v h.algebra := by
  obtain ⟨b,hb⟩ := m.perfect hs detect comm hv
  have ev : ∀ᶠ d in atTop, ∀ t, XY.Positive T v (d - qval (T t) v) :=
    eventually_all.mpr (fun _ => XY.positive_eventually ..)
  obtain ⟨d,hd,p⟩ := ((eventually_ge_atTop (max b 4)).and ev).exists
  have ht : IsTwist (d • theta) d := by simpa using isTwist_theta.zsmul d
  refine XY.ReadingService.read Q a v _ refl d (max_le_iff.mp hd).2 ?_
  dsimp only
  intro R hR
  apply h.matrix
  · intro V
    rw [← GaugeOp.secArr_eq]
    exact h.neutral hs comm proj m zero ht p V
  · rw [← GaugeOp.secArr_eq]
    exact hb d (max_le_iff.mp hd).1 a _ ht R hR

end TransverseChart
end OAI.NumberTheory.BSD.RADCOM.C11
