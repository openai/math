module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumH
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length

/-!
# Joint stage chart

Grade arbitrary column frames with the common grade index. The
specified frames of the graded chart are covered by the amplified
filtrations in this joint chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Stage
open Sheet Energy

variable {B : Blocks} {v : Dims B} {C : Sheet} [C.Length] [C.Complete]

structure Frame (s : Stage C v) where
  valid : s.Valid
  col : s.W.Col
  f : C.Fil s.γ
  chain : f.Chain
  base : f.base = col.total
  filters : (s.raw.D col).Filters f

variable {s : Stage C v}

namespace Frame
variable (A B' : s.Frame)

abbrev gr := A.f.gr

abbrev D := (s.raw.D A.col).gradeFil A.f 0

theorem test_filters (X : Form v) : ((s.raw.test X).D A.col).Filters A.f :=
  ⟨A.filters.valid, A.filters.lo, A.filters.hi⟩

def plus : s.Frame where
  valid := A.valid
  col := s.W.columnShell.plus A.col B'.col
  f := A.f ⊞ B'.f
  chain := A.chain.plus B'.chain
  base := congrArg₂ (· ⊞ ·) A.base B'.base
  filters := by
    have h := (A.valid.law _ (le_refl 0)).filters_plus (A := A.col) (A' := B'.col)
      A.base B'.base (A.test_filters 0) (B'.test_filters 0)
    exact ⟨h.valid, h.lo, h.hi⟩

end Frame

def shell (s : Stage C v) : Shell C where
  F := s.Frame
  Ok _ := True
  η := Frame.gr
  plus := Frame.plus
  ok_plus _ _ := trivial
  eta_plus _ _ := rfl

def chart (s : Stage C v) : Chart s.shell (Form v) where
  D := Frame.D

namespace Frame
variable (A B' : s.Frame)

abbrev lat := s.chart.lat A

theorem testD (X : Form v) :
    A.D.test X = ((s.raw.test X).D A.col).gradeFil A.f 0 := by
  unfold D Deg.test
  rw [Deg.map_gradeFil]
  simp only [Pi.zero_apply, map_zero]
  rfl

theorem total : A.D.deg A.gr.full = 0 := by
  rw [D, Deg.gradeFil_deg_full_zero _ A.chain, A.base]
  exact sub_eq_zero.mpr ((A.valid.total A.col).trans (A.valid.raw_ei A.col).deg_bot.symm)

theorem test_total (X : Form v) : (A.D.test X).deg A.gr.full = 0 := by
  simp only [Deg.test, Deg.map, A.total, map_zero]

theorem full : A.D.Reg A.gr.full := A.filters.reg_full _

theorem host {x} (hx : A.D.Reg x) : x ≤ A.gr.full :=
  Deg.gradeFil_host hx

theorem gain (X : Form v) (hX : 0 ≤ X) {x} (hx : s.raw.Reg A.col x) :
    (A.D.test X).Reg (A.f.cut x) ∧
    (s.raw.test X).deg A.col x ≤ (A.D.test X).deg (A.f.cut x) := by
  have hl := A.valid.law X hX
  have hd := hl.law A.col.ok
  have hu : x ≤ A.f.base.full := A.base ▸ hl.le hx
  rw [A.testD]
  exact ⟨hd.gradeFil_reg_cut (A.test_filters X) _ hx,
    hd.le_gradeFil (A.test_filters X) A.chain hx hu⟩

theorem rk : A.gr.rk = (Nat.card A.col.I : ℝ) := by
  rw [gr, A.chain.rk_gr, A.base, A.col.rk_total, A.valid.rank, mul_one]

theorem gradeFrame (X : Form v) :
    (s.raw.test X).GradeFrame 0 (s.chart.test X) A.f A.col A where
  ok_base := A.col.ok
  ok_gr := trivial
  base := A.base
  gr := rfl
  filters := A.test_filters X
  same := by
    rw [← A.testD]
    exact Deg.Same.refl _

end Frame

theorem Valid.chart_law (h : s.Valid) (X : Form v) (hX : 0 ≤ X) : (s.chart.test X).Law := by
  apply Chart.GradeScope.law (s := 0)
    (P := fun f a (A : s.Frame) => f = A.f ∧ a = A.col) _ (h.law X hX)
  exact {
    frame := by rintro _ _ A ⟨rfl, rfl⟩; exact Frame.gradeFrame A X
    plus := by rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    repr := fun _ => ⟨_, _, rfl, rfl⟩
    ok := fun _ => trivial }

def Frame.Amp (A : s.Frame) (a : s.W'.Col) : Prop :=
  s.fil.ColAmp A.f A.col a

namespace Frame.Amp
variable {A A' : s.Frame} {a a' : s.W'.Col} (h : A.Amp a)
include h

theorem plus (h' : A'.Amp a') :
    (A.plus A').Amp (s.W'.columnShell.plus a a') :=
  Fil.ColAmp.plus h h'

theorem gr : A.gr = a.total := Fil.ColAmp.gr h

theorem same : (s.gr.D a).Same A.D := A.valid.grade.same h

end Frame.Amp

namespace Valid

def frame (h : s.Valid) {f : C.Fil s.γ} {a : s.W.Col} {b : s.W'.Col}
    (hf : s.fil.ColAmp f a b) : s.Frame :=
  ⟨h, a, f, hf.chain h.chain, hf.base, h.grade.amp_filters hf⟩

theorem amp (h : s.Valid) (b : s.W'.Col) : ∃ A : s.Frame, A.Amp b := by
  obtain ⟨f,a,hf⟩ := h.grade.scope.repr b.ok
  exact ⟨h.frame hf, hf⟩

variable (h : s.Valid) (ι : Type) [Finite ι]

def cols : s.Frame := h.frame (h.chain.colAmp_cols h.grade.base h.grade.gr ι)

theorem cols_amp : (h.cols ι).Amp (s.W'.colsCol ι) :=
  h.chain.colAmp_cols h.grade.base h.grade.gr ι

end Valid
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Stage
