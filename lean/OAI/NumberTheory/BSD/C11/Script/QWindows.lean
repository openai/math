module

public import OAI.NumberTheory.BSD.C11.Script.QColumn
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps

/-!
# Windows of quaternionic charts

Simultaneous version of taking all windows on an allowable domain.
Works also with the full window palette since the domain does not
change across probes or scalarizations.

Convention: for a QChart D,
* use D.domain (rather than (D.probe z).domain, defeq but may be expensive
  between different z);
* w : D.Win X, D.wd w : QDegree ι X.Cut;
* D.win : QChart ι D.domain.palette;
* D.win.probe z scalar chart.

Similarly for QColumn.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette

variable {G : Stage} [G.Full] {X Y : G.Obj}
variable {ι : Type} [Fintype ι]

namespace QChart

variable {P : Palette G} {R : P.Domain}

variable (D : QChart ι P)

theorem reg_pairCut (x y U V) :
    (D.d (P.pair x y)).reg (P.pairCut x y U V) ↔ (D.d x).reg U ∧ (D.d y).reg V :=
  (D.probe 0).reg_pairCut ..

@[implicit_reducible] def domain : P.Domain where
  reg x := (D.d x).reg
  bot x := (D.d x).reg_bot
  top x := (D.d x).reg_top
  pair h k := (D.reg_pairCut ..).mpr ⟨h,k⟩

theorem domain_scalar (A hA) : (D.scalar A hA).domain = D.domain := rfl
theorem domain_probe (z) : (D.probe z).domain = D.domain := rfl

variable (h : R ≤ D.domain) (w : R.Win X)

def window (h : R ≤ D.domain) (w : R.Win X) : QDegree ι X.Cut :=
  (D.d w.x).restrict w.q.pull (h _ _ w.bot) (h _ _ w.top) w.q.pull_inf w.q.pull_sup

theorem reg_window (U) : (D.window h w).reg U ↔ (D.d w.x).reg (w.q.pull U) :=
  Iff.rfl

theorem d_window {U} (hu : (D.d w.x).reg (w.q.pull U)) :
    (D.window h w).d U = (D.d w.x).d (w.q.pull U) - (D.d w.x).d (w.q.pull ⊥) :=
  (D.d w.x).d_restrict hu

theorem scalar_window (A hA) :
    (D.window h w).scalar A hA = (D.scalar A hA).window h w :=
  QDegree.scalar_restrict ..

theorem probe_window (z) :
    (D.window h w).probe z = (D.probe z).window h w :=
  QDegree.probe_restrict ..

theorem extd_window_add (U) :
    (D.window h w).extd U + (D.d w.x).extd (w.q.pull ⊥) =
      (D.d w.x).extd (w.q.pull U) := by
  apply QHerm.bot_ext
  intro z
  simp only [map_add, ← QDegree.extd_probe, D.probe_window]
  exact (D.probe z).extd_window_add ..

set_option backward.isDefEq.respectTransparency false in
theorem window_full (x : P.Expr) : D.window h (.full R x) = D.d x :=
  QDegree.ext_probe _ _ fun z => by
    rw [D.probe_window, Chart.window_full, d_probe]

def windows (h : R ≤ D.domain) : QChart ι R.palette :=
  .ofProbe (fun x => D.window h x.2) (fun z => (D.probe z).windows h)
    (fun z x => (D.probe_window h x.2 z).symm)

theorem windows_d : (D.windows h).d w.expr = D.window h w := rfl

theorem scalar_windows (A hA) :
    (D.windows h).scalar A hA = (D.scalar A hA).windows (R := R) h :=
  Chart.ext _ _ fun x => D.scalar_window h x.2 A hA

theorem probe_windows (z) :
    (D.windows h).probe z = (D.probe z).windows (R := R) h :=
  Chart.ext _ _ fun x => D.probe_window h x.2 z

set_option backward.isDefEq.respectTransparency false in
theorem integral_full {x y : P.Expr} {f} :
    (D.windows h).Integral (Window.full R x).expr (Window.full R y).expr f ↔
      D.Integral x y f :=
  forall_congr' fun z => by
    rw [D.probe_windows, Chart.integral_full]

abbrev Win := D.domain.Win
abbrev wd (w : D.Win X) : QDegree ι X.Cut := D.window le_rfl w
abbrev win : QChart ι D.domain.palette := D.windows le_rfl

theorem win_d (w : D.Win X) : D.win.d w.expr = D.wd w := rfl

theorem reg_wd (w : D.Win X) (U) : (D.wd w).reg U ↔ w.Reg U := Iff.rfl

theorem wd_full (x : P.Expr) : D.wd (.full D.domain x) = D.d x :=
  D.window_full le_rfl _

theorem scalar_wd (w : D.Win X) (A hA) :
    (D.wd w).scalar A hA = (D.scalar A hA).window (R := D.domain)
      (D.domain_scalar A hA).ge w :=
  D.scalar_window le_rfl w A hA

theorem probe_wd (w : D.Win X) (z) :
    (D.wd w).probe z = (D.probe z).window (R := D.domain) (D.domain_probe z).ge w :=
  D.probe_window le_rfl w z

theorem scalar_win (A hA) :
    D.win.scalar A hA = (D.scalar A hA).windows (R := D.domain) (D.domain_scalar A hA).ge :=
  D.scalar_windows le_rfl A hA

theorem probe_win (z) :
    D.win.probe z = (D.probe z).windows (R := D.domain) (D.domain_probe z).ge :=
  D.probe_windows le_rfl z

variable {D}

theorem Integral.window (v : R.Win Y) {f : P.obj w.x ⟶ₒ P.obj v.x} {g : X ⟶ₒ Y}
    (hf : D.Integral w.x v.x f) (sq : w.q.Sq v.q f g) :
    (D.windows h).Integral w.expr v.expr g := by
  intro z
  rw [probe_windows]
  exact (hf z).window h w v sq

theorem Closed.window (hc : D.Closed) : (D.window h w).Closed :=
  (hc w.x).restrict w.q.continuous_pull

theorem Closed.windows (hc : D.Closed) : (D.windows h).Closed :=
  fun x => hc.window h x.2

theorem Closed.win (hc : D.Closed) : D.win.Closed :=
  hc.windows le_rfl

end QChart

namespace QColumn

variable (D : QColumn ι X)

abbrev domain : (Palette.sheets X).Domain := D.chart.domain
abbrev Win := D.domain.Win
abbrev wd (w : D.Win Y) : QDegree ι Y.Cut := D.chart.wd w
abbrev win : QChart ι D.domain.palette := D.chart.win

/-- Window on the base object. -/
abbrev port : D.Win X := .full D.domain (.one X)

theorem win_d (w : D.Win Y) : D.win.d w.expr = D.wd w := rfl

theorem reg_wd (w : D.Win Y) (U) : (D.wd w).reg U ↔ w.Reg U := Iff.rfl

theorem wd_full (s : Sheet X) : D.wd (.full D.domain s) = D.d s :=
  D.chart.wd_full s

theorem wd_port : D.wd D.port = D.base :=
  D.wd_full (.one X)

theorem domain_scalar (A hA) : (D.scalar A hA).chart.domain = D.domain := rfl
theorem domain_probe (z) : (D.probe z).chart.domain = D.domain := rfl

theorem scalar_win (A hA) :
    D.win.scalar A hA =
      (D.scalar A hA).chart.windows (R := D.domain) (D.domain_scalar A hA).ge :=
  D.chart.scalar_win A hA

theorem probe_win (z) :
    D.win.probe z = (D.probe z).chart.windows (R := D.domain) (D.domain_probe z).ge :=
  D.chart.probe_win z

theorem scalar_wd (w : D.Win Y) (A hA) :
    (D.wd w).scalar A hA =
      (D.scalar A hA).chart.window (R := D.domain) (D.domain_scalar A hA).ge w :=
  D.chart.scalar_wd w A hA

theorem probe_wd (w : D.Win Y) (z) :
    (D.wd w).probe z = (D.probe z).chart.window (R := D.domain) (D.domain_probe z).ge w :=
  D.chart.probe_wd w z

theorem integral_port {f} :
    D.win.Integral D.port.expr D.port.expr f ↔ D.Integral f :=
  D.chart.integral_full (R := D.domain) le_rfl (x := .one X) (y := .one X)

theorem integral_port_probe {f} (z) :
    (D.win.probe z).Integral D.port.expr D.port.expr f ↔ (D.probe z).Integral f := by
  rw [probe_win]
  exact (D.probe z).chart.integral_full (R := D.domain) _ (x := .one X) (y := .one X)

theorem integral_port_scalar {f} (A hA) :
    (D.win.scalar A hA).Integral D.port.expr D.port.expr f ↔ (D.scalar A hA).Integral f := by
  rw [scalar_win]
  exact (D.scalar A hA).chart.integral_full (R := D.domain) _ (x := .one X) (y := .one X)

theorem Closed.win {D : QColumn ι X} (hc : D.Closed) : D.win.Closed :=
  QChart.Closed.win (D := D.chart) hc

end QColumn

end OAI.NumberTheory.BSD
