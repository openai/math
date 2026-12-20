module

public import OAI.NumberTheory.BSD.C11.E.Site.Badge
public import OAI.NumberTheory.BSD.C11.C.Lift.Taut
public import OAI.NumberTheory.BSD.C11.Script.QWindows
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Initial triviality of gauges with degrees
-/

public section
namespace OAI.NumberTheory.BSD.C11.Gauge
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AG AuxGeom Palette

variable {C : Stage} [C.Full] {W : C.Obj} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Compatibility and trivialization at all vector bundles. -/
structure QTrivial (G : Gauge W ι) (D : QColumn κ W) (A : G.F.Rep D.domain) : Prop where
  framed : G.QFramed A D.port D.win
  tr (V : VB (pow ι).sp) :
    ∃ e : G.F.on V ≅ₒ C.copies V.ι W, ∀ z,
      (D.win.probe z).Isom (A.on V).expr (Window.full D.domain (.copies W V.ι)).expr e

namespace QTrivial
variable {G : Gauge W ι} {D : QColumn κ W} {A : G.F.Rep D.domain} (h : G.QTrivial D A)
include h

lemma probe (z) :
    G.Framed A D.port ((D.probe z).chart.windows (D.domain_probe z).ge) :=
  D.probe_win z ▸ h.framed z

lemma d_on (V : VB (pow ι).sp) (z) :
    ((D.win.probe z).d (A.on V).expr).d ⊤ = V.rank * (D.probe z).base.d ⊤ := by
  obtain ⟨e,he⟩ := h.tr V
  rw [(he z).d_top, D.probe_win, Chart.windows_d, Chart.window_full]
  exact (D.probe z).d_copies_top V.ι

lemma tr_n (V : VB (pow ι).sp) (n : ℕ) (hr : V.rank = n) :
    ∃ e : G.F.on V ≅ₒ C.copies (Fin n) W, ∀ z,
      ((D.probe z).chart.windows (D.domain_probe z).ge).Isom
        (A.on V).expr (Window.full D.domain (.copies W (Fin n))).expr e := by
  have op := Fintype.equivFinOfCardEq hr
  let s := Sheet.copies W V.ι
  let t := Sheet.copies W (Fin n)
  obtain ⟨e,he⟩ := h.tr V
  refine ⟨e.trans (s.perm t op), fun z => ?_⟩
  have he' := he z
  rw [D.probe_win] at he'
  refine he'.trans ⟨?_,?_⟩
  · rw [Chart.integral_full]
    exact ((D.probe z).isom_perm s t op).hom
  · rw [Chart.integral_full]
    exact ((D.probe z).isom_perm s t op).symm_hom

lemma deg_zero (hd : D.base.d ⊤ = 0) (V : VB (pow ι).sp) :
    (D.wd (A.on V)).d ⊤ = 0 := by
  refine QHerm.ext_eval fun z => ?_
  have hi := h.d_on V z
  rw [QChart.d_probe, D.win_d, QDegree.d_probe, D.base_probe, QDegree.d_probe, hd] at hi
  simpa using hi

lemma extd_code [GaugeAPI] (hd : D.base.d ⊤ = 0)
    {H : Line M.sp} {d : ℤ} (hH : Deg' H d) (hp : 0 < d)
    {S : Finset Tors} (hs : d < S.card) (u : ι → Tors) (w : ι → ℤ) :
    (D.copies S).extd (G.code u w H S) = 0 := by
  have sat z : (D.win.probe z).SatMono (A.on (testVB u w H)).expr
      (Window.full D.domain (.copies W S)).expr (G.ev u w H S) := by
    rw [D.probe_win]
    exact (h.probe z).ev_columns hH hp hs u w
  have hi := QChart.satMono_eq sat
  rw [D.win_d, D.win_d, D.wd_full, QDegree.extd_top, h.deg_zero hd] at hi
  exact hi.symm

lemma d_code [GaugeAPI] (hd : D.base.d ⊤ = 0)
    {H : Line M.sp} {d : ℤ} (hH : Deg' H d) (hp : 0 < d)
    {S : Finset Tors} (hs : d < S.card) (u : ι → Tors) (w : ι → ℤ) :
    (D.copies S).d (G.code u w H S) = 0 := by
  apply WithBot.coe_eq_coe.mp
  have hi := h.extd_code hd hH hp hs u w
  rw [← QDegree.extd_eq _ (by rw [← QDegree.extd_ne_bot, hi]; simp)]
  exact hi

end QTrivial

variable {G : Gauge W ι} {D : QColumn κ W}

/-- Constructing the initial representation from badge trivializations. -/
lemma Badged.qTrivial (h : G.Badged D.Integral) :
    ∃ A : G.F.Rep D.domain, G.QTrivial D A := by
  obtain ⟨b⟩ := h
  let w (U : (powChart ι).Obj) := Window.full D.domain (.copies W U.vb.ι)
  let A : G.F.Rep D.domain := ⟨fun U => (w U).transport (b.tr U)⟩
  have tr U z : (D.win.probe z).Isom (A.obj U).expr (w U).expr (b.tr U) := by
    rw [D.probe_win]
    apply Chart.isom_transport
  refine ⟨A, ?_, fun V => ⟨_,tr (.ofVB V)⟩⟩
  intro z
  have pp U : (D.win.probe z).IsPi (A.obj U).expr (fun _ => D.port.expr) (b.tr U) := by
    have cp : (D.win.probe z).IsPi (w U).expr (fun _ : U.vb.ι => D.port.expr) (.refl _) := by
      rw [D.probe_win]
      exact ((D.probe z).isPi_copies _).full _
    exact cp.trans (tr U z)
  have root f (hf : D.Integral f) : (D.win.probe z).Integral D.port.expr D.port.expr f :=
    (D.integral_port.mpr hf) z
  have int {U V f} (hf : G.InFrames D.Integral b.tr U V f) :
      (D.win.probe z).Integral (A.obj U).expr (A.obj V).expr f :=
    ((pp U).integral_entries (pp V)).mpr fun i j => root _ (hf i j)
  constructor
  · refine ⟨fun U V f => int (b.map U V f), ?_, ?_⟩
    · intro U V f hf
      obtain ⟨g,hg,e⟩ := b.inj U V f hf
      exact (int (b.map U V f)).satMono_of_split (int hg) e
    · intro U V f hf
      obtain ⟨g,hg,e⟩ := b.surj U V f hf
      exact (int (b.map U V f)).strictEpi_of_split (int hg) e
  · intro t
    have hp := pp (.ofVB (taut t).vb)
    exact ⟨hp.integral_out.mpr fun j => root _ (b.gauge_hom t j),
      hp.integral_into.mpr fun i => root _ (b.gauge_inv t i)⟩

end OAI.NumberTheory.BSD.C11.Gauge
