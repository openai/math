module

public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C12.Action.Defs
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Central shifts on windows and representations

In particular the label of a central shift acts on every represented
family, with transport given by `Label.window`; and, for a framed
gauge, all event projectors act compatibly.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj C11 AG MeasureTheory

variable {α : Type*} [MeasurableSpace α]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G} {R : P.Domain} {W X Y : G.Obj}


namespace Chart.Uncenters

variable {D E : Chart R.palette} {x : ∀ a, Label (R.palette.obj a).Cut α}
  {g : α → ℝ} (h : D.Uncenters E x g)
include h

lemma valid {F : LexMod S G} {A : F.Rep R} (ha : A.Valid D) : A.Valid E where
  integral U V f := h.integral.mpr (ha.integral U V f)
  satMono U V _ hf := h.satMono.mpr (ha.satMono U V hf)
  strictEpi U V _ hf := h.strictEpi.mpr (ha.strictEpi U V hf)

lemma framed {F : Gauge W κ} {A : F.F.Rep R} {b : R.Win W} (ha : F.Framed A b D) :
    F.Framed A b E :=
  ⟨h.valid ha.valid, fun t => h.isom.mpr (ha.isom t)⟩

end Chart.Uncenters

namespace QChart.Uncenters

section
variable {D E : QChart ι R.palette} {x : ∀ a, Label (R.palette.obj a).Cut α}
  {g : α → QHerm ι} (h : D.Uncenters E x g)
include h

lemma valid {F : LexMod S G} {A : F.Rep R} (ha : A.QValid D) : A.QValid E :=
  fun z => (h.probe z).valid (ha z)

lemma framed {F : Gauge W κ} {A : F.F.Rep R} {b : R.Win W} (ha : F.QFramed A b D) :
    F.QFramed A b E :=
  fun z => (h.probe z).framed (ha z)

end

variable {D E : QChart ι P} {x : ∀ a, Label (P.obj a).Cut α}
  {g : α → QHerm ι} (h : D.Uncenters E x g)
include h

lemma domain : E.domain = D.domain :=
  Palette.Domain.ext (fun _ => (h.val _).reg_iff)

lemma intertwines {a b} {f : P.obj a ⟶ₒ P.obj b} (hf : D.Integral a b f) :
    (x a).Intertwines f (x b) :=
  (h.probe 0).intertwines (hf 0).rational

variable (hd : R ≤ D.domain) (he : R ≤ E.domain)
include hd

lemma mass_window_le (w : R.Win X) : (Label.window x w).mass ≤ (x w.x).mass := by
  obtain ⟨hi,hp⟩ := Label.subquot_span (q := w.q) ((h.val _).preserves (hd _ _ w.bot))
    ((h.val _).preserves (hd _ _ w.top))
  exact (hp.mass_le_epi w.q.proj_surjective).trans (hi.mass_le_mono w.q.incl_injective)

lemma window (w : R.Win X) :
    (D.window hd w).Uncenters (E.window he w) (Label.window x w) g := by
  refine QDegree.Uncenters.of_probe
    ((h.val _).integrable.mono_measure (h.mass_window_le hd w)) fun z => ?_
  rw [probe_window, probe_window]
  exact (h.probe z).window hd he w

lemma windows : (D.windows hd).Uncenters (E.windows he) (fun a => Label.window x a.2) g where
  val a := h.window hd he a.2
  fst := ((h.probe 0).windows hd he).fst
  snd := ((h.probe 0).windows hd he).snd

omit hd

lemma win : D.win.Uncenters (E.windows h.domain.ge) (fun a => Label.window x a.2) g :=
  h.windows le_rfl _

end QChart.Uncenters

namespace QColumn

variable {D E : QColumn ι X} {x : Label X.Cut α} {g : α → QHerm ι}

@[simp] lemma sheetWindow_port (D : QColumn ι X) (x : Label X.Cut α) :
    x.sheetWindow D.port = x :=
  (x.sheetWindow_full (.one X) _).trans (Label.sheet_one x)

namespace Uncenters

variable (h : D.Uncenters E x g)
include h

lemma domain : E.domain = D.domain :=
  h.chart.domain

lemma win : D.win.Uncenters (E.chart.windows h.domain.ge) (fun a => x.sheetWindow a.2) g :=
  h.chart.win

lemma wd (w : D.Win Y) :
    (D.wd w).Uncenters (E.chart.window h.domain.ge w) (x.sheetWindow w) g :=
  h.win.val w.expr

lemma intertwines (a : D.Win Y) (b : D.Win W) {f : Y ⟶ₒ W}
    (hf : D.win.Integral a.expr b.expr f) :
    (x.sheetWindow a).Intertwines f (x.sheetWindow b) :=
  h.win.intertwines (a := a.expr) (b := b.expr) hf

section
variable {F : LexMod S G} {A : F.Rep D.domain} (ha : A.QValid D.win)
include ha

lemma map_intertwines (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (x.sheetWindow (A.obj U)).Intertwines (F.map U V f) (x.sheetWindow (A.obj V)) :=
  h.intertwines (a := A.obj U) (b := A.obj V) (ha.integral U V f)

lemma act : F.Act (x.sheetWindow A.base) :=
  .of_family (fun U => x.sheetWindow (A.obj U)) (h.map_intertwines ha) rfl

lemma label [Nonempty α] (hr : F.HomRank) (U : S.Obj) :
    F.label (x.sheetWindow A.base) U = x.sheetWindow (A.obj U) :=
  LexMod.label_eq_of_family (fun U => x.sheetWindow (A.obj U)) (h.map_intertwines ha) rfl hr U

end

variable {F : Gauge X κ} {A : F.F.Rep D.domain} (ha : F.QFramed A D.port D.win)
include ha

lemma gauge_intertwines (t) :
    (x.sheetWindow (A.sec (taut t))).Intertwines (F.gauge t).hom x := by
  have hb := h.intertwines (A.sec (taut t)) D.port (f := (F.gauge t).hom)
    (fun z => ((ha z).isom t).hom)
  rw [sheetWindow_port] at hb
  exact hb

lemma base_intertwines : (x.sheetWindow A.base).Intertwines F.gaugeBase.hom x := by
  have hb := h.intertwines A.base D.port (f := F.gaugeBase.hom)
    (fun z => (ha z).base.hom)
  rw [sheetWindow_port] at hb
  exact hb

lemma mass_base : (x.sheetWindow A.base).mass = x.mass := by
  rw [(h.base_intertwines ha).mass_mono F.gaugeBase.injective,
    Hom.range_eq_top.mpr F.gaugeBase.surjective, Label.massOn_top]

lemma acts (s) : F.Acts (x.proj s) := by
  let t : F.F.Hom F.F :=
    ⟨fun U => (x.sheetWindow (A.obj U)).proj s,
      fun U V f => ((h.map_intertwines ha.valid U V f).square s).symm⟩
  exact ⟨t, fun r => (h.gauge_intertwines ha r).square s⟩

end Uncenters
end QColumn
end OAI.NumberTheory.BSD
