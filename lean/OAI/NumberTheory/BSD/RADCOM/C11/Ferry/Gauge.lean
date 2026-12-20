module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Port
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight

/-!
# Carrying frames along a display in chosen gauges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

section Gauge

variable {C : Sheet}

lemma idOn (X : C.Ob) : X.id :ₒ X ⟶ X := ⟨rfl,rfl⟩

/-- Chosen gauge for realizing a single object. -/
structure Gauge (F : C.Map C) (W V : C.Ob) where
  dom : F.Dom W
  σ : C.Arr
  on : σ :ₒ F.ob W ⟶ V
  iso : σ.Iso

namespace Gauge

variable {F : C.Map C} {W V : C.Ob} (g : Gauge F W V)

def link : F.Link := ⟨W, V, g.dom, g.σ, g.on, g.iso⟩

/-- Transport endomorphisms: conjugate F-image by gauge. -/
def dag (f : C.Arr) : C.Arr := g.link.arr g.link f

def send : W.End →+* V.End := g.link.mapEnd

theorem arr_send (f : W.End) : (g.send f).arr = g.dag f.arr := rfl

theorem dag_on (f : C.Arr) : g.dag f :ₒ V ⟶ V :=
  g.link.arr_on _ _

@[simp] theorem src_dag (f : C.Arr) : (g.dag f).src = V := (g.dag_on f).src
@[simp] theorem tgt_dag (f : C.Arr) : (g.dag f).tgt = V := (g.dag_on f).tgt

@[simp] theorem dag_id : g.dag W.id = V.id := g.link.arr_id

theorem dag_sca [C.Linear KB] [F.Linear KB] (z : KB) :
    g.dag (W.sca z) = V.sca z := g.link.arr_sca z

variable {f a : C.Arr}

theorem dag_add (hf : f :ₒ W ⟶ W) (ha : a :ₒ W ⟶ W) :
    g.dag (f + a) = g.dag f + g.dag a := g.link.arr_add _ hf ha

theorem dag_comp (hf : f :ₒ W ⟶ W) (ha : a :ₒ W ⟶ W) :
    g.dag (f ⊚ a) = g.dag f ⊚ g.dag a :=
  g.link.arr_comp g.link g.link ha hf

theorem comm (hf : f :ₒ W ⟶ W) (ha : a :ₒ W ⟶ W)
    (e : f ⊚ a = a ⊚ f) :
    g.dag f ⊚ g.dag a = g.dag a ⊚ g.dag f := by
  rw [← g.dag_comp hf ha, ← g.dag_comp ha hf, e]

variable [C.Tensor]

def left (Q W : C.Ob) : Gauge Q.tensorLeft W (Q * W) :=
  ⟨trivial, (Q * W).id, idOn _, (Q * W).iso_id⟩

theorem dag_left (Q : C.Ob) (hf : f :ₒ W ⟶ W) :
    (left Q W).dag f = Q.id * f := by
  apply Map.Link.arr_eq _ _ hf.src
  · exact ((idOn Q).mul hf).src
  · exact (Arr.comp_id ((idOn Q).mul hf).src).trans (Arr.id_comp ((idOn Q).mul hf).tgt).symm

def pair (Q W : C.Ob) :
    Gauge (Q*Q).tensorLeft (W * W) ((Q * W) * (Q * W)) :=
  ⟨trivial, Q.interchange Q W W, Q.interchange_on .., Q.iso_interchange ..⟩

theorem dag_pair_mul (Q : C.Ob) (hf : f :ₒ W ⟶ W) (ha : a :ₒ W ⟶ W) :
    (pair Q W).dag (f * a) = (Q.id * f) * (Q.id * a) := by
  apply Map.Link.arr_eq _ _ (hf.mul ha).src
  · exact (((idOn Q).mul hf).mul ((idOn Q).mul ha)).src
  · change _ = Q.interchange Q W W ⊚ (Q * Q).id * _
    rw [Ob.id_mul, Ob.interchange_nat_on (idOn Q) (idOn Q) hf ha]
    rfl

end Gauge
end Gauge

/-! ## Direct realization and gauge change -/

variable {D : Coh} [D.Strict]
variable {S : Shell D.G} {c : Chart S ℝ} {d : S.F → D.C.Ob}

structure Direct (F : D.G.Map D.G) (c : Chart S ℝ) (d : S.F → D.C.Ob) : Prop where
  form {A} : S.Ok A → D.Form (d A) (F.ob (S.η A))
  integral {A B f} : c.Integral A B f → D.Integral (d A) (d B) (F.arr f)
  tight {A B f} : c.Tight A B f → D.chart.Tight (d A) (d B) (F.arr f)

variable {Q : D.G.Ob}

theorem Display.direct (h : Display Q c d) : Direct Q.tensorLeft c d where
  form := h.form
  integral := h.integral
  tight := h.tight

variable {F : D.G.Map D.G}

/-- A realization, aligned with the given display by a gauge isometry. -/
structure Realized (d : S.F → D.C.Ob) (A : S.F) (Y : D.C.Ob) (l : F.Link) : Prop where
  ok : S.Ok A
  src : S.η A = l.src
  isom : D.Isom (d A) Y l.iso

variable {A B : S.F} {X Y : D.C.Ob} {l m : F.Link}

theorem Direct.realize (h : Direct F c d) (l : F.Link)
    (o : S.Ok A) (e : S.η A = l.src) :
    Realized d A (D.transport (d A) l.iso) l :=
  ⟨o, e, D.transport_isom (h.form o).bundle
    (by rw [(h.form o).eta, e, l.iso_on.src]) l.isIso⟩

theorem tight_of_isom [Coh.ChartTheory] {f}
    (h : D.Isom X Y f) : D.chart.Tight X Y f := by
  refine (D.chart_tight).2 ⟨h.toIntegral, ?_⟩
  rw [h.iso_lift.epi.im, D.tgt_lift]
  exact D.saturated_full _

namespace Realized

section

variable (x : Realized d A X l)
include x

omit [D.Strict] in
theorem form : D.Form X l.tgt :=
  ⟨x.isom.right, x.isom.on.tgt.symm.trans l.iso_on.tgt⟩

theorem integral (y : Realized d B Y m)
    (h : Direct F c d) {f} (hf : c.Integral A B f) :
    D.Integral X Y (l.arr m f) :=
  y.isom.toIntegral.comp ((h.integral hf).comp x.isom.inv.toIntegral)

theorem tight [Coh.ChartTheory] (y : Realized d B Y m)
    (h : Direct F c d) {f} (hf : c.Tight A B f) :
    D.chart.Tight X Y (l.arr m f) :=
  (tight_of_isom y.isom).comp_mono D.chart_law y.isom.iso.mono
    ((h.tight hf).comp_epi D.chart_law (tight_of_isom x.isom.inv) x.isom.inv.iso.epi)

end

variable {l m : Q.tensorLeft.Link}

theorem map_isom (x : Realized d A X l) (y : Realized d B Y m)
    (h : Display Q c d) {f} (hf : c.Isom A B f) :
    D.Isom X Y (l.arr m f) :=
  y.isom.comp ((h.isom hf).comp x.isom.inv)

theorem plus (x : Realized d A X l) (y : Realized d B Y m)
    (h : Display Q c d) :
    Realized d (S.plus A B) (X ⊞ Y) (l ⊞ m) := by
  refine ⟨S.ok_plus x.ok y.ok, ?_, ?_⟩
  · rw [S.eta_plus, x.src, y.src]; rfl
  · rw [Map.Link.iso_plus, ← x.src, ← y.src]
    exact (x.isom.plus y.isom).comp (h.plus x.ok y.ok)

end Realized

/-- Identity gauge for unary displays. -/
theorem Display.left (h : Display Q c d) {W : D.G.Ob}
    (o : S.Ok A) (e : S.η A = W) :
    Realized d A (d A) (Gauge.left Q W).link := by
  refine ⟨o, e, ?_⟩
  have i := D.isom_id (h.form o).bundle
  rw [(h.form o).eta, e] at i
  exact i

/-- Pair gauge: realizations of boxes. -/
theorem Pairs.pair {T : Shell D.G} {b : S.Box S T}
    {d' : S.F → D.C.Ob} {p : T.F → D.C.Ob}
    (h : Pairs Q Q b d d' p) {W : D.G.Ob}
    (o : S.Ok A) (e : S.η A = W)
    (o' : S.Ok B) (e' : S.η B = W) :
    Realized p (b.box A B) (d A * d' B) (Gauge.pair Q W).link := by
  refine ⟨b.ok o o', ?_, ?_⟩
  · rw [b.eta_box, e, e']; rfl
  · have i := h o o'
    rw [e, e'] at i
    exact i

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
