module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Line
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box

/-!
# Spectator lemma for realized line actions

Integrality persists from base to all lines for arrows commuting with
actors, even with an extra spectator bundle on the right.
The proof transfers vertical operator presentations (`Exhibits`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

section Stacks

variable {C : Sheet} {F : C.Map C} {W V : C.Ob} (g : Gauge F W V)
variable {i j : Type} [Fintype i] [Fintype j]

theorem Gauge.arr_opMat {s s' : C.Stack i} {t t' : C.Stack j} {l m : F.Link}
    (a : Map.LinkedStack s s' (fun _ => g.link) l)
    (b : Map.LinkedStack t t' (fun _ => g.link) m)
    (M : Matrix j i W.End) :
    l.arr m (s.opMat t M) = s'.opMat t' (M.map g.send) :=
  a.arr_mat b fun h k => by
    rw [← a.part_src, ← b.part_src]
    exact (M h k).on

theorem Gauge.cols_stack {s : C.Stack i} (p : ∀ k, s.part k = W) :
    ∃ l, Map.LinkedStack s (V.colsStack i) (fun _ => g.link) l :=
  ⟨_, s.linkedStack _ _ (fun k => (p k).symm) (fun _ => rfl)⟩

theorem Gauge.single_stack :
    Map.LinkedStack (.single W) (.single V) (fun _ => g.link) g.link :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => g.link.arr_id⟩

end Stacks

variable {D : Coh} [D.Strict]
variable {S : Shell D.G} {c : Chart S ℝ} {d : S.F → D.C.Ob}

section Exhibit

variable [Coh.ChartTheory]
variable {F : D.G.Map D.G} {W V : D.G.Ob} {g : Gauge F W V}
variable {A B : S.F} {X Y : D.C.Ob}
variable {i j : Type} [Fintype i] [Fintype j]

theorem Direct.stable {l m : F.Link} (h : Direct F c d)
    (x : Realized d A X l) (y : Realized d B Y m)
    {s t : D.G.Stack i} (a : Map.LinkedStack s t (fun _ => l) m)
    (st : c.Stable s (fun _ => A) B) :
    D.chart.Stable t (fun _ => X) Y where
  ok := y.form.bundle
  total := a.tgt.symm.trans y.form.eta.symm
  inc k := by
    rw [D.chart_integral, ← a.arr_inc]
    exact x.integral y h (st.inc k)
  pr k := by
    rw [D.chart_integral, ← a.arr_pr]
    exact y.integral x h (st.pr k)

variable [F.MidExact]

/-- Transfer a line presentation. -/
theorem Direct.exhibits (h : Direct F c d)
    (x : Realized d A X g.link) (y : Realized d B Y g.link)
    {J : Matrix j i W.End} {P : Matrix Unit i W.End}
    (e : Exhibits c A J P (.single W) B) :
    Exhibits D.chart X (J.map g.send) (P.map g.send) (.single V) Y := by
  obtain ⟨s, t, H, _, us, ut, st, hj, mo, hp, ep⟩ := e.pres
  obtain ⟨l, a⟩ := g.cols_stack us
  obtain ⟨m, b⟩ := g.cols_stack ut
  have u := h.realize l hj.ok_src (by rw [a.src, ← hj.on.src, Stack.src_opMat])
  have v := h.realize m st.ok (by rw [b.src, st.total])
  refine ⟨x.form.eta, fun _ => rfl, V.colsStack i, V.colsStack j, D.transport (d H) l.iso, _,
    fun _ => rfl, fun _ => rfl, h.stable x v b st, ?_⟩
  rw [← g.arr_opMat a b, ← g.arr_opMat a g.single_stack]
  refine ⟨u.tight v h hj, l.mono_arr _ ?_ mo, u.tight y h hp, l.epi_arr _ ?_ ep⟩
  · rw [← u.src, ← v.src]; exact hj.on
  · rw [← u.src, ← y.src]; exact hp.on

theorem Direct.spectator [D.Linear KB] {R : AG.Space KB}
    {p : Port S W R} (h : Direct F c d) (v : p.Valid c) {L}
    (x : Realized d p.base X g.link) (y : Realized d (p.ev L) Y g.link)
    {f} (hf : D.Integral X X f)
    (k : ∀ a, g.dag (p.op.act a).arr ⊚ f = f ⊚ g.dag (p.op.act a).arr) :
    D.Integral Y Y f := by
  obtain ⟨_, e⟩ := v.good.presentable L.bundle
  have z := h.exhibits x y
    (v.good.exhibits (fun _ => rfl) e (p.op.frame_spec _) (p.op.lframe_spec L).bundle)
  have o : f :ₒ V ⟶ V := by
    have t : D.η.ob X = V := x.form.eta
    rw [← t]
    exact hf.on
  rw [← D.chart_integral, ← diag_singleton o]
  exact z.integral_diag D.chart_law z (D.chart_integral.mpr hf)
    (fun _ _ => (k _).symm) (fun _ _ => (k _).symm)

end Exhibit

namespace Gauge
variable {C : Sheet} [C.Tensor] {W V : C.Ob} {F : C.Map C}
variable (g : Gauge F W V)

def amp (N : C.Ob) : Gauge (N.tensorRight.comp F) W (V*N) :=
  ⟨⟨g.dom, trivial⟩, g.σ * N.id, g.on.mul (idOn N), g.iso.mul N.iso_id⟩

theorem dag_amp (N : C.Ob) {f} (o : f :ₒ W ⟶ W) :
    (g.amp N).dag f = g.dag f * N.id := by
  apply Map.Link.arr_eq _ _ o.src (((g.dag_on f).mul (idOn N)).src)
  change _ ⊚ g.link.iso * N.id = g.link.iso * N.id ⊚ (F.arr f) * N.id
  rw [← Arr.comp_mul_id, ← Arr.comp_mul_id]
  · exact congrArg (· * N.id) (g.link.arr_iso _ o.src)
  · rw [F.tgt_arr, o.tgt, g.link.iso_on.src]; rfl
  · rw [src_dag, g.link.iso_on.tgt]; rfl

end Gauge

section Amp
variable {F : D.G.Map D.G} {N : D.C.Ob}

theorem Direct.amp [Coh.ChartTheory] (h : Direct F c d) (n : D.Bundle N) :
    Direct ((D.η.ob N).tensorRight.comp F) c (fun A => d A * N) where
  form o := (h.form o).mul n.form
  integral hf := (h.integral hf).mul (D.integral_id n)
  tight hf := D.chart_monoidal.toBoxed.tight D.chart_law D.chart_law D.chart_law
    (h.tight hf) (tight_of_isom (D.isom_id n))

theorem Realized.amp {W V} {g : Gauge F W V} {A X}
    (x : Realized d A X g.link) (n : D.Bundle N) :
    Realized (fun B => d B * N) A (X * N) (g.amp (D.η.ob N)).link :=
  ⟨x.ok, x.src, x.isom.mul (D.isom_id n)⟩

end Amp

variable [Coh.ChartTheory] [D.Linear KB]
variable {Q W V : D.G.Ob} {X : AG.Space KB} {p : Port S W X}
variable {g : Gauge Q.tensorLeft W V} {e : AG.Line X → D.C.Ob}

/-- Amplified spectator lemma. -/
theorem Realizes.spectator (r : Realizes p c d g e)
    {B} (b : Realized d p.base B g.link)
    {A N} (n : D.Form A N)
    {f} (hf : D.Integral (B * A) (B * A) f)
    (k : ∀ a, g.dag (p.op.act a).arr * N.id ⊚ f = f ⊚ g.dag (p.op.act a).arr * N.id) :
    ((line p g e).amp A).Acts f where
  integral L :=
    (r.display.direct.amp n.bundle).spectator r.valid (b.amp n.bundle)
      ((r.at_ev L).amp n.bundle) hf (fun a => by
        rw [g.dag_amp _ (p.op.act a).on, n.eta]
        exact k a)
  comm L M s hs := by
    change D.η.arr ((line p g e).map L M s * A.id) ⊚ _ =
      _ ⊚ D.η.arr ((line p g e).map L M s * A.id)
    rw [Map.arr_mulT, Map.arr_idT, n.eta, r.eta_map hs]
    exact k _

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
