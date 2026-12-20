module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Chart
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Generic
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain

/-!
# Coherent realization through the envelope

Trimming follows from generation. Density and tensor compatibility on
the spanned category are addressed separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Sheet

variable {S : Studio} {P : Carpet S} {W : Coh}

namespace Render

private theorem int_iff [W.Strict] {A B} (a : W.Bundle A) (b : W.Bundle B)
    {f : W.G.Arr} (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.Integral A B f ↔
      W.Reg (A ⊞ B) f.graph ∧ W.d A ≤ W.deg (A ⊞ B) f.graph :=
  ⟨fun i => ⟨i.rational.graph, sub_nonpos.mp i.pole_zero.le⟩,
   fun ⟨r,k⟩ => (show W.Rational A B f from ⟨a,b,hf,r⟩).pole_le_iff.mp (sub_nonpos.mpr k)⟩

theorem via_envelope [W.Strict] (R : P.Render W.G) (g : R.Generated)
    (r : Envelope.Realization W R.chart R.shellBox (R.frame R.one))
    (sp : r.Spans) :
    ∃ E : P.Realization W, E.Generated ∧ E.Spans := by
  let bun {A} (l : R.Link A) := r.send (R.frame l)
  have bundle {A} (l : R.Link A) : W.Bundle (bun l) := r.bundle (R.frame_ok l)
  have eta {A} (l : R.Link A) : W.η.ob (bun l) = R.ob l := r.eta (R.frame_ok l)
  have plus {A B} (l : R.Link A) (m : R.Link B) : bun (R.plus l m) = bun l ⊞ bun m :=
    r.plus (R.frame_ok l) (R.frame_ok m)
  have reg {A} (l : R.Link A) (x) : W.Reg (bun l) (R.cut l x) ↔ P.Reg x :=
    (r.reg (R.frame_ok l)).trans (R.chart_reg l x)
  have deg {A} (l : R.Link A) {x} (hx : P.Reg x) :
      W.deg (bun l) (R.cut l x) = P.deg x :=
    (r.deg ((R.chart_reg l x).mpr hx)).trans (R.chart_deg l x)
  have d {A} (l : R.Link A) : W.d (bun l) = P.total A := by
    rw [← W.deg_full, eta, ← cut_top, deg l (P.reg_top A)]
  let E : P.Realization W := {
    toRender := R
    bun := bun
    bundle := bundle
    eta := eta
    bun_zero := (bundle _).eq_zero (W.tor_iff_zero.mpr ((eta R.zero).trans R.ob_zero))
    bun_one := r.unit
    bun_plus := plus
    bun_mul := fun l m => r.box (R.frame_ok l) (R.frame_ok m)
    d := d
    reg := reg
    deg := deg
    integral := fun l m f => by
      rw [int_iff (bundle l) (bundle m) (by rw [eta, eta]; exact R.arr_on ..),
          ← plus, ← cut_graph, reg, d]
      exact ⟨fun ⟨h,k⟩ => ⟨h,k.trans_eq (deg _ h)⟩,
        fun h => ⟨h.reg,h.le.trans_eq (deg _ h.reg).symm⟩⟩ }
  refine ⟨E,g,fun _ b => ?_⟩
  obtain ⟨a,_,t⟩ := sp b
  exact ⟨_,a.2,t⟩

end Render

namespace Realization

theorem trimmed (R : P.Realization W) (g : R.Generated) : W.Trimmed where
  interval X := by
    obtain ⟨A,l,u,v,f,h,k,on,i⟩ := g X
    refine ⟨R.bun l,u,v,f, ⟨R.bundle l, ?_⟩, h, ?_, i⟩ <;> rwa [R.eta]

theorem via_envelope [SimulationTheory] [AbelTheory] [FreeReplacement]
    [Envelope.Available] (hp : P.Ready) :
    ∃ (W : Coh) (_ : W.Strict), W.Metric ∧ W.G.FreeShape ∧
      ∃ R : P.Realization W, R.Generated ∧ R.Spans := by
  obtain ⟨G,_,_,_,_,_,_,free,_,complete,_,R,g⟩ := Render.exists_render hp.toPure
  obtain ⟨O,strict,metric,r,sp⟩ :=
    Envelope.Available.realize (R.chart_law hp) (R.chart_monoidal hp)
  exact ⟨O.coh, strict, metric complete R.chart_closed, free,
    Render.via_envelope (W := O.coh) R g r sp⟩

end Realization
end OAI.NumberTheory.BSD.RADCOM.Carpet
