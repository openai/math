module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Stock
public import OAI.Analysis.AsymptoticField.GaugeSpace.ScalarActionAndClosedBalls
public import OAI.Analysis.AsymptoticField.GaugeSpace.GradedEstimates


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable [Scale]

/-! ## Stability of stock gauges -/

namespace Stock.OK

variable {A : Type} [NormedCommRing A] [NormedAlgebra 𝓡 A]
  {s : LayerSplice.Stock A} {c : Cell A} {p g : ℝ}
variable (hs : (Stock.OK s))
include hs

theorem pay_test (a b) : (s.test a b).Pay where
  closed := hs.closed a b
  smul _ _ _ _ hx ha := (hs.smul ha hx).mono (add_comm ..).le
  radial _ _ h := hs.radial h
  bound := by
    obtain ⟨C, hC⟩ := hs.compare a b 0 0
    exact ⟨C, fun _ _ hx => hs.bound (hC hx)⟩

theorem pay_m : s.m.Pay :=
  .pi fun _ => hs.pay_test ..

theorem pay_v : s.v.Pay :=
  .pi fun _ => hs.pay_test ..

theorem pay_columns (b) : (s.columns b).Pay :=
  .pi fun _ => .pi fun _ => hs.pay_test ..

theorem pay_F : s.F.Pay :=
  .prod (hs.pay_columns _) (hs.pay_columns _)

theorem pay_dF : s.dF.Pay :=
  .prod (hs.pay_columns _) (hs.pay_columns _)

theorem pay_S : s.S.Pay :=
  .pi fun _ => .pi fun _ => hs.pay_test ..

theorem pay_shift : s.shift.Pay :=
  .pi fun _ => hs.pay_test ..

theorem pay_disp : s.disp.Pay :=
  .prod hs.pay_shift hs.pay_shift

theorem pay_X : s.X.Pay :=
  .prod hs.pay_v (hs.pay_test ..)

theorem pay_knob : s.knob.Pay :=
  .prod hs.pay_m hs.pay_X

theorem pay_ins : s.ins.Pay :=
  .prod hs.pay_F (.prod hs.pay_S hs.pay_knob)

variable [IsUltrametricDist A] [Algebra ℚ A]

-- Residual: measure the average and oscillatory parts separately.
theorem pay_res (hc : CellLaw s c p g) : (s.res c).Pay := by
  let f := (LayerSplice.Stock.onState c.avg : State A →+ State A)
  refine (hs.pay_X.prod (hs.pay_m.prod (hs.pay_test 0 1))).of_map
    (fun x => (f x, x - f x)) ?_ ?_ ?_ (fun _ _ => Iff.rfl)
  · have hd : Continuous f :=
      (continuous_pi fun i =>
        hc.toGood.cont_avg.comp ((continuous_apply i).comp continuous_fst)).prodMk
        (hc.toGood.cont_avg.comp continuous_snd)
    exact hd.prodMk (continuous_id.sub hd)
  · intro a x
    have e : f (a • x) = a • f x :=
      Prod.ext (funext fun _ => hc.smul_avg ..) (hc.smul_avg ..)
    rw [e, ← smul_sub]
    rfl
  · intro x
    simpa [Prod.norm_def] using IsUltrametricDist.norm_add_le_max (f x) (x - f x)

theorem pay_outs (hc : CellLaw s c p g) : (s.outs c).Pay :=
  .prod hs.pay_F (.prod hs.pay_S (hs.pay_res hc))

end Stock.OK

/-! ## Mark calculus -/

variable {X Y : Type}

namespace Mark

namespace Laws

variable [AddCommGroup X] [Module 𝓡 X] [TopologicalSpace X]
         [AddCommGroup Y] [Module 𝓡 Y] [TopologicalSpace Y]
         {m : Mark X} {n : Mark Y} (h : m.Laws) {f g : 𝓡 → X}

include h

theorem prod (k : n.Laws) : (m.prod n).Laws where
  zero := ⟨h.zero, k.zero⟩
  add _ _ x y := ⟨h.add x.1 y.1, k.add x.2 y.2⟩
  neg _ x := ⟨h.neg x.1, k.neg x.2⟩
  smul a _ x := ⟨h.smul a x.1, k.smul a x.2⟩
  limit _ _ x t :=
    ⟨h.limit (fun i => (x i).1) fun z hz => (t z hz).fst_nhds,
     k.limit (fun i => (x i).2) fun z hz => (t z hz).snd_nhds⟩

theorem congr (hf : m.ok f) (he : ∀ z, ‖z‖ < 1 → f z = g z) : m.ok g :=
  h.limit (fun _ => hf) (fun z hz => he z hz ▸ tendsto_const_nhds)

theorem sub (hf : m.ok f) (hg : m.ok g) : m.ok (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add hf (h.neg hg)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → 𝓡 → X}
    (hf : ∀ i ∈ s, m.ok (f i)) : m.ok (fun z => ∑ i ∈ s, f i z) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction f m.ok (fun _ _ hx hy => h.add hx hy) h.zero hf

theorem tsum {f : ℕ → 𝓡 → X}
    (hf : ∀ i, m.ok (f i)) (hs : ∀ z, ‖z‖ < 1 → Summable (fun i => f i z)) :
    m.ok (fun z => ∑' i, f i z) :=
  h.limit (fun n => h.sum (Finset.range n) fun i _ => hf i) fun z hz =>
    (hs z hz).hasSum.tendsto_sum_nat

theorem pi (I : Type) : (m.pi I).Laws where
  zero _ := h.zero
  add _ _ x y i := h.add (x i) (y i)
  neg _ x i := h.neg (x i)
  smul a _ x i := h.smul a (x i)
  limit _ _ x t i := h.limit (fun j => x j i) fun z hz => tendsto_pi_nhds.mp (t z hz) i

theorem vec : m.vec.Laws := h.pi _
theorem mat : m.mat.Laws := h.vec.vec
theorem defo : m.defo.Laws := h.mat.prod h.mat
theorem state : m.state.Laws := h.vec.prod h
theorem knob : m.knob.Laws := h.vec.prod h.state
theorem disp : m.disp.Laws := h.vec.prod h.vec
theorem ins : m.ins.Laws := h.defo.prod (h.mat.prod h.knob)
theorem outs : m.outs.Laws := h.defo.prod (h.mat.prod h.state)

end Laws

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Predicate agrees with Disc. -/
structure Ana (m : Mark X) : Prop where
  iff {f} : m.ok f ↔ Disc f

/-- For use as e.g. `Mark.ana.ins`: the componentwise Disc mark on
inputs amounts to being a Disc in the full input space. -/
theorem ana : (analytic X).Ana := ⟨fun {_} => Iff.rfl⟩

namespace Ana

theorem mp {m : Mark X} (h : m.Ana) {f} : m.ok f → Disc f := h.iff.mp
theorem mpr {m : Mark X} (h : m.Ana) {f} : Disc f → m.ok f := h.iff.mpr

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
         {m : Mark X} {n : Mark Y} (h : m.Ana)
include h

theorem prod (k : n.Ana) : (m.prod n).Ana :=
  ⟨fun {_} => ⟨fun hx => (h.mp hx.1).prodMk (k.mp hx.2),
    fun hx => ⟨h.mpr hx.fst, k.mpr hx.snd⟩⟩⟩

theorem pi (I : Type) [Fintype I] : (m.pi I).Ana :=
  ⟨fun {_} => ⟨fun hx => .pi fun i => h.mp (hx i), fun hx i => h.mpr (hx.apply i)⟩⟩

theorem vec : m.vec.Ana := h.pi _
theorem mat : m.mat.Ana := h.vec.vec
theorem defo : m.defo.Ana := h.mat.prod h.mat
theorem state : m.state.Ana := h.vec.prod h
theorem knob : m.knob.Ana := h.vec.prod h.state
theorem disp : m.disp.Ana := h.vec.prod h.vec
theorem ins : m.ins.Ana := h.defo.prod (h.mat.prod h.knob)
theorem outs : m.outs.Ana := h.defo.prod (h.mat.prod h.state)

end Ana

theorem laws_analytic [IsUltrametricDist X] : (analytic X).Laws where
  zero := Disc.const _
  add _ _ := Disc.add
  neg _ := Disc.neg
  smul a _ := Disc.smul (Disc.const a)
  limit _ _ hf := Disc.of_tendsto hf

end Mark

section

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]
         {s : LayerSplice.Stock A} {c : Cell A} {p g : ℝ}

private theorem disc_map (h : CellLaw s c p g) (L : A →+ A)
    (hb : (Gauge.norm A).Cost (Gauge.norm A) L p)
    (hs : ∀ (a : 𝓡) x, L (a • x) = a • L x)
    {f} (hf : Disc f) : Disc (fun z => L (f z)) :=
  hf.map ⟨{ L with map_smul' := hs }, h.equiv.continuous hb⟩

/-- The Disc mark satisfies the extra cell compatibility laws:
each basic operation individually preserves discs. -/
theorem CellLaw.analytic (h : CellLaw s c p g) : (Mark.analytic A).CellOK c where
  toLaws := Mark.laws_analytic
  one := Disc.const _
  mul _ _ := Disc.mul
  rat a f hf := by
    change Disc (fun z => a • f z)
    simp_rw [← Rat.cast_smul_eq_qsmul 𝓡]
    exact Disc.smul (Disc.const _) hf
  avg _ := disc_map h _ h.bound_avg h.smul_avg
  prim _ := disc_map h _ h.bound_prim h.smul_prim
  d i _ := disc_map h (c.d i).toLinearMap.toAddMonoidHom (h.bound_d i) (h.smul_d i)
  b i _ := disc_map h (c.b i).toLinearMap.toAddMonoidHom (h.toGood.bound_b i) (h.smul_b i)

end

/-! ## Preservation of marks -/

namespace Mark.CellOK

variable {A : Type} [CommRing A] [Module 𝓡 A] [Algebra ℚ A] [TopologicalSpace A]
         {m : Mark A} {c : Cell A} (h : m.CellOK c)
         {F : 𝓡 → Defo A} {v : 𝓡 → Vec A}
include h

theorem frozen : m.CellOK c.frozen := { h with d := h.b }

private theorem tc {a : 𝓡 → A} (hv : m.vec.ok v) (n : ℕ) (ha : m.ok a) :
    m.ok (fun z => c.tc (v z) n (a z)) := by
  induction n generalizing a with
  | zero => simpa [Cell.tc]
  | succ n ih =>
    simp only [Cell.tc]
    exact h.rat _ (h.toLaws.sum _ fun i _ => h.mul (hv i) (ih (h.d i ha)))

private theorem pc {a : 𝓡 → A} (hv : m.vec.ok v) (n : ℕ) (ha : m.ok a) :
    m.ok (fun z => c.pc (v z) n (a z)) := by
  induction n generalizing a with
  | zero => simp only [Cell.pc]; exact h.avg ha
  | succ n ih =>
    simp only [Cell.pc]
    exact h.neg (h.rat _ (h.toLaws.sum _ fun i _ => h.d i (ih (h.mul (hv i) ha))))

variable {M N : 𝓡 → Mat3 A}

theorem mv (hM : m.mat.ok M) (hv : m.vec.ok v) :
    m.vec.ok (fun z => M z *ᵥ v z) :=
  fun i => h.toLaws.sum Finset.univ fun j _ => h.mul (hM i j) (hv j)

theorem mm (hM : m.mat.ok M) (hN : m.mat.ok N) :
    m.mat.ok (fun z => M z * N z) :=
  fun i j => h.toLaws.sum Finset.univ fun k _ => h.mul (hM i k) (hN k j)

theorem adj (hM : m.mat.ok M) :
    m.mat.ok (fun z => (M z).adjugate) := by
  intro i j
  simp only [adjugate_entry]
  exact h.toLaws.sub (h.mul (hM ..) (hM ..)) (h.mul (hM ..) (hM ..))

theorem jacobian (hv : m.vec.ok v) : m.mat.ok (fun z => jacobian c.d (v z)) :=
  fun i j => h.d j (hv i)

theorem relabel (hv : m.vec.ok v) : m.vec.ok (fun z => c.h (v z)) :=
  fun i => h.prim (hv i)

theorem km (hv : m.vec.ok v) : m.mat.ok (fun z => c.km (v z)) := by
  refine h.toLaws.mat.add ?_ (h.jacobian (h.relabel hv))
  intro i j
  simp only [one_apply]
  split
  · exact h.one
  · exact h.zero

theorem detRate (hv : m.vec.ok v) : m.ok (fun z => c.detRate (v z)) :=
  h.toLaws.sum Finset.univ fun i _ => h.mm (h.adj (h.km hv)) (h.jacobian hv) i i

theorem force (hM : m.mat.ok M) (hN : m.mat.ok N) :
    m.vec.ok (fun z => DifferentialLayer.force c.d (M z) (N z)) := by
  simp only [DifferentialLayer.force]
  refine h.mv (fun i j => hM j i) ?_
  intro i
  simp only [DifferentialLayer.div]
  exact h.toLaws.sum _ fun j _ => h.toLaws.sum _ fun k _ =>
    h.mul (h.adj hM k j) (h.d k (hN i j))

theorem osc {f} (hf : m.ok f) : m.ok (fun z => c.osc (f z)) :=
  h.toLaws.sub hf (h.avg hf)

theorem parent (hF : m.defo.ok F) : m.defo.ok (fun z => c.parent (F z)) :=
  ⟨fun i j => h.avg (hF.1 i j), fun i j => h.avg (hF.2 i j)⟩

variable (cv : ∀ z : 𝓡, ‖z‖ < 1 → c.Converges (c.h (v z)))
include cv

theorem push {a : 𝓡 → A} (hv : m.vec.ok v) (ha : m.ok a) :
    m.ok (fun z => c.push (c.h (v z)) (a z)) :=
  h.toLaws.tsum (fun n => h.pc (h.relabel hv) n ha) fun z hz => (cv z hz).pc _

theorem pull {a : 𝓡 → A} (hv : m.vec.ok v) (ha : m.ok a) (hs : ∀ z, c.slow (a z)) :
    m.ok (fun z => c.pull (c.h (v z)) (a z)) :=
  h.toLaws.tsum (fun n => h.tc (h.relabel hv) n ha) fun z hz => (cv z hz).tc (hs z)

theorem bridge {a : 𝓡 → A} (hv : m.vec.ok v) (ha : m.ok a) (hs : ∀ z, c.slow (a z)) :
    m.ok (fun z => c.bridge (c.h (v z)) (a z)) := by
  simp only [Cell.bridge]
  exact h.toLaws.tsum (fun n => h.rat _ (h.tc (h.relabel hv) n ha))
    (fun z hz => (cv z hz).bridge (hs z))

variable (l : c.Laws) (hF : m.defo.ok F) (hv : m.vec.ok v)
include l hF hv

theorem atQ : m.mat.ok (fun z => c.atQ (F z) (v z)) :=
  fun i j => h.pull cv hv ((h.parent hF).1 i j) fun _ => l.slow_avg _

theorem rateQ : m.mat.ok (fun z => c.rateQ (F z) (v z)) := by
  intro i j
  simp only [Cell.rateQ, Matrix.add_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Function.comp_apply]
  have P := h.parent hF
  exact h.add (h.pull cv hv (P.2 i j) fun _ => l.slow_avg _) (h.toLaws.sum _ fun k _ =>
    h.mul (hv k) (h.pull cv hv (h.d k (P.1 i j)) fun _ => l.slow_d k (l.slow_avg _)))

theorem slip : m.vec.ok (fun z => c.slip (F z) (v z)) :=
  h.mv (h.atQ cv l hF hv) hv

theorem child : m.defo.ok (fun z => c.child (F z) (v z)) :=
  ⟨h.mm (h.atQ cv l hF hv) (h.km hv), h.toLaws.mat.add
    (h.mm (h.rateQ cv l hF hv) (h.km hv)) (h.mm (h.atQ cv l hF hv) (h.jacobian hv))⟩

theorem displ : m.disp.ok (fun z => c.displ (F z) (v z)) := by
  have P := h.parent hF
  simp only [Cell.displ]
  refine ⟨?_, ?_⟩
  · exact h.mv (fun i j => h.bridge cv hv (P.1 i j) fun _ => l.slow_avg _) (h.relabel hv)
  · exact h.toLaws.vec.add (h.slip cv l hF hv)
      (h.mv (fun i j => h.bridge cv hv (P.2 i j) fun _ => l.slow_avg _) (h.relabel hv))

theorem stress (hM : m.mat.ok M) : m.mat.ok (fun z => c.stress (F z) (M z) (v z)) := by
  have s := h.slip cv l hF hv
  exact fun i j => h.push cv hv (h.add (hM i j) (h.mul (s i) (s j)))

theorem inc : m.vec.ok (fun z => c.inc (F z) (v z)) := by
  have P := h.parent hF
  have Z := h.displ cv l hF hv
  have C := h.child cv l hF hv
  simp only [Cell.inc]
  refine h.toLaws.vec.sub (h.toLaws.vec.sub (h.mv (fun i j => C.1 j i) Z.2)
    (h.mv (fun i j => P.2 j i) Z.1)) ?_
  intro i
  simp only [grad, Pi.smul_apply, dotProduct]
  exact h.rat _ (h.d i (h.toLaws.sum _ fun j _ =>
    h.mul (h.mv P.1 (h.relabel hv) j) (h.mv P.2 (h.relabel hv) j)))

theorem pressure {a} (hM : m.mat.ok M) (ha : m.vec.ok a) :
    m.vec.ok (fun z => c.pressure (F z) (M z) (a z) (v z)) :=
  h.toLaws.vec.add (h.toLaws.vec.sub (h.inc cv l hF hv) ha)
    (fun i => h.prim (h.force (h.child cv l hF hv).1 hM i))

omit cv hv

theorem res {a X} (hM : m.mat.ok M) (ha : m.vec.ok a) (hX : m.state.ok X)
    (cx : ∀ z : 𝓡, ‖z‖ < 1 → c.Converges (c.h (X z).1)) :
    m.state.ok (fun z => c.res (F z) (M z) (a z) (X z)) :=
  ⟨fun i => h.add (h.push cx hX.1 (hX.1 i))
    (h.osc (h.toLaws.sub (h.pressure cx l hF hX.1 hM ha i) (h.d i hX.2))),
    h.add (h.osc (h.detRate hX.1)) (h.avg hX.2)⟩

omit hF

/-- The actual equations preserve any compatible mark, assuming pointwise
series convergence throughout the open disc. -/
theorem outputs {x} (hx : m.ins.ok x)
    (cx : ∀ z : 𝓡, ‖z‖ < 1 → c.Converges (c.h (x z).2.2.2.1)) :
    m.outs.ok (fun z => LayerSplice.result c (x z)) :=
  ⟨h.child cx l hx.1 hx.2.2.2.1, h.stress cx l hx.1 hx.2.2.2.1 hx.2.1,
    h.res l hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 cx⟩

/-- For the frozen equations the convergence side condition is automatic. -/
theorem ice {x} (hx : m.ins.ok x) : m.outs.ok (fun z => LayerSplice.frozen c (x z)) := by
  have e : LayerSplice.result c.frozen = LayerSplice.frozen c := by
    funext _
    simp only [LayerSplice.result, LayerSplice.frozen, l.frozen_res, l.frozen_child, l.frozen_stress]
  rw [← e]
  exact h.frozen.outputs l.frozen hx (fun _ _ => l.frozen_converges _)

end Mark.CellOK
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
