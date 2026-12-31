module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ControlSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Odd
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ramp
import OAI.MathematicalPhysics.NewtonianGravity.Two.Cross.Extend
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Density Loss.Hol Cross Cross.Recross
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache Matrix.Norms.Operator

namespace ScaleProof

/-! ## Opening up a collinear passage

At the dock we have a collinear two-binding parametrization in a
direct planar passage. We use the zero-binding seed to launch both
a planar and a spatial family (a ramp).
-/

def Genuine (S : Station) : Relation ℝ 2 :=
  fun z y => PortHop S.main S.main S.m S.h z.1 z.2 y.1 y.2

structure Launched (S : Station) (f : Passage) (R : Ramp) (t : ℝ) : Prop where
  cartan : S.main.Cartanic
  left : S.main.safe 2 S.m S.h (0, 0, inlet f 0)
  right : S.main.safe 2 S.m S.h (0, 0, outlet f 0)
  pos : 0 < t
  ramp : R.Valid S.m S.h 1 1
    (S.main.shore 2 .past S.m S.h) (S.main.shore 2 .future S.m S.h)
    (S.main.shore 3 .past S.m S.h) (S.main.shore 3 .future S.m S.h)
    (inlet f 0) (outlet f 0) t
  planar : ∀ᶠ z in 𝓝 (0, 0, inlet f 0), Genuine S z (R.f z, R.fee z)
  direct : Extends R.f f 0

variable {S : Station} {f : Passage}

theorem inlet_smooth {F : JSect → Sect} (h : Extends F f 0) :
    CAt ∞ (inlet f) 0 :=
  cAt_fst.prodMk (CAt.fst h.smooth_graph).fst

theorem launch (hc : S.main.Cartanic) (h : (dock S.main S.m S.h).valid f 0) :
    ∃ R t, Launched S f R t := by
  obtain ⟨F, δ, h⟩ := h
  obtain ⟨left, right, c, pass, pos⟩ := h.flow.self_of_nhds
  let z := onCol (inlet f 0)
  have e := h.matches_graph.self_of_nhds.1
  have out : keepSpin F z = (0, 0, outlet f 0) := Prod.ext rfl e
  have yaw : δ z = ((δ z).1, 0) := Prod.ext rfl h.yaw.self_of_nhds
  rw [out] at right pass
  rw [yaw, hop_zero_iff] at pass
  obtain ⟨R, g⟩ := (hc.twin left .past).ramp (hc.twin right .future) pass
  -- The planar map of the ramp agrees locally with F by slice uniqueness.
  have ta := g.smooth.continuousAt.tendsto
  have tb := h.smooth.self_of_nhds.continuousAt.tendsto
  have td := g.smooth_fee.continuousAt.tendsto.sub c.tendsto
  rw [g.value] at ta
  rw [e] at tb
  rw [g.fee_value, ← yaw, sub_self] at td
  obtain ⟨eF, eδ⟩ := (S.main.slice right .future).unique
    (continuousAt_fst (p := z)) ta tb td g.planar
    (h.flow.mono fun _ h => h.2.2.2.1)
  refine ⟨R, _, hc, left, right, pos, g, ?_, g.smooth, h.smooth_graph, ?_⟩
  · filter_upwards [eF, eδ, h.flow] with _ e e' h
    rw [e, e']
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · have t := (ContinuousAt.chainTo (inlet_smooth h.toExtends).continuousAt) onCol.continuous.continuousAt
    filter_upwards [t.eventually eF.eventually_nhds, h.matches_graph] with _ e h
    exact ⟨e.self_of_nhds.trans h.1, (odd_congr e).trans h.2⟩

variable {R : Ramp} {t : ℝ}

theorem Launched.inlet_smooth (h : Launched S f R t) :
    CAt ∞ (inlet f) 0 :=
  ScaleProof.inlet_smooth h.direct

/-- Identify the affine map once and for all, both for reading the planar
derivative and for describing the scaled spatial germ. -/
theorem Launched.affine (h : Launched S f R t) :
    ∀ᶠ b in 𝓝 0, ∀ (u : ℝ) (x : Pair),
      R.lin (inlet f b) x + u • R.bias (inlet f b) =
        (act (f b).2 (u, x)).2 := by
  have i := h.inlet_smooth.continuousAt
  have a := (ContinuousAt.chainTo i) onCol.continuous.continuousAt
  filter_upwards [h.direct.matches_graph, a.eventually h.direct.smooth,
    i.eventually h.ramp.derivative] with _ g s d u x
  rw [← g.2, act_odd (s.differentiableAt (by decide))]
  exact (d u x 0).symm

/-! ## Crossing

Given an inlet center and two bindings we need the inlet momentum,
outlet momentum, outlet center and fees. Here is the generic argument
for both families. Using the known collinear parametrization for the
trial inlet momentum, it suffices that it works at base parameters and
center (for all nearby binding pairs). This gives the arc needed for
recrossing. The resulting crossed graph will follow the trial wherever
the trial works (locally).
-/

section
variable {P : Type} {d : ℕ}

def source (F : P × Port d → Answer d) (z : P × Port d) :=
  setC z (beta (F z))

def trial (f : Passage) (z : P × Port d) : P × Port d :=
  (z.1, z.2.1, inlet f z.2.2)

/-- The input to the new map F, as to the direct map D, consists of the
parameters and an inlet port point; the output is an outlet port point
and fees. But for F the slots for final binding and inlet momentum are
exchanged. (`beta` is the output slot; inlet momentum for F.) -/
theorem crossed [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : P} {x : Center d} {D : P × Port d → Answer d} {H : Relation P d}
    (si : CAt ∞ (inlet f) 0)
    (sm : CAt ∞ D (p, x, inlet f 0))
    (solves : ∀ᶠ z in 𝓝 (p, x, inlet f 0), H z (D z))
    (face : ∀ᶠ b in 𝓝 0, beta (D (p, x, inlet f b)) = b.2) :
    ∃ F, CAt ∞ F (p, x, 0) ∧
      (∀ᶠ z in 𝓝 (p, x, 0), exchange H z (F z)) ∧
      (∀ᶠ z in 𝓝 (p, x, 0), (F z).1.1 = (D (source F z)).1.1) ∧
      ∀ᶠ z in 𝓝 (p, x, 0), beta (D (trial f z)) = binding z → source F z = trial f z := by
  let G z y := D z = y ∧ H z y
  let z₀ : P × Port d := (p, x, 0)
  let v (z : P × Port d) := setBeta (D (trial f z)) (inlet f z.2.2).2
  have st : CAt ∞ (trial f) z₀ :=
    cAt_fst.prodMk (cAt_snd.fst.prodMk ((cAt_snd (p := z₀)).snd.chainTo si))
  have sv : CAt ∞ v z₀ :=
    ((st.chainTo sm).prodMk st.snd.snd.snd).chainTo (ContDiff.cAt smooth_setBeta)
  have good : ∀ᶠ z in 𝓝 z₀, beta (D (trial f z)) = binding z → exchange G z (v z) := by
    filter_upwards [st.continuousAt.eventually solves] with z h e
    unfold exchange
    rw [← e]
    exact ⟨rfl, h⟩
  have arc : Arc (exchange G) z₀ (v z₀) := by
    have c : CAt ∞ (setC z₀) (binding z₀) :=
      (CAt.const.prodMk CAt.id).chainTo (ContDiff.cAt smooth_setC)
    have s := c.chainTo sv
    exact ⟨_, rfl, s.continuousAt, s.fst.snd.fst.differentiableAt (by decide),
      (c.snd.snd.continuousAt.eventually face).mp (c.continuousAt.eventually good)⟩
  obtain ⟨F, h⟩ := recross arc ⟨D, sm, arc.self.1, solves.mono fun _ h => ⟨rfl, h⟩,
    .of_forall fun _ h => h.1⟩
  refine ⟨F, h.smooth, h.solves.mono (fun _ h => h.2),
    h.solves.mono (fun _ h => congrArg (·.1.1) h.1.symm), ?_⟩
  have c := continuousAt_id.prodMk sv.continuousAt
  filter_upwards [c.eventually h.unique, good] with z u g e
  have a : F z = v z := u (g e)
  unfold source; rw [a]; rfl

end

namespace Launched
variable (h : Launched S f R t)
include h

/-! ## Planar crossed family -/

theorem reads : ∃ G, S.Reads (fun b => (f b).2) G := by
  have face : ∀ᶠ b in 𝓝 0, (R.f (onCol (inlet f b))).2.1 = b.2 :=
    h.direct.matches_graph.mono fun _ h => congrArg (·.2.1) h.1
  obtain ⟨F, s, g, centers, follows⟩ :=
    crossed h.inlet_smooth (h.ramp.smooth.prodMk h.ramp.smooth_fee) h.planar face
  -- On the collinear graph the source port is still as prescribed.
  have c := onCol.continuous.continuousAt (x := 0)
  have src : ∀ᶠ b in 𝓝 0, source F (onCol b) = onCol (inlet f b) :=
    face.mp (c.eventually follows)
  refine ⟨fun j x => (F (j, x)).1, ?_, ?_, ?_⟩
  · refine Realizes.of_hops (δ := fun z => (F z).2) one_ne_zero
      (.of_forall fun _ => ⟨contDiffAt_const, contDiffAt_const, contDiffAt_id⟩) s.fst.ev ?_
    simp only [portScale_one]
    exact (s.snd.ev.and g).mono fun _ h => ⟨h.1.continuousAt, h.2⟩
  · filter_upwards [c.eventually centers, src, h.direct.matches_graph] with b e u m
    refine e.trans ?_
    rw [u]
    exact congrArg Prod.fst m.1
  · -- Differentiate in the spin and input center. Variation of the inlet
    -- phase doesn't affect the output center to first order.
    have i := h.inlet_smooth.continuousAt
    have a := (ContinuousAt.chainTo i) onCol.continuous.continuousAt
    filter_upwards [c.eventually centers.eventually_nhds, src, c.eventually s.ev,
      a.eventually h.direct.smooth, i.eventually h.ramp.derivative, h.affine]
      with b e u s d der aff v
    have id := Dx.id 0 v
    have dz := id.fst.prodMk (id.snd.prodMk (.const 0 v b))
    have df := dz.chainToF (s.differentiableAt (by decide))
    have ds := dz.fst.prodMk (dz.snd.fst.prodMk (dz.snd.snd.fst.prodMk df.fst.snd.fst))
    have dr := ds.chainToF (d.differentiableAt (by decide)) u
    have linked := dz.diff.continuousAt.eventually e
    exact (dr.fst.congr_of_eventuallyEq linked).eq.trans ((der ..).trans (aff ..))

end Launched

/-! ## Spatial graph -/

/-- Input, direct or crossed. Parameters `(σ, u)`. -/
abbrev Input := Pair × Port 3

def unpack (z : Input) : ScaleArgs := (z.1.1, z.1.2, z.2)

def pack (p : ScaleArgs) : Input := ((p.1, p.2.1), p.2.2)

def scaled (R : Ramp) (z : Input) : Answer 3 :=
  (R.g (unpack z), R.scaledFee (unpack z))

/-- Required physical validity of direct ports (off zero scale). -/
def GenuineScaled (S : Station) : Relation Pair 3 :=
  fun z y => z.1.1 ≠ 0 →
    PortHop S.main S.main S.m S.h (z.1.1 * z.1.2)
      (portScale z.1.1 z.2) (portScale z.1.1 y.1) y.2

namespace Launched
variable (h : Launched S f R t)
include h

theorem spatial_direct (x : Center 3) :
    CAt ∞ (scaled R) ((0, 1), x, inlet f 0) ∧
      ∀ᶠ z in 𝓝 ((0, 1), x, inlet f 0), GenuineScaled S z (scaled R z) := by
  let z : Input := ((0, 1), x, inlet f 0)
  obtain ⟨vg, ve, cg, ce, path⟩ := h.ramp.scaled.self_of_nhds 1 one_ne_zero x
  rw [h.ramp.value] at vg
  rw [h.ramp.fee_value] at ve
  have i := CAt.id (x := z) (n := ∞)
  have c : CAt ∞ unpack z := i.fst.fst.prodMk (i.fst.snd.prodMk i.snd)
  refine ⟨c.chainTo (cg.prodMk ce), ?_⟩
  have cz := c.continuousAt.tendsto
  have ty := cg.continuousAt.tendsto
  rw [vg] at ty
  have tr := i.fst.fst.continuousAt.prodMk_nhds
    (i.fst.snd.continuousAt.prodMk_nhds (ty.comp cz))
  have te := ce.continuousAt.tendsto
  rw [ve] at te
  filter_upwards [cz.eventually path,
    cz.eventually (h.cartan.safe_scaled h.left 1 one_ne_zero x),
    tr.eventually (h.cartan.safe_scaled h.right 1 one_ne_zero _),
    (te.fst_nhds.comp cz).eventually (lt_mem_nhds h.pos)]
    with _ path left right pos ne
  exact ⟨left ne, right ne, path ne, pos⟩

/-- At zero scale, the center-to-center map depends also on the scaled
spin and two bindings. This is the corresponding affine family. -/
def shape (f : Passage) : Shape :=
  fun z =>
    let A := (f z.2).2
    (z.1 • shift A, lin A, lin A)

theorem smooth_shape : (shape f).Smooth := by
  have i := CAt.id (x := ((1, 0) : ℝ × Pair)) (n := ∞)
  have g : CAt ∞ f 0 := h.direct.smooth_graph
  have a := (i.snd.chainTo g).snd
  have l := a.chainTo (ContDiff.cAt lin.contDiff)
  exact (i.fst.smul (a.chainTo (ContDiff.cAt shift.contDiff))).prodMk (l.prodMk l)

theorem face :
    ∀ᶠ b in 𝓝 0, ∀ u : ℝ, u ≠ 0 → ∀ x : Center 3,
      beta (scaled R ((0, u), x, inlet f b)) = b.2 ∧
        (scaled R ((0, u), x, inlet f b)).1.1 = (shape f (u, b)).action x := by
  filter_upwards [h.inlet_smooth.continuousAt.eventually h.ramp.scaled,
    h.direct.matches_graph, h.affine] with b g m a u hu x
  have e := (g u hu x).1
  have d := congrArg (·.2.1) e
  refine ⟨d.trans (congrArg (·.2.1) m.1), (congrArg Prod.fst e).trans (Prod.ext ?_ ?_)⟩
  · exact (a u x.1).trans ((act_snd ..).trans (add_comm ..))
  · have l := a 0 x.2
    rw [zero_smul, add_zero] at l
    exact l

/-- Recross at each desired center. -/
theorem spatial (x : Center 3) :
    ∃ F : Input → Answer 3,
      CAt ∞ F ((0, 1), x, 0) ∧
      (∀ᶠ q in 𝓝 (1, x, 0),
        (F (pack (0, q))).1.1 = (shape f (q.1, q.2.2)).action q.2.1) ∧
      ∀ᶠ z in 𝓝 ((0, 1), x, 0), exchange (GenuineScaled S) z (F z) := by
  obtain ⟨sd, gd⟩ := h.spatial_direct x
  obtain ⟨F, s, g, centers, follows⟩ :=
    crossed h.inlet_smooth sd gd (h.face.mono fun _ h => (h 1 one_ne_zero x).1)
  refine ⟨F, s, ?_, g⟩
  have i := continuousAt_id (x := ((1, x, 0) : ℝ × Port 3))
  have c : ContinuousAt (fun q => pack (0, q)) (1, x, 0) :=
    (continuousAt_const.prodMk i.fst).prodMk i.snd
  filter_upwards [c.eventually centers, c.eventually follows, i.fst.eventually_ne one_ne_zero,
    i.snd.snd.eventually h.face] with q e follows ne m
  have a := m q.1 ne q.2.1
  rw [e, follows a.1]
  exact a.2

theorem available {σs : ℕ → ℝ} (hσ : SmallSpin σs) :
    Available S σs (shape f) := by
  refine ⟨h.smooth_shape, fun x => ?_⟩
  obtain ⟨F, sf, m, g⟩ := h.spatial x
  let deformed (σ u : ℝ) : Cross 3 := fun z => (F (pack (σ, u, z))).1
  have i := CAt.id (x := ((0, 1, x, 0) : ScaleArgs)) (n := ∞)
  have cp : CAt ∞ pack (0, 1, x, 0) := (i.fst.prodMk i.snd.fst).prodMk i.snd.snd
  have c := cp.chainTo sf
  refine ⟨deformed 0, fun n => deformed (σs n), m, cConv_param c.fst.ev hσ.tendsto, ?_⟩
  have e := c.ev.and (cp.continuousAt.eventually g)
  rw [nhds_prod_eq] at e
  obtain ⟨_, h₁, _, h₂, u⟩ := eventually_prod_iff.mp e
  refine ⟨_, h₂, ?_⟩
  filter_upwards [hσ.tendsto.eventually h₁] with n hn
  have ne := (hσ.pos n).ne'
  refine Realizes.of_hops (δ := fun z => (F (pack (σs n, z))).2) ne ?_ ?_ ?_
  · exact .of_forall fun _ => ⟨contDiffAt_const, contDiffAt_const,
      (S.setup (σs n) 0).spin_contDiff.contDiffAt⟩
  · intro z hz
    exact (ContDiffAt.chainTo (contDiffAt_const.prodMk contDiffAt_id)) (u hn hz).1.fst
  · intro z hz
    exact ⟨(ContinuousAt.chainTo (continuousAt_const.prodMk continuousAt_id)) (u hn hz).1.snd.continuousAt,
      (u hn hz).2 ne⟩

end Launched
end ScaleProof

/-- Collinear input in genuine crossed passages; and its spatial scaling. -/
public theorem Station.collinear_dock (S : Station) {σs : ℕ → ℝ}
    (hd : IsDock (dock S.main S.m S.h)) (hr : Rich (dock S.main S.m S.h))
    (hc : S.main.Cartanic) (hσ : SmallSpin σs) :
    S.Collinear (dock S.main S.m S.h) ∧ Holonomy S σs (dock S.main S.m S.h) := by
  refine ⟨⟨hd, hr, fun _ hf => ?_⟩, hd, hr, fun _ hf => ?_⟩
  · obtain ⟨_, _, d⟩ := ScaleProof.launch hc hf
    exact d.reads
  · obtain ⟨_, _, d⟩ := ScaleProof.launch hc hf
    refine ⟨_, d.available hσ, .of_forall fun _ => ?_⟩
    simp only [ScaleProof.Launched.shape, one_smul]

end OAI.MathematicalPhysics.NewtonianGravity.Two
