module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.MetricCv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Geometric regularity and convergence for transmission

The station cylinder metric is globally regular and so are all the null flows
we use with the physical metric. Here are convenient hypotheses to use,
with a convergence wrapper. All metric convergence here takes just
three derivatives. We get:

* the same ambient convergence for physical representatives;
* convergence with two derivatives for Christoffel symbols, flow
  and transport; with one for flight linearization (`Ambient.fly`);
* tools for changing to Jacobi or label coordinates;
* auxiliary identities including for epoch shifts.

We use `Reg` (see `Stair`), so the results can also be used just for
regularity in the limit metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est

open Filter Topology
open scoped Accelerate FastAdditive Cache SpaceMemo

structure Flowing (G : Met) : Prop where
  good (x : X 4) : TemporalAt 2 G x
  flows (s t : ℝ) {z : Pose} : z.2 ≠ 0 → Ray.Flows G 0 s t z

/-- C³ convergence on compact sets, in the form needed here. -/
structure Ambient (G : 𝕊 Met) : Prop where
  ev : Ev (Flowing (row G))
  limit : Flowing (tip G)
  reg (x : X 4) : Reg 3 G x

theorem Flowing.of_regular {G : Met} {C : ℝ} (h : Ray.Regular G C) : Flowing G :=
  ⟨fun x => (h x).1, fun s t _ hz => h.flows s t hz⟩

theorem MetricCv.ambient {G : ℋ Met} {G₀ : Met} (h : MetricCv G G₀) :
    Ambient (lay G G₀) where
  ev := h.regular.mono fun ⟨_, r⟩ => .of_regular r
  limit := let ⟨_, r⟩ := h.limit; .of_regular r
  reg _ := .mk' (fun _ => h.cv)

theorem Flowing.temporal {G : Met} (h : Flowing G) (x : X 4) :
    Temporal (G x) := (h.good x).temporal

/-! ## Physical scaling identities -/

theorem physical_factor_cat (τ : ℝ) (x : X 4) (k : ℕ∞) :
    CAt k (fun x : X 4 => Real.exp (2*(τ - x 0))) x :=
  (contDiffAt_const.mul
    (contDiffAt_const.sub ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt))).exp

theorem physical_scale (G : Met) (t s : ℝ) :
    physical G t = Real.exp (2*(t-s)) • physical G s := by
  funext x
  rw [Pi.smul_apply, physical, physical, smul_smul, ← Real.exp_add,
    ← mul_add, sub_add_sub_cancel]

theorem physical_flow (G : Met) (τ : ℝ) :
    Ray.flow (physical G τ) 0 = Ray.flow G 0 :=
  Ray.flow_conf_null (fun _ => Real.exp_pos _) G

theorem physical_momentum (G : Met) (τ : ℝ) :
    Ray.momentum (physical G τ) 0 = Ray.momentum G 0 := by
  funext t z
  rw [Ray.momentum, Ray.momentum, physical, Ray.cov_conf, Pi.zero_apply, mul_zero]
  exact Real.exp_pos _

theorem scale_gamma (G : Met) (τ σ : ℝ) :
    Ray.Γdot (physical G τ) 0 = Ray.Γdot (physical G σ) 0 := by
  funext t z
  unfold Ray.Γdot
  rw [physical_momentum, physical_momentum]
  rw [physical_scale G τ σ, christ_smul (Real.exp_pos _).ne']

theorem scale_transport (G : Met) (τ σ : ℝ) :
    Ray.transport (physical G τ) 0 = Ray.transport (physical G σ) 0 := by
  rw [physical_scale G τ σ, Ray.transport_smul (Real.exp_pos _), smul_zero]

theorem Flowing.phys {G : Met} (h : Flowing G) (τ : ℝ) :
    Flowing (physical G τ) where
  good x := (h.good x).smul (physical_factor_cat τ x 2) (Real.exp_pos _)
  flows s t _ hz := ((h.flows s t hz).conf_null
    (fun _ _ => ⟨physical_factor_cat τ _ 2, Real.exp_pos _⟩)).1

theorem Ambient.phys {G : 𝕊 Met} (h : Ambient G) (τ : ℝ) :
    Ambient (physical G τ) where
  ev := h.ev.mono (fun r => r.phys τ)
  limit := h.limit.phys τ
  reg x := (Reg.fixed (physical_factor_cat τ x 3)).smul (h.reg x)

/-! ## Regularity rules for matrix and coordinate algebra -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}

namespace Reg

variable {m n p : ℕ} {A : 𝕊 (E → Mat m n)}

@[est] theorem tp (h : Reg k A x) : Reg k (fun a => (A a).tp) x :=
  h.smooth (CAt.lower Mat.smooth_tp.contDiffAt le_top)

@[est] theorem mm {B : 𝕊 (E → Mat n p)} (h : Reg k A x) (h' : Reg k B x) :
    Reg k (fun a => (A a).mm (B a)) x :=
  (h.pair h').smooth (CAt.lower Mat.smooth_mm.contDiffAt le_top)

@[est] theorem mv {b : 𝕊 (E → X n)} (h : Reg k A x) (h' : Reg k b x) :
    Reg k (fun a => (A a).mv (b a)) x :=
  (h.pair h').smooth (CAt.lower Mat.smooth_mv.contDiffAt le_top)

@[est] theorem invMat {A : 𝕊 (E → Mat n)} (h : Reg k A x) (hd : (tip A x).det ≠ 0) :
    Reg k (fun a => (A a).inv) x :=
  h.smooth ((Mat.smoothAt_inv hd).lower le_top)

@[est] theorem tail {b : 𝕊 (E → X (n+1))} (h : Reg k b x) :
    Reg k (fun a => X.tail (b a)) x :=
  h.clm (X.tailL n)

@[est] theorem vec {t : 𝕊 (E → ℝ)} {b : 𝕊 (E → X n)}
    (h : Reg k t x) (h' : Reg k b x) :
    Reg k (fun a => X.cons (t a) (b a)) x :=
  (h.pair h').clm (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

@[est] theorem event {t : 𝕊 (E → ℝ)} {z : 𝕊 (E → Pose)}
    (h : Reg k t x) (h' : Reg k z x) :
    Reg k (fun a => Ray.event (t a) (z a)) x :=
  h.vec h'.fst

@[est] theorem div {f g : 𝕊 (E → ℝ)} (h : Reg k f x) (h' : Reg k g x)
    (hg : tip g x ≠ 0) :
    Reg k (fun a => f a / g a) x :=
  (h.pair h').smooth (contDiffAt_fst.div contDiffAt_snd hg)

@[est] theorem op_comp {A B : 𝕊 (E → Op)} (h : Reg k A x) (h' : Reg k B x) :
    Reg k (fun a => (A a).comp (B a)) x :=
  of_eval fun v => h.eval (h'.eval (const (Close.fixed v)))

@[est] theorem liftIn {B D : 𝕊 (E → Mat 3)} (h : Reg k B x) (h' : Reg k D x)
    (hd : (tip B x).det ≠ 0) :
    Reg k (fun a => liftIn (B a) (D a)) x :=
  of_eval fun _ => by simp only [liftIn_apply]; est

@[est] theorem liftOut {B D : 𝕊 (E → Mat 3)} (h : Reg k B x) (h' : Reg k D x)
    (hd : (tip B x).det ≠ 0) :
    Reg k (fun a => liftOut (B a) (D a)) x :=
  of_eval fun _ => by simp only [liftOut_apply]; est

theorem fix {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    Reg k (fun _ => v) x :=
  const (.fixed v)

theorem vel {g : 𝕊 (E → Mat (n+1))} {b : 𝕊 (E → X n)}
    (hg : Reg k g x) (hb : Reg k b x)
    (ht : Temporal (tip g x)) (hn : tip b x ≠ 0) :
    Reg k (fun a => Ray.vel (g a) 0 (b a)) x :=
  (hg.pair ((fix 0).pair hb)).smooth
    ((Ray.vel_reg ht ((Ray.radicand_zero_pos ht).2 hn)).lower le_top)

theorem cov {g : 𝕊 (E → Mat (n+1))} {b : 𝕊 (E → X n)}
    (hg : Reg k g x) (hb : Reg k b x)
    (ht : Temporal (tip g x)) (hn : tip b x ≠ 0) :
    Reg k (fun a => Ray.cov (g a) 0 (b a)) x :=
  (hg.pair ((fix 0).pair hb)).smooth
    ((Ray.cov_reg ht ((Ray.radicand_zero_pos ht).2 hn)).lower le_top)

@[est] theorem vecCons {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a : 𝕊 (E → F)} {b : 𝕊 (E → Fin n → F)}
    (ha : Reg k a x) (hb : Reg k b x) :
    Reg k (fun y => Matrix.vecCons (a y) (b y)) x := by
  apply pi
  exact Fin.cases ha hb.apply

@[est] theorem dot {n : ℕ} {a b : 𝕊 (E → X n)}
    (ha : Reg k a x) (hb : Reg k b x) :
    Reg k (fun y => a y ⬝ᵥ b y) x :=
  sum _ fun i _ => (ha.apply i).mul (hb.apply i)

@[est] theorem rotation {b : 𝕊 (E → X 2)} (h : Reg k b x) :
    Reg k (fun y => Leg.rotation (b y)) x := by
  unfold Leg.rotation
  est_core
  exact two_ne_zero

end Reg

/-! ## Geometry in the ambient metric -/

namespace Ambient

variable {G : 𝕊 Met} (h : Ambient G)

include h

theorem tip_temporal (y : X 4) : Temporal (tip G y) := h.limit.temporal y

theorem eval {y : 𝕊 (E → X 4)} (hy : Reg k y x) (hk : k ≤ 3 := by decide) :
    Reg k (fun a => G (y a)) x :=
  hy.chain ((h.reg _).lower hk)

theorem gamma (y : X 4) : Reg 2 (christ G) y := by
  have d (i) : Reg 2 (pd i G) y :=
    ((h.reg y).der le_rfl).eval (.fix (axis (X 4) i))
  have inv : Reg 2 (fun y => (G y).inv) y :=
    ((h.reg y).lower (by decide)).invMat (h.limit.good y).metricAt.det
  unfold christ
  est_core
  exact two_ne_zero

variable {s t : 𝕊 (E → ℝ)} {z : 𝕊 (E → Pose)}

theorem gammaDot (ht : Reg k t x) (hz : Reg k z x) (hn : (tip z x).2 ≠ 0)
    (hk : k ≤ 2 := by decide) :
    Reg k (fun a => Ray.Γdot G 0 (t a) (z a)) x := by
  have mom : Reg k (fun a => Ray.momentum G 0 (t a) (z a)) x :=
    (h.eval (ht.event hz) (hk.trans (by decide))).cov hz.snd (h.tip_temporal _) hn
  have g := (ht.event hz).chain ((h.gamma _).lower hk)
  unfold Ray.Γdot
  est

private theorem cvTrip {s t : ℝ} {z : Pose} (hn : z.2 ≠ 0)
    {w : ℋ (ℝ × ℝ × Pose)} (hw : Cv w (s, t, z)) :
    Ray.FlowCv 2 (row G) 0 w.1 w.2.1 w.2.2 (tip G) 0 s t z :=
  Ray.flowCv_near (h.limit.flows s t hn) hw.fst_nhds hw.snd_nhds.fst_nhds
    hw.snd_nhds.snd_nhds (fun _ _ =>
      Eventually.of_forall fun _ y hy =>
        ⟨h.ev.mono (fun r => ⟨r.good y, contDiffAt_const⟩), (h.reg _).jet hy,
          CvJet.const tendsto_const_nhds⟩)

theorem flowMap {s t : ℝ} {z : Pose} (hn : z.2 ≠ 0) :
    Reg 2 (fun w => Ray.flow G 0 w.1 w.2.1 w.2.2) (s, t, z) :=
  Reg.mk' (fun _ hw => (cvTrip h hn hw).flow)

theorem transportMap {s t : ℝ} {z : Pose} (hn : z.2 ≠ 0) :
    Reg 2 (fun w => Ray.transport G 0 w.1 w.2.1 w.2.2) (s, t, z) :=
  Reg.mk' (fun _ hw => (cvTrip h hn hw).transport)

theorem flow (hs : Reg k s x) (ht : Reg k t x) (hz : Reg k z x)
    (hn : (tip z x).2 ≠ 0) (hk : k ≤ 2 := by decide) :
    Reg k (fun a => Ray.flow G 0 (s a) (t a) (z a)) x :=
  (hs.pair (ht.pair hz)).chain ((h.flowMap hn).lower hk)

theorem transport (hs : Reg k s x) (ht : Reg k t x) (hz : Reg k z x)
    (hn : (tip z x).2 ≠ 0) (hk : k ≤ 2 := by decide) :
    Reg k (fun a => Ray.transport G 0 (s a) (t a) (z a)) x :=
  (hs.pair (ht.pair hz)).chain ((h.transportMap hn).lower hk)

theorem flyMap {s t : ℝ} {z : Pose} (hn : z.2 ≠ 0) :
    Reg 1 (fun w => fly G w.1.1 w.1.2 w.2) ((s, t), z) := by
  have i := Reg.id (k := 2) (x := ((s, t), z))
  exact (h.flow i.fst.fst i.fst.snd i.snd hn).slice le_rfl

theorem fly (hs : Reg 1 s x) (ht : Reg 1 t x) (hz : Reg 1 z x)
    (hn : (tip z x).2 ≠ 0) :
    Reg 1 (fun a => fly G (s a) (t a) (z a)) x :=
  ((hs.pair ht).pair hz).chain (h.flyMap hn)

end Ambient

/-! ## Jacobi coordinate changes -/

/-- Permits changing coordinates, irrespective of frame geometry. -/
structure Valid (F : Mat 4) : Prop where
  det : F.det ≠ 0
  time : 0 < F 0 0

theorem Valid.jbase {F : Mat 4} (h : Valid F) :
    (Ray.jbase F).det ≠ 0 := by
  rw [Ray.jbase_det h.det]
  exact div_ne_zero h.time.ne' h.det

theorem Reg.jbase {F : 𝕊 (E → Mat 4)} (h : Reg k F x) (v : Valid (tip F x)) :
    Reg k (fun a => Ray.jbase (F a)) x :=
  h.smooth ((Ray.jbase_reg v.det).lower le_top)

theorem toJac_phys (G : Met) (τ σ : ℝ) :
    toJac (physical G τ) = toJac (physical G σ) := by
  unfold toJac; rw [scale_gamma G τ σ]

theorem fromJac_phys (G : Met) (τ σ : ℝ) :
    fromJac (physical G τ) = fromJac (physical G σ) := by
  unfold fromJac; rw [scale_gamma G τ σ]

namespace Ambient

variable {G : 𝕊 Met} (h : Ambient G)
  {t : 𝕊 (E → ℝ)} {z : 𝕊 (E → Pose)} {F : 𝕊 (E → Mat 4)}
  (ht : Reg k t x) (hz : Reg k z x) (hF : Reg k F x)
  (hn : (tip z x).2 ≠ 0) (v : Valid (tip F x))
include h ht hz hF hn v

theorem toJac (hk : k ≤ 2 := by decide) :
    Reg k (fun a => toJac G (t a) (z a) (F a)) x :=
  (hF.jbase v).liftIn (h.gammaDot ht hz hn hk) v.jbase

theorem fromJac (hk : k ≤ 2 := by decide) :
    Reg k (fun a => fromJac G (t a) (z a) (F a)) x :=
  (hF.jbase v).liftOut (h.gammaDot ht hz hn hk) v.jbase

theorem toPhys (τ : 𝕊 (E → ℝ)) (hk : k ≤ 2 := by decide) :
    Reg k (fun a => Transmit.toJac (physical G (τ a)) (t a) (z a) (F a)) x :=
  ((h.phys 0).toJac ht hz hF hn v hk).congr_fun fun a => by rw [toJac_phys G 0 (τ a)]

theorem fromPhys (τ : 𝕊 (E → ℝ)) (hk : k ≤ 2 := by decide) :
    Reg k (fun a => Transmit.fromJac (physical G (τ a)) (t a) (z a) (F a)) x :=
  ((h.phys 0).fromJac ht hz hF hn v hk).congr_fun fun a => by rw [fromJac_phys G 0 (τ a)]

end Ambient

/-! ## Identities: changing coordinates, composition, epoch shifts -/

variable {F : Mat 4} {G : Met} {z : Pose}

theorem Valid.to_from (v : Valid F) (G : Met) (s : ℝ) (z w : Pose) :
    toJac G s z F (fromJac G s z F w) = w :=
  Ray.jcoord_unjcoord v.jbase w

theorem Valid.from_to (v : Valid F) (G : Met) (s : ℝ) (z w : Pose) :
    fromJac G s z F (toJac G s z F w) = w :=
  Ray.unjcoord_jcoord v.jbase w

theorem Flowing.ne (h : Flowing G) (s t : ℝ) (hz : z.2 ≠ 0) :
    (Ray.flow G 0 s t z).2 ≠ 0 := (h.flows s t hz).good.snd_ne

theorem Flowing.fly_trans (g : Flowing G) (hz : z.2 ≠ 0) (s t u : ℝ) (w : Pose) :
    fly G t u (Ray.flow G 0 s t z) (fly G s t z w) = fly G s u z w := by
  have e : Ray.flow G 0 t u ∘ Ray.flow G 0 s t =ᶠ[𝓝 z] Ray.flow G 0 s u := by
    filter_upwards [continuousAt_snd.eventually_ne hz] with x hx
    exact (g.flows s t hx).flow_change (g.flows s u hx)
  rw [fly, fly, fly, ← e.fderiv_eq,
    fderiv_comp z (g.flows _ _ (g.ne _ _ hz)).differentiableAt (g.flows _ _ hz).differentiableAt]
  rfl

theorem fly_self (G : Met) (s : ℝ) (z w : Pose) : fly G s s z w = w := by
  rw [fly, show Ray.flow G 0 s s = id from funext (fun _ => Ray.flow_self), fderiv_id]
  rfl

variable {d : ℝ}

theorem event_add (t d : ℝ) (z : Pose) :
    Ray.event (t+d) z = Ray.event t z + X.cons d 0 := by
  rw [Ray.event, Ray.event, ← X.cons_add, add_zero]

theorem gamma_add {H : Met} (h : ∀ x, H (x + X.cons d 0) = G x)
    (t : ℝ) (z : Pose) :
    Ray.Γdot H 0 (t+d) z = Ray.Γdot G 0 t z := by
  have u (x) : fderiv ℝ H (x + X.cons d 0) = fderiv ℝ G x := by
    rw [← fderiv_comp_add_right, funext h]
  funext i j
  simp only [Ray.Γdot, Ray.momentum, christ, pd, Pi.zero_apply, event_add, h, u]

variable (p : Function.Periodic G (X.cons d 0))
include p

theorem gamma_phys_add (τ t : ℝ) (z : Pose) :
    Ray.Γdot (physical G (τ+d)) 0 (t+d) z = Ray.Γdot (physical G τ) 0 t z :=
  gamma_add (fun x => by
    rw [physical, Pi.add_apply, X.cons_zero, add_sub_add_right_eq_sub, p x]; rfl) t z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
