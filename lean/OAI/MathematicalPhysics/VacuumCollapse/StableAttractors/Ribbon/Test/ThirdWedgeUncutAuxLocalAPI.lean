module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverAuxAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Repair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverDepth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local auxiliary repair (EAux/EXVac): theorems

`Graph.frayed`: the tension difference on a single ribbon has the ribbon class
and even enjoys its smallness factor. `threader`: uniformly invert the host
operator on the local coefficient-change RHS, modulo a slow term and negligible
error, gaining a fixed power of ℓ (with depth improvement). The local repair is
on the entire tube; the class includes rapid decay at the transverse boundary
and shutter for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

open scoped Accelerate FastAdditive

public noncomputable section

open scoped Dominance Sat.Tactic

open ER Filter Topology

variable {T : Test (Fin 0)} {x : ℋ (X 4)} {v v' : ℋ Strand} {a a' : ℋ ℝ}

/-! ## Dual class at a point -/

theorem DualAt.mono (h : T.DualAt x v a) (le : T.K.g.Dom a a') :
    T.DualAt x v a' := /-impl-/
  ⟨h.mean.mono le, fun ψ j => (h.osc ψ j).mono (by dominance only [le])⟩

theorem DualAt.congr (h : T.DualAt x v a)
    (e : Ev (∀ᶠ y in 𝓝 x, ∀ ψ, v (y, ψ) = v' (y, ψ))) :
    T.DualAt x v' a := /-impl-/ by
  have eqn : Ev (Cyc.mean v' =ᶠ[𝓝 x] Cyc.mean v) :=
    e.mono fun h => h.mono fun _ hy => (Cyc.mean_congr hy).symm
  refine ⟨h.mean.congr eqn, fun ψ j => (h.osc ψ j).congr ?_⟩
  evt [e, eqn]
  filter_upwards [continuousAt_fst.eventually (e.and eqn)] with y hy
  unfold Cyc.osc
  rw [hy.2, ← hy.1]

open MeasureTheory
open scoped Real

theorem DualAt.add (h : T.DualAt x v a) (h' : T.DualAt x v' a) :
    T.DualAt x (v + v') a := /-impl-/ by
  have integ {v : ℋ Strand} (h : T.DualAt x v a) :
      Ev (∀ᶠ y in 𝓝 x, Cyc.IntAt v y) := by
    have k : Ev (∀ t, CAt 0 (Cyc.osc v) (x, t)) :=
      Ev.forall_iff.mpr fun t => (h.osc t 0).uc 0 le_top
    evt [k]
    have c : ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.uIcc 0 (2 * π), CAt 0 (Cyc.osc v) (y, t) :=
      eventually_all_compact isCompact_uIcc (fun t _ => (k t).eventually (by simp))
    filter_upwards [c] with y hy
    refine ContinuousOn.intervalIntegrable (fun t ht => ContinuousAt.continuousWithinAt ?_)
    have z := (hy t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    simpa [Pi.add_def, Function.comp_def, Cyc.osc] using
      z.add (continuousAt_const (y := Cyc.mean v y))
  have eqn : Ev (Cyc.mean (v + v') =ᶠ[𝓝 x] fun y => Cyc.mean v y + Cyc.mean v' y) :=
    ((integ h).and (integ h')).mono fun k =>
      (k.1.and k.2).mono fun _ hy => Cyc.mean_add_int hy.1 hy.2
  refine ⟨(h.mean.add h'.mean).congr eqn,
    fun ψ j => ((h.osc ψ j).add (h'.osc ψ j)).congr ?_⟩
  evt [eqn]
  filter_upwards [continuousAt_fst.eventually eqn] with y hy
  simp only [Cyc.osc, Pi.add_apply, hy]
  abel

-- No tube-membership hypothesis here, unlike Valid.caps, to allow the same for DualAt.sym etc.

private theorem dualCosts (hT : T.Valid) (x : ℋ (X 4)) (i : Fin 4) :
    T.K.g.Dom (T.s.slow T.R x i) (T.s.edge T.R x i) ∧
      T.K.g.Dom (T.s.edge T.R x i) (T.s.core T.R i) := /-impl-/ by
  unfold Span.slow Span.edge Span.cap Span.core
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last]
  case zero | last => exact ⟨.refl, .refl⟩
  case tx k =>
    have hk : Ev (0 < T.s.ti (x 3) k) := .all (T.s.ti_pos ..)
    constructor <;> dominance +defeq only [hk, hT.W x, hT.sep]

theorem DualAt.smul (h : T.DualAt x v a) (hT : T.Valid) {f : ℋ (X 4 → ℝ)}
    (hf : T.K.g.Sym ⊤ f x (T.s.edge T.R x) a') :
    T.DualAt x (fun y => f y.1 • v y) (a' * a) := /-impl-/ by
  let r : ℋ Strand := fun y => f y.1 • v y
  have eqn : Ev (∀ y, Cyc.mean r y = f y • Cyc.mean v y) :=
    .all fun y => Cyc.mean_smul (f y) v y
  refine ⟨(hf.smul h.mean).congr (eqn.mono fun e => Eventually.of_forall e), fun ψ j => ?_⟩
  have k := (hf.cost fun i => (dualCosts hT x i).2).extra ψ (fun _ => 1)
  refine ((k.smul (h.osc ψ j)).mono (by dominance only)).congr ?_
  evt [eqn]
  apply Eventually.of_forall
  intro y
  change Cyc.osc r y = _
  simp only [Cyc.osc, eqn, smul_sub]
  rfl

private theorem dualBase {z : ℋ VecF}
    (hz : T.K.g.Sym ⊤ z x (T.s.edge T.R x) a) :
    T.DualAt x (fun y => z y.1) a := /-impl-/ by
  refine ⟨hz.congr (.all (Eventually.of_forall (Cyc.mean_base z))), fun ψ j => ?_⟩
  refine Gauge.Sym.zero.congr ?_
  exact .all (Eventually.of_forall fun y => by simp [Cyc.osc, Cyc.mean_base])

theorem DualAt.of_slow {z : ℋ VecF} (hT : T.Valid)
    (hz : T.K.g.Sym ⊤ z x (T.s.slow T.R x) a) :
    T.DualAt x (fun y => z y.1) a := /-impl-/
  dualBase (hz.cost fun i => (dualCosts hT x i).1)

theorem DualAt.zero : T.DualAt x 0 a := /-impl-/
  dualBase (z := fun _ => 0) .zero

theorem DualAt.sym (h : T.DualAt x v a) (hT : T.Valid) (ψ : ℋ ℝ) :
    T.K.g.Sym ⊤ v (x, ψ) (ang (T.s.core T.R)) a := /-impl-/ by
  have k := (h.mean.cost fun i => (dualCosts hT x i).2).extra ψ (fun _ => 1)
  refine (((h.osc ψ 0).mono (by dominance only)).add k).congr ?_
  exact .all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

/-! ## Tension -/

private theorem toDual {s : ℋ (X 4 → ℝ)} (hT : T.Valid)
    (ho : T.H (0 : ℋ (X 0)) (fun _ => Cyc.osc v) s)
    (hm : T.Edg (0 : ℋ (X 0)) (fun _ => Cyc.mean v) s)
    (hx : T.In x) (n : ℕ) :
    T.DualAt x v (s x * T.s.rc x ^ n) := /-impl-/ by
  refine ⟨(hm x hx n).onFiber, fun ψ j => (ho x hx ψ (n+j)).onFiber.mono ?_⟩
  dominance only [hT.rh hx]

/-- Starting strand: tension in one ribbon. -/
theorem Graph.frayed {g : ℋ Tube} {b : ℋ Incoming} {Q : ℋ Fields}
    (hQ : T.Graph (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) (fun _ => Q))
    (hT : T.Valid) (hg : T.Geometry (0 : ℋ (X 0)) (fun _ => g))
    (hb : T.IncomingOK (0 : ℋ (X 0)) (fun _ => b)) :
    T.Frayed (g.tension T.s Q) (T.threadPrice (fun _ => 1)) := /-impl-/ by
  obtain ⟨hp, ho, hm⟩ := hQ.tension hT hg hb
  refine ⟨hp, fun x hx n => (toDual hT ho hm hx n).mono ?_⟩
  unfold threadPrice
  dominance! only [hT.dt_size hx.time, hT.sep, hT.d_size hx.time]

/-! ## Local repair -/

-- begin internal

variable {g : ℋ Tube} {b : ℋ Incoming} {Q : ℋ Fields}

section
open Repair

variable (T) (w : ℋ (ℝ → ℝ))

/-- Common input budget between the operator gain and the threader output cost. -/
private def allowance : ℋ (X 4 → ℝ) :=
  fun x => w (x 3) * T.s.ℓ ^ (0.93 : ℝ) * T.s.dt (x 3) ^ (0.93 : ℝ)

variable {T} {w} (hT : T.Valid)
  (hg : T.Geometry (0 : ℋ (X 0)) (fun _ => g)) (hw : T.K.g.StepEnv w)

include hT hw

private theorem allowance_edge : T.EdgeSize (allowance T w) := by
  refine ⟨?_, ?_⟩
  · evt [hw.pos, hT.ℓ_pos] with hw hl
    exact fun x => ⟨mul_pos (mul_pos (hw _) (Real.rpow_pos_of_pos hl _))
      (Real.rpow_pos_of_pos (T.s.dt_positive _) _), rfl⟩
  intro x y _ _ h
  have t : ¬ T.K.g.Dom (1 : ℋ ℝ) (x 3 - y 3) := by
    have n : T.K.g.Dom (x 3 - y 3) (T.s.R0 ^ (-0.5 : ℝ)) :=
      (show T.K.g.Dom (x-y) _ from by dominance only [h]).coord 3
    dominance only [n, hT.sep]
  have d : T.K.g.Dom (T.s.dt (x 3)) (T.s.dt (y 3)) :=
    hT.depth_near (by dominance only [t]) hT.good.m_bound
  unfold allowance
  dominance +defeq only [hw.near t, d, Span.ev_dt_pos T.s (x 3), Span.ev_dt_pos T.s (y 3)]

include hg

private theorem allowance_forward : T.Forward (g.linC T.s).lead (allowance T w) := by
  intro u r t hr ht le
  refine (hg.c hr ht le).trans ?_
  unfold allowance
  simp only [axisPt, ixt_last]
  have pos : Ev (0 < w r) := hw.pos.mono fun k => k _
  dominance only [Span.ev_dt_pos T.s r, Span.ev_dt_pos T.s t, hT.good.dt_mono le,
    hw.past le, pos, hT.ℓ_pos]

variable
  (hb : T.IncomingOK (0 : ℋ (X 0)) (fun _ => b))
  (hQ : T.Graph (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) (fun _ => Q))
  (hp : Ev (Cyc.Per v)) (hv : ∀ x : ℋ (X 4), T.In x → T.DualAt x v (w (x 3)))
include hb hQ hp hv

omit hw in
private theorem entry :
    let k : ℋ Strand := g.opDiff T.s Q v
    Input T (allowance T w) (Cyc.mean k) (Cyc.osc k) := by
  obtain ⟨pk, ho, hm⟩ := hQ.opDiff hT hg hb (S := fun x => w (x 3)) hp
    (fun x hx ψ j => ((hv x hx).osc ψ j).liftRight.mask (fun _ _ => trivial))
    (fun x hx => (hv x hx).mean.liftRight.mask (fun _ _ => trivial))
  refine ⟨fun x hx j => (hm x hx j).mono ?_, fun x hx ψ j => (ho x hx ψ j).mono ?_,
    pk.mono Cyc.Per.osc, fun _ => Ev.all (congrFun (Cyc.mean_osc _) _)⟩ <;>
    unfold allowance <;>
    dominance +defeq only [hT.sep, hT.dt_size hx.time, hT.d_size hx.time, hT.W_to_V hx.time]

private theorem single :
    ∃ r : ℋ Strand, ∃ f : ℋ VecF, T.Threaded g Q w v r f := by
  obtain ⟨m, o, q, ⟨dm, dang, po, dq⟩, e⟩ := Repair.solve hT (hg.toGeo.wave_c hT)
    (allowance_edge hT hw) (allowance_forward hT hg hw) (entry hT hg hb hQ hp hv)
  let m' : ℋ Strand := fun z => m z.1
  let r : ℋ Strand := m' + o
  let f : ℋ VecF := fun x => (T.s.d (x 3) * g.ν x)⁻¹ • q x
  have M {x : ℋ (X 4)} (hx : T.In x) (j : ℕ) :=
    dualBase (dm x hx j).onFiber
  have O {x : ℋ (X 4)} (hx : T.In x) (j : ℕ) :=
    toDual hT dang.osc (dang.mean_edge hT) hx j
  have gain {x : ℋ (X 4)} (hx : T.In x) :
      T.K.g.Dom (T.R / T.s.d (x 3) * soft T (allowance T w) x) (T.threadPrice w x) := by
    unfold threadPrice soft allowance
    dominance +defeq only [hT.d_size hx.time, hT.dt_size hx.time, hT.sep]
  refine ⟨r, f, ⟨?_, ?_⟩, ?_, ?_⟩
  · evt [po]
    exact fun x ψ => congrArg (m x + ·) (po x ψ)
  · intro x hx j
    refine ((M hx j).add (O hx j)).mono ?_
    dominance only [gain hx, hT.d_size hx.time, hT.sep]
  · intro x hx j
    refine ((hg.toGeo.unscale hT hx).onFiber.smul (dq x hx j).onFiber).mono ?_
    dominance only [gain hx]
  -- Residual. Evaluate the repair identity at the fast phase and unscale.
  intro x hx ψ c
  let φ : ℋ ℝ := x 0 / T.s.lam + ψ
  let s : ℋ ℝ := T.s.d (x 3) * g.ν x
  refine (((hg.toGeo.unscale hT hx).onFiber.val.smul (e c x hx φ)).trans ?_).congr ?_
  · have h : T.K.g.Dom (T.threadPrice w x) (w (x 3)) := by
      unfold threadPrice
      dominance +defeq only [hT.sep, hT.d_size hx.time, hT.dt_size hx.time]
    dominance only [gain hx, h]
  evt [hg.point x hx, hg.toGeo.linC hx, ((M hx 0).sym hT φ).uc 2 le_top,
    ((O hx 0).sym hT φ).uc 2 le_top] with h k a b
  have hs : s ≠ 0 := mul_ne_zero (T.s.d_pos _).ne' h.self_of_nhds.accel
  have real : (g.linC T.s).apply m x + (g.linC T.s).circle T.s o (x, φ) =
      s • g.base.Q g.base.G (g.putC T.s r ψ) (g.emb x) :=
    ((g.linC T.s).circle_add T.s a b).symm.trans (k r ψ (a.add b))
  rw [real, Cyc.osc, sub_sub_sub_cancel_right]
  simp only [Tube.opDiff, φ, add_sub_cancel_left]
  rw [smul_sub, smul_sub s⁻¹, inv_smul_smul₀ hs, inv_smul_smul₀ hs]
  rfl

end

-- end internal

/-- One-step local auxiliary repair, uniformly. -/
theorem threader (K : Scale) :
    ∃ φ : ℋ Threader, ∀ {T : Test (Fin 0)}, T.K = K →
      ∀ {g : ℋ Tube} {b : ℋ Incoming} {Q : ℋ Fields},
        T.Valid →
        T.Geometry (0 : ℋ (X 0)) (fun _ => g) →
        T.IncomingOK (0 : ℋ (X 0)) (fun _ => b) →
        T.Graph (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) (fun _ => Q) →
        ∀ {w : ℋ (ℝ → ℝ)}, K.g.StepEnv w →
          ∀ {v : ℋ Strand}, Ev (Cyc.Per v) →
            (∀ x : ℋ (X 4), T.In x → T.DualAt x v (w (x 3))) →
            T.Threaded g Q w v
              (φ T.s T.R T.hi g Q w v).1
              (φ T.s T.R T.hi g Q w v).2 := /-impl-/ by
  -- Select the output pair as a function of the displayed arguments alone.
  -- The conclusion doesn't use the taper or Test envelopes.
  let D := (Span × ℝ × ℝ) × (Tube × Fields) × ((ℝ → ℝ) × Strand)
  let mk (d : ℋ D) : Test (Fin 0) :=
    ⟨K, d.1.1, d.1.2.1, d.1.2.2, 0, 0⟩
  let R (d : ℋ D) (z : ℋ (Strand × VecF)) :=
    (mk d).Threaded d.2.1.1 d.2.1.2 d.2.2.1 d.2.2.2 z.1 z.2
  -- Use `se` in `sati` for quantification over all power levels.
  have se : Sat fun z : ℋ (X 4 × ℝ) => ∀ c : ℝ, K.g.Dom z.1 (K.val ^ c * z.2) := by
    refine Sat.iff (P := fun z : ℋ (X 4 × ℝ) => ∀ n : ℕ, K.g.Dom z.1 (K.val ^ (-(n : ℝ)) * z.2))
      (by sati) (fun z => ⟨fun h c => ?_, fun h _ => h _⟩)
    obtain ⟨n, hn⟩ := exists_nat_ge (-c)
    dominance only [hn, h n]
  obtain ⟨φ, hφ⟩ := Sat.selector (R := R) (by
    simp only [R, mk, threaded_iff, frayed_iff, dualAt_iff, In, threadPrice]
    sati)
  refine ⟨fun s R hi g Q w v => φ ((s, R, hi), (g, Q), w, v), ?_⟩
  intro T hk g b Q hT hg hb hQ w hw v hp hv
  subst K
  let d : ℋ D := ((T.s, T.R, T.hi), (g, Q), w, v)
  have eqn (z : ℋ (Strand × VecF)) :
      R d z ↔ T.Threaded g Q w v z.1 z.2 := by
    simp only [R, threaded_iff, frayed_iff, dualAt_iff]
    rfl
  refine (eqn _).mp (hφ d ?_)
  obtain ⟨r, f, h⟩ := single hT hg hw hb hQ hp hv
  exact ⟨(r, f), (eqn _).mpr h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
