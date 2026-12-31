module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.FlightCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweepFrames

/-!
# Local smooth dependence of ideal legs

A regular family of leg data produces regular geometry and aperture
coefficients (`LegCalm`). For continuity, specialize to constant
families. For stability estimates, vary over a skeleton (data without
kicks).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Transmit
open scoped Accelerate FastAdditive Transmit.Cache SpaceMemo

namespace Leg.Live

variable {l : Leg} {G : Met} (h : l.Live G)
include h

theorem valid : Valid l.F := h.equipped.valid

theorem frame_valid (θ : ℝ) : Valid (l.frame θ) :=
  (h.equipped.byTurn h.temporal _).valid

end Leg.Live

namespace Transmit
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}

/-- Componentwise local smooth convergence. -/
structure LegReg (k : ℕ∞) (l : 𝕊 (E → Leg)) (x : E) : Prop where
  start : Reg k (fun a => (l a).start) x
  stop : Reg k (fun a => (l a).stop) x
  t : Reg k (fun a => (l a).t) x
  z : Reg k (fun a => (l a).z) x
  F : Reg k (fun a => (l a).F) x
  turn : Reg k (fun a => (l a).turn) x
  kick (j : ℕ) : Reg k (fun a => (l a).kick j) x

namespace LegReg

variable {l : 𝕊 (E → Leg)} {θ : 𝕊 (E → ℝ)} (h : LegReg k l x)
include h

theorem converges [FiniteDimensional ℝ E] {y : ℋ E} (hy : Cv y x) :
    Leg.Converges (row l y) (tip l x) :=
  letI := anyAxes E
  ⟨(h.start.jet hy).val, (h.stop.jet hy).val, (h.t.jet hy).val, (h.z.jet hy).val,
    (h.F.jet hy).val, (h.turn.jet hy).val, fun j => ((h.kick j).jet hy).val⟩

theorem frame (hθ : Reg k θ x) :
    Reg k (fun a => (l a).frame (θ a)) x :=
  h.F.mm (hθ.smul h.turn).rotation

theorem kickOf (J : ℕ) : Reg k (fun a => kickOf J (l a)) x :=
  Reg.pi fun _ => h.kick _

/-- Higher-order sweep convergence just needs high order data *at* the bend. -/
theorem sweep_of {G : 𝕊 Met} (hθ : Reg k θ x)
    (hb : Reg k (fun a => (l a).before G) x)
    (hm : Reg k (fun a => G ((l a).event G)) x) :
    Reg k (fun a => (l a).sweep G (θ a)) x :=
  hb.fst.pair (hm.mv ((h.frame hθ).tp.apply 0)).tail

end LegReg

/-- Include the metrics; require leg geometry (`Leg.Live`) only in the limit. -/
structure LegCalm (G : 𝕊 Met) (k : ℕ∞) (l : 𝕊 (E → Leg)) (x : E) :
    Prop extends LegReg k l x where
  ambient : Ambient G
  live : (tip l x).Live (tip G)
  bound : k ≤ 2

namespace LegCalm

variable {l : 𝕊 (E → Leg)} {G : 𝕊 Met} {u θ : 𝕊 (E → ℝ)}
    (h : LegCalm G k l x)
include h

theorem before : Reg k (fun a => (l a).before G) x :=
  h.ambient.flow h.start h.t h.z h.live.z_ne h.bound

theorem event : Reg k (fun a => (l a).event G) x :=
  h.t.event h.before

theorem metric : Reg k (fun a => G ((l a).event G)) x :=
  h.ambient.eval h.event (h.bound.trans (by decide))

theorem ruling : Reg k (fun a => (l a).ruling G) x :=
  (h.metric.mv (h.F.tp.apply 3)).tail.neg

theorem sweep (hθ : Reg k θ x) :
    Reg k (fun a => (l a).sweep G (θ a)) x :=
  h.toLegReg.sweep_of hθ h.before h.metric

theorem pose (hu : Reg k u x) (hθ : Reg k θ x) :
    Reg k (fun a => (l a).pose G (u a) (θ a)) x :=
  h.ambient.flow h.t hu (h.sweep hθ) (h.live.sweep_ne _) h.bound

theorem out : Reg k (fun a => (l a).out G) x :=
  h.pose h.stop (.fix _)

theorem transport (hu : Reg k u x) (hθ : Reg k θ x) :
    Reg k (fun a => (l a).transport G (u a) (θ a)) x :=
  let r := h.ambient.transport h.start h.t h.z h.live.z_ne h.bound
  let s := h.ambient.transport h.t hu (h.sweep hθ) (h.live.sweep_ne _) h.bound
  let tw := (h.toLegReg.frame hθ).mm (h.F.invMat h.live.valid.det)
  s.mm (tw.mm r)

omit h in
theorem stencil (h : LegCalm G 1 l x) (J : ℕ) (hu : Reg 1 u x) (hθ : Reg 1 θ x) :
    Reg 1 (fun a => stencil G J (l a) (u a) (θ a)) x :=
  let r := h.ambient.fly h.start h.t h.z h.live.z_ne
  let s := h.ambient.fly h.t hu (h.sweep hθ) (h.live.sweep_ne _)
  let i := h.ambient.toPhys h.t h.before h.F h.live.before_ne h.live.valid (fun a => (l a).t)
  let o := h.ambient.fromPhys h.t (h.sweep hθ) (h.toLegReg.frame hθ) (h.live.sweep_ne _)
    (h.live.frame_valid _) (fun a => (l a).t)
  (i.op_comp r).pair ((s.op_comp o).pair ((h.toLegReg.kickOf J).pair hθ))

end LegCalm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[elab_without_expected_type]
theorem Reg.at_cv [FiniteDimensional ℝ E] {f : 𝕊 (E → F)} (h : Reg k f x) :
    Cv (row f x) (tip f x) :=
  h.close (.fixed x)

theorem Reg.cv_const {a : ℋ F} {b : F} (h : Cv a b) :
    Reg k (fun _ => lay a b) x :=
  Reg.const h

end

variable {E : Type} [NormedAddCommGroup E] {x : E} {d : ℋ ℝ} {a b : ℋ E}

theorem dom_symm {P : Gauge}
    (h : P.Dom (a - b) d) : P.Dom (b - a) d :=
  h.neg.congr (Ev.all (neg_sub _ _))

theorem cv_of_dom (h : ordinary.Dom (a - b) d) (hd : Cv d 0) (hb : Cv b x) : Cv a x := by
  have ha : Cv ((a - b) + b) (0 + x) := (h.cv_zero hd).add hb
  simpa only [sub_add_cancel, zero_add] using ha

end Transmit

namespace Leg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}
    {l l' : ℋ Leg} {l₀ : Leg} {d : ℋ ℝ} {G : ℋ Met} {G₀ : Met}

theorem Converges.reg (h : Converges l l₀) :
    LegReg k (fun _ => lay l l₀) x :=
  ⟨.const h.start, .const h.stop, .const h.t, .const h.z, .const h.F,
    .const h.turn, fun i => .const (h.kick i)⟩

variable (h : Converges l l₀) (m : MetricCv G G₀) (h₀ : l₀.Live G₀)
include h m h₀

theorem Converges.calm : LegCalm (lay G G₀) 2 (fun _ => lay l l₀) (0 : ℝ) :=
  ⟨h.reg, m.ambient, h₀, le_rfl⟩

theorem Converges.stencil (J : ℕ) {u θ : ℋ ℝ} {u₀ θ₀ : ℝ}
    (hu : Cv u u₀) (hθ : Cv θ θ₀) :
    Cv (stencil G J l u θ) (stencil G₀ J l₀ u₀ θ₀) :=
  let j : LegCalm (lay G G₀) 1 (fun _ => lay l l₀) (0 : ℝ) :=
    ⟨h.reg, m.ambient, h₀, by decide⟩
  (j.stencil J (.cv_const hu) (.cv_const hθ)).at_cv

/-! A parameter chart convenient for stability. We'll test geometric
functions, which factor through the skeleton since independent of the
kicks. Thus we need regularity in the parameter only for fixed kicks,
and can even compare legs with *different* kicks. -/

omit h m h₀

abbrev Skeleton := (ℝ × ℝ × ℝ) × Pose × Mat 4 × X 2

def skeleton (l : Leg) : Skeleton :=
  ((l.start, l.stop, l.t), l.z, l.F, l.turn)

def build (l : Leg) (a : Skeleton) : Leg :=
  ⟨a.1.1, a.1.2.1, a.1.2.2, a.2.1, a.2.2.1, a.2.2.2, l.kick⟩

include h m h₀ in
theorem Converges.chart :
    LegCalm (lay G G₀) 1 (build (lay l l₀)) (skeleton l₀) :=
  let i := Reg.id (k := 1) (x := skeleton l₀)
  ⟨⟨i.fst.fst, i.fst.snd.fst, i.fst.snd.snd, i.snd.fst, i.snd.snd.fst,
    i.snd.snd.snd, fun j => .const (h.kick j)⟩,
    m.ambient, h₀, by decide⟩

include h in
theorem Converges.skeleton : Cv l.skeleton l₀.skeleton :=
  (h.start.prodMk_nhds (h.stop.prodMk_nhds h.t)).prodMk_nhds
    (h.z.prodMk_nhds (h.F.prodMk_nhds h.turn))

theorem Stable.skeleton (s : Stable l l' d) :
    ordinary.Dom (l.skeleton - l'.skeleton) d :=
  let ea {a b : ℋ ℝ} (h : Ev (a = b)) : ordinary.Dom (a-b) d :=
    Gauge.Dom.zero.congr (h.mono fun e => (sub_eq_zero.mpr e).symm)
  ((ea s.start).prodMk ((ea s.stop).prodMk (ea s.t))).prodMk
    (s.z.prodMk (s.F.prodMk s.turn))

@[elab_without_expected_type]
theorem Stable.test (s : Stable l l' d) (h : Converges l l₀) (hd : Cv d 0)
    {f : 𝕊 (Skeleton → E)} (hf : Reg 1 f l₀.skeleton) :
    ordinary.Dom (row f l.skeleton - row f l'.skeleton) d :=
  hf.stable h.skeleton (cv_of_dom (dom_symm s.skeleton) hd h.skeleton) s.skeleton

end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
