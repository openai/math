module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Moving
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScriptAPI

/-!
# Propagation of the invariants

End of the shared induction. We pass from
scripts to the exact row/solution operations. `Complete` bundles
both invariants on a solution field along with a prior bounds
property; as a consequence we can use it not just to read a trace
with the desired twist but to recover caps.

For runs including the leg, we share a rule on labels between
two cells; we package here the conditions to use the rule. We also
show how to reconcile the elliptic tools with the twist by a
simple test: translate a leap in a suitable chart (`Kernel`).

See `Free` for simpler applications (singleton rules and
plant reduction using `free.Pump` below, locality).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open scoped Accelerate
open Fifth Scale Cell

-- As elsewhere, uniform Kit.

set_option linter.unusedSectionVars false

variable [Epoch] [Kit] {c : ℋ Cell} {y : ℝ} {S : Shade} {p : ℋ Port}
  {R : Rule} {P : Policy}

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

/-- Rough price bound on a low-frequency input. -/
abbrev BaseLF (f : ℋ LF) := LFGood 0.051 1.001 f

theorem base {f : ℋ LF} (hy : y ≤ 0.051) (hf : LFGood y 1.001 f) : BaseLF f :=
  hf.mono le_rfl hy le_rfl

theorem base_lf {f : ℋ LF} (hf : BaseLF f) : BeamLF 0.051 f := ⟨core_cap, hf⟩

theorem fed_base {s : ℋ (Finset Addr)} {b : ℝ} {u : ℋ Feed}
    (hy : y ≤ 0.051) (hu : Fed s y b u) : Fed s 0.051 b u :=
  hu.mono hy le_rfl

theorem dom_zero : dom 0 := Bd.zero

/-! ### Support induction through a raw solve -/

theorem Shade.Ok.raw (h : S.Ok c y) (hc : Ev c.Ok) (hy : a ≤ y)
    {f : ℋ LF} (hf : BaseLF f)
    {u : ℋ Feed} (hu : disk c 0.051 u) (hl : S.Load c u) :
    S.Allows c (c.raw f u) := by
  have hraw := raw_generated (D := dom) (load := fun v => S.Load c (v 0))
    (f := fun _ => f) (u := fun _ => u)
    (via := fun _ => False) hc (fun _ _ => base_lf hf) (fun _ _ => hu) hl
  exact .pi fun i => h.script hy (hraw i).2 (hraw i).1 dom_zero (fun _ => id)

/-! ### Motion through solves -/

theorem tag_finite (r : ℋ FieldTag) : ∃ r' : FieldTag, Ev (r' = r) := by
  have h : Ev (.act = r ∨ .cmp = r ∨ .bound = r ∨ .driver = r ∨ .rem = r) := by
    evt []; cases r <;> simp
  simp only [Ev.or_iff] at h
  rcases h with h | h | h | h | h <;> exact ⟨_, h⟩

theorem Rough.congr {v w : ℋ Entry}
    (h : Rough c v) (he : Ev (v = w)) : Rough c w :=
  let ⟨b, h⟩ := h
  ⟨b, h.congr he⟩

namespace Rule

variable {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}

def Pels (R : Rule) (P : Policy) (c : ℋ Cell) : Prop :=
  ∀ T : Pel, R.Via P c (c.el T)

/-- Both invariants and the auxiliary rough bound. -/
structure Complete (R : Rule) (P : Policy) (c : ℋ Cell) (w : ℋ (ℝ → Entry)) : Prop
    extends R.Works P c, R.Preserved P c w where
  rough (t : ℋ ℝ) (_ : dom t) : Rough c (w t)

theorem Complete.congr {v w : ℋ (ℝ → Entry)}
    (h : R.Complete P c v) (he : ∀ t : ℋ ℝ, dom t → Ev (v t = w t)) :
    R.Complete P c w :=
  ⟨h.toWorks, h.toPreserved.congr he, fun t ht => (h.rough t ht).congr (he t ht)⟩

private theorem generated (h : R.Works P c) (hs : R.Slow P c f)
    {w : ℋ (ℝ → Entry)} (hg : Generated c dom f (R.Load c) (R.Via P c) w) :
    R.Complete P c w :=
  ⟨h, .pi fun i => h.script hs (fun _ => id) (fun _ => id) (hg i).2 (hg i).1,
    fun _ => roughEntry (fun i => (hg i).1)⟩

theorem Works.raw (h : R.Works P c)
    (hf : ∀ t : ℋ ℝ, dom t → BaseLF (f t))
    (hp : R.Slow P c f)
    (hu : ∀ t : ℋ ℝ, dom t → disk c 0.051 (u t))
    (hl : R.Load c u) :
    R.Complete P c (fun t => c.raw (f t) (u t)) :=
  generated h hp (raw_generated h.ok (fun _ ht => base_lf (hf _ ht)) hu hl)

end Rule

/-! ### Results on traces -/

namespace Rule

namespace Complete

variable {w : ℋ (ℝ → Entry)} (h : R.Complete P c w)
include h

theorem read (hp : Has c p) {v : ℋ Vertex} (hv : Ev ((c.outCut p).vertex = v))
    {i : ℋ Addr} (hi : Ev (c.slot p = i)) :
    R.Output p v (fun t => c.give (w t) i) where
  toTrace := (h.toPreserved.give h.toWorks hp).matchEq hv fun _ _ => by evt [hi]; rw [hi]
  tight t ht :=
    let ⟨_, hr⟩ := h.rough t ht
    tight (give_safe hp.ok core_cap hr i (by evt [hi, hp.slot] with hi hs; rwa [← hi]))
  rate := h.rate
  stable := h.stable
  has := by evt [hp.out_vertex, hv] with hout hv; rwa [← hv]

theorem coarse {t : ℋ ℝ} (ht : dom t) {q : ℋ Far.Charge} (hq : Token q) :
    Coarse c (w t q) :=
  (h.rough t ht).coarse hq

theorem slow : R.Slow P c (fun t => w t .lf) := h.moves.slow

end Complete
end Rule

/-! ### Through run (including processing the leg)

To use this, provide two instances of `Rule.Install`, on the root
and here, and load the root. A single rule (on labels);
the policy, on spacetime, is per-cell.
-/

theorem out_vertex (h : Ev (c.leg = none)) (p : ℋ Port) :
    Ev ((c.outCut p).vertex = c.vertex) := by
  evt [h]; rw [outCut, ite_eq_right (not_exits h), next, h]; rfl

theorem Has.root (h : Has c p) : Has c.root p := h.mono Cell.Has.root

namespace Rule

structure Install (R : Rule) (P : Policy) (c : ℋ Cell) (f : ℋ (ℝ → LF)) : Prop
    extends R.Works P c where
  pels : R.Pels P c
  slow : R.Slow P c f

variable {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {P' : Policy}

theorem Load.pumps (h : R.Load c u) (d : ℋ Cell) :
    R.Load c (fun t => d.pumps (u t)) := by
  intro p hp hi
  by_cases hs : Ev (d.strong (c.slot p))
  · exact (h p hp hi).congr fun _ _ => by evt [hs]; rw [Cell.pumps, ite_eq_left hs]
  · exact Trace.zero.congr fun _ _ => by
      evt [Ev.not_iff.mpr hs] with hs
      rw [Cell.pumps, ite_eq_right hs]; rfl

theorem Load.of_root (h : R.Load c.root u) (he : Ev (c.leg = none)) : R.Load c u :=
  fun p hp hi => h p (Has.root hp) (by evt [he, hi]; rwa [root_eq he])

theorem Complete.load {w : ℋ (ℝ → Entry)} (h : R.Complete P c.root w) :
    R.Load c (fun t => c.root.give (w t)) :=
  fun _ hp _ => (h.read (Has.root hp) (out_vertex (Ev.all rfl) _) (Ev.all rfl)).toTrace

namespace Install

theorem solve (hr : R.Install P c f) {v : ℋ (ℝ → Feed)}
    (hf : ∀ t : ℋ ℝ, dom t → BaseLF (f t))
    (hu : ∀ t : ℋ ℝ, dom t → disk c 0.051 (u t))
    (hv : ∀ t : ℋ ℝ, dom t → disk c 0.051 (v t))
    (hl : R.Load c u) (hl' : R.Load c v)
    (r : ℋ FieldTag) :
    R.Complete P c (fun t => c.solve (f t) (u t) (v t) r) := by
  obtain ⟨r', he⟩ := tag_finite r
  apply (generated hr.toWorks hr.slow
    (solve_generated hr.ok (fun _ ht => base_lf (hf _ ht)) hu hv hl hl' hr.pels r')).congr
  intro t _
  evt [he]; rw [he]

variable (hc : R.Install P c f) (hr : R.Install P' c.root f)
  (h : ∀ t : ℋ ℝ, dom t → Running c 0.051 (f t) (u t)) (hl : R.Load c.root u)
include hr h hl

theorem start (r : ℋ FieldTag) :
    R.Complete P' c.root (fun t => c.start (f t) (u t) r) :=
  hr.solve (fun _ ht => (h _ ht).lf.good)
    (fun _ ht => (h _ ht).disk_input) (fun _ ht => (h _ ht).disk_pumps) hl (hl.pumps _) r

theorem use :
    R.Load c (fun t => c.useAct (f t) (u t)) ∧
      R.Load c (fun t => c.useCmp (f t) (u t)) := by
  by_cases he : Ev (c.leg = none)
  · exact ⟨(hl.of_root he).congr (fun _ _ _ _ => by evt [he]; rw [useAct, ite_eq_left he]),
      ((hl.of_root he).pumps c).congr (fun _ _ _ _ => by evt [he]; rw [useCmp, ite_eq_left he])⟩
  · replace he := Ev.not_iff.mpr he
    exact ⟨(hr.start h hl .act).load.congr (fun _ _ _ _ => by evt [he]; rw [useAct, ite_eq_right he]),
      (hr.start h hl .cmp).load.congr (fun _ _ _ _ => by evt [he]; rw [useCmp, ite_eq_right he])⟩

include hc

theorem run (r : ℋ FieldTag) :
    R.Complete P c (fun t => c.run (f t) (u t) r) :=
  hc.solve (fun _ ht => (h _ ht).lf.good)
    (fun _ ht => (h _ ht).act) (fun _ ht => (h _ ht).cmp)
    (hr.use h hl).1 (hr.use h hl).2 r

end Install
end Rule

theorem gate_running [PriceCells] {g : ℋ Gate} (h : OverGate c g)
    {f : ℋ LF} {u : ℋ Feed} {d : ℝ} (hu : StepData 0.051 d g f u) :
    Running c 0.051 f (g.unprice u) :=
  let s := PriceCells.cell h.gate h.ok h.vertex
  ⟨hu.core_mounted h core_cap, s.diskAct hu core_cap, s.diskCmp hu core_cap⟩

/-! ## Elliptic tools

For `Pels` it suffices that moves remain allowed on translating
both starting point and path by the same small shift — in any
chosen local coordinates (`Atlas`). We always have a cushion
between the basic isotropic cap z and the kernel scale, and in
these uses also between z and the move scale.
-/

variable {x : ℋ (X 4)} {d : ℝ}
section

omit [Kit] [Epoch]

/-- The same displacements. -/
def Parallel {E : Type} [AddCommGroup E] (h k : ℋ (Leap E)) : Prop :=
  ∀ t : ℋ ℝ, dom t → Ev (h.delta t = k.delta t)

namespace Parallel

variable {E : Type} [AddCommGroup E] {h k l : ℋ (Leap E)}

theorem refl : Parallel h h := fun _ _ => Ev.all rfl

theorem symm (he : Parallel h k) : Parallel k h := fun t ht => (he t ht).mono Eq.symm

theorem trans (he : Parallel h k) (he' : Parallel k l) : Parallel h l := by
  intro t ht; evt [he t ht, he' t ht] with h k; exact h.trans k

theorem of_same (he : Same h k) : Parallel h k := fun _ => he.delta

theorem jump (h : ℋ (Leap E)) (r : ℋ E) : Parallel h (.jump r h.delta) := by
  intro t _; evt []; simp

end Parallel

theorem Parallel.heads {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h k : ℋ (Leap E)} {v : ℋ E}
    (he : Parallel h k) (hh : Heads d h v) : Heads d k v :=
  fun t ht => (hh t ht).congr (by evt [he t ht] with e; rw [e])

end

section
variable {F U : CoordMap} {r : ℋ (X 4)} {h k : ℋ (Leap (X 4))}

/-- Margin around kernel support. -/
abbrev Margin (x : ℋ (X 4)) : Prop := K.Fine (0.96 * e) x

theorem margin {x : ℋ (X 4)} (h : K.Bd (-0.97 * e) x) : Margin x := h.fine (by fair)

theorem Cruise.iso (hy : Floor c y) (he : 2 * a ≤ y) (hx : Here c h.x) (hh : Wiggle y h) :
    Cruise c y h :=
  .eulerian hy hx (by rwa [time_iso he])

namespace Atlas

theorem euler : Atlas c z id id where
  lower := by fair
  upper := le_rfl
  left _ := Ev.all rfl
  right _ _ := Ev.all rfl
  back _ _ _ := Gauge.Drift.kid _
  drift _ _ _ _ := Gauge.Drift.kid _
  det _ := (Pel.Chart.id _).det

variable (A : Atlas c d F U)
include A

theorem chart (hx : Here c x) : Pel.Chart F (U x) where
  drift _ h := A.drift hx (h.fine (by fair)) _ A.upper
  det := A.det hx

end Atlas

namespace Rule

def Kernel (R : Rule) (P : Policy) (c : ℋ Cell) (U : CoordMap) : Prop :=
  ∀ {h k : ℋ (Leap (X 4))}, R.Move P c h → Cruise c R.y k →
    Margin (k.x - h.x) → Parallel (h.map U) (k.map U) → P k

namespace Kernel

variable (hk : R.Kernel P c U) (A : Atlas c d F U)
  (hy : Floor c R.y) (he : 1.1 * z ≤ R.y)
include hk A hy he

theorem move (hh : R.Move P c h) (hr : Margin (r - U h.x)) :
    R.Move P c ((Leap.jump r (h.map U).delta).map F) := by
  have hm : d ≤ 0.96 * e := A.upper.trans (by fair)
  have hd : d ≤ R.y := A.upper.trans (by fair)
  let k : ℋ (Leap (X 4)) := .jump r (h.map U).delta
  have hf : Here c (F r) := A.here hh.base hm hr
  have hb : K.Fine R.y (k.x - U (F r)) :=
    .via_eq ((A.right hh.base (hr.mono (by fair))).mono Eq.symm)
  have hp := Parallel.jump (h.map U) r
  have hw : Wiggle R.y k := (A.wiggle hh.base hd hh.euler).of_delta hp
  have hc := Cruise.iso hy (by fair) (h := k.map F) hf (A.forward hf hd hw hb)
  exact ⟨hc, hk hh hc (A.fine hh.base hm hr)
    (hp.trans (.of_same (A.undo hf hy.le hw hb).symm))⟩

theorem pels : R.Pels P c := by
  intro T f hf hs h hh
  have hw := A.wiggle hh.base (A.upper.trans (by fair)) hh.euler
  refine ((elReady c).op_moving T (A.chart hh.base)
    (Here.congr hh.base ((A.left hh.base).mono Eq.symm)) hw.plot ?_ hf ?_).congr ?_
  · exact fun _ ht => (hw.fine ht).bd.mono (by fair)
  · exact fun _ hr => hs _ (hk.move A hy he hh (margin hr))
  · intro t ht
    evt [(A.recover hh.base hy.le hh.euler).path ht] with h
    rw [Leap.delta, Leap.map_x, add_sub_cancel, ← h]; rfl

end Kernel

theorem pels_off (hc : Ev (c.elMask = 0)) : R.Pels P c := by
  intro T f _ _ h _
  apply Plot.zero.congr
  intro t _; evt [hc]
  rw [el, Pel.op_apply, hc]; simp

theorem pels_supply (hc : Ev c.zone.Supply) : R.Pels P c :=
  pels_off (hc.mono elMask_supply)

end Rule

theorem free.pels {A : Aperture} (hy : Floor c y) (he : 1.1 * z ≤ y) :
    (free y A).Pels anyMove c :=
  Rule.Kernel.pels (fun _ _ _ _ => trivial) Atlas.euler hy he

end

/-- Interface for `Free`. For gate cells and the pump input,
it suffices to have a free rule with the strong pump slots lit. -/
def free.Pump : Prop :=
  ∀ (c : ℋ Cell) (y : ℝ), Ev c.Ok → GateScene c → Floor c y →
    ∃ A : Aperture, (free y A).Works anyMove c ∧
      ∀ p : ℋ Port, Has c p → Ev (c.slot p ∈ c.inputs) → Ev (c.strong (c.slot p)) →
        ∀ w : ℋ (X 3), Width w → A p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
