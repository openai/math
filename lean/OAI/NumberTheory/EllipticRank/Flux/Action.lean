module
public import OAI.NumberTheory.EllipticRank.Flux.Law
public import OAI.NumberTheory.EllipticRank.Flux.Target
public import OAI.NumberTheory.EllipticRank.Housing.Closure
public import OAI.NumberTheory.EllipticRank.XTR.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

open Housing Classical
variable {env : ★(Env)} {S : ★(Stock env.d)}

/-- Housing action with compatibility and approximate activation. -/
structure Motion (p : Job m) (env : ★(Env)) (S : ★(Stock env.d)) where
  action : Action env S p.V
  good_scalar : ∀ s : ★(S.Scalar), ★(Scalar S s) → p.Good (action.scalar s)
  good_gate : ∀ g : ★(S.Table), ★(Gate S g) → p.Good (action.gate g)
  tolInv : ℝˢ
  activate : ∀ g : ★(S.Table), ★(Gate S g) → ★(Ready env S tolInv⁻¹ g) →
    activateScale.Tiny (action.gate g).ker.dim.val

variable (r : Motion p env S)

theorem scalar_ok {s : ★(S.Scalar)} (h : ★(Scalar S s)) : Mobile (r.action.scalar s) :=
  Moves.good (r.good_scalar s h)

theorem gate_ok {g : ★(S.Table)} (h : ★(Gate S g)) : Mobile (r.action.gate g) :=
  Moves.good (r.good_gate g h)

def scalar (s : ★(S.Scalar)) : w.stone ⟶ₕ w.stone :=
  if h : ★(Scalar S s) then w.compile _ (scalar_ok r h) else 0

def gate (g : ★(S.Table)) : w.stone ⟶ₕ w.stone :=
  if h : ★(Gate S g) then w.compile _ (gate_ok r h) else 0

theorem scalar_eq {s : ★(S.Scalar)} (h : ★(Scalar S s)) :
    w.scalar r s = w.compile _ (scalar_ok r h) := dite_eq_left h

theorem gate_eq {g : ★(S.Table)} (h : ★(Gate S g)) :
    w.gate r g = w.compile _ (gate_ok r h) := dite_eq_left h

/-- Compiled Housing action (compile on the required domains, zero elsewhere). -/
def action : Action env S w.stone where
  scalar := w.scalar r
  gate := w.gate r
  legal_scalar := by unfold scalar; legal
  legal_gate := by unfold gate; legal
  identity := by
    rw [scalar_eq w r, ← compile_id]
    · exact w.compile_congr _ _ r.action.identity
    · standardize; exact Scalar.identity
  mul {a b} h k := by
    rw [scalar_eq w r, scalar_eq w r h,scalar_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.mul h k)
    · standardize with h k; exact h.mul k
  add_scalar h k l := by
    rw [scalar_eq w r, scalar_eq w r h,scalar_eq w r k, ← compile_add]
    · exact w.compile_congr _ _ (r.action.add_scalar h k l)
    · standardize with l; exact l
  add_gate h k l := by
    rw [gate_eq w r, gate_eq w r h,gate_eq w r k, ← compile_add]
    · exact w.compile_congr _ _ (r.action.add_gate h k l)
    · standardize with l; exact l
  post {u a} h k := by
    rw [gate_eq w r, scalar_eq w r h,gate_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.post h k)
    · standardize with h k; exact k.post h
  pre {a u} h k := by
    rw [gate_eq w r, gate_eq w r h,scalar_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.pre h k)
    · standardize with h k; exact h.pre k
  missing h k := by
    rw [gate_eq w r h, ← compile_zero]
    exact w.compile_congr _ _ (r.action.missing h k)
  square a b c d h := by
    rw [gate_eq w r a,gate_eq w r b,gate_eq w r c,gate_eq w r d, ← compile_comp,← compile_comp]
    exact w.compile_congr _ _ (r.action.square a b c d h)

/-- Tiny kernel upgrade. -/
theorem active : Geo.Active r.tolInv (w.action r) := by
  intro g h
  have k : ★(Gate S g) := by standardize with h; exact h.gate
  change (w.gate r g).ker = _
  rw [gate_eq w r k]
  exact (w.compile_inj _ (r.activate _ k h)).ker

/-- Now eligible for veto. -/
theorem noPort (q : p.toRequest.Setup) : XTR.NoPort w.stone := by
  let c : Motion p q.e q.S := ⟨q.action,q.good_scalar,q.good_gate,q.tolInv,q.activate⟩
  refine ⟨w.dim_stone,w.stone_double,Geo.clock (by trop), ?_, ?_,
    q.veto _ _ w.dim_stone w.stone_double.ker (w.action c) (w.active c)⟩
  all_goals rw [Geo.q_clock]; xtrop
