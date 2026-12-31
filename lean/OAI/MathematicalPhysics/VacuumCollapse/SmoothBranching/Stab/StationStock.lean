module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationReq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Program

/-!
# Limiting and working stations; station factory for tickets

Vp tuning. Instead of effectively finding generic
input as in Vt, we'll use a single sufficiently good approximation to it
chosen as advice (the recipe underlying `working`). `IsTiny` describes tickets
in a suitably small neighborhood. These tickets will still approximate the
generic station, even though non-computable limits (including `Script.lim`)
were used to obtain it.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

open Ultra Param
open Ultra.Budget (level)

class Stock [Bench] where
  /-- The station, generic as in Xp. -/
  generic : Hy Station
  /-- Exact tickets, for requests in a neighborhood. -/
  factory : Hy (Req → Station)

export Stock (generic factory)

class StockOK [Bench] [Stock] : Prop where
  std_generic : Std YY generic
  std_factory : Std TicketLvl factory

/-- The bare request at the limiting value specified in the script. -/
def baseReq [Cal.Program] : Hy Req :=
  Req.base Cal.Program.script.lim

/-- Station of `baseReq`, serving as the limiting station at the next scale. -/
def working [Bench] [Stock] [Cal.Program] : Hy Station :=
  factory baseReq

variable [Cal.Device] [Cal.Program]

/-- An internal request in the halo at level `k`. -/
structure TinyReq (k : ℕ) (q : Hy Req) : Prop where
  ok : Ev (q.ok Λ (Cal.Device.fw.P * Real.log 2))
  h : q.h ≺[level k] 1
  alpha1 : q.alpha1 - Cal.Program.script.lim ≺[level k] 1
  pin : q.pin ≺[level k] 1
  tilt (i : Hy Hb.TiltKey) : q.tilt i ≺[level k] 1

/-- The main validity condition on tickets. -/
abbrev IsTiny (q : Hy Req) := TinyReq YY q

/-- Stronger, as on the actual calendar in late years. -/
abbrev IsLate (q : Hy Req) := TinyReq TicketLvl q

lemma TinyReq.mono {q : Hy Req} {j k : ℕ} (h : TinyReq k q) (hle : j ≤ k) : TinyReq j q :=
  have w (x : Hy ℝ) : x ≺[level k] 1 → x ≺[level j] 1 := by
    rw [Budget.infinitesimal_level_iff, Budget.infinitesimal_level_iff]
    exact fun hx ε hε => hx ε (hε.mono hle)
  ⟨h.ok, w _ h.h, w _ h.alpha1, w _ h.pin, fun _ => w _ (h.tilt _)⟩

lemma IsLate.tiny {q : Hy Req} (h : IsLate q) : IsTiny q :=
  h.mono (by decide)

lemma late_baseReq : IsLate baseReq := by
  refine ⟨.of_forall (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_, fun _ => ?_⟩ <;>
    rw [Budget.infinitesimal_level_iff] <;>
    intros ε _ hp <;>
    simpa [baseReq, Req.base] using hp

lemma tiny_baseReq : IsTiny baseReq := late_baseReq.tiny

lemma std_working [Cal.ProgramOK] [Bench] [Stock] [StockOK] :
    Std TicketLvl working := by
  unfold working baseReq
  ustd [StockOK.std_factory, Cal.ProgramOK.std_script.mono (show YY ≤ TicketLvl from by decide)]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
