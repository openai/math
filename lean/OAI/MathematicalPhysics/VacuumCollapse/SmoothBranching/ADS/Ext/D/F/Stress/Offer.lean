module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway

/-!
# The ticket for a return

Two types of stress return at an emission station, governed by
the same complete-transaction rule. The emitter ticket bundles
all the insertions due to repeated primary GL legs, using a twist factor
given by a single exponential (cf. ADS emission and Geons F4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Spool

/-- Real waves give two signs. A transaction (or leaf) will be signed
with this convention. -/
def orient (b : Bool) : ℤ := if b then 1 else -1

variable [Request] [Design] [Forecast] [Zoom]

inductive Ticket (f : Gateway)
  /-- Return at positive unit on a GL primary. -/
  | det (j : f.Glider)
  /-- Return at positive harmonic n+1 of an E carrier, in one half belt. -/
  | emit (i : f.Target) (n : Fin f.c.banner)

variable {f : Gateway}

namespace Ticket

def label : Ticket f → f.register.Label
  | .det j => .primary j 1
  | .emit i n => .note (f.carrier i) ((n.val + 1 : ℕ) : ℤ)

def pins : Ticket f → ℕ
  | .det _ => 1
  | .emit i n => (n.val + 1) * (f.crew (f.port i)).len

def here : Ticket f → K → Prop
  | .det _, _ => True
  | .emit i _, x => f.road.InHalf (f.half i) x

def Matches : Ticket f → Bool → f.Txn → Prop
  | .det _, _, .inl _ => True
  | .emit i n, b, .inr (a, _) => b = true ∧ f.aim a = (i, n)
  | _, _, _ => False

open scoped Classical in
/-- Exact twist coefficient with divided powers per insertion,
including the transaction payment phase. `ψ` has no `i` and no orientation. -/
def xi (t : Ticket f) (ψ : f.Txn → f.Glider → Place → KC)
    (b : Bool) (τ : f.Txn) (z : Place) : KC :=
  if t.Matches b τ then
    KC.phase (orient b * (f.whistle τ z.2.1 + f.ripple τ z.2)) *
    match t with
    | .det j => KC.I * orient b * ψ τ j z
    | .emit i n =>
      ∏ j ∈ (f.crew (f.port i)).support,
        (KC.I * ψ τ j z) ^ (n.val + 1) / (n.val + 1).factorial
  else 0

end Ticket

/-- Diagonal action on the planar seed (ordered plus polarization). -/
def seed (f : Foundry) : ℝ :=
  Gen.row 1 1 1 (Gen.line f.vel) f.weight Finset.univ (fun _ => 0)

/-- Coefficient in the return. This does not require the final gateway. -/
def t0 (f : Foundry) (τ : f.Txn) : K :=
  -(K.real (seed f)) / 2 * (f.stretch τ * f.size τ) ^ 2

/-- Product of scalar launches, at the kinematic feet, times the return
coefficient. Retains dependencies on the pair coordinates. -/
def principal (launch : Bool → f.Leaf → Slice → KC)
    (b : Bool) (τ : f.Txn) (z : Place) : KC :=
  t0 f.toFoundry τ * ∏ i, launch b (τ, i) (z.1, (f.arrow (τ, i)).foot z.2)

/-- Heard crossing region. -/
def market (f : Gateway) (τ : f.Txn) (z : Place) : Prop :=
  f.Cross τ z.2 ∧ f.road.Heard τ z.1.1 z.2.2

def portico (f : Gateway) (l : f.Leaf) (z : Place) : Prop :=
  f.road.tube l f.c.wall z.2 ∧ f.road.Heard l.1 z.1.1 z.2.2

/-- Witnesses to the return stress law. The B coefficients describe
the entire tensor, which is important when testing against a polar
nearly aligned with a source leg. -/
structure Bid (f : Gateway) where
  amount : Bool → f.Txn → Place → KC
  B : Bool → f.Leaf → Place → KC

variable {g : Foundry}

theorem seed_ne (h : g.Seed) : seed g ≠ 0 := h.physical.test 0

theorem exact_t0 (h : g.Seed) (τ : g.Txn) : ExactPrice 0 (t0 g τ) := by
  have h2 : ExactPrice 0 (2:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num))
  simpa only [t0, sub_zero, add_zero, mul_zero] using
    ((ExactPrice.real (seed_ne h)).neg.div h2).mul (((h.stretch τ).mul (h.size τ)).pow 2)

theorem lifts_t0 (h : g.Portable) : Lifts (t0 g) :=
  LiftsOn.mul (.const _) ((LiftsOn.mul h.stretch h.size).pow 2)

theorem market_portico {τ z} (h : market f τ z) (i) : portico f (τ, i) z :=
  ⟨h.1 i, h.2⟩

theorem finite_portico (h : f.Won) (z : Place) : {l | portico f l z}.Finite :=
  (h.sparse _ _ _ le_rfl).leaves

theorem finite_market (h : f.Won) (z : Place) : {τ | market f τ z}.Finite :=
  ((finite_portico h z).image Prod.fst).subset fun _ hm =>
    ⟨_, market_portico hm f.register.mark, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
