module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Set
open scoped FastVector

variable {p : CostBounds}

abbrev Field := ℝ → World → R3
abbrev WallField := ℝ → R3 → R3

/-- Active set in flat labels (nested). -/
def cabins (c : Camera p) (i : ℝ) : Set R3 := c.A i ∪ c.B i

/-- Velocity at flat labels. -/
def velocity (c : Camera p) (v : StaffView) (k : Field) : Field := fun t z =>
  let β := z.2
  let m := fun u : World => transp (m := 3) (n := 3) (v.F t u).inverse (k t u)
  project (slice (v.Y t) β) (c.push (slice m β)) (c.e z.1)

/-- Self-interaction term in momentum. -/
def kick (c : Camera p) (v : StaffView) (k : Field) : Field := fun t z =>
  cross ((v.F t z).inverse (velocity c v k t z)) (v.η z)

/-! ## Coercivity tests -/

/-- Low call (`n = 0`): full geometry and weights, no discount.
High call (`n ≥ 2`): probe-free geometry, pure mode $n$ at unit weight,
momentum equation with discount. -/
structure Ticket where
  tier : Fin 6
  n : ℕ

namespace Ticket

variable (q : Ticket)

def Valid (p : CostBounds) : Prop := q.n = 0 ∨ (2 ≤ q.n ∧ q.n ≤ 4 * p.M)

def view (f : Staff) : StaffView := if q.n = 0 then f.toStaffView else f.o

def weight (c : Camera p) : Weight :=
  if q.n = 0 then c.w q.tier else fun _ _ _ => 1

def discount (c : Camera p) (t s : ℝ) (x : R3) : ℝ :=
  if q.n = 0 then 1
  else c.w q.tier t (x 2) q.n / c.w q.tier s (x 2) q.n

def error (p : CostBounds) : ℝ :=
  if q.n = 0 then (p.a 902)⁻¹ else p.G ^ (-0.002 : ℝ)

def tariff (p : CostBounds) : ℝ :=
  if q.n = 0 then (p.a 901)⁻¹ else p.G ^ (-0.001 : ℝ)

end Ticket

/-- Packet hypothesis for both coercivity and regeneration. -/
structure Parcel (c : Camera p) (q : Ticket) (level : ℝ)
    (k : Field) (B A : ℝ) : Prop
  extends Packet c 2 (q.weight c) (4 * p.M) k B A where
  lives (t) : Lives (k t) (cabins c level)
  zoned (t) : Zoned (k t) (c.A level)
  pure : q.n ≠ 0 → ∀ t, mode q.n (k t) = k t

/-- Within $δ$ in primitive, allowing a pointwise error of $δ$
in the integrand as well. -/
def Charge (i t : ℝ) (k : R3) (f : ℝ → R3) (δ : ℝ) : Prop :=
  ∃ g, IntervalIntegrable g MeasureTheory.volume i t ∧
    (∀ s ∈ Icc i t, ‖g s - f s‖ ≤ δ) ∧
    ‖k - ∫ s in i..t, g s‖ ≤ δ

/-- Ticket test. Weakly satisfies the unforced momentum equation
on section zero, with or without discount →
small through the whole envelope (all sections). -/
def Coerces (c : Camera p) (f : Staff) : Prop :=
  ∀ (q : Ticket), q.Valid p →
    ∀ k, Parcel c q 100 k (p.a 899) (p.x 25) →
    (∀ t ∈ f.period, ∀ x ∈ cabins c 100,
      Charge f.a t (k t (x, 0))
        (fun s => q.discount c t s x • kick c (q.view f) k s (x, 0))
        (q.error p)) →
      ∀ t ∈ f.period, ∀ z, ‖k t z‖ ≤ q.tariff p

/-- Projection preserves packet information through the work space.
Slightly larger input region than for coercivity, to accommodate a reblur.
No purity required on output. -/
def Regenerates (c : Camera p) (f : Staff) : Prop :=
  ∀ (q : Ticket), q.Valid p →
    ∀ k, Parcel c q 110 k (p.a 921) (p.x 27) →
      ∃ v, Packet c 2 (q.weight c) (10 * p.M) v (p.a 930) (p.x 40) ∧
        (∀ t, Zoned (v t) (c.A 200)) ∧
        ∀ t ∈ f.period, ∀ x ∈ c.C 800, ∀ β,
          ‖v t (x, β) - velocity c (q.view f) k t (x, β)‖ ≤ (p.x 1)⁻¹

/-! ## Unit call on wall labels -/

/-- $F_0^{-T}m$ pushed to physical space. -/
def place (f : Staff) (m : WallField) : WallField := fun t =>
  placed (f.Y₀ t) (m t) ∘ Function.invFun (f.Y₀ t)

/-- Right-hand side of the momentum equation including interaction
with ambient velocity. Compare `kick`; here we use wall labels. -/
def drive (f : Staff) (wind m : WallField) : WallField := fun t x =>
  cross ((f.F₀ t x).inverse
    (wind t (f.Y₀ t x) + project (f.Y₀ t) (placed (f.Y₀ t) (m t)) x)) (f.launch x)

/-- Unit momentum data at voucher rate $W$.
Launch $π$ plus ambient drive. The camera uses the actual full view.
A forecast will require additional conditions according to the invitation. -/
structure Loaded (c : Camera p) (f : Staff) (W : ℝ) (π : R3 → R3)
    (wind m : WallField) : Prop where
  cash : p.a 997 ≤ W
  breeze (t) : t ∈ f.period → ∀ y, ‖wind t y‖ ≤ p.a 955
  price : ∃ s : Slot, s.Ok ∧ Ball c 2 s m (p.a 918)
  support (t) : Function.support (m t) ⊆ c.e '' cabins c 10
  equation : ∀ t ∈ f.period, ∀ x ∈ c.e '' c.C 800,
    Charge f.a t (m t x - π x) (drive f wind m · x) ((W ^ 10)⁻¹)

end PressureFeedback.ChamberPackets.Cargo

/-! ## Active geometry -/

namespace PressureFeedback.ChamberPackets.Camera

open Set Cargo
open scoped FastVector

variable {p : CostBounds}

/-- Cutoff for `cabins`, sum of the A and B cutoffs (disjoint for
levels from 0 to 999 in the regime here). -/
def cabinCut (c : Camera p) (i : ℝ) : R3 → ℝ := c.A.cut i + c.B.cut i

namespace FlatOk

variable {i j : ℝ} {c : Camera p} (h : c.FlatOk)

lemma cabins_mono (o : c.FlatOk) : Monotone (cabins c) :=
  fun _ _ h => union_subset_union (o.A.mono h) (o.B.mono h)

lemma cabins_closed (o : c.FlatOk) (i) : IsClosed (cabins c i) :=
  (o.A.closed i).union (o.B.closed i)

lemma cabins_inside (o : c.FlatOk) (hi : i ≤ 1000) (hj : 0 ≤ j) : cabins c i ⊆ c.C j :=
  (o.cabins_mono hi).trans ((union_subset o.AC o.BC).trans (o.C.mono hj))

private theorem level (hi : i ∈ Icc (0 : ℝ) 999) : i ∈ levels :=
  ⟨hi.1, hi.2.trans (by norm_num)⟩

include h

theorem AB : Disjoint (c.A 1000) (c.B 1000) :=
  h.BW.symm.mono_left (h.AW.trans (h.W.mono (by norm_num)))

theorem cabinCut_supp (hi : i ∈ Icc (0 : ℝ) 999) (hj : i + p.tick ≤ j) :
    Function.support (c.cabinCut i) ⊆ cabins c j :=
  (Function.support_add ..).trans (union_subset_union
    ((h.A.supp (level hi)).trans (h.A.mono hj))
    ((h.B.supp (level hi)).trans (h.B.mono hj)))

variable [p.Ready]

private theorem pair (hi : i ∈ Icc (0 : ℝ) 999) (x) :
    c.A.cut i x = 0 ∨ c.B.cut i x = 0 := by
  by_contra! hn
  have le : i + p.tick ≤ 1000 := p.tick_room
    ((add_le_add hi.2 le_rfl).trans (by norm_num))
  exact disjoint_left.mp h.AB (h.A.mono le (h.A.supp (level hi) hn.1))
    (h.B.mono le (h.B.supp (level hi) hn.2))

theorem cabinCut_mem (hi : i ∈ Icc (0 : ℝ) 999) (x) : c.cabinCut i x ∈ Icc (0 : ℝ) 1 := by
  rw [cabinCut, Pi.add_apply]
  rcases h.pair hi x with ha | hb
  · rw [ha, zero_add]
    exact h.B.mem (level hi) x
  · rw [hb, add_zero]
    exact h.A.mem (level hi) x

theorem cabinCut_norm (hi : i ∈ Icc (0 : ℝ) 999) (x) : ‖c.cabinCut i x‖ ≤ 1 :=
  (Real.norm_of_nonneg (h.cabinCut_mem hi x).1).trans_le (h.cabinCut_mem hi x).2

theorem cabinCut_one (hi : i ∈ Icc (0 : ℝ) 999) {x} (hx : x ∈ cabins c i) :
    c.cabinCut i x = 1 := by
  have a := h.pair hi x
  rw [cabinCut, Pi.add_apply]
  rcases hx with ha | hb
  · rw [(h.A.one (level hi) ha).self_of_nhds] at a ⊢
    rw [a.resolve_left one_ne_zero, add_zero]
  · rw [(h.B.one (level hi) hb).self_of_nhds] at a ⊢
    rw [a.resolve_right one_ne_zero, zero_add]

end FlatOk

end PressureFeedback.ChamberPackets.Camera

end

end OAI.MathematicalPhysics.NavierStokes
