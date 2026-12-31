module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Trek

/-!
# Ray routing from gate to gate

Geometric assertions specific to wires. Unlike a general through
itinerary, the route is forced all the way from source to destination.
With integral slip one gets exact scheduling, regardless of what
defocus setting is in effect. This allows not only to reference
charges but also to identify kernel data computed from stationary
phase on the designated passages. Thanks to pins, the itinerary is
also affordable even when some banks are off, or when traversed inside
a more general wave chain.

See Cj, Vd.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Code Pass

local notation "ly" => Budget.level YY

/-- Era: trial of a nearby cycle. -/
def Here [Cal.Device] [Annual] [Scale] (s : Hy ℝ) (τ : Hy Trial) : Prop :=
  ∃ i : Hy ℤ, NearTime s (cal.time i) ∧ Ev (τ = actual (cal.label i))

variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons]

/-- A link occurring on a wire route, at its scheduled cycle
(starting step index `k = 0`). -/
def stop [UIdx] (p : Route) (i : ℤ) (n k : ℕ) : Spark where
  link := circuit.link p k
  echo := i + (k + 1 : ℤ) * n

/-- The second socket of a spark (unstable). -/
def farFace [UIdx] (e : Spark) : Face :=
  Ribbons.cut (.link e.link .unstable) e.echo

section
variable [Scale]

/-- Aperture data: phase small, covector matches a positive
multiple of the slope, and a stronger direction-only estimate. -/
structure Locked (b : Hy Beam) (a : Hy Face) (q : Hy ℝ) : Prop where
  pos : Ev (0 < q)
  phase : a.phase b.x ≲[sub] hh ^ (0.65 * σ0)
  cov : ‖b.k - q • a.slope b.x‖ ≲[sub] q * hh ^ (0.4 * σ0)
  dir : dirErr b.k (a.slope b.x) ≲[sub] hh ^ (0.32 : ℝ)

def NarrowAt (f : Hy Track) (e : Hy Spark) (q Q : Hy ℝ) : Prop :=
  let y : Hy ℝ := ‖e.face.side (sp (f.x e.time))‖
  Locked (f.beam g₀ e.time) e.face q ∧
  Locked (f.beam g₀ e.time) (farFace e) q ∧
  y ^ D ≲[sub] hh ^ (0.32 : ℝ) ∧ Q * y ^ 2 ≲[sub] hh ^ (0.32 : ℝ)

/-- Visits a scheduled spark. -/
def Visit (s t : Hy ℝ) (f : Hy Track) (e : Hy Spark) : Prop :=
  Ev (e.time ∈ Set.Icc s t) ∧ Touch f e.time e.face ∧ Touch f e.time (farFace e)

/-- Routing geometry, for integral slip `n` in the common bank.
With more accurate travel and good initial positional proximity one
also has narrow-aperture estimates, with one common frequency `q`. -/
structure Routed (τ : Hy Trial) (s t : Hy ℝ) (f : Hy Track)
    (x : Hy Gate) (y : Hy Terminal) (i j : Hy ℤ) (n : Hy ℕ) (p : Hy Route) : Prop where
  path : Ev (p ∈ circuit.paths ∧ p.wire.src = x ∧ p.wire.dst = y ∧
    j = i + (circuit.len p.wire : ℤ) * n)
  visit {k : Hy ℕ} : Ev (k+1 < circuit.len p.wire) → Visit s t f (stop p i n k)
  narrow :
    FastBeat g₀ 0.32 s t f →
    ‖f.x s - (outFace x i).center‖ ≲[sub] hh ^ (0.65 * σ0) →
      ∃ q : Hy ℝ,
        Locked (f.beam g₀ s) (outFace x i) q ∧
        Locked (f.beam g₀ t) (inFace y.gate j y.slot) q ∧
        ∀ k : Hy ℕ, Ev (k+1 < circuit.len p.wire) →
          NarrowAt f (stop p i n k) q (τ.Q x.outBank)

/-- Wire geometry with or without integral slip. -/
structure Connected (τ : Hy Trial) (s t : Hy ℝ) (f : Hy Track)
    (x : Hy Gate) (y : Hy Terminal) (i j : Hy ℤ) : Prop where
  bank : Ev (x.outBank = y.gate.bank)
  long : Huge YY (t - s)
  left : Touch f s (outFace x i)
  right : Touch f t (inFace y.gate j y.slot)
  via (n : Hy ℕ) : Ev (τ.N x.outBank = n) →
    ∃ p : Hy Route, Routed τ s t f x y i j n p

end

/-- Route, bank and eligibility rules. -/
class WireAPI [Annual] : Prop where
  badge [Scale] {e : Hy Spark} {τ : Hy Trial} :
    Ev e.Valid → Alive e.time → Here e.time τ →
      (Ev e.Eligible → Ev (∃ n : ℕ, τ.N e.link.src.bank = n)) ∧
      (¬ Ev e.Eligible → τ.Q e.link.src.bank ≐[sub] 1)
  apart [Scale] {x : Hy Gate} {y : Hy Terminal} {i j : Hy ℤ} :
    StampOn .logic x i → Stamp y.gate j →
      ¬ ((outFace x i).stamp.gap (inFace y.gate j y.slot).stamp ≺[ly] 1)
  hit_bank [Scale] {x : Hy Gate} {i : Hy ℤ} {s t : Hy ℝ} {f : Hy Track}
      {e : Hy Spark} :
    StampOn .logic x i → Travels g₀ s t f →
    (f.beam g₀ s).gap (outFace x i).stamp ≺[ly] 1 →
    Hits f e → Ev (e.time ≤ t) → Huge YY (e.time - s) →
      Ev (x.outBank = e.link.src.bank)
  connect [Scale] {x : Hy Gate} {y : Hy Terminal} {i j : Hy ℤ}
      {s t : Hy ℝ} {f : Hy Track} {τ : Hy Trial} :
    StampOn .logic x i → Stamp y.gate j → Travels g₀ s t f → Here s τ →
    (f.beam g₀ s).gap (outFace x i).stamp ≺[ly] 1 →
    (f.beam g₀ t).gap (inFace y.gate j y.slot).stamp ≺[ly] 1 →
      Connected τ s t f x y i j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
