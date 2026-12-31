module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadLoader

/-!
# Passing between the raw solve and the load solve

In the junction solve with load (ADS jbelt) we call for
station data on the current metric approximation. The spectral
information is handled on the Penrose side and via tape during
the loading call. There are currency and region issues: we must
be able to keep paying wages, and work with an advancing radius
for support.

* `Drive.Warm`: assumptions for a loaded raw solve.
* `Drive.spill` and `Drive.rotor`: loads given metric correction
  coefficients in Penrose variables.
* `AmberTheory` contract: how these load operators interact
  with the solution-building process. In particular the
  support sleeve in this step need not be diminished. This
  contract covers the operations in coefficient space, not
  yet final evaluation or use.
* Some tools for the warm wages. We include `Stamp` wages on
  all stamps. The load operators actually give a sizable premium,
  permitting in particular a quiet constraint step at one edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

-- Deep function types in the contract

set_option synthInstance.maxSize 1000

open Classical D

section

variable [Zoom] [Request] [Design] [Forecast]

/-- Stamps of the silent studio. -/
abbrev Stamp (c : Chamber) := c.silent.Stamp

/-- Degree range with loading. -/
abbrev cap (c : Chamber) := c.silent.cap

abbrev Data (c : Chamber) (b : Book) := Spool (Stamp c) b

/-! ## Wages -/

/-- Per-letter allowance in estimates with load. -/
abbrev hotFee (s : Stage) := s.fy (s.v 210)

abbrev stamp (c : Chamber) (i : Stamp c) : ℝ :=
  if i ∈ c.silent.txn then 0.999 * c.p else 0.999 * c.z.cheap 0

variable {s : Stage} {b : Book}

namespace Wage
variable (W : Wage b) (s : Stage) (c : Chamber)
  (d : Degree (Stamp c)) (m : Ink b.Wave)

abbrev gross : ℝ :=
  W.sum s d m + d.grade .venue * Studio.hot c.z +
    d.stamps.weight (stamp c)

abbrev net : ℝ :=
  W.gross s c d m - d.size * hotFee s

end Wage

/-! ## Inputs -/

namespace Drive

variable (R : Drive s b)

/-- Speed in actual evaluation. -/
def speed : Speed b :=
  ⟨fun k i => R.row.pace k i + if i = 0 then (R.rho k : KC) else 0⟩

/-- Qualification for the loaded raw solve. -/
structure Warm (c : Chamber) (w : ℝ) : Prop extends valid : R.Valid w where
  speed : R.speed.Valid s w
  ticket : ∃ z j, c.Ticket s R.G z j
  loader : c.LoaderTicket s

/-! ## Loading on correction fields -/

variable (c : Chamber) (f : Data c b)

/-- Metric data to pack at a degree and ink.
The `venue` tag marks the background switch between
the junction and the studio calls. -/
def wrap (d : Degree (Stamp c)) (m : Ink b.Wave) (t : Bool) : MF :=
  (if d = 0 ∧ m = 0 then c.silent.venue 0 else 0) +
    (if d = Degree.ofToken .venue ∧ m = 0 then c.extra s t else 0) +
    (if t then c.encode s R.speed m (fun e => f e d m) else 0)

/-- The multiset-graded call to the studio. -/
def draw : Ghost.Draw c.silent Token b.Wave :=
  ⟨fun d m t a => a.turn.pull (R.wrap c f d m t)⟩

/-- Rotation frequency in the Ward spectator. -/
def spin (l : b.Wave → K) (m : Ink b.Wave) : K :=
  m.word.dot l

def fuel (d : Degree (Stamp c)) (m : Ink b.Wave) (t : Bool) : MF :=
  (R.draw c f).corr d m t 0

def oil (l : b.Wave → K) (d : Degree (Stamp c)) (m : Ink b.Wave)
    (t : Bool) : Chamber.VF :=
  (R.draw c f).fee (spin l) d m t 0

/-- Density load: on each side, decode the deviation due
to the studio's correction. -/
def spill : Data c b :=
  fun e d m => c.decodeD s R.speed m (R.fuel c f d m) e

/-- Ward load. -/
def rotor : Flow (Stamp c) b :=
  fun l e d m => c.decodeB s R.speed m (R.oil c f l d m) e

end Drive

namespace Amber

/-- Spectral invariant for passing corrections. -/
structure Packed (s : Stage) (c : Chamber) (r w : ℝ)
    {A B : Type} [Zero A] [Arcs A] [Reps A B] [SMul KC A]
    (f : Rack (Stamp c) b (K4 → A)) : Prop where
  lifts (e d) : d.size ≤ cap c →
    Lifts (fun z : Ink b.Wave × Beat × K4 => f e d z.1 z.2.1 z.2.2)
  spray (e d m) : d.size ≤ cap c → b.Spray s r w m (f e d m)
  count (e d m) : d.size ≤ cap c → f e d m ≠ 0 → Count b d m
  zero (e) : f e 0 = 0

/-- Input condition for metric corrections. -/
structure Bundle (s : Stage) (c : Chamber) (r w : ℝ) (f : Data c b) : Prop
    extends Packed s c r w f where
  sym (e d m i) : d.size ≤ cap c → SymF (f e d m i)

/-- Additional support on loads. -/
structure Stored (s : Stage) (c : Chamber)
    {A : Type} [Zero A] (f : Rack (Stamp c) b (K4 → A)) : Prop where
  dry (e d) : d.size ≤ cap c → d.Dry → f e d = 0
  quiet (d m i) : d.size ≤ cap c → s.Misted (0.98 * s.w) (f 1 d m i)

/-- Pay invariant. -/
def Pay (s : Stage) (c : Chamber) (W : Wage b) (q : ℝ)
    {A : Type} [Prices A] (f : Rack (Stamp c) b A) : Prop :=
  ∀ e d m, d.size ≤ cap c → Price (W.net s c d m + q) (f e d m)

/-- Pay on both loads. -/
structure Earns (s : Stage) (c : Chamber) (W : Wage b) (q : ℝ)
    (f : Data c b) (g : Flow (Stamp c) b) : Prop where
  spill : Pay s c W q f
  rotor (l) : Rot s b l → Pay s c W q (g l)

/-- Comparing two outputs for naturality. -/
structure Plays (s : Stage) (c : Chamber) (t : Hue (Stamp c) b)
    (f : Data c b) (g : Flow (Stamp c) b)
    (f' : Data c b) (g' : Flow (Stamp c) b) : Prop where
  spill : t.HoldsTo (cap c) f f'
  rotor (l) : Rot s b l → ∀ e d, d.size ≤ cap c → ∀ m i X j,
    g' l e (t.index d) (t.ink m) (t.note i) X j = t.act m (g l e d m i X j)

variable (R : Drive s b) (c : Chamber) (r w : ℝ) (f : Data c b)

/-- All properties used in constructing the solution.
For assembly with further properties (e.g. of the raw multiset call)
it will suffice to know `Bundle` and the formula. -/
structure Clear : Prop where
  spill : Bundle s c r w (R.spill c f)
  stored : Stored s c (R.spill c f)
  rotor (l) : Rot s b l →
    Packed s c r w (R.rotor c f l) ∧ Stored s c (R.rotor c f l)
  lifts (l : b.Wave → b.Wave → K) : Lifts (Function.uncurry l) →
    (∀ i, Rot s b (l i)) →
    ∀ e d, d.size ≤ cap c →
      Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 =>
        R.rotor c f (l z.1) e d z.2.1 z.2.2.1 z.2.2.2)
  earns {W} : Pay s c W (hotFee s / 8) f →
    Earns s c W (10 * c.eta) (R.spill c f) (R.rotor c f)
  lip {R' : Drive s b} {f' : Data c b} {W z} :
    R'.Warm c w → Bundle s c r w f' →
    Pay s c W (hotFee s / 8) f → Pay s c W (hotFee s / 8) f' →
    Pay s c W (hotFee s / 8 + z) (f - f') →
    (∀ m, m.card ≤ cap c → Chamber.PhaseNear s R.speed R'.speed m z) →
    Earns s c W (10 * c.eta + z)
      (R.spill c f - R'.spill c f') (R.rotor c f - R'.rotor c f')
  mirror :
    let t := Hue.mirror (b := b) c.silent.flipStamp
    t.HoldsTo (cap c) f f →
    Plays s c t (R.spill c f) (R.rotor c f) (R.spill c f) (R.rotor c f)
  dye {f' : Data c b} (a : Atom b → KC) :
    Bundle s c r w f' → Lifts a →
    (Hue.dye a).HoldsTo (cap c) f f' →
    Plays s c (.dye a) (R.spill c f) (R.rotor c f) (R.spill c f') (R.rotor c f')

end Amber

end

/-- Transfer rules for loading in the raw junction solve. -/
class AmberTheory [Request] [Design] [Forecast] : Prop where
  clear [Zoom] {s : Stage} {b : Book} {R : Drive s b} {c : Chamber} {r w} {f : Data c b} :
    R.Warm c w → s.Tier 0 r w → Amber.Bundle s c r w f → Amber.Clear R c r w f

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {c : Chamber}

/-! ## Warm wage arithmetic -/

namespace Wage

variable (W : Wage b) (s : Stage) (c : Chamber)

/-- Like `token`, also charging the venue token. -/
def bill (t : Token) :=
  W.token s t + if t = .venue then Studio.hot c.z else 0

/-- Net on a tag, except for strike wages (counted on Ink). -/
def honors (i : Tag (Stamp c)) :=
  Sum.elim (W.bill s c) (stamp c) i - hotFee s

theorem gross_zero : W.gross s c 0 0 = 0 := by
  simp [gross, W.sum_zero]

theorem gross_add (d e) (m n) :
    W.gross s c (d + e) (m + n) = W.gross s c d m + W.gross s c e n := by
  simp only [gross, W.sum_add, Degree.grade_add, Degree.stamps_add,
    Pi.add_apply, Nat.cast_add, MI.weight_add]
  ring

theorem gross_token (t) :
    W.gross s c (Degree.ofToken t) 0 = W.bill s c t := by
  simp [gross, W.sum_token, MI.basis, bill, eq_comm]

theorem gross_stamp (k) :
    W.gross s c (Degree.ofStamp k) 0 = stamp c k := by
  rw [gross, W.sum_stamp, Degree.grade_ofStamp]
  simp

theorem gross_strike (a) :
    W.gross s c (toll b a) {a} = W.strike a := by
  rw [gross, W.sum_strike]
  simp [toll, MI.basis]
theorem net_zero : W.net s c 0 0 = 0 := by
  simp [net, W.gross_zero]

theorem net_add (d e) (m n) :
    W.net s c (d + e) (m + n) = W.net s c d m + W.net s c e n := by
  rw [net, net, net, W.gross_add, MI.size_add, Nat.cast_add, add_mul]
  exact add_sub_add_comm ..

theorem net_token (t) :
    W.net s c (Degree.ofToken t) 0 = W.bill s c t - hotFee s := by
  rw [net, W.gross_token]
  simp [Degree.ofToken]

theorem net_stamp (k) :
    W.net s c (Degree.ofStamp k) 0 = stamp c k - hotFee s := by
  rw [net, W.gross_stamp]
  simp [Degree.ofStamp]

theorem net_strike (a) :
    W.net s c (toll b a) {a} = W.strike a - hotFee s := by
  rw [net, W.gross_strike]
  simp [toll, Degree.ofToken]

theorem net_basis (i) :
    W.net s c (MI.basis i) 0 = W.honors s c i := by
  cases i with
  | inl t => exact W.net_token s c t
  | inr k => exact W.net_stamp s c k

theorem net_add_token (d m t) :
    W.net s c (d + Degree.ofToken t) m =
      W.net s c d m + (W.bill s c t - hotFee s) := by
  simpa only [add_zero, W.net_token] using W.net_add s c d (Degree.ofToken t) m 0

theorem net_add_stamp (d m k) :
    W.net s c (d + Degree.ofStamp k) m =
      W.net s c d m + (stamp c k - hotFee s) := by
  simpa only [add_zero, W.net_stamp] using W.net_add s c d (Degree.ofStamp k) m 0

theorem net_weight (d m) :
    W.net s c d m = d.weight (W.honors s c) + (m.map W.strike).sum := by
  induction d using MI.induction with
  | zero => simp [net, gross, Wage.sum]
  | step d i ih =>
    rw [MI.weight_add, MI.weight_basis, add_right_comm, ← ih]
    simpa only [add_zero, W.net_basis] using W.net_add s c d (MI.basis i) m 0

/-- Additive induction for lower bounds on the net wage.
Typical applications subtract weighted counts and ask for nonnegativity.
Here is the case of size, ink count and an additive degree weight. -/
theorem net_ge (p q : ℝ) (z : Degree (Stamp c) → ℝ)
    (hz : ∀ d e, z (d + e) = z d + z e)
    (token : ∀ t, (∀ w, t ≠ .wave w) →
      p + z (Degree.ofToken t) ≤ W.bill s c t - hotFee s)
    (stamp : ∀ k, p + z (Degree.ofStamp k) ≤ stamp c k - hotFee s)
    (strike : ∀ a, p + q + z (toll b a) ≤ W.strike a - hotFee s)
    (d m) (h : Count b d m) :
    p * d.size + q * m.card + z d ≤ W.net s c d m := by
  induction d, m, h using Count.induction with
  | zero =>
    have z0 : z 0 = 0 := by simpa using (hz 0 0).symm
    simp [z0, W.net_zero]
  | token d m _ t ht ih =>
    rw [W.net_add_token, hz, MI.size_add]
    simp only [Degree.ofToken, MI.size_basis, Nat.cast_add, Nat.cast_one]
    linarith [token t ht]
  | stamp d m _ k ih =>
    rw [W.net_add_stamp, hz, MI.size_add]
    simp only [Degree.ofStamp, MI.size_basis, Nat.cast_add, Nat.cast_one]
    linarith [stamp k]
  | strike d m _ a ih =>
    rw [W.net_add, W.net_strike, hz, MI.size_add, Multiset.card_add,
      Multiset.card_singleton]
    simp only [toll, Degree.ofToken, MI.size_basis, Nat.cast_add, Nat.cast_one]
    linarith [strike a]

end Wage

namespace Drive

variable {R R' : Drive s b}

private theorem draw_speed (h : R.speed = R'.speed) (f : Data c b) :
    R.draw c f = R'.draw c f := by
  unfold draw wrap
  rw [h]

theorem spill_speed (h : R.speed = R'.speed) :
    R.spill c = R'.spill c := by
  funext f
  unfold spill fuel
  rw [h, draw_speed h]

theorem rotor_speed (h : R.speed = R'.speed) :
    R.rotor c = R'.rotor c := by
  funext f
  unfold rotor oil
  rw [h, draw_speed h]

variable (R)

/-- Strict causality of the density load. -/
theorem spill_causal {f g : Data c b} {d}
    (h : ∀ k < d, ∀ e, f e k = g e k) (e) :
    R.spill c f e d = R.spill c g e d := by
  have pre (k) (hk : k < d) : (R.draw c f).g k = (R.draw c g).g k := by
    simp only [draw, wrap, h k hk]
  unfold spill fuel
  rw [Ghost.Draw.corr_causal pre]

end Drive

namespace Amber
variable {r w : ℝ} {d : Degree (Stamp c)}

section
variable {A B : Type} [Zero A] [Arcs A] [Reps A B] [SMul KC A]
variable {f : Rack (Stamp c) b (K4 → A)}

theorem Packed.count_family (h : Packed s c r w f)
    (hd : d.size ≤ cap c) (m) (ne : (fun e => f e d m) ≠ 0) : Count b d m := by
  contrapose! ne
  funext e
  exact of_not_not (mt (h.count e d m hd) ne)

theorem Packed.inventory (h : Packed s c r w f) (g : Stored s c f)
    (hd : d.size ≤ cap c) (a : Row b) (e m i) (ne : f e d m i ≠ 0) :
    Inventory s a w e d m i := by
  have wet (h : d.Dry) : False := ne (by rw [g.dry e d hd h]; rfl)
  exact {
    count := h.count e d m hd fun eq => ne (congrFun eq i)
    allows := (h.spray e d m hd).allowed i ne
    slow := fun h => (wet h).elim
    dc := fun h => (wet h).elim
    venue := fun h => (wet h).elim
    side := fun h => (wet h).elim
  }

end

theorem Packed.seeds {f : Data c b} (h : Packed s c r w f)
    (hd : d.size ≤ cap c) (m) :
    Chamber.Seeds s r w d.size m (fun e => f e d m) :=
  ⟨fun e => h.spray e d m hd, fun ne => (h.count_family hd m ne).card_le⟩

end Amber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
