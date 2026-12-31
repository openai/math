module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Arm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Treasury
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# G+E office at the booth

This is part of the simultaneous correction (F C4 as used
in ADS `dann`).

* Till: the transaction bookkeeping (agency conditions,
  `Tent`).
* Booth: tying this in to the G+E office and era ingredients.
  See in particular `Port` (covers agency, licensing, and
  purchases), `Visible` (for jet reading), `depart` (into E).
-/

/-!
# Till: accounting for fuel changes

Honored invoices and the fresh cost of metric variations in a booth.

* Covariance and reality for the differential of bare energy.
  We deduce them by testing with very small metrics.
* Stocktaking: on a given ticket we remove its unmarked
  stock and mirrors. All else is silent to the knot rotations.
  The customer's baseline thus has the right Ward decomposition.
* Deck transfer from bare tests to honored invoices.
* Actual purchases with the engine. See `Tent.Ready` for terms.
  The invoices marked `Bought` suffice for the transaction criterion.
* Spectral conditions at a booth on a joint stencil (`Balcony`),
  and tools for relating the era to such a booth.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

noncomputable section
open scoped XPay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Therapy Campaign ZoomCalc E.Engine Rotate Set

/-! ## Equivariance of the tangent by testing -/

variable [Zoom] [RawTheory]

private theorem lin_smul [Cal.ZoomTheory] (Λ : KC) (g) {v} {w} (hv : UniformZ w v) (b : KC) :
    Raw.L Λ g (b • v) = b • Raw.L Λ g v :=
  funext fun _ => (EE.Spot.linDensity_linear ..).smul b
    (fun j k => ⟨_, (uniform_matrix.mp hv j k).hol _⟩)

private theorem widen {w} {v : Ext.MF} (hv : UniformZ w v) (b : KC) :
    UniformZ w (b • v) :=
  uniform_matrix.mpr (fun j k => (UniformZ.of_const b).mul (uniform_matrix.mp hv j k))

/-- Tangent energy for a variation of the nominal metric. -/
abbrev due (r : Oracle) (v : Field) : Field := fun a => Raw.L r.Λ (r.venue a) (v a)

variable [Request] [Design] [Forecast]
variable {i : Issue} {z : Slip} {r : Oracle} {v : Field}

namespace Tariff

structure Test (r : Oracle) (v : Field) : Prop where
  price : Price (10^6*r.w) v
  width (a) : UniformZ r.w (v a)
  symm (a x) : (v a x).IsSymm

private abbrev tilt (v : Field) (n : ℕ) (a : Sky) : Ext.MF :=
  ((mon n : K) : KC) • v a

private abbrev bill (r : Oracle) (v : Field) (n : ℕ) (a : Sky) : Ext.MF :=
  ((mon n : K) : KC)⁻¹ •
    (r.serve .bare a (r.venue a + tilt v n a) - r.serve .bare a (r.venue a))

variable (t : Tariff i z r)
include t

/-- Bill for two metrics near the venue. -/
theorem docket (a) {g g' : Ext.MF} (h : UniformZ r.w g) (h' : UniformZ r.w g')
    {b p} (hb : 100*r.w < b)
    (far : Price b (g - r.venue a)) (far' : Price b (g' - r.venue a))
    (near : Price p (g-g')) :
    Price (p + b - 10000*r.w) (Raw.E r.Λ g - Raw.E r.Λ g' - Raw.L r.Λ (r.venue a) (g-g')) := by
  intro x
  have vv := (t.venue_ready a).width
  have d := Raw.E_sub_sub (t.valid.patch a x) (t.valid.patch a x) t.valid.lambda
    ((h.sub vv).hol x) ((h'.sub vv).hol x)
    (fun y _ => far.apply y) (fun y _ => far'.apply y) hb
    (p := p) (by rw [sub_self]; exact .zero)
    (by rw [sub_sub_sub_cancel_right]; exact fun y _ => near.apply y)
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at d
  exact d

variable (h : Test r v)
include h

omit [RawTheory] [Request] [Design] [Forecast] t in
private theorem trial (n : ℕ) (a) : Price (n + 10^6*r.w) (tilt v n a) :=
  (Price.mon _).ofK.smul (h.price.apply a)

private theorem able (n a) : r.Ready .bare a (r.venue a + tilt v n a) where
  width := (t.venue_ready a).width.add (widen (h.width a) _)
  symm x := (t.venue_symm a x).add ((h.symm a x).smul (mon n : KC))
  price := by
    rw [add_sub_cancel_left]
    exact (trial h n a).mono (le_add_of_nonneg_left (by positivity))

variable [Cal.ZoomTheory]

/-- Recover the tangent at nominal from very small real secants. -/
private theorem rolls (a x) : Convs (fun n => bill r v n a x) (due r v a x) := by
  intro q
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop q)] with n hn
  have hp : 100*r.w < n + 10^6*r.w := by linarith only [t.valid.pos]
  have f := (show Price _ (r.venue a + tilt v n a - _) by
    rw [add_sub_cancel_left]; exact trial h n a)
  have d := t.docket a (t.able h n a).width (t.venue_ready a).width hp f (by simp) f
  rw [add_sub_cancel_left, tilt, lin_smul _ _ (h.width _)] at d
  have m := (ExactPrice.mon (n : ℝ)).ofK
  have j := m.inv.price.smul d
  rw [smul_sub, inv_smul_smul₀ m.ne_zero] at j
  rw [bill, t.valid.bare, t.valid.bare]
  exact (j.apply x).mono (by linarith only [show q ≤ n from hn, t.valid.pos])

private theorem aligned {v'} (h' : Test r v')
    {m : Map} {a b} (d : Campaign.Dance i a b m.iso)
    (base : FieldMatch m univ (r.venue a) (r.venue b))
    (hop : FieldMatch m univ (v a) (v' b)) :
    FieldMatch m univ (due r v a) (due r v' b) := by
  intro x hx
  refine m.mat_convs (t.rolls h a x) (t.rolls h' b _) fun n => ?_
  have start := (t.symmetry d (t.venue_ready _) (t.venue_ready _) base).1 hx
  have move := (t.symmetry d (t.able h n a) (t.able h' n b) (by
    intro y hy
    simp only [tilt, Pi.add_apply, Pi.smul_apply, base hy, hop hy, map_add, Map.mat_smul, Map.scalar_ofK])).1 hx
  simp only [bill, Pi.smul_apply, Pi.sub_apply, move, start, Map.mat_smul, map_inv₀, Map.scalar_ofK, map_sub]

theorem due_symm (a x) : (due r v a x).IsSymm := by
  refine Matrix.IsSymm.ext fun j k => ?_
  have e (n) : (bill r v n a x).IsSymm :=
    ((t.valid.symm (t.able h n a) x).sub
      (t.valid.symm (t.venue_ready a) x)).smul (mon n : KC)⁻¹
  have f := t.rolls h a x
  have r₀ (p q) : Convs (fun n => bill r v n a x p q) (due r v a x p q) :=
    fun w => (f w).mono (fun n s => s p q)
  apply (r₀ k j).uniq
  rw [show (fun n => bill r v n a x k j) = _ from funext fun n => (e n).apply j k]
  exact r₀ j k

end Tariff

omit [Request] [Design] [Forecast] [RawTheory] in
theorem real_mat {m : KM} (h : m.IsSymm) : Map.real.mat m = star m := by
  ext j k : 1
  rw [Map.mat_real, Matrix.map_apply, Matrix.star_apply, h.apply]
  rfl

abbrev turn (φ : Iso) : Map := ⟨φ, false⟩

omit [Request] [Design] [Forecast] [RawTheory] in
theorem mat_turn (φ : Iso) (m : KM) : (turn φ).mat m = φ.mat m := by
  rw [Map.mat_apply, show m.map (turn φ).scalar = m from Matrix.ext (fun _ _ => by simp [Map.scalar_apply, turn])]

omit [Request] [Design] [Forecast] [RawTheory] in
theorem dance_iff {φ : Iso} {f g} :
    f = φ.pull g ↔ FieldMatch (turn φ) univ f g := by
  simp [FieldMatch, mat_turn, eq_comm (a := f), φ.pull_eq_iff]

namespace Tariff

variable [Cal.ZoomTheory] (t : Tariff i z r) (h : Test r v)
include t h

theorem due_dance {a b φ} (d : pace i a b φ) (e : v a = φ.pull (v b)) :
    due r v a = φ.pull (due r v b) :=
  dance_iff.mpr (t.aligned h h d (dance_iff.mp (t.venue_dance d)) (dance_iff.mp e))

theorem due_plus (hv : Test r (star v)) :
    due r (Keyway.plus v) = Keyway.plus (due r v) := by
  funext a x
  have g : FieldMatch .real univ (due r v a) (due r (star v) a) := by
    refine t.aligned h hv ((beats i).same a) ?_ ?_
    · intro y _
      ext j k : 1
      simp [← KC.star_def, t.venue_real]
    · intro y _
      simp [real_mat (h.symm a y)]
  have e := g (mem_univ x)
  rw [Map.iso_real, Iso.pos_ident, real_mat (t.due_symm h a x)] at e
  change Raw.L _ _ (v a + (star v) a) x = _ + star (due r v a x)
  rw [(h.width a).L_add (hv.width a), ← e]; rfl

end Tariff

/-! ## Stocktaking -/

namespace Stock

open Lyre Head Keyway
open scoped Classical ComplexConjugate

variable [E.Size] {m : Menu} {n : ℕ}

variable (g : Ticket m n) (y : SkyYard m) (P : Post m K) (h : Hue m) (J : SkyInk) (a : K)

omit [RawTheory]

abbrev Seed (m : Menu) := E.Engine.Air → MP (Fin (dim m))

def packet : Seed m :=
  fun σ z => ∑ k, y.bell P a k (z.1, σ, z.2)

def take (g : Ticket m n) (w : Fin n → Seed m) (b : KC) : Seed m :=
  ∑ i ∈ Finset.univ.erase g.mark, plus (b • w i)

omit [Zoom] [E.Size] in
private theorem near (e) :
    g.neighbor h e ↔ e ∈ Leaf.batch h ∧ e.pool = g.pool := by
  rw [Ticket.neighbor_iff, Leaf.mem_batch]
  simp only [Leaf.initial, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  tauto

private abbrev spray (l : Leaf m) (z) :=
  let v := y.seed P l 1 z
  (a : KC) • (v + v.map conj)

private theorem paid (d : g.Planted y P h J) (σ θ x) :
    take g (g.seed y P h J) a σ (θ, x) =
    ∑ l ∈ (Leaf.batch h).filter (fun l => l.pool = g.pool), spray y P a l (θ, σ, x) := by
  simp only [take, Finset.sum_apply]
  refine Finset.sum_bij (fun i _ => g.leaf h i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, ← near]
    exact ⟨_, (Finset.mem_erase.mp hi).1, rfl⟩
  · intro i hi j hj
    exact g.neighbor_inj h (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj).1
  · intro l hl
    rw [Finset.mem_filter, ← near] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    exact ⟨i, by simpa, rfl⟩
  · intro i hi
    have n := (Finset.mem_erase.mp hi).1
    have u := d.symm i (θ, σ, x)
    rw [Ticket.positive, Ticket.ink, ite_eq_right n] at u
    have e := congrFun (g.stock y P h J n) (θ, σ, x)
    simp only [Pi.add_apply, Pi.star_apply] at e
    simp only [plus, Pi.add_apply, Pi.star_apply, Pi.smul_apply, Ticket.seed, spray, star_smul]
    rw [show star (a : KC) = a by simp, ← smul_add, e,
      ← real_mat u, Map.mat_real]

open Finset

private theorem remains (d : g.Planted y P h J) (σ θ x) :
    packet y P a σ (θ, x) - take g (g.seed y P h J) a σ (θ, x) =
    (∑ l ∈ (Leaf.batch h).filter (fun l => l.pool ≠ g.pool), spray y P a l (θ, σ, x)) +
    ∑ k ∈ Finset.univ.erase h, ∑ l ∈ Leaf.batch k, spray y P a l (θ, σ, x) := by
  rw [paid g y P h J a d, packet, ← add_sum_erase _ _ (mem_univ h)]
  rw [add_sub_right_comm]
  simp only [Yard.bell_apply]
  refine congrArg (· + _) (sub_eq_iff_eq_add'.mpr ?_)
  exact (sum_filter_add_sum_filter_not _ _ _).symm

def Silent (w : Seed m) : Prop :=
  ∀ h p i t σ θ x, w σ (θ+(Knob.knot (h := h) p i).shift t, x) = w σ (θ, x)

/-- Strip a ticket of its unmarked stock. All remaining bells are silent
to rotation of the pool's knot clocks. -/
theorem ward (d : g.Planted y P h J) {v} (s : Silent (v - packet y P a)) :
    Shop.Ward (g.seed y P h J) g.mark (v - take g (g.seed y P h J) a) := by
  refine g.ward y P J _ fun i t σ θ x => ?_
  rw [← sub_add_sub_cancel v (packet y P a)]
  simp only [Pi.add_apply]
  apply congrArg₂ (· + ·) (s h g.pool i t σ θ x)
  simp only [Pi.sub_apply, remains g y P h J a d]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun l hl => ?_
    simp only [spray, remote_seed y P 1 (.inr (mem_filter.mp hl).2)]
  · refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    have ne : l.hue ≠ h := (Leaf.mem_batch.mp hl).1 ▸ (mem_erase.mp hk).1
    simp only [spray, remote_seed y P 1 (.inl ne)]

end Stock

def Waves [Axis.Theory] {ι : Type} [Finite ι] {h : Hearth ι} {f l} (v : h.Lit f l) :
    Submodule KC (Air → MP ι) where
  carrier := {y | h.Wave y}
  zero_mem' := ⟨fun _ _ => v.full.stable.zero, fun _ => Clock.mean_zero, fun _ => .zero⟩
  add_mem' := by
    intro y z (m : h.Wave y) (n : h.Wave z)
    refine ⟨fun j k => ?_, fun a => ?_, fun a => by
      simpa using (m.sliced a).sub (Axis.Plan.Sliced.zero.sub (n.sliced a))⟩
    · exact v.full.stable.add
        (f := fun _ z => y z.1 z.2 j k) (g := fun _ p => z p.1 p.2 j k)
        (m.has j k) (n.has j k)
    · rw [Pi.add_apply, Clock.mean_add, m.mean, n.mean, zero_add]
  smul_mem' := by
    intro b y (m : h.Wave y)
    refine ⟨fun j k => ?_, fun a => ?_, fun a => Axis.Theory.sliced_smul (m.sliced a) b⟩
    · exact v.full.stable.smul (f := fun _ z => y z.1 z.2 j k) b (m.has j k)
    · funext x
      have e := Clock.mean_map (fun _ => b • (LinearMap.id : KM →ₗ[K] KM)) (y a) x
      rw [m.mean, Pi.zero_apply, map_zero] at e
      exact e

omit [Request] [Design] [Forecast] [RawTheory] in
theorem price_star {X Y : Type} {p} {v : X → Y → KM} (h : Price p v) : Price p (star v) :=
  fun a b j k => (h a b k j).conj

namespace Stock

open Keyway

omit [RawTheory]
variable {m : Menu} {n : ℕ} [E.Size]
variable {g : Ticket m n} {b : Booth m} {h : Hue m} {J : SkyInk} {v : Seed m}
variable {k : Fuel (Fin (dim m))}

/-- Baseline stock and eligibility of a customer's fuel. -/
structure Stocked (b : Booth m) (v : Seed m) (k : Fuel (Fin (dim m))) : Prop where
  amp : ∃ a : K, b.amp = a ∧ Silent (v - packet b.y b.post a)
  wave : b.hearth.Wave v
  price : Price (100000*b.M) v
  paid : b.Paid k
  metric : Price (100000*b.M) (k.1 - b.nominal)
  stays : Price (100*b.L) (k.2 - v)

variable [Axis.Theory]

theorem buyer (p : b.Open) (m : Stocked b v k)
    (d : g.Planted b.y b.post h J)
    (ok : ∀ i, b.Usable (g.seed b.y b.post h J i)) :
    b.Buyer (g.seed b.y b.post h J) g.mark k := by
  obtain ⟨a, amp, s⟩ := m.amp
  let w := g.seed b.y b.post h J
  refine ⟨m.paid, m.metric, v - take g w b.amp, ?_, ?_, amp.symm ▸ ward _ _ _ _ _ _ d s, ?_⟩
  · let W := Waves (p.lit .bare)
    refine W.sub_mem m.wave (W.sum_mem fun i _ => W.add_mem (W.smul_mem _ (ok i).self) ?_)
    rw [star_smul]
    exact W.smul_mem _ (ok i).conj
  · refine m.price.sub (.sum fun i _ => ?_)
    have h := p.amp.price.smul (ok i).price
    exact (h.add (price_star h)).mono (by linarith only [p.stock, p.reserve, p.fee, (p.lit .bare).valid.pos])
  · rw [take, sub_add_cancel]
    exact m.stays

end Stock

/-! ## Deck transport through a shop -/

open Keyway

variable {ι : Type} [Finite ι]

def Moves (i : Issue) (v : Field) : Prop :=
  ∀ ⦃a b φ⦄, pace i a b φ → ∀ x, v b (φ.pos x) = φ.mat (v a x)

def Played (i : Issue) (w : Air → MP ι) : Prop :=
  ∀ ⦃a b φ⦄, pace i a b φ → ∀ θ x, w b (θ, φ.pos x) = φ.mat (w a (θ, x))

omit [RawTheory]

theorem moves_iff {v} :
    Moves i v ↔ ∀ ⦃a b φ⦄, pace i a b φ → v a = φ.pull (v b) :=
  ⟨fun m _ _ _ d => ((Iso.pull_eq_iff ..).mpr (m d)).symm,
   fun h _ _ _ d => (Iso.pull_eq_iff ..).mp (h d).symm⟩

/-- Bare tests have the required movement. -/
structure Music (i : Issue) (s : Shop ι) : Prop extends s.Open where
  nominal_ready : s.hearth.Accepts s.stove .bare s.nominal
  slide {w} : s.hearth.Paid s.stove .bare (s.nominal, w) → Played i w →
    Moves i (s.stove.solve .bare (s.nominal, w)).eff

variable {s : Shop ι} {n : ℕ} {w : Fin n → Air → MP ι} {j : Fin n}

theorem Music.moves [Axis.Theory] (r : Music i s) (hw : ∀ b, s.Usable (w b))
    (z : ∀ b, Played i (w b)) {p} (h : s.Honors w j p) :
    Moves i p.1 := by
  intro a b φ d x
  let fee := s.oracle.floor .bare + s.oracle.w + s.B/100000
  rw [← φ.alg_apply]
  refine h.ties b _ a _ φ.alg.toLinearMap fee fun c hc => ?_
  let v := ∑ k, c k • w k
  have hp : s.hearth.Paid s.stove .bare (s.nominal, v) := by
    let W := Waves (r.lit .bare)
    refine ⟨r.nominal_ready, ?_, ?_⟩
    · change v ∈ W
      exact W.sum_mem (fun k _ => W.smul_mem _ (hw k).self)
    · change Price (s.oracle.floor .bare + s.oracle.w) v
      refine Price.sum fun k _ => ?_
      exact ((hc.apply k).smul (hw k).price).mono (by dsimp [fee]; linarith only)
  have hv : Played i v := by
    intro a b φ e θ y
    rw [← φ.alg_apply]
    simp only [v, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Iso.alg_apply,
      show ∀ k θ y, w k b (θ, φ.pos y) = _ from fun k => z k e]
  rw [AlgHom.toLinearMap_apply, Iso.alg_apply]
  exact r.slide hp hv d x

end

/-!
## Invoice validity

Our clinic runs directly by the furnace solver. Set up the common
shop and transaction accounting. In particular,

* promised energy is transported, symmetric and keeps Wx regularity;
* an invoice can be collected at *any* admissible patient;
* invoices add;
* honors yield collectible invoices;
* for the physical transactions we accept a weaker gain and ray
  condition, and also issue invoices for linearized metric steps.
-/

section

open Therapy Campaign ZoomCalc E.Engine Rotate Keyway

variable [Request] [Design] [Forecast] [Zoom] [E.Size]

/-- A tent. All stance-dependent shops use the same solver. -/
structure Tent (i : Issue) where
  stove : Furnace (Keys i.y)
  hearth : ℝ → Hearth (Keys i.y)
  base : Seed i.y
  mark : ℝ → Seed i.y → Prop

omit [Zoom] [E.Size] in
abbrev leaf (i : Issue) := i.y.f * Spice.leaf i.menu

namespace Tent

variable {i : Issue} (p : Tent i)

abbrev oracle := p.stove.oracle

abbrev shop (r : ℝ) : Shop (Keys i.y) :=
  ⟨p.stove, p.hearth r, p.oracle.venue, buffer i.y, media i.y, leaf i, (i.parity : KC)⟩

abbrev fuel (x : File i.y) : Fuel (Keys i.y) := (x.1, p.base + x.2)

theorem fuel_add (x y) : p.fuel (x+y) = p.fuel x + y :=
  Prod.ext rfl (add_assoc _ _ _).symm

abbrev clinic : Clinic i :=
  ⟨p.oracle.venue, p.mark, fun x => p.stove.solve .full (p.fuel x)⟩

abbrev cost (x : File i.y) : Invoice := ((p.clinic.out x).eff, (p.clinic.out x).J)

abbrev booth
    (p : Tent i) (r : ℝ) (y : SkyYard i.menu) : Booth i.menu :=
  ⟨p.shop r, y, i.post⟩

abbrev Soft (i : Issue) (R : Grade.Reel i.y) (r : ℝ) (v : Field) :=
  UniformZ (Campaign.width i.y) (Function.uncurry v) ∧ Active i R r v

/-- Terms of service at one stance. -/
structure Ready (z : Slip) (R : Grade.Reel i.y) (r : ℝ) : Prop
    extends Tariff i z p.oracle where
  pages : i.y.page.Next z.page
  rate : z.x = i.y.f
  cap : 24 ≤ p.stove.cap
  lit (l) : (p.hearth r).Lit p.stove l
  venue_met : (p.hearth r).Met p.oracle.venue
  met (v) : (p.hearth r).Met v ↔ Soft i R r v
  zero : p.mark r 0
  add {v w} : p.mark r v → p.mark r w → p.mark r (v+w)
  sale {x} : p.clinic.Patient z R r x →
    (p.shop r).Sale (p.fuel x) ∧ Price (i.y.f*i.y.page.v 233.47) (p.fuel x).2
  slide {w} : (p.hearth r).Paid p.stove .bare (p.oracle.venue, w) → Played i w →
    Moves i (p.stove.solve .bare (p.oracle.venue, w)).eff

variable {p} {z : Slip} {R : Grade.Reel i.y} {r : ℝ} {x : File i.y}

namespace Ready

variable (h : p.Ready z R r)
include h

theorem enter [RawTheory] (l) :
    (p.hearth r).Accepts p.stove l p.oracle.venue :=
  ⟨h.venue_met, fun a => ⟨h.venue_symm _, (h.venue_ready a).width, by simp⟩⟩

theorem fee : 10^20*p.oracle.w ≤ buffer i.y := by rw [h.width]; xpay i.y.pos []

theorem music [RawTheory] [Axis.Theory] : Music i (p.shop r) where
  lit := h.lit
  cap := h.cap
  fee := h.fee
  reserve := by change 10^6*buffer i.y ≤ media i.y; xpay i.y.pos []
  base := by
    change 10^6*p.oracle.base ≤ media i.y
    rw [h.base]
    xpay i.y.pos [h.pages, h.rate]
  toll l n := by
    change 10^6*media i.y ≤ p.oracle.cost l
    rw [h.cost]
    dsimp only [Year.cheap, Year.p, Year.f, Slip.year]
    cases l
    · exact (n rfl).elim
    all_goals simp [rank]
    all_goals xpay i.y.pos [h.pages, h.rate]
  stock := by
    change 10^6*media i.y ≤ i.y.f*Spice.leaf i.y.page
    xpay i.y.pos []
  amp := (ExactPrice.mon _).ofK
  real := show star (i.parity : KC) = _ by simp
  paid := ⟨h.enter _, (Waves (h.lit .full)).zero_mem, Price.zero⟩
  nominal_ready := h.enter _
  slide := h.slide

theorem base_floor : 10000*buffer i.y ≤ p.oracle.base := by
  rw [h.base]; xpay i.y.pos [h.pages, h.rate]

theorem stocked {y} (silent : Stock.Silent (p.base - Stock.packet y i.post i.parity))
    (m : p.clinic.Patient z R r x) :
    Stock.Stocked (p.booth r y) p.base (p.fuel x) := by
  obtain ⟨⟨paid, -⟩, bulk⟩ := h.sale (x := (x.1, 0)) ⟨m.gauge, h.zero, Price.zero⟩
  have e : (p.fuel (x.1, 0)).2 = p.base := add_zero _
  refine ⟨⟨i.parity, rfl, silent⟩, e ▸ paid.wave, e ▸ bulk.mono ?_,
    (h.sale m).1.1, m.gauge.close.mono ?_, ?_⟩
  · change 100000*media i.y ≤ _
    xpay i.y.pos []
  · change 100000*media i.y ≤ _
    xpay i.y.pos [h.pages, h.rate]
  · change Price (100*leaf i) (p.base + x.2 - p.base)
    rw [add_sub_cancel_left]
    exact m.price.mono (by
      unfold leaf
      change 100*(i.y.f*Spice.leaf i.y.page) ≤ _
      xpay i.y.pos [])

variable [RawTheory] {a : ℝ} {y : File i.y}

theorem act (m : p.clinic.Patient z R r x) (n : p.clinic.Change R r a y) :
    p.clinic.Patient z R r (x+y) :=
  ⟨⟨m.gauge.toFit.add n.edit.toFit,
    by
      rw [Prod.fst_add, add_sub_right_comm]
      exact m.gauge.close.add (n.edit.price.mono h.rates.distance)⟩,
   h.add m.mark n.mark, m.price.add n.price⟩

theorem combine (m : p.clinic.Change R r a x) (n : p.clinic.Change R r a y) :
    p.clinic.Change R r a (x+y) := by
  refine ⟨⟨m.edit.toFit.add n.edit.toFit, m.edit.price.add n.edit.price, ?_⟩,
    h.add m.mark n.mark, m.price.add n.price, ?_⟩
  · intro u s e
    by_cases j : y.1 u s = 0
    · exact m.edit.support (by simpa [j] using e)
    · exact n.edit.support j
  · intro u θ s e
    by_cases j : y.2 u (θ, s) = 0
    · exact m.support (by simpa [j] using e)
    · exact n.support j

end Ready

/-- A movable bill line. -/
structure SlipLine (i : Issue) (R : Grade.Reel i.y) (r : ℝ) (v : Field) : Prop where
  soft : Soft i R r v
  symm (a x) : (v a x).IsSymm
  moves : Moves i v

namespace SlipLine

variable [RawTheory] {v w : Field}

omit [E.Size]

theorem zero : SlipLine i R r 0 where
  soft := ⟨UniformZ.of_const 0, fun _ _ _ _ _ => .const _⟩
  symm _ _ := Matrix.isSymm_zero
  moves _ _ _ _ _ := (Iso.mat_zero _).symm

theorem add (m : SlipLine i R r v) (n : SlipLine i R r w) : SlipLine i R r (v+w) where
  symm _ _ := (m.symm ..).add (n.symm ..)
  soft := ⟨m.soft.1.add n.soft.1, fun _ x _ _ y => (m.soft.2 x y).add (n.soft.2 x y)⟩
  moves _ _ _ d x := by simp [m.moves d, n.moves d, Iso.mat_add]

private theorem linear (m : SlipLine i R r v) (f : KM →ₗ[K] KM)
    (sym : ∀ b, Matrix.IsSymm b → (f b).IsSymm)
    (rotate : ∀ (φ : Iso) b, f (φ.mat b) = φ.mat (f b)) :
    SlipLine i R r (fun a x => f (v a x)) where
  soft := ⟨m.soft.1.linear f, fun _ x _ _ y => (m.soft.2 x y).linear f⟩
  symm _ _ := sym _ (m.symm ..)
  moves _ _ _ d x := by dsimp; rw [m.moves d x, rotate]

theorem smul (m : SlipLine i R r v) (c : KC) : SlipLine i R r (c • v) :=
  m.linear (c • LinearMap.id) (fun _ h => h.smul c) (fun φ b => (φ.mat_smul b c).symm)

theorem mirror (m : SlipLine i R r v) : SlipLine i R r (star v) := by
  rw [show star v = fun a x => Map.real.mat (v a x) from
    funext fun a => funext fun x => (real_mat (m.symm a x)).symm]
  refine m.linear Map.real.mat.toLinearMap ?_ ?_
  · intro b s
    change (Map.real.mat b).IsSymm
    rw [real_mat s]; exact s.conjTranspose
  · intro φ b
    change Map.real.mat _ = φ.mat (Map.real.mat b)
    rw [Map.mat_apply, Map.mat_apply, Map.iso_real, Iso.mat_ident, Iso.mat_ident, Map.scalar_map_mat]

omit [RawTheory] in
theorem fit (m : SlipLine i R r v) (real : star v = v) : Fit i R r v where
  symm := m.symm
  real a x j k := by
    have e : star (v a x k j) = v a x j k :=
      congrArg (fun g : Field => g a x j k) real
    rwa [(m.symm a x).apply j k] at e
  deck d := moves_iff.mp m.moves d
  width := m.soft.1
  active := m.soft.2

end SlipLine

omit [E.Size] in
theorem edit_zero [RawTheory] {a : ℝ} : Edit i R r a 0 :=
  ⟨SlipLine.zero.fit (star_zero _), Price.zero, fun n => (n rfl).elim⟩

/-- A rate on the phase component of a bill. -/
abbrev Ray (p : Tent i) (u : ℝ) (j : Air → OH) :=
  ∀ a, Raw.PriceOn p.oracle.Ω u (j a)

variable {d : Dose} {optic : Bool}

/-- Error allowed on collecting a bill, after subtracting the bill. -/
structure Margin (p : Tent i) (d : Dose) (optic : Bool) (w : Invoice) : Prop where
  energy : Price (d.q+2000*buffer i.y) w.1
  ray : p.Ray (d.q-2*media i.y) w.2
  optical : optic → (p.shop d.r).Cost (d.q+200*media i.y) w

/-- A movable and collectable invoice. -/
structure Bought (p : Tent i) (z : Slip) (R : Grade.Reel i.y) (d : Dose) (optic : Bool)
    (w : Invoice) : Prop where
  line : SlipLine i R d.r w.1
  price : Price (d.q-2*buffer i.y) w.1
  ray : p.Ray (d.q-2*media i.y) w.2
  edit {x : File i.y} : p.clinic.Patient z R d.r x → ∃ y, p.clinic.Change R d.r d.a y ∧
    p.Margin d optic (p.cost (x+y) - p.cost x - plus w)

theorem Margin.add {u v} (h : p.Margin d optic u) (k : p.Margin d optic v) :
    p.Margin d optic (u+v) :=
  ⟨h.energy.add k.energy, fun a => (h.ray a).add (k.ray a),
    fun o => ⟨(h.optical o).eff.add (k.optical o).eff,
      fun a => ((h.optical o).ray a).add ((k.optical o).ray a)⟩⟩

theorem Margin.total {u v} (h : p.Margin d optic (u - plus v)) (k : Bought p z R d optic v) :
    p.Ray (d.q-2*media i.y) u.2 := by
  rw [← sub_add_cancel u (plus v)]
  exact fun a => (h.ray a).add ((k.ray a).add (fun x hx => (k.ray a x hx).conj))

namespace Ready

variable (h : p.Ready z R d.r)
include h

variable [RawTheory]

theorem nil : Bought p z R d optic 0 where
  line := SlipLine.zero
  price := Price.zero
  ray _ := Raw.PriceOn.zero
  edit _ := by
    refine ⟨0, ⟨edit_zero, h.zero, Price.zero, fun n => (n rfl).elim⟩, ?_⟩
    simp only [plus, star_zero, add_zero, sub_self]
    exact ⟨Price.zero, fun _ => .zero, fun _ => ⟨Price.zero, fun _ => .zero⟩⟩

theorem sum {u v} (m : Bought p z R d optic u) (n : Bought p z R d optic v) :
    Bought p z R d optic (u+v) where
  line := m.line.add n.line
  price := m.price.add n.price
  ray a := (m.ray a).add (n.ray a)
  edit {x} g := by
    obtain ⟨a, r, s⟩ := m.edit g
    obtain ⟨b, t, w⟩ := n.edit (h.act g r)
    refine ⟨a+b, h.combine r t, ?_⟩
    rw [← add_assoc, show plus (u+v) = plus u + plus v by simp only [plus, star_add]; abel,
      ← sub_add_sub_cancel _ (p.cost (x+a)) (p.cost x), add_comm (plus u), add_sub_add_comm]
    exact w.add s

/-! ### Metric invoices -/

variable [BoilerTheory]

omit h [E.Size] [RawTheory] [BoilerTheory] in
theorem reserve : 10^6*buffer i.y ≤ media i.y := by xpay i.y.pos []

/-- Estimate on the change in cost with the differential subtracted from
the energy bill (no approximation claimed for the optical bill). -/
private theorem metric_margin {x y : File i.y}
    (m : p.clinic.Patient z R d.r x) (n : p.clinic.Patient z R d.r y)
    (e : y.2 = x.2) (c : Price (d.q-buffer i.y) (y.1-x.1)) :
    p.Margin d false (p.cost y - p.cost x - (due p.oracle (y.1-x.1), 0)) := by
  have b : Price _ (p.fuel y - p.fuel x) := ⟨c, by simp [fuel, e]⟩
  have l := h.lit .full
  have stable := l.stability (h.sale n).1.1 (h.sale m).1.1 b
  have refund := l.rebate (h.sale n).1.1 (h.sale m).1.1 b
  refine ⟨fun a => ?_, fun a => ?_, by simp⟩
  · have dkt := h.docket a (h.ready n.gauge a .full).width (h.ready m.gauge a .full).width
      (show 100*p.oracle.w < Therapy.distance z by linarith only [h.fee, h.capacity, h.valid.pos])
      (n.gauge.close.apply a) (m.gauge.close.apply a) (c.apply a)
    change Price _ ((p.cost y).1 a - (p.cost x).1 a - _)
    rw [← sub_add_sub_cancel _ (Raw.E p.oracle.Λ (y.1 a) - Raw.E p.oracle.Λ (x.1 a)), sub_sub_sub_comm]
    refine ((refund.apply a).mono ?_).add (dkt.mono ?_)
    · change _ ≤ _ + p.oracle.base - _
      linarith only [h.fee, h.base_floor, h.valid.pos]
    · linarith only [h.fee, h.capacity, h.valid.pos]
  · change Raw.PriceOn _ _ ((p.cost y).2 a - (p.cost x).2 a - 0)
    rw [sub_zero]
    refine (stable.J a).mono ?_
    linarith only [h.fee, h.valid.pos, reserve (i := i)]

omit h [E.Size] [RawTheory] [BoilerTheory] in
theorem enough (s : Settings i z d) :
    premium i.y ≤ d.q-buffer i.y := by
  rw [le_sub_iff_add_le]; exact le_trans (by xpay i.y.pos []) s.min

variable (s : Settings i z d)
include s

omit [BoilerTheory] in
private theorem tests {v} (m : SlipLine i R d.r v)
    (c : Price (d.q-buffer i.y) v) : Tariff.Test p.oracle v where
  symm := m.symm
  width a := by
    rw [h.width]
    exact m.soft.1.freeze a
  price := c.mono (le_trans (by
    linarith only [h.capacity, h.rates.distance, h.fee, h.valid.pos]) (enough s))

variable [AfterTheory] [Cal.ZoomTheory]

theorem metric {v} (m : SlipLine i R d.r v)
    (c : Price (d.q-buffer i.y) v)
    (u : ∀ a x, v a x ≠ 0 → x ∈ hot i R d.r d.a) :
    Bought p z R d false (due p.oracle v, 0) := by
  have t := h.tests s m c
  refine ⟨⟨?_, h.due_symm t, moves_iff.mpr (fun _ _ _ e =>
      h.due_dance t e (moves_iff.mp m.moves e))⟩,
    ?_, fun _ => .zero, ?_⟩
  · refine (h.met (due p.oracle v)).mp ?_
    have hv := (h.lit .bare).warm.has_driver
      (y := fun a => inert (v a)) (p := d.q-buffer i.y) (h.enter .bare)
      ((h.met _).mpr m.soft) (fun a x => m.symm _ _) (fun a x => c a x.2)
    exact hv
  · intro a x
    exact (Raw.L_price (h.valid.patch a x) h.valid.lambda ((t.width a).hol x)
      (fun y _ => c a y)).mono (by linarith only [h.fee, h.valid.pos])
  · intro x k
    have cost := c.add (price_star c)
    have fl := (m.add m.mirror).fit (by rw [star_add, star_star, add_comm])
    have cg : p.clinic.Change R d.r d.a (plus v, 0) := by
      refine ⟨⟨fl, cost.mono (enough s), ?_⟩, h.zero, Price.zero, fun n => (n rfl).elim⟩
      intro a y ne
      exact u a y (fun e => ne (by simp [plus, e]))
    refine ⟨_, cg, ?_⟩
    have jump : (x + (plus v, 0)).1 - x.1 = plus v := add_sub_cancel_left _ _
    have l := h.metric_margin k (h.act k cg) (add_zero _)
      (jump.symm ▸ cost)
    rw [jump, h.due_plus t (h.tests s m.mirror (price_star c))] at l
    rw [show plus (due p.oracle v, (0 : Air → OH)) = (plus (due p.oracle v), 0) from
      Prod.ext rfl (by simp [plus])]
    exact l

end Ready

/-! ### Honored ticket invoices -/

variable {n : ℕ}

/-- The additional conditions needed on a ticket for honoring.
The edit authorization is called only if all price conditions hold. -/
structure Eligible (p : Tent i) (R : Grade.Reel i.y) (d : Dose)
    (g : Ticket i.menu n) (y : SkyYard i.menu) (h : Hue i.menu) (J : SkyInk) : Prop where
  silent : Stock.Silent (p.base - Stock.packet y i.post i.parity)
  planted : g.Planted y i.post h J
  usable (j) : (p.shop d.r).Usable (g.seed y i.post h J j)
  played (j) : Played i (g.seed y i.post h J j)
  edit (b : KC) : Price (premium i.y) (plus (b • g.seed y i.post h J g.mark)) →
    p.mark d.r (plus (b • g.seed y i.post h J g.mark))
  support (a θ x) : g.seed y i.post h J g.mark a (θ, x) ≠ 0 → x ∈ hot i R d.r d.a

namespace Eligible
variable [RawTheory] [Axis.Theory]
variable (t : p.Ready z R d.r) (s : Settings i z d)
variable {g : Ticket i.menu n} {y h J} (m : Eligible p R d g y h J)
include t s m

private theorem issue {b : KC} (c : Price (d.q-buffer i.y/2) b) :
    p.clinic.Change R d.r d.a
      ((p.shop d.r).edit n (g.seed y i.post h J g.mark) b) := by
  have fee := (t.music.amp.pow (n-1)).inv.price
  have unit := (c.mul fee).smul (m.usable g.mark).price
  have pos : 0 ≤ leaf i := by
    change 0 ≤ i.y.f*Spice.leaf i.y.page; xpay i.y.pos []
  have hn : n ≤ 24 := by cases g <;> omega
  have cash : premium i.y + buffer i.y + 24*leaf i ≤ d.q := by
    refine le_trans ?_ s.min
    change _ + 24*(i.y.f*Spice.leaf i.y.page) ≤ _
    xpay i.y.pos []
  have cost := (unit.add (price_star unit)).mono (q := premium i.y) (by
    have hr := mul_le_mul_of_nonneg_right
      (show ((n-1 : ℕ) : ℝ) ≤ 24 from by exact_mod_cast (show n-1 ≤ 24 by omega)) pos
    change _ ≤ _ + -(_*leaf i) + -(buffer i.y/100000)
    linarith only [buffer_nonneg i.y, cash, hr])
  rw [Shop.edit, div_eq_mul_inv]
  refine ⟨edit_zero, m.edit _ cost, cost, fun {a θ x} e => m.support a θ x fun k => e ?_⟩
  simp [plus, k]

theorem buy {v} (hv : (p.shop d.r).Honors (g.seed y i.post h J) g.mark v)
    {b : KC} (c : Price (d.q-buffer i.y/2) b) :
    Bought p z R d optic (b • v) := by
  have cash := Ready.reserve (i := i)
  have bp := buffer_nonneg i.y
  have line : SlipLine i R d.r v.1 :=
    ⟨(t.met _).mp hv.met, hv.symm, t.music.moves m.usable m.played hv⟩
  refine ⟨line.smul b, (c.smul hv.cost.eff).mono ?_,
    fun a x hx => (c.smul (hv.cost.ray a x hx)).mono ?_, ?_⟩
  · change _ ≤ _ + -(buffer i.y/4); linarith only [bp]
  · change _ ≤ _ + -(buffer i.y/4); linarith only [bp, cash]
  intro x k
  have hq : 1000*(p.shop d.r).L ≤ d.q :=
    le_trans (by
      change 1000*(i.y.f*Spice.leaf i.y.page) ≤ _
      xpay i.y.pos []) s.min
  have offers {u} (n : p.clinic.Change R d.r d.a u) :
      (p.shop d.r).Sale (p.fuel x + u) :=
    p.fuel_add x u ▸ (t.sale (t.act k n)).1
  have w := issue t s m c
  have w' := issue t s m (b := KC.I*b) ((Price.I.mul c).mono (zero_add _).ge)
  have buyer := Stock.buyer t.music.toOpen (t.stocked m.silent k) m.planted m.usable
  have fresh := hv.fresh (p.fuel x) b d.q hq c buyer (t.sale k).1 (offers w) (offers w')
  rw [← fuel_add] at fresh
  refine ⟨_, w, ?_⟩
  refine ⟨fresh.eff.mono ?_, fun a => (fresh.ray a).mono ?_,
    fun _ => ⟨fresh.eff.mono ?_, fun a => (fresh.ray a).mono ?_⟩⟩
  all_goals
    change _ ≤ d.q + 1000*media i.y
    linarith only [bp, cash]

end Eligible
end Tent

end

section

open E.Engine Keyway ZoomCalc

/-! ## Balcony

Consider a booth using a particular Rig/dock. Relate solo modes to
the dock's plan, and suppose the joint surface projects onto a growing
surface in the yard at the solo frequencies. -/

variable [Request] [Design] [Forecast] [Zoom] [E.Size] {m : Menu}

structure Balcony (b : Booth m) (d : Dock (Fin (dim m))) : Prop where
  plan (a) : b.hearth.plan a = d.plan
  ops (a) : b.stove.ops a = d.ops .full
  safe : d.Safe
  sector : ∃ (g e : Dock (Fin (dim m))) (p : _), d = g.merge e p ∧ g.plan = b.skin.plan ∧ g.Pair e p
  free : b.y.fixed = none
  law : b.y.Law
  project {f} : b.hearth.space f → ∃ s, b.y.Grows s ∧
    ∀ k, CartInt k → Soloist k → ∀ a x,
      Clock.mode (fun z => f (a, z)) k x = Clock.mode s k (a, x)

namespace Balcony

variable {b : Booth m} {d} (h : Balcony b d)
include h

theorem link {k} (s : b.SoloMode k) :
    d.plan.Has k ∧ b.skin.window k ∈ d.plan.windows k ∧
    d.plan.face k = b.skin.plan.face k := by
  obtain ⟨g, e, p, rfl, id, pair⟩ := h.sector
  have t : g.plan.Has k := id.symm ▸ (show b.skin.plan.Has k from ⟨s.int, s.legal⟩)
  refine ⟨Dock.merge_has.mpr (.inl t), ?_⟩
  simp only [Dock.merge, pair.left k t, ite_true, id]
  exact ⟨Set.mem_singleton _, trivial⟩

theorem extra {f} (m : d.plan.extra f) : b.skin.plan.extra f := by
  obtain ⟨g, e, p, rfl, id, -⟩ := h.sector
  rw [← id]; exact m.1

theorem ne {k} (s : b.SoloMode k) : k ≠ 0 := by
  rintro rfl
  exact h.safe.dc (h.link s).1.2

theorem sliced {y} {k} (m : b.hearth.Wave y) (s : b.SoloMode k) (a) :
    (b.skin.window k).Sliced (Clock.mode (y a) k) := by
  have r := m.sliced a
  rw [h.plan] at r
  exact r k (h.link s).1 _ (h.link s).2.1

variable [FourierTheory]

private theorem osc {k} (s : b.SoloMode k) (f : MP (Fin (dim m))) :
    Clock.mode (Clock.osc f) k = Clock.mode f k := by
  funext x
  rw [Clock.osc, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply, Clock.mode_apply (inert _)]
  simp only [inert, fourierCoeffZ_const _ s.int, ite_eq_right (h.ne s), sub_zero]

variable (o : b.Open)
include o

theorem answers [Axis.Theory] [ClockTheory] {u y F k}
    (f : b.hearth.Feedback b.stove u y F) (s : b.SoloMode k) (a) :
    (b.skin.window k).Answers (Clock.mode (y a) k) (Clock.mode (F a) k)
      (Clock.mode (y a) k - Clock.mode (u a) k) := by
  have y_ok := (o.lit .bare).wave_fine f.wave a
  have F_ok := (o.lit .bare).fine f.has a
  rw [h.plan] at y_ok F_ok
  have c := h.safe.calibrated.response
    (Axis.Theory.fineM_basic y_ok)
    (Axis.Theory.fineM_basic F_ok) (h.link s).1 (h.link s).2.1
  have k := f.fixed a
  rw [h.ops, h.safe.ops_full, add_sub_assoc] at k
  rwa [h.osc s, ← sub_eq_iff_eq_add'.mpr k, Clock.mode_sub] at c

theorem prim {f} (v : b.hearth.space f) (a) : b.Prim a (fun z => f (a, z)) := by
  let F (a : Air) : MP (Fin (dim m)) := fun z => Matrix.of fun _ _ => f (a, z)
  have t := (o.lit .bare).fine (y := F) (fun _ _ => v) a 0 0
  rw [h.plan] at t
  let g := fun z => Clock.osc (F a) z 0 0
  let e := fun z => f (a, z)
  have per : Clock.Periodic e := by
    intro x θ j i
    exact sub_left_inj (a := Clock.mean (F a) x 0 0) |>.mp (t.band.periodic x θ j i)
  have same (k) (s : b.SoloMode k) : Clock.mode e k = Clock.mode g k := by
    funext x
    calc
      _ = Clock.mode (F a) k x 0 0 := by rw [Clock.mode_entry]; rfl
      _ = _ := by rw [← h.osc s (F a), Clock.mode_entry]
  obtain ⟨p, u, vv⟩ := h.project v
  refine ⟨per, ?_, ?_, ?_, ?_⟩
  · intro k i solo ne nz
    obtain ⟨x, n⟩ := Function.ne_iff.mp nz
    rw [vv k i solo] at n
    exact (h.law.range u k i ne a x n).1.2
  · intro k s
    rw [same k s, Axis.Plan.OnFace, ← (h.link s).2.2]
    exact t.face k (h.link s).1
  · intro k s
    rw [same k s]
    exact h.extra t.extra k s.int s.legal
  · intro h' k θ r i solo x w _ nz
    have eq := Yard.slice_multiply h' (f := p) (x := (a, x))
      (g := e) (y := x) (c := 1)
      (LiftsOn.pair LiftsOn.id (.const _) |>.post u.lifts)
      (u.periodic _)
      ((LiftsOn.pair (.const a) (.pair .id (.const x))).post ((o.lit .bare).full.width v).lifts)
      (per x) i (by
        intro j ij kj
        rw [one_mul]
        refine vv j ij (fun l => ?_) a x
        simpa [kj, Yard.trim, Yard.clock] using solo l) θ
    rw [one_mul] at eq
    rw [eq] at nz
    simpa only [Yard.Orbit, h.free, Option.getD] using u.sat _ _ i θ _ _ nz _ w

end Balcony

theorem solo_eh [E.Place.Socket] {k : Spool m} (h : Soloist k) : eh k = 0 := by
  rw [← eh_zero, eh, eh]
  exact congrArg _ (funext fun _ => h _)

/-! ## Era dances -/

open Therapy Rotate E.Place

abbrev book (i : Issue) := Book.openSet i.y i.h

variable {i : Issue}

omit [E.Size] in
theorem pace_iff {a b φ} : pace i a b φ ↔ E.Engine.Dance (book i) a b φ := by
  constructor
  · rintro ⟨d, eq, (m | m)⟩ <;> have : a-b = d := by rw [eq, add_sub_cancel_right]
    · exact .beat (this.symm ▸ m.1) m.2
    · exact .rest (this.symm ▸ m.1) (this.symm ▸ m.2)
  · intro h
    refine ⟨a-b, (sub_add_cancel ..).symm, ?_⟩
    cases h with
    | beat h k => exact .inl ⟨h, k⟩
    | rest h k => exact .inr ⟨h, k⟩

omit [E.Size] in
theorem flows {v} : Moves i v ↔ (book i).Flowing v := by
  constructor
  · intro m a b φ d
    exact dance_iff.mp (moves_iff.mp m (pace_iff.mpr d))
  · intro m
    exact moves_iff.mpr (fun _ _ _ d => dance_iff.mpr (m (pace_iff.mp d)))

theorem moving {w : Seed i.y} : Played i w ↔ (book i).Moving w := by
  constructor
  · rintro m a b φ d θ _ rfl x _
    exact (m (pace_iff.mpr d) θ x).trans (mat_turn ..).symm
  · intro m a b φ d θ x
    rw [← mat_turn]
    exact m (pace_iff.mp d) rfl (Set.mem_univ _)

/-! ## Handling planted tickets -/

open Lyre

theorem touched {y : SkyYard m} {p} {e : Leaf m} {J : SkyInk}
    (sent : y.Planted p e J)
    (lt : ∀ a, Attached (y.b.wing e.hue) a → y.b.Lit e.hue a)
    {σ θ x} (w : y.seed p e J (θ, σ, x) ≠ 0) :
    x ∈ y.patch e.hue ∧ ∃ a v, y.Witness e.hue x a ∧
      y.tint e.hue a ≠ 0 ∧ |v| ≤ 2 ∧ J σ a.1 v ≠ 0 := by
  have k := sent.support _ _ _ w
  obtain ⟨a, h, rfl⟩ := k.2.2
  rw [sent.lit _ _ _ (lt _ h), Yard.pixel, Yard.brace] at w
  have q : y.flag p e J θ σ a ≠ 0 := by intro t; rw [t, zero_smul] at w; exact w rfl
  have u : y.tint e.hue a ≠ 0 := by intro t; rw [t] at w; simp at w
  simp only [Yard.flag, Post.badge, KC.ofK_mul, mul_ne_zero_iff] at q
  refine ⟨k, a, _, ⟨h, rfl⟩, u, ?_, q.1.1.2⟩
  exact (Post.paint_on (fun t => q.1.1.1.2 (by rw [t, KC.ofK_zero]))).le

omit [Request] [Design] [Forecast] [E.Size] in
theorem star_mat (φ : Iso) (x : KM) :
    φ.mat (star x) = star (φ.mat x) := by
  have star_eq (x : KM) : star x = x.transpose.map Map.real.scalar := by
    ext j k : 1
    rw [Matrix.star_apply, Matrix.map_apply, Matrix.transpose_apply, Map.scalar_real]
    rfl
  rw [star_eq, star_eq (φ.mat x), ← φ.mat_transpose, Map.scalar_map_mat]

omit [E.Size] in
theorem Played.flip {ι : Type} {v : Air → MP ι} (h : Played i v) :
    Played i (star v) :=
  fun _ _ φ d θ x => by rw [Pi.star_apply, Pi.star_apply, h d, ← star_mat]; rfl

omit [E.Size] in
theorem Played.step {ι : Type} {v : Air → MP ι} (h : Played i v) (b : KC) :
    Played i (plus (b • v)) :=
  fun _ _ φ d θ x => by simp only [plus, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
    h d, φ.mat_add, star_mat, φ.mat_smul]

/-! ## Venue eligibility -/

open Campaign Geo

omit [E.Size]

theorem Tariff.venue_soft [Camera] [RawTheory] {z r R q}
    (t : Tariff i z r) (l : Landing i R) (w : (Season.active q).Valid) :
    Tent.Soft i R q r.venue := by
  refine ⟨t.venue_width.mono (by xpay i.y.pos []), ?_⟩
  intro s m a p probe
  have u := (l.flight.ladder w).plan m
  have k : PoseSafe i.y p :=
    ⟨u.pose probe, Fuzzy.trans_right (u.field probe.zone) (by
      have g : 0 < 2*i.y.nextDial.Hdiam := (ranges i.y).top_pos
      linarith only [g])⟩
  exact fun j k' => t.arc_cue (t.venue .bare j k') k a

end

/-!
# Booth: the active clinic

Selling fuel changes with a G+E office, and reading the jet.
-/

section

open ZoomCalc E E.Engine Geo Therapy

variable [Request] [Design] [Forecast] [Zoom]

/-- Albums used in the pursuit. -/
abbrev projector [Camera] (i : Issue) := Keyway.exhibit i

variable [E.Size] [Place.Socket]

/-- Start with `id` and the baton. Act at active stances. -/
def tent (i : Issue) (o : Engine.Office (book i)) (id : Seed i.y) : Tent i where
  stove := o.rig.furnace .full
  hearth r := o.idle (.active r)
  base := o.base id
  mark r := o.Mark (.active r)

/-- Clinic for G+E at idle. -/
abbrev clinic (i : Issue) (o : Engine.Office (book i)) (id : Seed i.y) : Clinic i :=
  (tent i o id).clinic

end

section

open Therapy Campaign ZoomCalc E E.Engine Geo
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [E.Size]

namespace Tent

variable {i : Issue} (p : Tent i)

/-- Reading on pocket probes, for the normalized slit. -/
def Scans (i : Issue) (R : Reel i.y) (r : ℝ) (F : Air → OH) : Prop :=
  ∀ ⦃s⦄, s ∈ Wx.active i.y (R.down r) → ∀ ⦃a x⦄, Wx.Probe i.ann s a x →
    Set.MapsTo x delta (arena i R).zone →
    ∀ v, Arc v →
    (∀ t ∈ delta, Ark.Plain i.y (v t) ∧ Ark.Slant i.y i.ann (x t) (v t)) →
    Arc (fun t => F (a t) (i.ann.pocketChart (x t), v t))

/-- Stance-specific terms we need for the jet. -/
structure Visible (z : Slip) (R : Reel i.y) (r : ℝ) : Prop
    extends p.Ready z R r where
  arc {F : Air → OH} : (p.hearth r).Nice p.stove (fun a => inert (F a)) →
    Scans i R r F
  lifts {F : Air → OH} : (p.hearth r).Nice p.stove (fun a => inert (F a)) →
    LiftsOn (Function.uncurry F) (Set.univ ×ˢ p.oracle.Ω)
  real {x} : p.clinic.Patient z R r x → (p.clinic.out x).Real p.oracle.Ω
  moves {x} : p.clinic.Patient z R r x → Output.Moves (book i) (p.clinic.out x) p.oracle.Ω
  accurate {x} : p.clinic.Patient z R r x →
    (p.clinic.out x).Close p.oracle.Ω (Grade.crude i.y) (Output.base i.h.lam x.1)

variable {p} {z : Slip} {R : Reel i.y} {r : ℝ} {x : File i.y}

namespace Ready

variable (h : p.Ready z R r)
include h
variable [BoilerTheory] (m : p.clinic.Patient z R r x)
include m

theorem ticket : (p.hearth r).Ticket p.stove .full (p.fuel x) (p.clinic.out x) :=
  (h.lit .full).ticket (h.sale m).1.1

end Ready

/-! ## The jet through the window -/

open Set

variable [Camera]

abbrev Framed (i : Issue) :=
  ∀ x ∈ hall i, Price 0 (i.ann.gCart x)

variable (l : Landing i R)
include l

omit [E.Size] in
theorem setting [StaffTheory] (d : Framed i) {v} (m : v ∈ (arena i R).zone) :
    Ark.Setting i.ann v :=
  ⟨(StaffTheory.line l.regular).staff (l.band m) _, d _ (l.sees m)⟩

theorem Visible.focus [StaffTheory] [ArcTheory] [F.PouchTheory] [Ark.RootTheorem]
    [BoilerTheory] {u} (d : Framed i) (h : p.Visible z R (number u))
    (m : p.clinic.Patient z R (number u) x) :
    (l.window u).Reg (p.clinic.measure x) := by
  have line := StaffTheory.line l.regular
  have nice := (h.ticket m).graded.J
  constructor
  · have wide : WideZ (arena i R).zone :=
      ⟨_, fun _ mv => (l.broad_patch _ _).trans
        (l.patch_subset mv (l.last (u := u) _))⟩
    refine Ark.note_liftsOn (u := Prod.snd)
      (f := fun z v => (p.clinic.out x).J z.1 (i.ann.pocketChart z.2, v))
      (fun _ hz => setting l d hz.2)
      ((line.lifts wide (fun _ => l.band) _).comp (.snd .id) (fun _ hz => hz.2)) ?_
    intro v hv q
    exact (h.lifts nice).comp
      (.pair (.fst .id) (.pair (l.adapted (u := u) l.rates.chart.toAdapted).lifts hv))
      (fun z hz => ⟨trivial, h.plain (q z hz) _⟩)
  · rintro _ ⟨q, hq, b, j, lit, rfl⟩ g ag gh
    let a t := (g t).1
    let w t := (g t).2
    have m' : MapsTo w delta (arena i R).zone :=
      fun _ ht => l.patch_subset hq lit (gh ht).2
    have probe := l.probe hq lit (a := a) (q := w) (b := b) ag.fst ag.snd
      (fun _ ht => (gh ht).1) (fun _ ht => (gh ht).2)
    refine Ark.note_arc (u := w)
      (f := fun t v => (p.clinic.out x).J (a t) (i.ann.pocketChart (w t), v))
      (fun _ ht => setting l d (m' ht)) ?_ ?_
    · exact line.hol (l.band hq) _ ag.snd (fun _ ht =>
        ⟨(show (1e3 : ℝ) = 1000 by norm_num) ▸ l.prep.patch l.toGood hq j (gh ht).2, l.band (m' ht)⟩)
    · intro v av vw
      exact h.arc nice ⟨j, rfl⟩ probe m' v av (fun _ ht =>
        ⟨(vw _ ht).plain (setting l d (m' ht)), vw _ ht⟩)
  · intro a b e j v hv
    obtain ⟨φ, dφ, spin⟩ := l.spin j
    change Spin i.ann φ e at spin
    refine Eq.symm (Ark.note_change (setting l d hv)
      (setting l d ((l.window u).move j hv)) (A := φ.m) ?_ ?_)
    · rw [spin.axis (l.band hv), ← mul_assoc, φ.orth, one_mul]
    · intro q hq _
      rw [spin.pos (l.band hv)]
      exact ((h.moves m).J (pace_iff.mp dφ) _ (h.plain hq _)).symm

theorem clear_view [StaffTheory] [ArcTheory] [F.PouchTheory] [Ark.RootTheorem]
    [BoilerTheory] [RawTheory]
    (d : Framed i) (h : ∀ u, p.Visible z R (number u)) :
    p.clinic.ClearView z R l where
  focus := fun {u _} m => (h u).focus l d m
  real := by
    intro u x m a v hv k
    have a' : Ark.RealOn i.y (fun q => (p.clinic.out x).J a (i.ann.pocketChart v, q)) := by
      intro q hq
      have e := congrArg KC.im (((h u).real m).J a _ ((h u).plain hq (i.ann.pocketChart v)))
      rw [KC.conj_im] at e
      exact neg_eq_self.mp e
    exact KC.ext (KC.conj_re _) ((KC.conj_im _).trans
      (neg_eq_self.mpr (a'.im_note (setting l d hv) k)))
  compare := by
    intro u x y m n a v hv q e k
    have hx := (h u).tone m.gauge l.layout a (((h u).accurate m).J a) hv
    have hy := (h u).tone n.gauge l.layout a (((h u).accurate n).J a) hv
    obtain ⟨g, g'⟩ := hx.pair hy (setting l d hv) (by xpay i.y.pos []) e
    exact ⟨(g k).mono (sub_le_sub_left (by xpay i.y.pos []) _),
      (g' k).mono (by rw [add_sub_assoc]; exact add_le_add le_rfl (by xpay i.y.pos []))⟩

end Tent

/-! ## Clinic promises from a well-furnished parlor -/

section
open E.Place
variable [Socket] [Camera]

abbrev room (i : Issue) := Engine.Office (book i)
abbrev stove (i : Issue) (o : room i) := o.rig.furnace .full
abbrev hearth (i : Issue) (o : room i) (r : ℝ) := o.idle (.active r)

variable (i : Issue) (o : room i)

/-- Total seed warranty used. -/
structure Premium (r : ℝ) (g : Field) (v : Seed i.y) : Prop where
  paid : (hearth i o r).Paid (stove i o) .full (g, v)
  clear : o.Clear v
  moving : (book i).Moving v
  real (a z j k) : star (v a z j k) = v a z j k
  price : Price (i.y.f*i.y.page.v 233.47) v

/-- Certificate at an active stance. -/
structure Parlor (z : Slip) (r : ℝ) : Prop extends Tariff i z o.oracle where
  pages : i.y.page.Next z.page
  rate : z.x = i.y.f
  landing : Landing i (projector i)
  season : (Season.active r).Valid
  climate : o.climate (.active r) = Wx.active i.y ((projector i).down r)
  cap : 24 ≤ (stove i o).cap
  lit (l) : (hearth i o r).Lit (stove i o) l
  met (v) : (hearth i o r).Met v ↔ Tent.Soft i (projector i) r v
  zero : o.Mark (.active r) 0
  add {v w} : o.Mark (.active r) v → o.Mark (.active r) w → o.Mark (.active r) (v+w)
  premium {id s g} : o.Identity id → o.Mark (.active r) s → o.Enters (.active r) g →
    Premium i o r g (o.total id s)
  exchange {l k k'} :
    (hearth i o r).Paid (stove i o) l k →
    (hearth i o r).Paid (stove i o) l k' →
    o.Exchange .full k.1 k.2 ((stove i o).solve l k) k'.1 k'.2 ((stove i o).solve l k')

variable {i o} {z : Slip} {id : Seed i.y} {r : ℝ}

namespace Parlor

variable (h : Parlor i o z r)
include h

variable [RawTheory]

theorem enters {g} (p : Gauge i z (projector i) o.oracle.venue r g) :
    o.Enters (.active r) g where
  ready a := h.ready p a _
  width := h.regular p
  test := h.climate.symm ▸ p.active

variable (c : o.Identity id) {x : File i.y}
variable (m : (clinic i o id).Patient z (projector i) r x)
include c m

theorem premium_at : Premium i o r x.1 (o.total id x.2) :=
  h.premium c m.mark (h.enters m.gauge)

theorem real : ((clinic i o id).out x).Real o.oracle.Ω :=
  let e := h.premium_at c m
  (h.exchange e.paid e.paid).real m.gauge.real e.real

theorem moves : Output.Moves (book i) ((clinic i o id).out x) o.oracle.Ω :=
  let e := h.premium_at c m
  (h.exchange e.paid e.paid).moves (flows.mp (moves_iff.mpr (fun _ _ _ => m.gauge.deck))) e.moving

variable [BoilerTheory]

theorem symm (a w) : (((clinic i o id).out x).eff a w).IsSymm := by
  have ht := (h.lit .full).ticket (h.premium_at c m).paid
  ext j k : 1
  rw [Matrix.transpose_apply]
  rw [Engine.Output.eff, Clock.mean_apply_apply, Clock.mean_apply_apply]
  refine Clock.mean_congr (fun θ => ?_)
  change ((stove i o).solve .full (x.1, o.total id x.2)).F _ _ _ _ =
    ((stove i o).solve .full (x.1, o.total id x.2)).F _ _ _ _
  rw [Furnace.solve_F]
  exact h.valid.symm (ht.ready a θ) w |>.apply _ _

theorem sale :
    ((tent i o id).shop r).Sale ((tent i o id).fuel x) := by
  refine ⟨(h.premium_at c m).paid, ?_, (h.real c m).J⟩
  change star ((clinic i o id).out x).eff = _
  funext a w; ext j k : 1
  rw [Pi.star_apply, Pi.star_apply, Matrix.star_apply]
  exact ((h.real c m).eff ..).trans ((h.symm c m a w).apply ..)

omit m

theorem open_ready : (tent i o id).Ready z (projector i) r where
  toTariff := h.toTariff
  pages := h.pages
  rate := h.rate
  cap := h.cap
  lit := h.lit
  venue_met := (h.met _).mpr (h.venue_soft h.landing h.season)
  met := h.met
  zero := h.zero
  add := h.add
  sale m := ⟨h.sale c m, (h.premium_at c m).price⟩
  slide paid played :=
    flows.mpr ((h.exchange paid paid).moves
      (flows.mp (moves_iff.mpr (fun _ _ _ => h.venue_dance)))
      (moving.mp played)).eff

theorem fit (m : (clinic i o id).Patient z (projector i) r x) :
    Fit i (projector i) r ((clinic i o id).out x).eff where
  symm := h.symm c m
  real := (h.real c m).eff
  deck d := moves_iff.mp (flows.mpr (h.moves c m).eff) d
  active := ((h.met _).mp ((h.open_ready c).ticket m).graded.eff).2
  width := ((h.met _).mp ((h.open_ready c).ticket m).graded.eff).1

end Parlor

end
end

section

open ZoomCalc Head Geo Rotate E E.Place E.Engine Therapy Keyway
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size] [Socket] [Bank]

/-! ## Planting a ticket -/

abbrev stall (i : Issue) (o : room i) (r : ℝ) (g : Wharf i) :=
  (tent i o 0).booth r g.yard

/-- Active certificate also authorizing transactions in annular wave modes. -/
structure Port (i : Issue) (o : room i) (z : Slip) (r : ℝ) (g : Wharf i) : Prop
    extends Parlor i o z r where
  time_int : IntK i.y.time.inherited⁻¹
  time_pos : 0 < i.y.time.inherited
  wharf : g.Valid
  active : g.Active i.reel r
  balcony : Balcony (stall i o r g) o.rig.dock
  trace (a) : ((stove i o).dev a).M = 0
  baton (a) : o.baton a = i.parade g.e (a 0) (a 1)
  silent_id {id} : o.Identity id → Stock.Silent id
  stamp {y} : (∀ j k, g.Good (fun z => y z.1 z.2 j k)) →
    g.yard.Quiet (fun z => y z.2.1 (z.1, z.2.2)) → o.Stamp (.active r) y
  stamp_add {y y'} : o.Stamp (.active r) y → o.Stamp (.active r) y' → o.Stamp (.active r) (y+y')
  stamp_smul {y} : o.Stamp (.active r) y → ∀ c : KC, o.Stamp (.active r) (c • y)

variable {i : Issue} {o : room i} {z : Slip} {id : Seed i.y} {r : ℝ} {g : Wharf i}

namespace Port

variable (p : Port i o z r g)
include p

theorem silent (c : o.Identity id) :
    Stock.Silent ((tent i o id).base - Stock.packet g.yard i.post i.parity) := by
  have h : o.baton = Stock.packet g.yard i.post i.parity := by
    funext a v
    erw [p.baton, Issue.parade, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => i.pile_apply _ _ rfl rfl _ _)
  rw [← h]
  let b : Seed i.y := o.baton
  change Stock.Silent (id + b - b)
  rw [add_sub_cancel_right]
  exact p.silent_id c

theorem permit [Quay] : i.Permit (some g.e) g.yard :=
  ⟨p.wharf.scene.proper, rfl, p.wharf.fixed p.active.idle⟩

private theorem package [Quay] [Lyre.Theory] : ∃ a, g.skin.Package a := by
  obtain ⟨_, q, k, f, s⟩ := p.wharf.scene.proper.setting
  exact ⟨_, Lyre.Theory.furnish q k f s⟩

theorem agency [RawTheory] [BoilerTheory] [Quay] [Lyre.Theory] [FourierTheory]
    [ClockTheory] [Axis.Theory] (c : o.Identity id) :
    (stall i o r g).Agency := by
  have d : (stall i o r g).Open := (p.open_ready c).music.toOpen
  obtain ⟨_, pkg⟩ := p.package
  refine ⟨d, pkg.issued, p.trace, p.balcony.prim d, ?_, p.balcony.sliced, p.balcony.answers d⟩
  intro l k k' u _ paid paid' e e'
  have P (a) := (p.exchange paid' paid).parallel (a' := a) (k := u) .univ .univ
    (.inl rfl) (fun _ _ => congrFun (congrFun e.symm _) _) (fun _ _ _ => (e' ..).symm)
  exact ⟨fun a _ _ => ((P a).y _ _ trivial).symm,
    fun a _ _ => ((P a).F _ _ trivial).symm,
    fun a _ _ m => ((P a).H _ _ m trivial).symm,
    fun _ a _ _ m => ((P a).G _ _ _ m trivial).symm,
    funext fun a => funext fun _ => ((P a).eff _ trivial).symm,
    fun a _ m => ((P a).J _ m trivial).symm⟩

open Keyway.Wallet (link)

private theorem returns {a b φ} (d : pace i a b φ) :
    ∃ t u, φ = .az t u ∧ link i a b t u ∧ i.Returns t u (a 0) (a 1) (b 0) (b 1) := by
  cases pace_iff.mp d with
  | beat m e =>
    refine ⟨0, 0, e.trans Iso.az_zero.symm, .inl ⟨m, rfl, rfl⟩, ?_, ?_⟩
    · have r : Round i.y.time.inherited _ ((a-b) 2) ((a-b) 0) := m.round
      have h := (p.time_int.mul r.fast).neg
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ p.time_pos.ne', one_mul, ← neg_div,
        Pi.sub_apply, neg_sub] at h
      simpa only [zero_add] using h
    · change IntK ((book i).mz * _ / _)
      simpa only [← neg_div, ← mul_neg, Pi.sub_apply, neg_sub, zero_add] using m.spin.neg
  | rest m e =>
    refine ⟨_, _, e, .inr ⟨m, rfl, rfl⟩, ?_, ?_⟩ <;>
      simpa only [Pi.sub_apply, sub_add_cancel, sub_self, mul_zero, zero_div] using IntK.zero

abbrev plant (g : Wharf i) (e : Leaf i.menu) (J : SkyInk) : Seed i.y :=
  fun a z => g.yard.seed i.post e J (z.1, a, z.2)

/-- Send with price and deck rule. -/
structure Label (g : Wharf i) (e : Leaf i.menu) (J : SkyInk) : Prop where
  send : g.Send e J
  price (a l v) : |v| ≤ 2 → Price (-(buffer i.y/1000000)) (J a l v)
  slide {a b t u} : link i a b t u → ∀ x ∈ g.yard.patch e.hue, ∀ l,
    g.yard.Witness e.hue x l → ∀ v, |v| ≤ 2 →
      J b (i.sent t u e.hue l.1) v = J a l.1 v

variable [Quay] [Sprig] [Bridge] [Marker]

/-- Properties of a positive leg. -/
structure Petal (i : Issue) (o : room i) (r : ℝ) (v : Seed i.y) : Prop where
  symm (a z) : (v a z).IsSymm
  stamped : o.Stamp (.active r) v
  mirror : o.Stamp (.active r) (star v)
  played : Played i v
  price : Price (-(buffer i.y/100000)) v

theorem sprig {e J} (m : Label g e J) :
    g.yard.Planted i.post e J ∧ Petal i o r (plant g e J) := by
  have j := p.wharf.scene.send p.active.idle m.send
  have k := Sprig.planted p.permit.proper j
  obtain ⟨ok, ok'⟩ := p.wharf.certified.marker p.active.idle m.send
  have w := p.wharf.credible.warranty p.wharf.usage
  refine ⟨k, fun _ _ => k.symm _, p.stamp ok k.quiet, p.stamp ok' ?_, ?_, ?_⟩
  · change g.yard.Quiet (star (g.yard.seed i.post e J))
    convert k.quiet.conj using 1
    funext z; ext s t : 1
    rw [Pi.star_apply, Matrix.star_apply, (k.symm z).apply]
    rfl
  · intro a b φ d θ x
    obtain ⟨_, _, rfl, st, ret⟩ := p.returns d
    rw [← mat_turn]
    refine w.slide p.permit p.permit j j ret (σ := a) (σ' := b) rfl rfl ?_ _
    intro hx
    obtain ⟨l, hl⟩ := w.witness p.permit hx
    exact ⟨l, hl, m.slide st x hx l hl⟩
  · intro a z
    refine (w.price p.permit j (x := z.2) (σ := a) (q := -(buffer i.y/1000000)) ?_ z.1).mono ?_
    · intro hx
      obtain ⟨l, hl⟩ := w.witness p.permit hx
      exact ⟨l, hl, m.price a l.1⟩
    · rw [Lyre.Skin.cost, show g.yard.skin.f = i.y.f from rfl]
      xpay i.y.pos []

omit [Quay] [Sprig] [Bridge] [Marker] in
theorem file {v} (f : Petal i o r v) (b : KC) (w : Price (premium i.y) (plus (b • v))) :
    o.Mark (.active r) (plus (b • v) : Seed i.y) where
  toStamp := by
    rw [plus, star_smul]
    exact p.stamp_add (p.stamp_smul f.stamped _) (p.stamp_smul f.mirror _)
  price := w.mono (show i.y.f*i.menu.v 233.74 ≤ _ by xpay i.y.pos [])
  moving := moving.mp (f.played.step b)
  real := by
    intro a θ x j k
    let H := b • v a (θ, x)
    have hs : H.IsSymm := (f.symm ..).smul b
    change star (H j k + star H j k) = H j k + star H j k
    rw [Matrix.star_apply, hs.apply j k, star_add, star_star, add_comm]

/-- Stamping a whole ticket, including its neighboring unit sprigs. -/
theorem eligible [Lyre.Theory] {n} {d : Dose} {t : Ticket i.menu n} {h J}
    (c : o.Identity id) (e : d.r = r) (m : Label g (t.leaf h t.mark) J)
    (sup : ∀ a x, x ∈ g.yard.patch h → ∀ l, g.yard.Witness h x l →
      g.yard.tint h l ≠ 0 → ∀ v, |v| ≤ 2 → J a l.1 v ≠ 0 →
      x ∈ hot i (projector i) d.r d.a) :
    (tent i o id).Eligible (projector i) d t g.yard h J := by
  subst r
  have L (j) : Label g (t.leaf h j) (t.ink J j) := by
    rw [Ticket.ink]
    split
    · subst j; exact m
    · rename_i hj
      obtain ⟨_, _, v, n⟩ := (t.neighbor_iff h _).mp ⟨j, hj, rfl⟩
      exact ⟨.initial ⟨v, by simpa using n⟩,
        fun _ _ _ _ => Price.one.mono (by xpay i.y.pos []),
        fun _ _ _ _ _ _ _ => rfl⟩
  have D (j) := p.sprig (L j)
  have P (j) : let w := t.seed g.yard i.post h J j
      ((tent i o id).shop d.r).Usable w ∧ Played i w := by
    let v := plant g (t.leaf h j) (t.ink J j)
    have f : Petal i o d.r v := (D j).2
    by_cases s : t.sign j = 1
    · have e : t.seed g.yard i.post h J j = v := by
        funext a z; rw [Ticket.seed, Ticket.leg, ite_eq_left s]; rfl
      rw [e]
      exact ⟨⟨f.stamped.wave, f.mirror.wave, f.price⟩, f.played⟩
    · have e : t.seed g.yard i.post h J j = star v := by
        funext a z; rw [Ticket.seed, Ticket.leg, ite_eq_right s]; rfl
      rw [e]
      have d' : o.Stamp (.active d.r) (star (star v) : Seed i.y) := by
        rw [star_star]; exact f.stamped
      exact ⟨⟨f.mirror.wave, d'.wave, price_star f.price⟩, f.played.flip⟩
  have key : t.seed g.yard i.post h J t.mark = plant g (t.leaf h t.mark) J := by
    funext a z
    rw [Ticket.seed, Ticket.leg_mark]
  refine ⟨p.silent c, ⟨fun j => (D j).1.symm, fun j => (D j).1.lit⟩, fun j => (P j).1,
    fun j => (P j).2, ?_, ?_⟩
  · rw [key]
    exact p.file (p.sprig m).2
  · rw [key]
    intro a θ x nv
    obtain ⟨_, pkg⟩ := p.package
    obtain ⟨patch, _, _, w, hue, small, lit⟩ :=
      touched (p.sprig m).1 (fun _ => pkg.attached _) nv
    exact sup _ _ patch _ w hue _ small lit

end Port

end

/-! ## Departure into E -/

section

open ZoomCalc Geo T.Glide Campaign E E.Engine E.Place G.Band E.Band Therapy

variable [Request] [Design] [Forecast] [Zoom] {i : Issue}

private theorem from_zone {x} (m : x ∈ E.Band.zone (book i)) :
    x ∈ watch i 1 :=
  outgoing _ m.2.2 m.1 m.2.1

private theorem area_case {x} (m : x ∈ i.area) : x ∈ casework (book i) := by
  have d := m.2 1 one_pos
  rw [map_one] at d
  have w : 0 < i.d.W := mon_pos _
  have h : 1e40*i.d.W ≤ i.d.Hdiam := i.y.next_W_Hdiam
  refine ⟨Fuzzy.of_le ?_, Fuzzy.of_le ?_, m.1.mono (mon_pos _).le (by norm_num)⟩
  · exact (show -(2*i.d.Hdiam) ≤ -((4+1)*i.d.W) by linarith only [w, h]).trans
      (abs_le.mp d).1
  · exact (abs_le.mp d).2.trans (mul_le_mul_of_nonneg_right (by norm_num) w.le)

variable [Camera] [E.Size] [Socket] {o : room i} {z : Slip} {id : Engine.Office.Seed (book i)} {b : Bat i}

theorem depart [RawTheory] (p : Parlor i o z (number 1)) (c : o.Identity id)
    (paid : o.Mark (.active (number 1)) o.baton)
    (strip : ∀ {v}, o.Mark (.active (number 1)) v →
      ∀ a θ x, v a (θ, x) ≠ 0 → x ∈ i.area)
    {x} (s : (clinic i o id).Live z (projector i) (mission b) 1 x)
    (vac : ∀ a, Raw.Above (watch i 1) (Clinic.goal z) (((clinic i o id).out x).F a))
    (aim : ∀ a, ∀ q ∈ i.ann.pocketBand, i.ann.pocketChart q ∈ watch i 1 →
      Price (Clinic.goal z) ((clinic i o id).measure x a q - b.j a q)) :
    ∃ k, Arm b z o id k := by
  have f := p.premium_at c s.toPatient
  let k : Page (book i) := (x.1, o.total id x.2)
  have mark : o.Mark (.active (number 1)) (k.2 - id) := by
    change o.Mark _ (o.total id x.2 - id)
    erw [Engine.Office.total, Engine.Office.base, add_assoc, add_sub_cancel_left]
    exact p.add paid s.mark
  have calc_out : out o .full (plate o k) = (clinic i o id).out x :=
    ((stove i o).solve_finish ..).symm
  refine ⟨k, ?_, ⟨flows.mp (moves_iff.mpr (fun _ _ _ => s.gauge.deck)), f.moving⟩,
    ⟨s.gauge.real, f.real⟩, ⟨s.close.mono ?_, mark.price⟩, ?_, mark.buzz, ?_, ?_⟩
  · rw [← number_one]
    exact f.paid
  · xpay i.y.pos []
  · constructor
    · intro a y n
      rw [Prod.fst_sub, Pi.sub_apply, Pi.sub_apply, sub_eq_zero]
      by_contra h
      obtain ⟨e, l, u⟩ := p.landing.release (s.edit h)
      exact n ⟨l, u, e⟩
    · intro a y n
      by_contra h
      exact n (area_case (strip mark a y.1 _ h))
  · intro a v m
    rw [calc_out]
    exact vac _ _ (from_zone m)
  · intro a q band m j
    rw [axis, calc_out]
    exact aim a q band (from_zone m) j

theorem offered (h : b.Charged z o.oracle.venue (Wx.down i.y i.reel 1))
    (light :
      let O := o.run b.g (o.base id)
      b.Light z O.eff (fun a u => Ark.note i.y i.ann u
        (fun q => O.J a (i.ann.pocketChart u, q)))) :
    (clinic i o id).Offered z (projector i) b := by
  have e : o.base id = o.total id 0 := (add_zero _).symm
  rw [e] at light
  exact ⟨h, light⟩

end

/-! ## Locality for comparing bills -/

section

open ZoomCalc Geo Rotate Head Campaign E E.Engine E.Place Therapy

variable [Request] [Design] [Forecast] [Zoom] [Camera]
variable {i : Issue} {u : Play.Beat} {U : Set Pt}

/-- Either global or cool. -/
abbrev Audience (i : Issue) (u : Play.Beat) (U : Set Pt) :=
  U = Set.univ ∨ U = cool i (projector i) u

theorem arrives [Flute] [Calendar] [VisorTheory] [Fares] (c : i.Credible) :
    Landing i (projector i) := landing
  ⟨c.ready.picture, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, c.reel.valid⟩
  c.regular

omit [Camera] in
theorem developed {x} (m : x ∈ watch i u) : (book i).Developed x :=
  ⟨m.1.1.1.trans_left (mul_le_mul_of_nonneg_right (by norm_num [map_ofNat]) (ranges _).lpos.le),
    m.1.1.2⟩

variable (l : Landing i (projector i))
include l

theorem watch_wide {w} (e : Wx.tiny i.y ≤ w) : Avg.Wide w (watch i u) :=
  fun _ m _ d => l.watch_disc m (High.mono d e)

theorem Audience.wide {w} (m : Audience i u U) (e : Wx.tiny i.y ≤ w) :
    Avg.Wide w U := by
  rcases m with rfl | rfl
  · exact fun _ _ _ _ => trivial
  · exact fun _ hx _ d => l.cool_disc hx (High.mono d e)

open Landing (shift short)

theorem Audience.shift (m : Audience i u U) {p q} (dp : short i p) (dq : short i q)
    (hx : i.ann.pocketChart p ∈ U) (e : shift i p q) :
    i.ann.pocketChart q ∈ U := by
  rcases m with rfl | rfl
  · trivial
  · exact l.cool_pocket dp dq hx e

omit [Request] [Design] [Forecast] [Camera] l in
private theorem follow {r} {w : Wing K} (a : w.Aperture r) {x s t}
    (v : Lyre.Attached w (x, s)) (p : w.Pass x s t) :
    Swoop w (w.chart.pos (x, t)) (w.chart.pos (x, s)) := by
  have f : Flash w (x, s) := by
    constructor
    · have h := v.1 (1/2) (by norm_num)
      rwa [map_div₀, map_one, map_ofNat] at h
    · have h := v.2 (1/10) (by norm_num)
      rwa [map_div₀, map_one, map_ofNat] at h
  refine Trail.swoop ?_ a f
  rcases p with rfl | ⟨d, n⟩ | ⟨d, n⟩
  · by_cases h : w.hinge (x, t) < 1
    · exact .inl ⟨le_rfl, h⟩
    · exact .inr ⟨le_rfl, zero_lt_one.trans_le (not_lt.mp h)⟩
  · exact .inr ⟨d.le, lt_of_le_of_ne (a.hinge _).1 n.symm⟩
  · exact .inl ⟨d.le, lt_of_le_of_ne (a.hinge _).2 n⟩

theorem Audience.holds [Flute] [Calendar] [Pen.Press] [Heads] (c : i.Credible)
    (m : Audience i u U) (e) : (i.alter e).Holds U := by
  intro h _ z s v ms t f
  rcases m with rfl | rfl
  · trivial
  let a := (projector i).a h.band
  let w := (i.alter e).b.wing h
  have we : w = (a.coil h.seat).wing := congrArg (·.wing) (c.receipt.spindle h)
  have b : a.Valid := c.reel.valid _
  have d := ((b.tuned h.seat).legal (g := (a.coil h.seat).model) (b.fits _) (fun _ _ => rfl)).aperture
  rw [← we] at d
  apply l.moves ms.1 (j := h.band) (k := h.seat)
  exact Eq.mp (congrArg (Swoop · _ _) we) (follow d v f)

omit l [Camera]

structure Cash (y z : Slip) : Prop where
  pay : ceiling z + 5000*buffer y ≤ z.year.cap
  gain : 5000*buffer y ≤ z.x * z.page.v 210
  tolerates : Clinic.goal z ≤ ceiling z - z.x * c 191
  quota : ceiling z ≤ 100*z.year.P 2
  world : Wx.tiny y ≤ z.x * c 191
  fence : Wx.tiny y ≤ z.x * c 90
  berth : Wx.tiny y ≤ 2.15*(y.f*db y.page)
  width : Wx.tiny y ≤ Campaign.width y

theorem cash {y z : Slip} (pages : y.page.Next z.page) (rate : z.x = y.f) :
    Cash y z := by
  have r' : z.year.x = y.f := rate
  have d : Wx.tiny y = 2.10 * (y.f*db y.page) := rfl
  have cost : z.year.P 2 = z.f * z.page.v 234.5 * (10^32)^2 * 10^15 := rfl
  constructor <;> xpay y.pos [pages, rate, r', d, cost]

end

/-! ## Opening a wallet -/

open ZoomCalc E E.Place E.Engine Therapy Keyway Geo Head

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Pen.Press] [Flute] [E.Size]
variable [Socket] {i : Issue} {o : room i} {id : Seed i.y} {t : Order (clinic i o id)}

def wallet (t : Order (clinic i o id)) (z : Slip) (g : Wharf i) : Wallet t where
  g := g
  shop := (tent i o id).shop t.d.r
  bought := (tent i o id).Bought z (projector i) t.d t.optical

variable [Bank] [Quay] [Sprig] [Bridge] [Marker]
variable [Lyre.Theory] [RawTheory] [BoilerTheory] [AfterTheory]
variable [FourierTheory] [ClockTheory] [Axis.Theory] [Credit] [Cal.ZoomTheory]

theorem Port.good {g : Wharf i} {z} (p : Port i o z t.d.r g) (k : o.Identity id) (m : t.Valid z)
    (lam : Price (-g.yard.skin.fee) (i.h.lam : KC))
    (slit : ∀ {u v}, u ∈ i.ann.pocketBand → Fuzzy |u 2| (10*i.y.nextDial.Hdiam) →
      Ark.Plain i.y v → Ark.Slant i.y i.ann u v → (wallet t z g).Open u v) :
    (wallet t z g).Good z := by
  have h := p.open_ready k
  refine ⟨p.wharf, p.active, p.toLegacy, rfl, rfl, lam, p.pages, p.rate, slit,
    h.nil, h.sum, ?_, ?_, ?_, ?_⟩
  · intro v (b : Tent.Bought ..)
    exact ⟨⟨b.line.symm, b.line.soft.1, b.line.soft.2, fun d => moves_iff.mp b.line.moves d⟩, b.price, b.ray⟩
  · intro f d v
    have e : t.fee f = due o.oracle f := by
      unfold Order.fee due
      rw [p.lambda]
      rfl
    change (tent i o id).Bought z (projector i) t.d t.optical _
    rw [d, e]
    exact h.metric m.settings ⟨⟨v.width, v.active⟩, v.symm, moves_iff.mpr (fun _ _ _ => v.deck)⟩
      (v.price.mono (sub_le_sub_left (by xpay i.y.pos []) _)) (fun _ _ => v.support)
  · intro n l J s
    have send : Label g (l.leaf t.h l.mark) J :=
      ⟨s.send, fun _ _ _ ok => (s.price _ _ _ ok).mono (by
        change _ ≤ -(i.y.f * (db i.menu * c 9))
        xpay i.y.pos []), s.deck⟩
    have elig := p.eligible (d := t.d) k rfl send
      (fun _ _ patch _ w tint _ small ink => s.support patch w small tint ink)
    obtain ⟨q, r⟩ := Credit.receipt _ _ _ _ (p.agency k) elig.planted elig.usable
    exact ⟨q, r, fun _ c => elig.buy h m.settings r.toHonors
      (c.mono (sub_le_sub_left (by xpay i.y.pos []) _))⟩
  · intro v (b : Tent.Bought ..)
    obtain ⟨r, w, f⟩ := b.edit m.patient
    exact ⟨r, w, f.total b, f.energy, fun d => ⟨(f.optical d).eff, (f.optical d).ray⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
