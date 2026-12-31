module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerBasin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Estimates in the recovery channel

ADS `jbelt` (recovery and rescue), `dstations`.

This file concerns price propagation when one has a through-density
in the recovery zone of the junction chamber. We use the
recovery estimates and coordinate interface (in `RecoveryKit`).

* Changing coordinates (tensor tool prices and widths).
* Wages: trading a price on the through-density for an improved
  price on its divergence.
* Provider for `ChargeTheory` at the low stage.
* `Chamber.Live.recover`: recovering the surrogate equation
  at full accuracies after rescue.

In the last theorem we allow the channel (recovery zone) to vary;
the same argument thus covers both the lower price, needed everywhere,
and the higher price, needed off the aperture. We will have tests
for a suitable adjusted surrogate residual much more accurately
than either of these. That residual will vanish at the active testing
edge. It is based on the surrogate equation because of its locality.
It is close to the actual residual only to a through-price (which will
vary with channel). Nonetheless we can still use the wage property
of the actual residual for recovery. See below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

open scoped XPay

open ZoomCalc
open T.Glide (Adapted)
open scoped Matrix

variable [Zoom]

/-! ## Coordinate changes -/

namespace Room

variable {p : ℝ} {H : KM}

local notation "ι" => algebraMap K KC

local notation "M" => Matrix (Fin 4) (Fin 4) K

theorem map_price {B : M} (h : Price p B) : Price p (B.map ι) :=
  fun i j => (h i j).ofK

theorem t_price (h : Price p H) : Price p Hᵀ :=
  fun i j => h j i

theorem map_adapted {B : X4 → M} {w Ω} (h : Adapted w Ω B) :
    Adapted w Ω (fun x => (B x).map ι) := by
  apply Adapted.matrix
  intro i j
  simpa only [Matrix.map_apply, Algebra.smul_def, mul_one] using (h.entry i j).smul (.const (1 : KC))

theorem smul_eq (c x : K) : ι (c • x) = c • ι x := by
  rw [smul_eq_mul, map_mul, Algebra.smul_def]

variable [Request] [Design] [Forecast]

section
variable (r : Room) (s : Stage) (u : X4) (B : M)

public theorem toPenG_map :
    r.toPenG s u (B.map ι) = (r.toPenG s u B).map ι := by
  rw [toPenG_apply, toPenG_apply, Matrix.map_smul _ _ (smul_eq _),
    Matrix.map_mul, Matrix.map_mul]
  rfl

public theorem fromPenG_map :
    r.fromPenG s u (B.map ι) = (r.fromPenG s u B).map ι := by
  rw [fromPenG_apply, fromPenG_apply, Matrix.map_smul _ _ (smul_eq _),
    Matrix.map_mul, Matrix.map_mul]
  rfl

public theorem toPenD_map :
    r.toPenD s u (B.map ι) = (r.toPenD s u B).map ι := by
  rw [toPenD_apply, toPenD_apply, Matrix.map_smul _ _ (smul_eq _),
    Matrix.map_mul, Matrix.map_mul]
  rfl

public theorem fromPenD_map :
    r.fromPenD s u (B.map ι) = (r.fromPenD s u B).map ι := by
  rw [fromPenD_apply, fromPenD_apply, Matrix.map_smul _ _ (smul_eq _),
    Matrix.map_mul, Matrix.map_mul]
  rfl

end

namespace BlockKit

variable {r : Room} {s : Stage} {u : X4} (k : r.BlockKit s)
include k

public theorem toPenG_price (hu : u ∈ s.U) (h : Price p H) :
    Price (p - s.fy 4) (r.toPenG s u H) := by
  have b := map_price (k.boost_price hu)
  refine (k.norm_price.smul (((t_price b).mul h).mul b)).mono ?_
  rw [add_comm _ p, add_assoc, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) _

public theorem fromPenG_price (hu : u ∈ s.U) (h : Price p H) :
    Price (p - s.fy 4) (r.fromPenG s u H) := by
  have b := map_price (k.lower_price hu)
  refine (k.norm_inv_price.smul (((t_price b).mul h).mul b)).mono ?_
  rw [add_comm _ p, add_assoc, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) _

public theorem toPenD_price (hu : u ∈ s.U) (h : Price p H) :
    Price (p - s.fy 4) (r.toPenD s u H) := by
  have b := map_price (k.lower_price hu)
  refine ((k.tick_price hu).smul ((b.mul h).mul (t_price b))).mono ?_
  rw [add_comm _ p, add_assoc, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) _

public theorem fromPenD_price (hu : u ∈ s.U) (h : Price p H) :
    Price (p - s.fy 4) (r.fromPenD s u H) := by
  have b := map_price (k.boost_price hu)
  refine ((k.tick_inv_price hu).smul ((b.mul h).mul (t_price b))).mono ?_
  rw [add_comm _ p, add_assoc, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) _

public theorem tick_action (hu : u ∈ s.U) {v : Fin 4 → KC} (h : Price p v) :
    Price (p - s.fy 4) (r.tick s u • ((r.lower s u).map ι *ᵥ v)) := by
  refine ((k.tick_price hu).smul ((map_price (k.lower_price hu)).mulVec h)).mono ?_
  rw [add_comm _ p, add_left_comm _ p, sub_eq_add_neg]
  exact add_le_add_right (by xpay s.weight_pos []) _

variable {F : MF} {w : ℝ} {Ω : Set X4} (hw : s.fee ≤ w) (sub : Ω ⊆ s.U)
include hw sub

public theorem toPenG_adapted (h : Adapted w Ω F) :
    Adapted w Ω (fun x => r.toPenG s x (F x)) :=
  have b := map_adapted ((k.boost_adapted.mono hw).restrict sub)
  .smul (.const _) ((b.transpose.mul h).mul b)

public theorem fromPenG_adapted (h : Adapted w Ω F) :
    Adapted w Ω (fun x => r.fromPenG s x (F x)) :=
  have b := map_adapted ((k.lower_adapted.mono hw).restrict sub)
  .smul (.const _) ((b.transpose.mul h).mul b)

public theorem toPenD_adapted (h : Adapted w Ω F) :
    Adapted w Ω (fun x => r.toPenD s x (F x)) :=
  have b := map_adapted ((k.lower_adapted.mono hw).restrict sub)
  ((k.tick_adapted.mono hw).restrict sub).smul ((b.mul h).mul b.transpose)

public theorem fromPenD_adapted (h : Adapted w Ω F) :
    Adapted w Ω (fun x => r.fromPenD s x (F x)) :=
  have b := map_adapted ((k.boost_adapted.mono hw).restrict sub)
  ((k.tick_inv_adapted.mono hw).restrict sub).smul ((b.mul h).mul b.transpose)

end BlockKit
end Room

variable [Request] [Design] [Forecast]

open D

/-! ## Cost of the residual -/

section

variable {s : Studio} {z : Year} {j : Year.Rank} {drive}
  (m : s.Mint z j drive) {σ : Type} [Finite σ] {t : s.Take σ}
  (ht : t.Fine) (wt : t.Warm z)
  [RawTheory] [ArcTheory]
include m ht wt

public theorem raw_floor : Price (-(90 * s.w)) (Raw.E s.Λ t.g0) := by
  rw [← t.freeze_meter 0]
  intro x
  have h := ((m.meter_lit ht wt).board m.cut.width (0,x)).eval_dens_match m.cut m.price_Λ
  exact h.price m.cut.slope m.cut.nonneg

private theorem on_floor {F : MF}
    (h : Price (0.999 * z.cheap j) (F - Raw.E s.Λ t.g0)) :
    Price (-(90 * s.w)) F := by
  rw [← sub_add_cancel F (Raw.E s.Λ t.g0)]
  refine (h.mono ?_).add (raw_floor m ht wt)
  rw [m.w]
  eprice [z.pos,j.isLt]

variable [Studio.BonusTheory]

public theorem floor_F [Logic.Theory] : Price (-(90 * s.w)) t.F :=
  on_floor m ht wt (m.F_price ht wt)

public theorem floor_F1 : Price (-(90 * s.w)) t.F1 :=
  on_floor m ht wt (m.F1_price ht wt)

end

omit [Request] [Design] [Forecast] in
public theorem patch_metric {w} {g : MF} {x} (h : Raw.Patch w g x) :
    EE.Spot.IsMetricAt g x where
  nice i j := (show Hol (fun y => g y i j) _ from fun _ a b => h.hol a b i j).at_disc mem_disc_self
  eventually_isSymm := by
    filter_upwards [disc_mem_nhdsZ w] with y hy
    exact h.symm y hy
  det_ne e := h.pos.ne' (by rw [e, neg_zero, KC.zero_re])

open Raw (PriceOn)
open Basin Recoil

/-! ## Wages

On any recovery channel. We will trade a price on the through-residual
for a price on its divergence, and change coordinates with modest
loss. Prices are quoted in valuation units throughout.
-/

namespace Chamber

public abbrev cartWidth (c : Chamber) : ℝ := c.z.x * SmoothBranching.ADS.c 190

variable {c : Chamber} {s : Stage} {G : Rest} {w : ℝ} {j : Metric}
  {V : Set K4} {p : ℝ} {F g : MF}

public theorem sym_carry (h : SymF F) : SymF (c.carry s F) :=
  fun _ => c.toPenD_symm s _ (h _)

namespace Ticket

variable (t : c.Ticket s G w j)
include t

public theorem tool_le : s.fy 10 ≤ c.toolWidth := by
  xpay s.weight_pos [t.currency.future]

public theorem gain_big : s.fy (s.v 231.46) ≤ Studio.gain c.z 0 := by
  simp only [Studio.gain, Year.cheap, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay s.weight_pos [t.currency.future, t.currency.advance]

omit t in
public theorem gain_small (c : Chamber) : Studio.gain c.z 0 ≤ 0.0001 * c.p := by
  eprice [c.z.pos]

theorem fee_le : s.fee ≤ c.toolWidth :=
  le_trans (by xpay s.weight_pos []) t.tool_le

public theorem thick (v : Channel c s V) :
    ∀ u ∈ bed c s V, disc c.toolWidth u ⊆ bed c s V :=
  fun u hu => (disc_anti (le_trans (by xpay s.weight_pos []) t.tool_le)).trans (v.span.thick u hu)

omit [Request] [Design] [Forecast] t in
public theorem unif {b} (h : UniformZ b F) : Adapted b V F :=
  ⟨h.lifts.mono (Set.subset_univ _), fun x _ => h.hol x⟩

variable [RoomTheory]

public theorem cash (v : Channel c s V) (h : PriceOn (bed c s V) p (c.carry s F)) :
    PriceOn V (p - s.fy 10) F := by
  intro X hx
  obtain ⟨u, hu, rfl⟩ := v.onto hx
  have k := t.proper.kit.fromPenD_price hu.1 (h u hu)
  rw [carry, t.proper.kit.from_to_D hu.1] at k
  exact k.mono (sub_le_sub_left (by xpay s.weight_pos []) _)

public theorem lifted (h : PriceOn V p F) :
    PriceOn (bed c s V) (p - s.fy 10) (c.carry s F) :=
  fun _ hu => (t.proper.kit.toPenD_price hu.1 (h _ hu.2)).mono
    (sub_le_sub_left (by xpay s.weight_pos []) _)

public theorem close (v : Channel c s V) (h : c.Wears s g) :
    PriceOn (bed c s V) (s.fy (s.v 221)) (c.pullG s g - (G.pen s.α).gc) := by
  intro u hu
  have e := t.venue 0 _ ((v.sub hu.2).1.mono (by xpay s.weight_pos []))
  have k := t.proper.kit.toPenG_price hu.1 (h.price (c.pen s u))
  rw [Pi.sub_apply, e, map_sub, c.toPenG_map s] at k
  rw [Pi.sub_apply, Rest.gc, ← t.proper.kit.pullG_ann hu.1]
  exact k.mono (by xpay s.weight_pos [t.currency.future,t.currency.advance])

variable [ArcTheory]

theorem compose (h : Adapted c.cartWidth V F) :
    Adapted c.toolWidth (bed c s V) (fun u => F (c.pen s u)) :=
  (h.comp_shift (t.proper.kit.pen_rate.restrict Set.inter_subset_left)
    (fun _ hu => hu.2) (by xpay c.z.pos [])).mono
    (by xpay s.weight_pos [t.currency.future])

public theorem carried (h : Adapted c.cartWidth V F) :
    Adapted c.toolWidth (bed c s V) (c.carry s F) :=
  t.proper.kit.toPenD_adapted t.fee_le Set.inter_subset_left (t.compose h)

public theorem pulled (h : c.Wears s g) :
    Adapted c.toolWidth (bed c s V) (c.pullG s g) :=
  t.proper.kit.toPenG_adapted t.fee_le Set.inter_subset_left
    (t.compose ((unif h.uniform).mono (by xpay c.z.pos [])))

variable [RecoveryKit]

public theorem near (v : Channel c s V) (h : c.Wears s g) :
    Near (bed c s V) (G.pen s.α).gc (c.pullG s g) c.toolWidth (s.fy (s.v 221)) :=
  RecoveryKit.near t.proper.valid t.eligible.trains.timber t.tool_le
    (by xpay s.weight_pos [t.currency.future])
    (t.thick v) (t.pulled h) (fun _ _ => c.toPenG_symm s _ (h.sym _)) (t.close v h)

omit [ArcTheory] in
public theorem div_pay (a : Adapted c.cartWidth V F)
    (mtr : ∀ X ∈ V, EE.Spot.IsMetricAt g X)
    (h : PriceOn V p (Raw.div g F)) :
    PriceOn (bed c s V) (p - s.fy 4) (Raw.div (c.pullG s g) (c.carry s F)) := by
  intro u hu
  rw [RecoveryKit.carry_div t.proper hu.1 (mtr _ hu.2)
    (fun i j => (a.entry i j).atZ hu.2)]
  exact t.proper.kit.tick_action hu.1 (h _ hu.2)

end Ticket

/-! ### Wages at the window -/

/-- On this channel, through `hi` in divergence, with window gain. -/
public structure Wage (c : Chamber) (s : Stage) (V : Set K4) (g F : MF) (hi : ℝ) : Prop where
  wears : c.Wears s g
  metric : ∀ X ∈ V, EE.Spot.IsMetricAt g X
  adapted : Adapted c.cartWidth V F
  gain (p : ℝ) : PriceOn V p F → PriceOn V (min hi (p + Studio.gain c.z 0)) (Raw.div g F)

public theorem wage_of_take [RawTheory] [Logic.Theory]
    {d : Studio} (m : d.Mint c.z 0 ∅) {σ : Type} [Finite σ] {k : d.Take σ} {hi}
    (fine : k.Fine) (sym : d.Symm k.g) (warm : k.Warm c.z)
    (win : k.Rec V hi (Studio.gain c.z 0)) (h : c.Wears s k.g0) :
    c.Wage s V k.g0 k.F hi where
  wears := h
  metric X _ := patch_metric (m.patch fine warm sym X)
  adapted := (Ticket.unif (wide_F m.toWorks fine)).mono m.w.le
  gain p hp := (win p hp).1

namespace Wage

variable [RoomTheory] [RecoveryKit] {hi : ℝ}
  (h : c.Wage s V g F hi) (t : c.Ticket s G w j)
  (v : Channel c s V) (le : p + Studio.gain c.z 0 ≤ hi)
  (price : PriceOn (bed c s V) p (c.carry s F))
include h t v le price

public theorem div :
    PriceOn (bed c s V) (p + s.fy (s.v 231.45)) (Raw.div (c.pullG s g) (c.carry s F)) := by
  have k := t.div_pay h.adapted h.metric (h.gain _ (t.cash v price))
  rw [min_eq_right ((add_le_add_left (sub_le_self _ (by xpay s.weight_pos [])) _).trans le)] at k
  refine k.mono ?_
  rw [sub_eq_add_neg p, sub_eq_add_neg, add_assoc p, add_assoc p]
  gcongr
  apply le_trans (b := -s.fy 10 + s.fy (s.v 231.46) + -s.fy 4)
  · xpay s.weight_pos []
  gcongr
  exact t.gain_big

public theorem div_pilot [ArcTheory] :
    PriceOn (bed c s V) (p + s.fy (s.v 220)) (Raw.div (G.pen s.α).gc (c.carry s F)) := by
  have d := (t.near v h.wears).div_diff price
  rw [← sub_sub_cancel (Raw.div (c.pullG s g) _) (Raw.div (G.pen s.α).gc _)]
  refine ((h.div t v le price).mono ?_).sub (d.mono ?_)
  · exact add_le_add_right (by xpay s.weight_pos []) _
  · rw [add_comm _ p]
    exact add_le_add_right (by xpay s.weight_pos [t.currency.future]) _

end Wage

end Chamber

/-! ### Low trail -/

omit [Zoom] [Request] [Design] [Forecast] in
public theorem charge [RoomTheory] [ArcTheory] [RecoveryKit] [RawTheory]
    [Logic.Theory] [Studio.BonusTheory] :
    ChargeTheory where
  earns := by
    intro _ _ _ _ c s G w j t _ _ k d e
    have W := Chamber.wage_of_take t.blank d.fine d.sym d.warm (t.window k d) e
    have v := low_channel t.proper
    have lim : ∀ {p}, p ≤ 40.6 * c.p → p + Studio.gain c.z 0 ≤ 110 * c.p :=
      fun le => (add_le_add le (Chamber.Ticket.gain_small c)).trans (by eprice [c.z.pos])
    exact {
      wide := t.tool_le
      near := t.near v e
      g_adapted := t.pulled e
      adapted := t.carried W.adapted
      sym := Chamber.sym_carry (sym_F t.blank.toWorks d.fine d.sym)
      moderate := ⟨_, t.lifted (fun X _ => floor_F t.blank d.fine d.warm X)⟩
      cash := t.cash v
      carry := t.lifted
      div := fun le => W.div t v (lim le)
      div_pilot := fun le h => W.div_pilot t v (lim le) h }

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.charge
end

/-! ## Local rules for divergence prices -/

namespace Recoil

omit [Request] [Design] [Forecast]
variable [ArcTheory] {F T g : MF} {w p q : ℝ} {Ω : Set K4}

public theorem dm_sub {u} (f : Cal.niceM F u) (t : Cal.niceM T u) :
    EE.Spot.dm (F - T) u = EE.Spot.dm F u - EE.Spot.dm T u :=
  funext fun _ => Matrix.ext fun i j => HolAt.difZ_sub (f i j) (t i j) _

public theorem div_sub {u} (f : Cal.niceM F u) (t : Cal.niceM T u) :
    Raw.div g (F - T) u = Raw.div g F u - Raw.div g T u := by
  funext j
  simp only [Raw.div, EE.Spot.divDen, EE.divDen, dm_sub f t,
    Pi.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

omit [ArcTheory] in
public theorem nice_at (a : Adapted w Ω F) {u} (hu : u ∈ Ω) :
    Cal.niceM F u :=
  fun i j => (a.entry i j).atZ hu

public theorem partial_price {f : K4 → KC} (i : Fin 4) (a : Adapted w Ω f)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω) (h : PriceOn Ω p f) :
    PriceOn Ω (p - w) (fun u => Cal.D i f u) := by
  have d : Price 0 (Pi.single i 1 : K4) := by
    intro j; rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  rw [← add_zero p]
  exact fun u hu => (a.hol u hu).price_difZ_disc
    (fun v hv => h v (thick u hu hv)) mem_disc_self d

public theorem dm_price (a : Adapted w Ω F)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω) (h : PriceOn Ω p F) :
    PriceOn Ω (p - w) (EE.Spot.dm F) :=
  fun u hu i j k => partial_price i (a.entry j k) thick (fun v hv => h v hv j k) u hu

public theorem div_price (christ : PriceOn Ω (-q) (EE.Spot.christ g))
    (a : Adapted w Ω F) (le : w ≤ q)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω) (h : PriceOn Ω p F) :
    PriceOn Ω (p - q) (Raw.div g F) := by
  intro u hu j
  apply Price.add
  · exact Price.sum fun i _ =>
      (dm_price a thick h u hu i i j).mono (sub_le_sub_left le _)
  rw [sub_eq_add_neg, add_comm]
  exact Price.sum fun i _ => Price.sum fun k _ =>
    (christ u hu j i k).mul (h u hu i k)

public theorem Near.div_lip {g₀ : MF} {b} (n : Near Ω g₀ g w b)
    (a : Adapted w Ω F) (t : Adapted w Ω T) (le : 0 ≤ w)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω) (h : PriceOn Ω p (F - T)) :
    PriceOn Ω (p - 100 * w) (Raw.div g F - Raw.div g T) := by
  have c := n.christ
  rw [neg_mul] at c
  exact (div_price c (a.sub t) (by linarith only [le]) thick h).congr
    fun _ hu => div_sub (nice_at a hu) (nice_at t hu)

end Recoil

/-! ## Recovery from slot testing the surrogate

We recover on a late channel (possibly cut by aperture). The window for
the actual operator `F` gives us a wage. `T` is an adjusted residual,
differing from `F` by a through-price. The through-price may itself
be lower than the test accuracy. `T` is what has a splitting and
slot tests.

Suppose the adjusted residual has some lower price throughout the
channel. This yields a much higher price for its divergence — via
the wage for the actual operator and the through-price for the
discrepancy. Using tests and the edge, recovery estimates then improve
the price of the adjusted residual itself. We iterate.
-/

namespace Chamber

variable {c : Chamber} {s : Stage} {G : Rest} {w : ℝ} {j : Metric}
  {V : Set K4} {g F T : MF} {hi p : ℝ}

public theorem tool_pos (c : Chamber) : 0 < c.toolWidth := by xpay c.z.pos []

namespace Wage

variable [RoomTheory] [ArcTheory] [RecoveryKit]
  (h : c.Wage s V g F hi) (t : c.Ticket s G w j)
  (v : Channel c s V)
include h t v

local notation "W" => c.toolWidth
local notation "Ω" => bed c s V
local notation "F'" => c.carry s F
local notation "g'" => c.pullG s g
local notation "k" => Rest.gc (G.pen s.α)

theorem improve_div (a : Adapted W Ω T) (le : p + Studio.gain c.z 0 ≤ hi)
    (d : PriceOn Ω (p + 50000*W) (F' - T))
    (paid : PriceOn Ω p T) :
    PriceOn Ω (p + 20000*W) (Raw.div k T) := by
  have pos := c.tool_pos
  have fp : PriceOn Ω p F' :=
    sub_add_cancel F' T ▸ (d.mono (by linarith only [pos])).add paid
  have n := t.near v h.wears
  have actual : PriceOn Ω (p + 20000*W) (Raw.div g' F') :=
    (h.div t v le fp).mono (add_le_add_right (by xpay s.weight_pos [t.currency.future]) _)
  have as_adj : PriceOn Ω (p + 20000*W) (Raw.div g' T) := by
    have lip := n.div_lip (t.carried h.adapted) a pos.le (t.thick v) d
    rw [← sub_sub_cancel (Raw.div g' F') (Raw.div g' T)]
    exact actual.sub (lip.mono (by linarith only [pos]))
  rw [← sub_sub_cancel (Raw.div g' T) (Raw.div k T)]
  refine as_adj.sub ((n.div_diff paid).mono ?_)
  rw [add_comm _ p]
  exact add_le_add_right (by xpay s.weight_pos [t.currency.future]) _

theorem recover_adj (sub : V ⊆ late c s)
    (le : p + Studio.gain c.z 0 ≤ hi)
    (a : Adapted W Ω T) (sym : SymF T) (moderate : ∃ b, PriceOn Ω b T)
    (d : PriceOn Ω (p + 50000*W) (F' - T))
    (edge : ∀ u ∈ Ω, u 2 = s.other / s.α → T u = 0)
    (tapped : c.Tapped s (p + 50000*W) T) :
    PriceOn Ω p T := by
  obtain ⟨_, split, soft, hard⟩ := tapped
  have subΩ : Ω ⊆ bed c s (late c s) := fun _ hu => ⟨hu.1, sub hu.2⟩
  have pos := c.tool_pos
  apply Raw.bootstrap _ pos moderate
  intro b paid
  rcases le_total p b with e | e
  · exact paid.mono ((min_le_left ..).trans e)
  have div_paid := h.improve_div t v a ((add_le_add_left e _).trans le)
    (d.mono (add_le_add_left e _)) paid
  have goal : b + 20000*W ≤ p + 50000*W := by linarith only [pos,e]
  have result := RecoveryKit.recover t.proper.valid t.eligible.trains.timber
    v.span v.reach t.tool_le a (fun _ _ => sym _) moderate
    (split.restrict subΩ) ((soft.subset subΩ).mono goal) ((hard.subset subΩ).mono goal)
    (fun u hu r j => by rw [edge u hu r]; exact Price.zero)
    div_paid
  exact result.mono ((min_le_right ..).trans (by linarith only [pos]))

theorem recover (sub : V ⊆ late c s)
    (le : p + W + Studio.gain c.z 0 ≤ hi)
    (a : Adapted c.cartWidth V T) (sym : SymF T) (moderate : ∃ b, PriceOn V b T)
    (d : PriceOn V (p + 100000*W) (F - T))
    (rear : ∀ X ∈ door c (reef s), T X = 0)
    (tapped : c.Tapped s (p + 100000*W) (c.carry s T)) :
    PriceOn V p T := by
  obtain ⟨_, paid⟩ := moderate
  have pos := c.tool_pos
  have cost := t.tool_le
  refine (t.cash v (h.recover_adj t v sub le (t.carried a)
    (sym_carry sym) ⟨_, t.lifted paid⟩ ?_ ?_
    (tapped.mono (by linarith only [pos])))).mono (by linarith only [cost])
  · rw [← carry_sub]
    exact (t.lifted d).mono (by linarith only [pos,cost])
  · intro u hu he
    rw [carry, rear _ ((anchor t).reef_edge ⟨hu.1, sub hu.2⟩ he), map_zero]

end Wage

/-! ### Retained residual -/

public abbrev due (c : Chamber) : MF :=
  fun X => c.shadow (c.ann.level X) • (c.lead.take 0).F1 X

public theorem arrears_eq (w : Wind c.full) :
    c.arrears w = (w.take 0).F1 - c.due := rfl

public theorem price_due (b : Anchored c s)
    (h : ∀ X ∈ V, X ∈ door c (gate c) → Price p ((c.lead.take 0).F1 X))
    (sub : V ⊆ c.lowTrail s) :
    PriceOn V p c.due := by
  intro X hx
  by_cases e : c.shadow (c.ann.level X) = 0
  · rw [due,e,zero_smul]; exact Price.zero
  have d := h X hx ⟨b.shadow_gate e, (b.trail_door (sub hx)).2⟩
  have a : Price 0 (c.shadow (c.ann.level X)) :=
    Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
  simpa only [zero_add] using a.smul d

namespace Live
variable [RawTheory] [Logic.Theory] {A : c.Allow} {k : Wind c.full}
  (h : c.Live s A k) (t : c.Ticket s G w j)
include h t

public theorem F1_adapted : Adapted c.cartWidth V (k.take 0).F1 :=
  (Ticket.unif (wide_F1 t.full.toWorks (h.fine t))).mono t.full.w.le

public theorem wage
    (win : c.full.Window c.z 0 0 (k.program 0) V hi) :
    c.Wage s V (k.take 0).g0 (k.take 0).F hi := by
  have a := win.recover (k.take 0) rfl rfl (h.fine t) (h.sym t) (h.bid t).warm
  apply wage_of_take t.full (h.fine t) (h.sym t) (h.bid t).warm a
  rw [Wind.take, Studio.single_g0, Wind.metric_zero]
  · exact h.wears
  · exact t.full.cap_pos

variable [RoomTheory] [ElemTheory] [ArcTheory] [Studio.BonusTheory] [RecoveryKit]
local notation "W" => c.toolWidth

/-- Recover the surrogate equation on this channel, from tests on the arrears. -/
public theorem recover (lead : c.Live s A c.lead)
    (v : Channel c s V) (sub : V ⊆ late c s)
    (win : c.full.Window c.z 0 0 (k.program 0) V hi)
    (le : p + W + Studio.gain c.z 0 ≤ hi)
    (due_price : PriceOn V (p + 100000*W) c.due)
    (gap : PriceOn V (p + 100000*W) ((k.take 0).F - (k.take 0).F1))
    (rear : Set.EqOn (k.take 0).F1 (c.lead.take 0).F1 (door c (reef s)))
    (tapped : c.Tapped s (p + 100000*W) (c.carry s (c.arrears k))) :
    PriceOn V p (k.take 0).F1 := by
  rw [← sub_add_cancel (k.take 0).F1 c.due, ← arrears_eq]
  refine ((h.wage t win).recover t v sub le ?_ ?_ ?_ ?_ ?_ tapped).add
    (due_price.mono (le_add_of_nonneg_right (mul_nonneg (by norm_num) c.tool_pos.le)))
  · have wide : width s ≤ c.cartWidth := by xpay s.weight_pos [t.currency.future]
    exact (h.F1_adapted t).sub ((((anchor t).shadow_adapted.mono wide).restrict v.sub).smul
      (lead.F1_adapted t))
  · exact fun X => (sym_F1 t.full.toWorks (h.fine t) (h.sym t) X).sub
      ((sym_F1 t.full.toWorks (lead.fine t) (lead.sym t) X).smul _)
  · have f := floor_F1 t.full (h.fine t) (h.bid t).warm
    exact ⟨_, fun X hx => ((f X).mono (min_le_left ..)).sub
      ((due_price X hx).mono (min_le_right ..))⟩
  · rw [arrears_eq, sub_sub_eq_add_sub, add_sub_right_comm]
    exact gap.add due_price
  · intro X hx
    rw [arrears, rear hx, (anchor t).reef_shadow hx, one_smul, sub_self]

end Live
end Chamber

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
