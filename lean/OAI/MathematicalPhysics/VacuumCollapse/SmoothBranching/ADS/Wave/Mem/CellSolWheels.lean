module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGlass

/-!
# Profile iteration and error criteria

Profile perturbations in the reflecting proof (ADS hcell). We isolate
the error between true and leading equations, then state the estimates
for it (`Wheels`), including
a contracting **secant** estimate. From them we prove the profile
solution contract (`solTheory`): nonlinear solution by Picard,
control of the true Jacobian, Picard again for its inverse,
dependence in families.

The error criteria include analyticity on certain paths. To get analytic
solution families in a regime where some terms would require a prohibitively
small path radius in the original equations, we will need the arc property
on certain *macroscopic* paths here - see `Wheels.arc`. In contrast, for
linear inversion about the solution we need only the secant estimate and
analyticity in *tiny* directions (available already from `CoverTheory`).
In particular we need not pay a possibly large radius loss for Cauchy
bounds on the full drift.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealArith

open ZoomCalc

section
variable [Request] [Design] [Block] [Loom]

namespace Seat

/-- A particular problem within the leading hypotheses. -/
structure Cabin (s : Seat) (M : Meter) (full : Bool) (p : ℝ) (lock still : Bool) : Prop
    extends Head s M full, Meter.Use M full p lock still

namespace Cabin

variable {s : Seat} {M : Meter} {full : Bool} {p : ℝ} {lock still : Bool}

theorem ker (h : Cabin s M full p lock still) : s.Kernel M p lock still :=
  h.toHead.kernel h.toUse

end Cabin
end Seat

namespace Meter

/-- Horizon for solving. Error estimates will also be tested
out to horizon -H. -/
abbrev pad (M : Meter) : ℝ := -M.H / 10

/-- Target cost for errors. -/
abbrev tab (M : Meter) (p : ℝ) : ℝ := M.toll p / 10

/-- Both row estimates wanted on increments. -/
structure Raised (M : Meter) (q : ℝ) (y : Vars) : Prop extends M.Box q y where
  keen : M.Clear (q + M.D) y

end Meter

section
variable [Through]

namespace Seat
variable (s : Seat) (M : Meter)

/-- Nonlinear error against the principal linearization.
Includes even the nonlinearity in the leading system. -/
def drift (lock : Bool) (lam : K) (z : Vars) : Vars :=
  s.eqn lock lam z - s.jac lock z - lam • s.jdose

structure Ride (p : ℝ) (lock still : Bool) (lam : K) (z : Vars) : Prop where
  pool : s.Pool M p still z
  ball : M.Ball M.pad z
  static : M.primary = true → Price M.r z.f
  splash : s.Splash M p lock lam
  charge : Price (M.pad + M.D) lam

/-- Error estimates at a particular width, for sharp visits. -/
structure Motion (p : ℝ) (lock still : Bool) : Prop where
  value {z} : s.Ride M p lock still 0 z →
    M.Box (-M.tab p) (s.drift lock 0 z) ∧
    M.Load (M.R - M.tab p) (s.drift lock 0 z - s.tilt)
  lip {lam z lam' z' q} :
    s.Ride M p lock still lam z → s.Ride M p lock still lam' z' →
    M.pad ≤ q → Price (q + M.D) (lam - lam') → M.Ball q (z - z') →
    M.Raised (q + 4 * M.H / 5) (s.drift lock lam z - s.drift lock lam' z')

end Seat

class Wheels : Prop where
  tilt {s : Seat} {M} : s.Sturdy M →
    s.Pool M M.r M.primary s.tilt ∧ M.Clear (M.D - M.toll M.r) s.tilt
  motion {s : Seat} {M full p lock still} :
    s.Cabin M full p lock still → s.Motion M p lock still
  arc {s : K → Seat} {M full} {a : K} {z} :
    Seat.HeadArc s M full → Price 0 a → Arc z →
    (∀ t ∈ delta, (s (a * t)).Ride M M.r (!M.primary) M.primary 0 (z t)) →
    (M.primary = false → ∀ t ∈ delta, M.Ball (20 * M.H) (z t - z 0)) →
    Arc fun t => (s (a * t)).drift (!M.primary) 0 (z t)
end
end

/-! ## Crude envelope costs -/

variable [Request] [Design] [Block] [Loom]

omit [Request] [Design] [Block] [Loom] in
theorem helDiff_price {I A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {g : I → Fin 2 → A} {q : ℝ} (h : Price q g) : Price q (helDiff g) :=
  fun i => (h i 1).sub (h i 0)

namespace Meter

variable {M : Meter} {s : Seat} {p q : ℝ} {z : Vars}

private theorem Good.pc_bound (h : M.Good) (hp : M.Width p) (i : Clr) :
    (s.venue M.r M.sat p).pc i ≤ 2 := by
  have h₁ : p ≤ 2 := by price [hp]
  have h₂ : M.sat ≤ 2 := by price [h.sat]
  unfold Venue.pc Venue.pw
  split
  · exact h₁
  · exact max_le h₁ h₂

/-- Ordinary sup price with ample slack controls even both kinds of envelopes
on width-controlled profiles. -/
theorem Good.crude [ArcTheory] (h : M.Good) (hp : M.Width p)
    (hf : (s.venue M.r M.sat p).Fit z) (hq : Price (q + 10) z) :
    M.Ball q z ∧ M.Raised q z := by
  obtain ⟨hm, hf', hu, hn, _, _, hh⟩ := Vars.price_iff.mp hq
  have l := h.ledger
  have lk : q + 6 + M.k ≤ q + 10 := by rarith [l]
  have l0 : q + 6 ≤ q + 6 + M.k := by rarith [l]
  have ld : q + M.D ≤ q + 6 := by rarith [l]
  have ll : q + M.L ≤ q + 6 := by rarith [l]
  have lp := hq.mono (l0.trans lk)
  have pc (i : Clr) : q + 6 + M.k ≤ q + 10 - (s.venue M.r M.sat p).pc i := by
    rarith [l, h.pc_bound (s := s) hp i]
  have b : M.Bright (q + 6) z :=
    { price := lp
      m := hm.mono lk
      f := hf'.mono lk
      dm i j := (((hf.m i).ribbon j).speed (hm i j)).mono (pc i)
      df i j := (((hf.f i).ribbon j).speed (hf' i j)).mono (pc i)
      du i j y := (((hf.u i).web j).speed (hu i j) y).mono (l0.trans (pc i)) }
  have c : M.Clear (q + 6) z :=
    ⟨⟨lp, hn.mono lk⟩, fun i j => (b.dm i j).mono l0, fun i j => (b.df i j).mono l0, b.du⟩
  have harm : Price (q + 2 * M.r) z.harm := hh.mono (by rarith [l])
  have lr : q + M.r ≤ q + 10 := by rarith [l]
  exact ⟨⟨b.toLight.mono ld, b.mono ll, harm,
      (helDiff_price hm).mono (by rarith [l]),
      (helDiff_price hf').mono (by rarith [l]),
      (helDiff_price hu).mono lr⟩,
    ⟨c.toLoad.mono ld, c.mono ll, harm,
      (helDiff_price hm).mono (by rarith [l]),
      (helDiff_price hf').mono lr, (helDiff_price hu).mono lr⟩,
    c.mono ld⟩

theorem Raised.add {y} (h : M.Raised q z) (g : M.Raised q y) : M.Raised q (z + y) :=
  ⟨h.toBox.add g.toBox, h.keen.add g.keen⟩

theorem Raised.smul {a : K} (h : M.Raised q z) (ha : Price p a) :
    M.Raised (p + q) (a • z) :=
  ⟨h.toBox.smul ha, by rw [add_assoc]; exact h.keen.smul ha⟩

theorem Raised.zero : M.Raised q 0 := ⟨.zero, .zero⟩

theorem Raised.sub {y} (h : M.Raised q z) (g : M.Raised q y) : M.Raised q (z - y) :=
  ⟨h.toBox.sub g.toBox, h.keen.sub g.keen⟩

theorem Raised.mono (h : M.Raised q z) (hp : p ≤ q) : M.Raised p z :=
  ⟨h.toBox.mono hp, h.keen.mono (add_le_add_left hp _)⟩

theorem Raised.close (h : ∀ p < q, M.Raised p z) : M.Raised q z := by
  refine ⟨.close fun p hp => (h p hp).toBox, .close fun p hp => ?_⟩
  simpa only [sub_add_cancel] using (h _ (sub_lt_iff_lt_add.mpr hp)).keen

omit [Block] [Loom] in
theorem totals (M : Meter) (p : ℝ) :
    0 ≤ M.fee p ∧
    100 * M.fee p ≤ M.tab p ∧
    10 * M.tab p ≤ M.toll p ∧
    1000000 * M.toll p ≤ M.H ∧
    0 < M.H ∧ M.pad = -M.H / 10 := by
  refine ⟨?_, ?_, ?_, (M.losses p).2.2.2, M.H_pos, rfl⟩
  · rarith [M.losses p]
  · unfold tab; rarith [M.losses p]
  · unfold tab; rarith []

end Meter

namespace Seat

variable {s : Seat} {M : Meter} {p q : ℝ} {full lock still : Bool}
variable {x y z : Vars}

local notation "V" => s.Pool M p still

theorem Pool.zero : V 0 := ⟨.zero, fun _ => .zero⟩

theorem Pool.add (h : V x) (g : V y) : V (x + y) :=
  ⟨h.1.add g.1, fun ht => (h.2 ht).add (g.2 ht)⟩

theorem Pool.neg (h : V x) : V (-x) :=
  ⟨h.1.neg, fun ht => (h.2 ht).neg⟩

theorem Pool.sub (h : V x) (g : V y) : V (x - y) :=
  ⟨h.1.sub g.1, fun ht => (h.2 ht).sub (g.2 ht)⟩

theorem Pool.smul (h : V x) (a : K) : V (a • x) :=
  ⟨h.1.smul a, fun ht => (h.2 ht).smul a⟩

namespace Kernel

local notation "J" => s.jac lock
local notation "R" => s.resolvent lock
variable (h : s.Kernel M p lock still)
include h

theorem inv_eq (hx : V x) (he : J x = y) : R y = x :=
  he ▸ h.inv_left hx

theorem jac_zero : J 0 = 0 := by simpa using h.jac_smul .zero 0

theorem jac_neg (hx : V x) : J (-x) = -J x := by
  simpa only [neg_one_smul] using h.jac_smul hx (-1)

theorem jac_sub (hx : V x) (hy : V y) : J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, h.jac_add hx hy.neg, h.jac_neg hy, ←sub_eq_add_neg]

theorem inv_zero : R 0 = 0 := h.inv_eq .zero h.jac_zero

theorem inv_add (hx : V x) (hy : V y) : R (x + y) = R x + R y :=
  h.inv_eq ((h.inv_pool hx).add (h.inv_pool hy)) (by
    rw [h.jac_add (h.inv_pool hx) (h.inv_pool hy), h.inv_right hx, h.inv_right hy])

theorem inv_neg (hx : V x) : R (-x) = -R x :=
  h.inv_eq (h.inv_pool hx).neg (by rw [h.jac_neg (h.inv_pool hx), h.inv_right hx])

theorem inv_sub (hx : V x) (hy : V y) : R (x - y) = R x - R y := by
  rw [sub_eq_add_neg, h.inv_add hx hy.neg, h.inv_neg hy, ←sub_eq_add_neg]

end Kernel

theorem Head.cabin (h : s.Head M full) :
    s.Cabin M full M.r (!M.primary) M.primary :=
  ⟨h, h.good.r, le_rfl, le_rfl, fun _ hp => ⟨hp, rfl⟩⟩

theorem Head.cabin_any (h : s.Head M true)
    (hp : M.Width p) (hl : lock ≤ !M.primary) (hr : still ≤ M.primary) :
    s.Cabin M true p lock still :=
  ⟨h, hp, hl, hr, by simp⟩

section
variable [Through] [CoverTheory] [ArcTheory]

open Filter

namespace Cabin

variable (h : s.Cabin M full p lock still)
include h

omit [Through] [CoverTheory] in
theorem crude (hx : V x) (hq : Price q x) :
    M.Ball (q - 10) x ∧ M.Raised (q - 10) x :=
  h.good.crude h.width hx.1 (by simpa only [sub_add_cancel] using hq)

omit [Through] [CoverTheory] [ArcTheory] in
theorem bound (hx : M.Ball q x) : Price q x :=
  hx.light.price.mono (by rarith [h.good.ledger])

/-- Wallet for the profile ball, including the venue restrictions. -/
def purse (h : s.Cabin M full p lock still) : Wallet Vars where
  val q x := V x ∧ M.Ball q x
  law :=
    { zero := ⟨.zero, .zero⟩
      add a b := ⟨a.1.add b.1, a.2.add b.2⟩
      mono a g := ⟨a.1, a.2.mono g⟩
      smul g a := ⟨a.1.smul _, a.2.smul g⟩
      close a := ⟨(a _ (sub_one_lt _)).1, .close fun _ g => (a _ g).2⟩
      bound a := h.bound a.2
      limit {q u x} hu a := by
        have hx : V x :=
          ⟨((CoverTheory.room _).cash.limit hu
              (a.mono fun _ g => ⟨g.1.1, h.bound g.2⟩)).1,
           fun ht => .limit hu (a.mono fun _ g => g.1.2 ht)⟩
        obtain ⟨n, ⟨hn, b⟩, d⟩ := (a.and (hu (q + 10))).exists
        have e := (h.good.crude h.width (hn.sub hx).1 d).1
        exact ⟨hx, sub_sub_cancel (u n) x ▸ b.sub e⟩ }

omit [Through] [CoverTheory] [ArcTheory] in
theorem cap (hx : M.Raised q x) : Price q x :=
  hx.load.price.mono (by rarith [h.good.ledger])

def raised (h : s.Cabin M full p lock still) : Wallet Vars where
  val q x := V x ∧ M.Raised q x
  law :=
    { zero := ⟨.zero, .zero⟩
      add a b := ⟨a.1.add b.1, a.2.add b.2⟩
      mono a g := ⟨a.1, a.2.mono g⟩
      smul g a := ⟨a.1.smul _, a.2.smul g⟩
      close a := ⟨(a _ (sub_one_lt _)).1, .close fun _ g => (a _ g).2⟩
      bound a := h.cap a.2
      limit {q u x} hu a := by
        have hx : V x :=
          ⟨((CoverTheory.room _).cash.limit hu
              (a.mono fun _ g => ⟨g.1.1, h.cap g.2⟩)).1,
           fun ht => .limit hu (a.mono fun _ g => g.1.2 ht)⟩
        obtain ⟨n, ⟨hn, b⟩, d⟩ := (a.and (hu (q + 10))).exists
        have e := (h.good.crude h.width (hn.sub hx).1 d).2
        exact ⟨hx, sub_sub_cancel (u n) x ▸ b.sub e⟩ }

theorem has (hx : V x) : h.purse.Has x :=
  let ⟨_, g⟩ := (CoverTheory.room _).finite hx.1
  ⟨_, hx, (h.crude hx g).1⟩

end Cabin
end

variable {lam : K}

theorem Splash.zero : s.Splash M p lock 0 :=
  ⟨.zero, fun h => (h rfl).elim⟩

theorem Splash.permit (a : s.Splash M p lock lam) (g : M.Good) :
    s.Permit M.sat p lam := by
  refine ⟨a.val.high (by rarith [g.ledger]), ?_⟩
  intro ne
  rw [(a.on ne).2.2.1]
  exact ⟨(a.on ne).2.1, g.sat.2⟩

theorem Ride.normal (a : s.Ride M p lock still lam z) (g : M.Good) :
    (s.venue M.r M.sat p).Normal M.primary z :=
  ⟨g.ball_visit a.pool.1 (a.ball.mono (by rarith [M.totals p])), a.static⟩

namespace Cabin

variable (h : s.Cabin M full p lock still)
local notation "ride" => s.Ride M p lock still
include h

theorem stop (a : ride lam z) : s.Stop M.primary M.r M.sat p z :=
  ⟨h.toSound, h.width.1, h.width.2, (a.normal h.good).toVisit⟩

theorem opening (a : ride lam z) : s.Opening M.primary M.r M.sat p z p :=
  ⟨le_rfl, by price [h.width], .inr (a.normal h.good)⟩

theorem still_primary (hr : still = true) : M.primary = true := by
  apply le_antisymm
  · cases M.primary <;> decide
  · rw [←hr]; exact h.rest_le

theorem spray_pool (a : s.Splash M p lock lam) : V (lam • s.jdose) := by
  by_cases e : lam = 0
  · rw [e, zero_smul]; exact .zero
  obtain ⟨hp, ha, rfl, _⟩ := a.on e
  apply Pool.smul
  exact ⟨(h.dose hp ha).1, fun hr => by have := h.still_primary hr; simp [hp] at this⟩

variable [Through] [CoverTheory]

theorem frame (a : ride lam z) : s.Frame M.primary M.r M.sat p z lam :=
  CoverTheory.frame (h.stop a) (a.splash.permit h.good)

theorem slopes (a : ride 0 z) : s.Slopes M.r M.sat p z lock :=
  CoverTheory.slopes (h.stop a) (a.normal h.good) _

theorem eqn_pool (a : ride lam z) : V (s.eqn lock lam z) := by
  refine ⟨(h.frame a).eqn (h.opening a) lock, ?_⟩
  intro hr
  have hp := h.still_primary hr
  have e : lam = 0 := by
    by_contra hn
    have := (a.splash.on hn).1
    simp [hp] at this
  subst lam
  have b := h.stop a
  rw [hp] at b
  exact CoverTheory.rest b (h.rest hp) (a.pool.2 hr) _

theorem drift_pool (a : ride lam z) : V (s.drift lock lam z) :=
  ((h.eqn_pool a).sub (h.ker.jac_pool a.pool)).sub (h.spray_pool a.splash)

end Cabin

/-! ## From secants to slopes -/

section

variable [Through] [CoverTheory] [ArcTheory] [Wheels]

namespace Cabin

variable (h : s.Cabin M full p lock still)
local notation "ride" => s.Ride M p lock still
include h

/-- First work in tiny but otherwise generic directions. -/
theorem tiny (a : ride 0 z) (hq : 300 ≤ q) (hx : h.purse q x)
    (hl : Price (q + M.D) lam)
    (on : lam ≠ 0 → M.primary = false ∧ s.Active 0 ∧ p = auxTop ∧ lock = false) :
    ∃ y, h.raised (q + 4 * M.H / 5) y ∧
      HasDifZ (fun t : K => s.eqn lock (t • lam) (z + t • x)) 0 1
        (y + s.jac lock x + lam • s.jdose) := by
  have ledger := h.good.ledger
  have hp : M.pad ≤ q := by rarith [M.totals p, hq]
  have small {t} (ht : t ∈ delta) : h.purse q (t • x) :=
    hx.smul0 (High.price ht)
  have lval {t} (ht : t ∈ delta) : Price (q + M.D) (t • lam) :=
    zero_add (q + M.D) ▸ (High.price ht).smul hl
  have b {t} (ht : t ∈ delta) : ride (t • lam) (z + t • x) :=
    { pool := a.pool.add (small ht).1
      ball := a.ball.add ((small ht).2.mono hp)
      static := fun e =>
        (a.static e).add (((small ht).price.mono (by rarith [ledger, hq])).2.1)
      splash :=
        ⟨(lval ht).mono (by rarith [ledger, hq]),
         fun ne => on (by rintro rfl; exact ne (smul_zero _))⟩
      charge := (lval ht).mono (add_le_add_left hp _) }
  have ar : Arc (fun t : K => s.eqn lock (t • lam) (z + t • x)) := by
    refine (CoverTheory.arc (s := fun _ => s) (z := fun t => z + t • x)
      (lam := fun t => t • lam)
      (fun t ht => ⟨h.stop (b ht), (b ht).splash.permit h.good⟩)
      (.const _) (.gline ..) (.smul .id (.const _)) (fun _ => .const _) ?_).2.2 lock
    intro t ht
    simp only [zero_smul, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [motion]
    exact ((small ht).price.mono hq).2.1
  have j (t : K) : s.jac lock (z + t • x) = s.jac lock z + t • s.jac lock x := by
    rw [h.ker.jac_add a.pool (hx.1.smul _), h.ker.jac_smul hx.1]
  let f := fun t : K => s.drift lock (t • lam) (z + t • x)
  have fa : Arc f := by
    simp only [f, drift, j, smul_assoc]
    exact (ar.gsub (.gline ..)).gsub (.gsmul .id (.const _))
  obtain ⟨d, w, _⟩ := Engine.arc_wallet_jet fa
    (W := h.raised) (p := q + 4 * M.H / 5) (x := s.drift lock 0 z)
    (fun t ht =>
      ⟨(h.drift_pool (b ht)).sub (h.drift_pool a),
       (Wheels.motion h).lip (b ht) a hp (by rw [sub_zero]; exact lval ht)
         (by rw [add_sub_cancel_left]; exact (small ht).2)⟩)
  refine ⟨_, w, ?_⟩
  have dl (u v : Vars) : HasDifZ (fun t : K => u + t • v) 0 1 v :=
    (hasDifZ_line_iff (f := fun x => x)).mpr HasDifZ.id
  have dd := (d.add (dl (s.jac lock z) (s.jac lock x))).add (dl 0 (lam • s.jdose))
  have e : (fun t : K => s.eqn lock (t • lam) (z + t • x)) =
      (fun t => f t + (s.jac lock z + t • s.jac lock x) + (0 + t • lam • s.jdose)) := by
    funext t
    rw [zero_add, add_right_comm]
    simp only [f, drift, j, smul_assoc, sub_add_cancel]
  rw [e]
  exact dd

theorem jac_error (a : ride 0 z) (hx : h.purse q x) :
    h.raised (q + 4 * M.H / 5) (s.trueJac lock 0 z x - s.jac lock x) := by
  let r := 300 - q
  obtain ⟨y, hy, d⟩ := h.tiny a (q := r + q) (by simp [r]) (hx.smul (Price.mon r)) .zero
    (fun h => (h rfl).elim)
  simp only [smul_zero, zero_smul, add_zero, hasDifZ_line_iff] at d
  have e : mon r • (s.trueJac lock 0 z x - s.jac lock x) = y := by
    rw [smul_sub, ←(h.slopes a).smul hx.1.1, ←h.ker.jac_smul hx.1, trueJac,
      d.difZ, add_sub_cancel_right]
  apply (Wallet.smul_iff (ExactPrice.mon r)).mp
  rw [e, ←add_assoc]
  exact hy

theorem jac_pool (a : ride 0 z) (hx : V x) : V (s.trueJac lock 0 z x) := by
  obtain ⟨_, g⟩ := h.has hx
  simpa only [sub_add_cancel] using (h.jac_error a g).1.add (h.ker.jac_pool hx)

theorem fuel_error (a : ride 0 z)
    (on : M.primary = false ∧ s.Active 0 ∧ p = auxTop ∧ lock = false) :
    h.raised (-M.D + 4 * M.H / 5) (s.fuel lock z - s.jdose) := by
  let r := 300 + M.D
  let u : K := mon r
  obtain ⟨y, hy, d⟩ := h.tiny a le_rfl .zero (Price.mon r) (fun _ => on)
  let f t := s.eqn lock t z
  have d' : HasDifZ f 0 u (y + u • s.jdose) := by
    rw [←hasDifZ_line_iff]
    simpa only [f, u, h.ker.jac_zero, smul_zero, add_zero, zero_add] using d
  have eu : u ≠ 0 := (ExactPrice.mon r).ne_zero
  have e : s.fuel lock z = u⁻¹ • (y + u • s.jdose) :=
    (show HasDifZ f 0 1 _ from
      (inv_mul_cancel₀ eu : u⁻¹ • u = 1) ▸ d'.dir_smul u⁻¹).difZ
  rw [e, smul_add, inv_smul_smul₀ eu, add_sub_cancel_right]
  exact (hy.smul (ExactPrice.mon r).inv.price).mono (by unfold r; rarith [])

end Cabin
end
end Seat

/-! ## Contraction lemma -/

open Filter

/-- A step contracting in a profile wallet. -/
structure Pull (W : Wallet Vars) (p d : ℝ) (f : Vars → Vars) : Prop where
  pos : 0 < d
  stays {x} : W p x → W p (f x)
  gains {x y q} : W p x → W p y → p ≤ q → W q (x - y) → W (q + d) (f x - f y)

namespace Pull

omit [Request] [Design] [Block] [Loom] in
theorem high {d : ℝ} (p : ℝ) (hd : 0 < d) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, q ≤ p + n * d := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((q - p) / d)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ hd).mp (hm.trans (Nat.cast_le.mpr hn)))

variable {W : Wallet Vars} {p d : ℝ} {f : Vars → Vars} {x y : Vars}

theorem mem (h : Pull W p d f) (hx : W p x) (n : ℕ) : W p (f^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.stays ih

theorem pair (h : Pull W p d f) (hx : W p x) (hy : W p y) (n : ℕ) :
    W (p + n * d) (f^[n] x - f^[n] y) := by
  induction n with
  | zero => simpa using hx.sub hy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul,
        ← add_assoc]
    exact h.gains (h.mem hx _) (h.mem hy _) (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) h.pos.le)) ih

theorem error (h : Pull W p d f) (hx : W p x) (hy : W p y) (ex : f x = x) (n : ℕ) :
    Price (p + n * d) (x - f^[n] y) := by
  simpa only [Function.iterate_fixed ex] using (h.pair hx hy n).price

theorem unique (h : Pull W p d f) (hx : W p x) (hy : W p y)
    (ex : f x = x) (ey : f y = y) : x = y := by
  refine sub_eq_zero.mp (PriceGroup.sep fun q => ?_)
  obtain ⟨n, hn⟩ := (high p h.pos q).exists
  simpa only [Function.iterate_fixed ey] using (h.error hx hy ex n).mono hn

theorem fixed (h : Pull W p d f) : ∃ x, W p x ∧ f x = x := by
  let s (n : ℕ) := f^[n] 0
  have m (n) : W p (s n) := h.mem .zero _
  have c : PriceCauchy s :=
    priceCauchy_of_succ fun q => (high p h.pos q).mono fun n hn =>
      (h.pair (h.stays .zero) .zero n).price.mono hn
  obtain ⟨x, l⟩ := PriceComplete.complete c
  have a : W p x := .limit l (.of_forall m)
  have b (n : ℕ) : W (p + n * d) (x - s n) := by
    refine Wallet.val.limit (s := fun i => s i - s n) ?_ ?_
    · intro q; simpa only [sub_sub_sub_cancel_right] using l q
    filter_upwards [eventually_ge_atTop n] with i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa only [s, Function.iterate_add_apply] using h.pair (m k) .zero n
  refine ⟨x, a, sub_eq_zero.mp (PriceGroup.sep fun q => ?_)⟩
  obtain ⟨n, hn⟩ := (high p h.pos q).exists
  have hp : p ≤ p + n * d :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.pos.le)
  have r := h.gains a (m n) hp (b n)
  have t := (b (n + 1)).sub_symm
  change W _ (f^[n + 1] 0 - x) at t
  rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ←add_assoc] at t
  exact (r.sub_trans t).price.mono (hn.trans (le_add_of_nonneg_right h.pos.le))

end Pull

variable [Through]

namespace Seat

/-! ## The nonlinear solution -/

def step (s : Seat) (M : Meter) (x : Vars) : Vars :=
  s.resolvent (!M.primary) (-s.drift (!M.primary) 0 x)

variable {s : Seat} {M : Meter} {full lock still : Bool} {p q : ℝ} {x y : Vars}

variable [CoverTheory] [ArcTheory]

namespace Head

variable (h : s.Head M full)
local notation "lk" => (!M.primary)
local notation "ride" => s.Ride M M.r lk M.primary 0
local notation "w" => h.cabin.purse

theorem ride_of (a : w M.pad x) : ride x :=
  ⟨a.1, a.2,
   fun hp => by rw [a.1.1.f_rest (a.1.2 hp)]; exact .zero,
   .zero, .zero⟩

theorem step_eq (a : w M.pad x) :
    s.step M x = x - s.resolvent lk (s.eqn lk 0 x) := by
  have e := h.cabin.eqn_pool (h.ride_of a)
  unfold step drift
  rw [zero_smul, sub_zero, neg_sub,
    h.cabin.ker.inv_sub (h.cabin.ker.jac_pool a.1) e,
    h.cabin.ker.inv_left a.1]

theorem fixed_iff :
    (w M.pad x ∧ s.step M x = x) ↔ s.Root M x := by
  constructor
  · rintro ⟨a, e⟩
    rw [h.step_eq a, sub_eq_self] at e
    have z := h.cabin.ker.inv_right (h.cabin.eqn_pool (h.ride_of a))
    rw [e, h.cabin.ker.jac_zero] at z
    exact ⟨⟨h.toSound, (h.ride_of a).normal h.good, z.symm⟩, a.1.2, a.2⟩
  · intro b
    have a : w M.pad x := ⟨⟨b.normal.toFit, b.rest⟩, b.near⟩
    exact ⟨a, by rw [h.step_eq a, b.eqn, h.cabin.ker.inv_zero, sub_zero]⟩

variable [Wheels]

theorem step_bound (a : w M.pad x) : w (-M.toll M.r) (s.step M x) :=
  let b := (h.cabin.drift_pool (h.ride_of a)).neg
  let e := (Wheels.motion h.cabin).value (h.ride_of a)
  ⟨h.cabin.ker.inv_pool b, (h.cabin.ker.ball b e.1.neg).mono (by rarith [M.totals M.r])⟩

theorem pull : Pull w M.pad (M.H / 2) (s.step M) where
  pos := by rarith [M.H_pos]
  stays a := (h.step_bound a).mono (by rarith [M.totals M.r])
  gains a b hq c := by
    have e := (Wheels.motion h.cabin).lip (h.ride_of b) (h.ride_of a) hq
      (by rw [sub_self]; exact .zero) c.sub_symm.2
    refine ⟨(h.step_bound a).1.sub (h.step_bound b).1, ?_⟩
    have u := h.cabin.drift_pool (h.ride_of a)
    have v := h.cabin.drift_pool (h.ride_of b)
    unfold Seat.step
    rw [←h.cabin.ker.inv_sub u.neg v.neg, neg_sub_neg]
    exact (h.cabin.ker.ball (v.sub u) e.toBox).mono (by rarith [M.totals M.r])

theorem solved : w M.pad (s.solve M) ∧ s.step M (s.solve M) = s.solve M := by
  obtain ⟨z, g⟩ := h.pull.fixed
  exact h.fixed_iff.mpr (Classical.epsilon_spec ⟨z, h.fixed_iff.mp g⟩)

include h in
theorem resol : s.Resolution M := by
  obtain ⟨a, e⟩ := h.solved
  have t := Wheels.tilt h.toSturdy
  exact {
    toRoot := h.fixed_iff.mp ⟨a, e⟩
    ball := e ▸ (h.step_bound a).2
    tilt_fit := t.1.1
    tilt_clear := t.2
    first := by
      rw [←e]
      unfold Seat.step
      have u := h.cabin.drift_pool (h.ride_of a)
      rw [←h.cabin.ker.inv_sub u.neg t.1.neg, neg_sub_neg, ← neg_sub _ s.tilt]
      have v := (Wheels.motion h.cabin).value (h.ride_of a)
      apply (h.cabin.ker.light (u.sub t.1).neg v.2.neg).mono
      rarith [M.totals M.r]
    unique := fun b =>
      let c := h.fixed_iff.mpr b
      h.pull.unique c.1 a c.2 e
  }

end Head

omit [Through] [CoverTheory] [ArcTheory] in
private theorem turn_ball (θ : K) (b : M.Ball q x) : M.Ball q (x.turn θ) := by
  have l {p} (g : M.Light p x) : M.Light p (x.turn θ) := by
    obtain ⟨hm, hf, hu, hn, hb, hg, hh⟩ := Vars.price_iff.mp g.price
    refine ⟨⟨?_, ?_, ?_, hn, hb, ?_, ?_⟩, ?_, ?_⟩
    · exact fun i j ψ => hm i j (ψ - θ)
    · exact fun i j ψ => hf i j (ψ - θ)
    · exact fun i j ψ => hu i j (ψ - θ)
    · intro i k
      fin_cases k
      · exact hg i 0
      · exact hg i 1
      · rw [←zero_add p]
        exact ((Price.cos θ).mul (hg i 2)).sub ((Price.sin θ).mul (hg i 3))
      · rw [←zero_add p]
        exact ((Price.sin θ).mul (hg i 2)).add ((Price.cos θ).mul (hg i 3))
    · exact fun w j ψ => hh w j (ψ - θ)
    · exact fun i j ψ => g.m i j (ψ - θ)
    · exact fun i j ψ => g.f i j (ψ - θ)
  exact
    ⟨l b.light,
     ⟨l b.bright.toLight,
       fun i j => (b.bright.dm i j).shift θ,
       fun i j => (b.bright.df i j).shift θ,
       fun i j y => (b.bright.du i j y).shift θ⟩,
     fun w j ψ => b.harm w j (ψ - θ),
     fun i ψ => b.spin_m i (ψ - θ),
     fun i ψ => b.spin_f i (ψ - θ),
     fun i ψ => b.spin_u i (ψ - θ)⟩

variable [Wheels]

theorem Head.solve_next {θ frm χ} (h : s.Head M full) (g : (s.next θ frm χ).Head M full) :
    (s.next θ frm χ).solve M = (s.solve M).turn θ := by
  have a := h.ride_of h.solved.1
  have t := CoverTheory.turns (h.cabin.stop a) (a.splash.permit h.good) θ frm χ
  refine (g.resol.unique ⟨⟨g.toSound, ⟨t.stop.visit, ?_⟩, ?_⟩, ?_, turn_ball θ a.ball⟩).symm
  · exact fun hp i j ψ => a.static hp i j (ψ - θ)
  · rw [t.eqn, h.resol.eqn, Vars.Rest.zero.turn]
  · intro hp
    have u := a.pool.2 hp
    rw [u.turn]
    exact u

/-! ## Analytic families

For ordinary cells we freeze the central solution to start Picard.
After a modest shrink we never stray far enough from the center value
to spoil analyticity even on non-resonant terms.
-/

namespace HeadArc

variable {s : K → Seat} (h : Seat.HeadArc s M full)
include h
local notation "o" => Seat.solve (s 0) M
local notation "hc" => h.head 0 zero_mem_delta
local notation "w" => Cabin.purse (Head.cabin hc)

omit [Wheels] in
theorem same {t} (ht : t ∈ delta) : (h.head t ht).cabin.purse = w := by
  have e := h.fixed t ht
  simp only [Seat.marks, Prod.mk.injEq] at e
  have g := CoverTheory.same (h.head t ht).toSound (hc).toSound
    e.2.2.2.1 e.2.2.1 e.2.2.2.2 M.r
  apply Wallet.ext
  intro q x
  change (_ ∧ _) ↔ (_ ∧ _)
  unfold Pool
  rw [g]

theorem pull {t} (ht : t ∈ delta) : Pull w M.pad (M.H / 2) ((s t).step M) := by
  rw [← h.same ht]
  exact (h.head t ht).pull

theorem arc_step {a : K} {z} (ha : Price 0 a)
    (az : Engine.ArcBall w M.pad z)
    (g : M.primary = false → ∀ t ∈ delta, w (20 * M.H) (z t - o)) :
    Engine.ArcBall w M.pad (fun t => (s (a * t)).step M (z t)) := by
  have d {t} (ht : t ∈ delta) : a * t ∈ delta :=
    show High 0 (a * t) from zero_add (0 : ℝ) ▸ ha.mul_high (show High 0 t from ht)
  have b : ∀ t ∈ delta, (s (a * t)).Ride M M.r (!M.primary) M.primary 0 (z t) :=
    fun t ht => (h.head _ (d ht)).ride_of (by rw [h.same (d ht)]; exact az.bound _ ht)
  refine ⟨?_, fun t ht => (h.pull (d ht)).stays (az.bound _ ht)⟩
  unfold Seat.step
  refine h.resolvent ha (Wheels.arc h ha az.arc b ?_).gneg ?_
  · exact fun hp t ht => ((g hp t ht).sub_trans (g hp _ zero_mem_delta).sub_symm).2
  · intro t ht
    have k := (h.head _ (d ht)).cabin
    exact ⟨(k.drift_pool (b t ht)).neg,
      ((Wheels.motion k).value (b t ht)).1.neg.mono (by rarith [M.totals M.r])⟩

theorem arc_solve {a : K} (ha : Price (if M.primary then 0 else 40 * M.H) a) :
    Arc fun t => (s (a * t)).solve M := by
  have ha0 := ha.mono (q := 0) (by split; exact le_rfl; rarith [M.H_pos])
  have d {t} (ht : t ∈ delta) : a * t ∈ delta :=
    show High 0 (a * t) from zero_add (0 : ℝ) ▸ ha0.mul_high (show High 0 t from ht)
  obtain ⟨center, fixed⟩ := (hc).solved
  have v : Engine.ArcBall w M.pad (fun _ => o) := ⟨.const _, fun _ _ => center⟩
  have c : Engine.ArcBall w M.pad (fun t => (s t).step M o) := by
    simpa only [one_mul] using h.arc_step Price.one v
      (fun _ _ _ => by rw [sub_self]; exact .zero)
  have near (hp : M.primary = false) {t} (ht : t ∈ delta) :
      w (20 * M.H) ((s (a * t)).step M o - o) := by
    have hn := ha.mul (High.price (show High 0 t from ht))
    simp only [add_zero, hp, Bool.false_eq_true, ↓reduceIte] at hn
    have e := (c.first (by rarith [M.H_pos]) hn).mono
      (q := 20 * M.H) (by rarith [M.totals M.r])
    rwa [fixed] at e
  let z n t := ((s (a * t)).step M)^[n] o
  have zs (n) : Engine.ArcBall w M.pad (z n) ∧
      (M.primary = false → ∀ t ∈ delta, w (20 * M.H) (z n t - o)) := by
    induction n with
    | zero => exact ⟨v, fun _ _ _ => by simp [z]; exact .zero⟩
    | succ n ih =>
      rw [show z (n + 1) = (fun t => (s (a * t)).step M (z n t)) from
        funext fun _ => Function.iterate_succ_apply' ..]
      exact ⟨h.arc_step ha0 ih.1 ih.2, fun hp t ht =>
        (((h.pull (d ht)).gains (ih.1.bound _ ht) center (by rarith [M.totals M.r])
          (ih.2 hp t ht)).mono (by rarith [M.H_pos])).sub_trans (near hp ht)⟩
  refine Gauze.arc fun e => arc_of_approx fun _ hr q => ?_
  obtain ⟨n, hn⟩ := (Pull.high M.pad (hc).pull.pos q).exists
  refine ⟨_, e.arc (zs n).1.arc, fun t ht => ?_⟩
  rw [← e.sub]
  have g := d (ht.high hr)
  have f := (h.head _ g).solved
  rw [h.same g] at f
  exact e.price (((h.pull g).error f.1 center f.2 n).mono hn)

end HeadArc

/-! ## Solving the linearized equation -/

def stepLin (s : Seat) (M : Meter) (lock : Bool) (y x : Vars) : Vars :=
  x + s.resolvent lock (y - s.trueJac lock 0 (s.solve M) x)

namespace Cabin

variable (h : s.Cabin M true p lock still)
local notation "w" => h.purse
local notation "V" => s.Pool M p still
local notation "L" => s.trueJac lock 0 (s.solve M)
local notation "J" => s.jac lock
local notation "R" => s.resolvent lock
local notation "f" => s.stepLin M lock
include h

theorem base : s.Ride M p lock still 0 (s.solve M) :=
  let a := h.toHead.resol
  ⟨⟨a.normal.toFit.mono h.width.1, fun hr => a.rest (h.still_primary hr)⟩,
   a.near, a.normal.static, .zero, .zero⟩

theorem add_L {z} (hx : V x) (hz : V z) : L (x + z) = L x + L z :=
  (h.slopes h.base).add hx.1 hz.1

theorem stepLin_fixed (hx : V x) (hy : V y) : f y x = x ↔ L x = y := by
  rw [stepLin, add_eq_left]
  constructor
  · intro e
    have g := h.ker.inv_right (hy.sub (h.jac_pool h.base hx))
    rw [e, h.ker.jac_zero] at g
    exact (sub_eq_zero.mp g.symm).symm
  · rintro rfl
    rw [sub_self, h.ker.inv_zero]

theorem stepLin_error {z} (hx : V x) (hy : V y) (hz : w q z) :
    let e := f y (x + z) - f y x
    w (q + 2 * M.H / 3) e ∧ M.Bright (q + M.D + 2 * M.H / 3) e := by
  have a := h.jac_pool h.base hx
  have b := h.jac_pool h.base hz.1
  have e : f y (x + z) - f y x = -R (L z - J z) := by
    unfold stepLin
    rw [h.add_L hx hz.1, ← sub_sub y,
      h.ker.inv_sub (hy.sub a) b, h.ker.inv_sub b (h.ker.jac_pool hz.1),
      h.ker.inv_left hz.1]
    abel
  dsimp only
  rw [e]
  obtain ⟨g, k⟩ := h.jac_error h.base hz
  exact
    ⟨⟨(h.ker.inv_pool g).neg,
       (h.ker.ball g k.toBox).neg.mono (by rarith [M.totals p])⟩,
     (h.ker.bright g k.keen).neg.mono (by rarith [M.totals p])⟩

theorem stepLin_zero : f y 0 = R y := by
  have a : L 0 = 0 := by
    have b := h.add_L .zero .zero
    rw [zero_add] at b
    exact add_eq_left.mp b.symm
  rw [stepLin, a, sub_zero, zero_add]

theorem pullLin (hy : V y) (h0 : w q (R y)) :
    Pull w q (2 * M.H / 3) (f y) where
  pos := by rarith [M.H_pos]
  stays {x} hx := by
    have b := (h.stepLin_error .zero hy hx).1
    rw [zero_add, h.stepLin_zero] at b
    exact sub_add_cancel (f y x) (R y) ▸ (b.mono (by rarith [M.H_pos])).add h0
  gains _ hz _ d := by
    have b := (h.stepLin_error hz.1 hy d).1
    rwa [add_sub_cancel] at b

/-- Uniqueness pooled; costs here needn't be uniform. -/
theorem unique {z} (hx : V x) (hz : V z) (e : L x = L z) : x = z := by
  have hy := h.jac_pool h.base hz
  obtain ⟨i, hi⟩ := h.has hx
  obtain ⟨j, hj⟩ := h.has hz
  obtain ⟨k, hk⟩ := h.has (h.ker.inv_pool hy)
  exact (h.pullLin hy (hk.mono (min_le_left k (min i j)))).unique
    (hi.mono (min_le_of_right_le (min_le_left ..)))
    (hj.mono (min_le_of_right_le (min_le_right ..)))
    ((h.stepLin_fixed hx hy).mpr e) ((h.stepLin_fixed hz hy).mpr rfl)

local notation "u" => s.returner M lock

theorem back_eq (hx : V x) (e : L x = y) : u y = x := by
  have a : (s.venue M.r M.sat auxTop).Fit x := hx.1.mono h.width.2
  have b : (s.venue M.r M.sat auxTop).Fit (u y) ∧ L (u y) = y :=
    Classical.epsilon_spec
      (p := fun z => (s.venue M.r M.sat auxTop).Fit z ∧ L z = y)
      ⟨x, a, e⟩
  exact (h.toHead.cabin_any h.good.top h.lock_le (Bool.false_le _)).unique
    ⟨b.1, by simp⟩ ⟨a, by simp⟩ (b.2.trans e.symm)

theorem back (hy : V y) (h0 : w q (R y)) : w q (u y) ∧ L (u y) = y := by
  obtain ⟨z, hz, e⟩ := (h.pullLin hy h0).fixed
  have t := (h.stepLin_fixed hz.1 hy).mp e
  rw [h.back_eq hz.1 t]
  exact ⟨hz, t⟩

omit [Wheels] in
theorem sharp0 (hy : V y) (b : M.Box q y) : w (q - M.toll p) (R y) :=
  ⟨h.ker.inv_pool hy, (h.ker.ball hy b).mono (by rarith [M.totals p])⟩

theorem sharp (hy : V y) (b : M.Box q y) :
    M.Ball (q - M.toll p) (u y) ∧
    M.Ball (q + M.H / 2) (u y - R y) ∧
    M.Bright (q + M.D + M.H / 2) (u y - R y) := by
  obtain ⟨j, e⟩ := h.back hy (h.sharp0 hy b)
  have g := h.stepLin_error .zero hy j
  dsimp only at g
  rw [zero_add, (h.stepLin_fixed j.1 hy).mpr e, h.stepLin_zero] at g
  exact ⟨j.2, g.1.2.mono (by rarith [M.totals p]), g.2.mono (by rarith [M.totals p])⟩

omit [Wheels] in
theorem cheap (hy : V y) (b : Price q y) : w (q - 11) (R y) :=
  (h.sharp0 hy (h.crude hy b).2.toBox).mono (by rarith [M.totals p, h.good.ledger])

theorem back_pool (hy : V y) : V (u y) ∧ L (u y) = y :=
  let ⟨_, b⟩ := h.has (h.ker.inv_pool hy)
  let t := h.back hy b
  ⟨t.1.1, t.2⟩

end Cabin

omit [Through] [CoverTheory] [ArcTheory] [Wheels] in
private theorem box_rest (g : M.Good) (hp : M.primary = true)
    (hy : (s.venue M.r M.sat p).Fit y) (hr : y.Rest) (b : Price q y) : M.Box (q - M.D) y := by
  have k : M.k = 0 := (g.primary hp).symm ▸ (show Meter.preset.k = 0 from rfl)
  have d : M.r = M.D := by rw [g.primary hp]; rfl
  have t : M.Load q y := ⟨b, by rw [k, add_zero]; exact b.2.2.2.1⟩
  refine
    { load := by rw [sub_add_cancel]; exact t
      clear := ⟨t.mono (by rarith [g.ledger]), ?_, ?_, ?_⟩
      harm := by rw [hr.harm]; exact .zero
      spin_m := ?_
      spin_f := ?_
      spin_u := ?_ }
  · intro i j
    rw [funext (hr.m i j)]
    exact .const _
  · intro i j
    rw [funext (hr.f i j)]
    exact .const _
  · intro i j z
    rw [funext (hr.u i j)]
    exact .const _
  · intro i
    rw [helDiff, hy.m_rest hr i, sub_self]
    exact .zero
  · rw [d, sub_add_cancel]
    exact helDiff_price b.2.1
  · rw [d, sub_add_cancel]
    exact helDiff_price b.2.2.1

theorem Head.sensitivity (h : s.Head M true) (hp : M.Width p) (hl : lock ≤ !M.primary) :
    s.Sensitive M p lock := by
  have c := h.cabin_any hp hl (Bool.false_le _)
  have i {z} (hz : (s.venue M.r M.sat p).Fit z) : s.Pool M p false z := ⟨hz, by simp⟩
  refine
    { fits := fun hy => (c.back_pool (i hy)).1.1
      trueJac_answer := fun hy => (c.back_pool (i hy)).2
      answer_trueJac := fun hx => c.back_eq (i hx) rfl
      price := fun hy b => (c.back (i hy) (c.cheap (i hy) b)).1.price.mono (by price [])
      sharp := fun hy b => c.sharp (i hy) b
      rest := ?_ }
  intro y q hprim hy hr b
  have s' := h.cabin_any hp hl (show true ≤ M.primary by rw [hprim])
  have a : s.Pool M p true y := ⟨hy, fun _ => hr⟩
  have t := (s'.back a (s'.sharp0 a (box_rest h.good hprim hy hr b))).1
  exact ⟨t.1.2 rfl, t.2.light.price.mono (by rarith [])⟩

/-- A forcing of near-unit cost, compared with a leading approximation.
Used also on other kinds of forcing besides occupation change. -/
theorem Cabin.brilliance (h : s.Cabin M true p lock still) {z}
    (hy : s.Pool M p still y) (by' : M.Box (-M.D - M.H / 20000) y)
    (hz : s.Pool M p still z) (bz : M.Clear (-M.H / 20000) z)
    (d : M.Clear (2 * M.H / 5) (y - z)) :
    let x := s.returner M lock y
    (s.venue M.r M.sat p).Fit x ∧ M.Ball (-M.D - M.H / 10000) x ∧
    M.Bright (-M.H / 10000) x ∧
    M.Bright (M.H / 3) (x - s.resolvent lock z) := by
  intro x
  have t := M.totals p
  obtain ⟨b, _, l⟩ := h.sharp hy by'
  have e := h.ker.bright (hy.sub hz) d
  rw [h.ker.inv_sub hy hz] at e
  have g : M.Bright (M.H / 3) (x - s.resolvent lock z) := by
    rw [← sub_add_sub_cancel x (s.resolvent lock y)]
    exact (l.mono (by rarith [t])).add (e.mono (by rarith [t]))
  refine ⟨(h.back_pool hy).1.1, b.mono (by rarith [t]), ?_, g⟩
  rw [← sub_add_cancel x (s.resolvent lock z)]
  exact (g.mono (by rarith [t])).add ((h.ker.bright hz bz).mono (by rarith [t]))

theorem Head.activates (h : s.Head M true) (hp : M.primary = false) (ha : s.Active 0) :
    s.Activation M := by
  have c := h.cabin_any h.good.top (Bool.false_le _) (Bool.false_le _)
  obtain ⟨f, g, b⟩ := h.dose hp ha
  obtain ⟨df, db⟩ := c.fuel_error c.base ⟨hp, ha, rfl, rfl⟩
  have fj : s.Pool M auxTop false s.jdose := ⟨f, by simp⟩
  let y := s.fuel false (s.solve M)
  have t := M.totals auxTop
  have e := c.brilliance (y:=-y) (z:=-s.jdose)
    ((sub_add_cancel y _ ▸ df.add fj).neg)
    (by
      rw [← sub_add_cancel y s.jdose]
      exact ((db.toBox.mono (by rarith [t])).add (b.mono (by rarith [t]))).neg)
    fj.neg (g.neg.mono (by rarith [t]))
    (by rw [neg_sub_neg, ←neg_sub]; exact db.keen.neg.mono (by rarith [t]))
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩

/-! ## Joint liftability -/

namespace HeadJoint

variable {P R : Type} [Reps P R] {U : Set P}

omit [ArcTheory] [Wheels] in
private theorem joint_fixed {x : P → Vars} (W : ∀ t ∈ U, Wallet Vars)
    (p d : P → ℝ) (f : P → Vars → Vars) (i : ℝ)
    (h : ∀ t (ht : t ∈ U), Pull (W t ht) (p t) (d t) (f t) ∧
      i ≤ p t ∧ a₁ ≤ d t ∧ W t ht (p t) (x t) ∧ f t (x t) = x t)
    (step : ∀ z : P → Vars, Vars.Joint z U → (∀ t (ht : t ∈ U), W t ht (p t) (z t)) →
      Vars.Joint (fun t => f t (z t)) U) :
    Vars.Joint x U := by
  have a (n : ℕ) : Vars.Joint (fun t => (f t)^[n] 0) U := by
    induction n with
    | zero => exact .zero
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact step _ ih (fun t ht => (h t ht).1.mem .zero n)
  refine CoverTheory.joint_limit fun q => ?_
  obtain ⟨n, hn⟩ := (Pull.high i (show 0 < a₁ by price []) q).exists
  refine ⟨_, a n, fun t ht => ?_⟩
  obtain ⟨g, hp, hd, m, e⟩ := h t ht
  exact (g.error m .zero e n).mono
    (hn.trans (add_le_add hp (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))))

variable {s : P → Seat} {M : P → Meter}

theorem joint_solve (h : Seat.HeadJoint s M U full) :
    Vars.Joint (fun t => (s t).solve (M t)) U := by
  refine joint_fixed (fun t ht => (h.head t ht).cabin.purse)
    (fun t => (M t).pad) (fun t => (M t).H / 2)
    (fun t => (s t).step (M t)) (-1) ?_ ?_
  · intro t ht
    have g := h.head t ht
    exact ⟨g.pull,
      by rarith [g.good.ledger, (M t).totals (M t).r],
      by rarith [g.good.ledger, (M t).a_cost], g.solved⟩
  intro z j m
  obtain ⟨b, hb⟩ := h.primary
  have a := fun t ht => (h.head t ht).ride_of (m t ht)
  have e : Vars.Joint (fun t => (s t).eqn (!b) 0 (z t)) U := by
    refine (CoverTheory.joint (primary := b) ?_ h.joint j (.const 0)).2.2.2 _
    intro t ht
    rw [← hb t ht]
    have g := h.head t ht
    exact ⟨_, _, _, g.cabin.stop (a t ht), (a t ht).splash.permit g.good⟩
  refine (j.sub (h.resolvent (rest := b) (lock:= !b) (q:=-(c 27 : ℝ))
    (p := fun t => (M t).r) ?_ e)).congr ?_
  · intro t ht
    rw [← hb t ht]
    have g := (h.head t ht).cabin
    exact ⟨g.toUse, g.eqn_pool (a t ht), ((g.frame (a t ht)).price _).2.2⟩
  · intro t ht
    rw [← hb t ht]
    exact ((h.head t ht).step_eq (m t ht)).symm

theorem joint_return (h : Seat.HeadJoint s M U true) {y : P → Vars}
    (g : ∀ t ∈ U, lock ≤ !(M t).primary ∧
      ((s t).venue (M t).r (M t).sat auxTop).Fit (y t) ∧ Price q (y t))
    (jy : Vars.Joint y U) :
    Vars.Joint (fun t => (s t).returner (M t) lock (y t)) U := by
  have k := fun t ht => (h.head t ht).cabin_any (h.head t ht).good.top
    (g t ht).1 (Bool.false_le _)
  have u (t) (ht : t ∈ U) : (s t).Pool (M t) auxTop false (y t) :=
    ⟨(g t ht).2.1, by simp⟩
  refine joint_fixed (fun t ht => (k t ht).purse)
    (fun _ => q - 11) (fun t => 2 * (M t).H / 3)
    (fun t => (s t).stepLin (M t) lock (y t)) (q - 11) ?_ ?_
  · intro t ht
    have a := u t ht
    have b := (k t ht).cheap a (g t ht).2.2
    obtain ⟨v, e⟩ := (k t ht).back a b
    exact ⟨(k t ht).pullLin a b, le_rfl,
      by rarith [(k t ht).good.ledger, (M t).a_cost],
      v, ((k t ht).stepLin_fixed v.1 a).mpr e⟩
  intro z j m
  obtain ⟨b, hb⟩ := h.primary
  have d : Vars.Joint (fun t => (s t).trueJac lock 0 ((s t).solve (M t)) (z t)) U := by
    refine CoverTheory.jac_joint (primary := b) ?_ h.joint h.joint_solve j
      (fun t ht => (m t ht).price) lock
    intro t ht
    rw [← hb t ht]
    exact ⟨_, _, _, (k t ht).stop (k t ht).base, (m t ht).1.1⟩
  refine j.add (h.resolvent (lock := lock) (rest := false) (p := fun _ => auxTop)
    (q := q - 11 - c 27) ?_ (jy.sub d))
  intro t ht
  have c' := k t ht
  exact ⟨c'.toUse, (u t ht).sub (c'.jac_pool c'.base (m t ht).1),
    ((g t ht).2.2.mono (by price [])).sub
      ((c'.slopes c'.base).price (m t ht).1.1 (m t ht).price)⟩

end HeadJoint
end Seat

/-- Profile solution theory from error estimates. -/
theorem solTheory [CoverTheory] [ArcTheory] [Wheels] : SolTheory where
  resolution h := Seat.Head.resol h
  sensitive := Seat.Head.sensitivity
  activation := Seat.Head.activates
  rotate := Seat.Head.solve_next
  arc := Seat.HeadArc.arc_solve
  joint := Seat.HeadJoint.joint_solve
  returner_joint h := Seat.HeadJoint.joint_return h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.solTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
