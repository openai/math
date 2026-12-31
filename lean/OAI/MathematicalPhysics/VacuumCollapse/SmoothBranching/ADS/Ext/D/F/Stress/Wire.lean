module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.StressBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Brazier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Xi

/-!
# The D charge splitting of a bare wave batch

## Preparing the bare batch

Fixing a sheet and preparing the data for sharp pricing and
transaction analysis at a chosen valuation and twist. On clean
degrees, we use the positive-degree perturbation and its jets;
the equation is expressed in bare vertices at every degree (including
the zero convention). Also inspection results, notably purity.

This and subsequent files use the bore width of the emissions
uniformly on the bench.

## Splitting the spectrum by charge

We chop a wave into locally finitely many parts according to its D-charge.
This need not here be an internal splitting globally; it amounts to finite
synthesis at each place, with the appropriate analyticity.

Includes the exact relation to charge-split vertices and the twist
equations on the bench. The point of the twist is that after changing
phase for each charge, even high powers of glider tokens have no large
coefficient buildup. To make this precise we will use width estimates,
charge by charge; we prepare the width analyticity here.

Shop signs within `Batch`:

* `rawM`: raw wave, positive units only (so, zero at zero index),
  scaled by the valuation and sliced to a single charge.
  `rawJ`: jet of raw wave. `rawS`: raw nonlinear drive.
* `Z`: same with twist exponential applied (`coil`).
  Correspondingly `fuel` is the twist of the jet, `urge` is the
  twist of the nonlinear drive.
* `force`: adding in the linear commutator, so that this drives `Z`
  with the ordinary linear operator. `lane` is a band of `Z`,
  `press` is a band of `force`.
* `stoveAt`: applying the Brazier algebra pointwise, allowing us to
  compute `urge` recursively. The finset in the stove allows all
  charges through half-wall clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc
open Wave Spool Bare Fees
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Forecast] [Zoom]

/-- A wave sheet through a cap; we also put here a choice of
valuation and twist so we can fix them. -/
structure Batch (f : Gateway) (σ : Type) [Finite σ] where
  s : Sheet f σ
  cap : ℕ
  Λ : KC
  q : Glider.Book f
  rail : Rail f
  ready : s.Ready cap Λ q rail
  wt : Index f.c σ →+ ℝ
  g : Glass f

variable {f : Gateway}
variable {σ : Type} [Finite σ] {d c : Index f.c σ}

namespace Batch

variable (b : Batch f σ)

/-- Nonnegative through-clean. -/
structure OK (d : Index f.c σ) : Prop where
  size : d.size ≤ b.cap
  clean : Clean d

def stop := max 2 b.cap

def rate (d : Index f.c σ) : KC :=
  mon (-b.wt d)

open Classical in
def cash (d : Index f.c σ) : KC :=
  if d = 0 then 0 else b.rate d

def M (d : Index f.c σ) : Cyl → KM :=
  b.cash d • b.s.M d

def jets (d : Index f.c σ) : Cyl → Jet :=
  f.c.jet (b.M d)

def issue (d : Index f.c σ) : Cyl → KM :=
  b.cash d • b.s.issue d

def S (d : Index f.c σ) : Cyl → KM :=
  b.rate d • b.s.S d

theorem start : b.OK 0 := ⟨by simp, fun _ => rfl⟩

theorem step (i) : b.OK (token i) :=
  ⟨by rw [token, MI.size_basis]; exact b.ready.cap_pos, clean_token _⟩

theorem rock (_b : Batch f σ) : f.c.Rock := _b.ready.prepped.usable.rig.rock
theorem usable (_b : Batch f σ) : f.Usable := _b.ready.prepped.usable
theorem won (_b : Batch f σ) : f.Won := _b.usable.won
theorem benched (_b : Batch f σ) : f.Benched := _b.ready.prepped.benched
theorem stage (_b : Batch f σ) : f.road.Stage f.bench .regular :=
  _b.benched.stage _

theorem rate_ne (d) : b.rate d ≠ 0 := by simp [rate, (mon_pos _).ne']

theorem rate_zero : b.rate 0 = 1 := by simp [rate]

theorem rate_add (d c) : b.rate (d + c) = b.rate d * b.rate c := by
  simp only [rate, map_add, neg_add, mon_add, KC.ofK_mul]

@[simp] theorem cash_zero : b.cash 0 = 0 := ite_eq_left rfl

theorem cash_eq (h : d ≠ 0) : b.cash d = b.rate d := ite_eq_right h

theorem cash_split {n u} (hu : u ∈ splits d n) :
    ∏ i, b.cash (u i) = b.rate d := by
  obtain ⟨rfl, hn⟩ := mem_splits.mp hu
  generalize (Finset.univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simp [rate_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, rate_add, ih, cash_eq _ (hn i)]

@[simp] theorem M_zero : b.M 0 = 0 := by rw [M, cash_zero, zero_smul]

@[simp] theorem jets_zero : b.jets 0 = 0 := by
  rw [jets, M_zero]
  exact funext fun _ => f.c.jet_const 0

@[simp] theorem S_zero : b.S 0 = 0 := by rw [S, b.ready.S_zero, smul_zero]
@[simp] theorem issue_zero : b.issue 0 = 0 := by rw [issue, cash_zero, zero_smul]

variable {b} {ℓ : f.register.Label} {z : Cyl} {p : Place}

namespace OK
variable (h : b.OK d)
include h

theorem mono (le : c ≤ d) : b.OK c :=
  ⟨(MI.size_mono le).trans h.size, h.clean.mono le⟩

theorem stop : d.size ≤ b.stop := h.size.trans (le_max_right ..)

theorem row : b.s.Row b.Λ b.q b.rail d := b.ready.row h.size

theorem wall : payload d ≤ f.c.wall := h.row.wall

theorem clear : b.s.Clear b.Λ d := h.row.clear h.clean

theorem M_tunes : f.Tunes (payload d) (b.M d) :=
  h.row.tunes.linear (b.cash d • LinearMap.id)
theorem issue_tunes : f.Tunes (payload d) (b.issue d) :=
  h.clear.issue.tunes.linear (b.cash d • LinearMap.id)
theorem S_tunes : f.Tunes (payload d) (b.S d) :=
  h.row.S.tunes.linear (b.rate d • LinearMap.id)

variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem jets_wheels : f.road.Wheels f.bench .regular (payload d) (b.jets d) :=
  (h.M_tunes.wheels.jet b.stage h.wall).1

theorem band_jets (ht : f.road.Tickets ℓ) :
    f.bench.EqOn (f.road.band ℓ (b.jets d))
      (f.c.pack (f.road.momentum ℓ) (f.road.band ℓ (b.M d))) :=
  (h.M_tunes.wheels.jet b.stage h.wall).2 ℓ ht

theorem jets_eq (hz : z ∈ f.onBench) :
    b.jets d z = b.cash d • b.s.jets z d :=
  f.c.jet_const_smul (h.row.tunes.wheels.holAt b.stage h.wall hz) _

variable [Bare.Theory]

theorem vertex_jets {n} {u : Fin n → Index f.c σ} (hu : u ∈ splits d n)
    (hz : z ∈ f.onBench) :
    f.c.vertex b.Λ z.2.2 (fun i => b.jets (u i) z) =
      b.rate d • f.c.vertex b.Λ z.2.2 (fun i => b.s.jets z (u i)) := by
  obtain ⟨G, e⟩ := b.rock.multilinear (n := n) b.Λ (b.benched.rock hz)
  rw [e, funext fun i => (h.mono (split_le hu i)).jets_eq hz,
      G.map_smul_univ, b.cash_split hu]

theorem equation (hz : z ∈ f.onBench) :
    b.S d z =
      (∑ n ∈ Finset.Icc 2 d.size, ∑ u ∈ splits d n,
        f.c.voice b.Λ (fun i => b.jets (u i)) z) + b.issue d z := by
  obtain rfl | hd := eq_or_ne d 0
  · simp
  have metr : EE.IsMetric (b.s.jets z 0).1 := by
    rw [b.ready.spot hz]; exact b.rock.metric (b.benched.rock hz)
  rw [S, Pi.smul_apply, h.clear.equation hd z hz,
    expansion _ _ metr hd, b.ready.spot hz, smul_add, issue, cash_eq _ hd, Pi.smul_apply]
  simp only [Finset.smul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ hu =>
    (h.vertex_jets hu hz).symm)

end OK
end Batch

/-! ## Band helpers -/

section
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]

def listen (f : Gateway) (ℓ : f.register.Label) (p : Place) : (Cyl → V) →ₗ[KC] V where
  toFun u := f.road.band ℓ u p
  map_add' _ _ := congrFun (Road.band_add ..) p
  map_smul' a u := congrFun (Road.band_linear (a • LinearMap.id) u) p

end

section
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
variable {p : Place}

theorem listen_congr {u v : Cyl → V} (he : ∀ z : Cyl, z.2.2 = p → u z = v z)
    (ℓ : f.register.Label) : listen f ℓ p u = listen f ℓ p v :=
  Road.band_congr (R := f.road) (f := u) (g := v) (A := {p}) (fun _ hz => he _ hz) ℓ (Set.mem_singleton p)

end

namespace Batch
variable (b : Batch f σ)

theorem band_M (d) (ℓ : f.register.Label) (p) :
    f.road.band ℓ (b.M d) p =
      b.cash d • (f.road.band ℓ (b.s.bg d) p + b.s.yl d ℓ p) :=
  ((listen f ℓ p).map_smul _ _).trans (congrArg (_ • ·) ((listen f ℓ p).map_add _ _))

theorem band_issue (d) (ℓ : f.register.Label) (p) :
    f.road.band ℓ (b.issue d) p =
      b.cash d • f.road.band ℓ (b.s.issue d) p :=
  (listen f ℓ p).map_smul _ _

theorem band_S (d) (ℓ : f.register.Label) (p) :
    f.road.band ℓ (b.S d) p = b.rate d • b.s.sl d ℓ p :=
  (listen f ℓ p).map_smul _ _

variable {b} {ℓ : f.register.Label} {p : Place}

theorem OK.no_ambient (h : b.OK d) (hne : ℓ.D ≠ 0)
    (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) :
    f.road.band ℓ (b.M d) p = b.rate d • b.s.yl d ℓ p ∧
    f.road.band ℓ (b.issue d) p = 0 := by
  have eg : f.road.band ℓ (b.s.bg d) p = 0 :=
    by_contra fun ne => hne (h.clear.bg.origin ht hp ne).2.1
  have ei : f.road.band ℓ (b.s.issue d) p = 0 :=
    by_contra fun ne => hne (h.clear.issue.origin ht hp ne).2.1
  rw [band_M, band_issue, eg, ei, zero_add, smul_zero]
  refine ⟨?_, rfl⟩
  obtain rfl | hd := eq_or_ne d 0
  · have e : b.s.yl 0 ℓ p = 0 := by
      rw [Sheet.yl, b.ready.y_zero]
      exact (listen f ℓ p).map_zero
    rw [e, smul_zero, smul_zero]
  · rw [cash_eq _ hd]

variable [FourierTheory] [ArcTheory] [ElemTheory] [Bare.Theory]

theorem OK.listen_equation (h : b.OK d) (hp : p ∈ f.bench) :
    listen f ℓ p (b.S d) =
      (∑ n ∈ Finset.Icc 2 d.size, ∑ u ∈ splits d n,
        listen f ℓ p (f.c.voice b.Λ (fun i => b.jets (u i)))) +
        listen f ℓ p (b.issue d) := by
  simp only [← map_sum, ← map_add]
  exact listen_congr (fun z e => by
    simpa only [Pi.add_apply, Finset.sum_apply] using
      h.equation (z := z) (show z.2.2 ∈ f.bench from e.symm ▸ hp)) _

variable (b)

theorem singleton (i) : f.onBench.EqOn (b.s.S (token i)) (b.s.issue (token i)) := by
  intro z hz
  have h := (b.step i).equation hz
  rw [Finset.Icc_eq_empty (by simp [token]), Finset.sum_empty, zero_add,
    S, issue, cash_eq _ (tok_ne i), Pi.smul_apply, Pi.smul_apply] at h
  exact smul_right_injective _ (b.rate_ne _) h

end Batch

/-! ## Static inspection -/

omit [Finite σ] in
theorem external_of_ambient (h : Uses Ambient d) : Uses external d :=
  ⟨h.1, fun _ ne => by rcases h.2 _ ne with rfl | ⟨_, rfl⟩ <;> trivial⟩

theorem source_income {u : Cyl → KM} {ℓ p} (h : Sheet.Income f d u) (hd : d ≠ 0)
    (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) (hne : f.road.band ℓ u p ≠ 0) :
    Origin f d ℓ :=
  let ⟨h1, h2, h3⟩ := h.origin ht hp hne
  .source (.issue hd (external_of_ambient h1) h2 h3)

omit [Finite σ] in
theorem source_ed {a : Rail f} {ℓ} (h : a.ed d ℓ ≠ 0) : Origin f d ℓ := by
  apply Origin.source
  rcases Rail.ed_ne h with ⟨l, rfl, (rfl|rfl), _⟩ | ⟨i, rfl, (rfl|rfl), _⟩
  · exact .beam l true
  · exact .beam l false
  · exact .trace i true
  · exact .trace i false

omit [Finite σ] in
theorem source_gl {a : Rail f} {ℓ} (h : a.gl d ℓ ≠ 0) : Origin f d ℓ := by
  apply Origin.source
  obtain ⟨j, rfl, (rfl|rfl), _⟩ := Rail.gl_ne h
  · exact .pin j true
  · exact .pin j false

theorem split_load {n u} (h : u ∈ splits d n) :
    ∑ i, payload (u i) = payload d :=
  let L : Index f.c σ →+ ℕ := ⟨⟨payload, payload_zero⟩, payload_add⟩
  (map_sum L u Finset.univ).symm.trans (congrArg payload (mem_splits.mp h).1)

namespace Batch

variable {b : Batch f σ} {ℓ : f.register.Label}

/-- Purity target. -/
structure PureAt (b : Batch f σ) (d : Index f.c σ) (ℓ : f.register.Label) : Prop where
  sl : f.bench.EqOn (b.s.sl d ℓ) 0
  silent : b.s.Silent d ℓ
  M : f.bench.EqOn (f.road.band ℓ (b.M d)) 0

theorem OK.pureAt (h : b.OK d) (ht : f.road.Tickets ℓ) (hn : ¬ Origin f d ℓ)
    (hs : ∀ p ∈ f.bench, listen f ℓ p (b.S d) = 0) :
    b.PureAt d ℓ := by
  have e : f.bench.EqOn (b.s.sl d ℓ) 0 := by
    intro p hp
    exact (smul_eq_zero.mp ((b.band_S d ℓ p).symm.trans (hs p hp))).resolve_left (b.rate_ne _)
  have si := (h.row.slot ht).silent e
    (by_contra fun h => hn (source_ed h))
    (by_contra fun h => hn (source_gl h))
  refine ⟨e, si, fun p hp => ?_⟩
  rw [band_M, si.yl hp, Pi.zero_apply, add_zero]
  obtain rfl | hd := eq_or_ne d 0
  · rw [cash_zero, zero_smul]
  · exact smul_eq_zero_of_right _ (by_contra fun ne => hn (source_income h.clear.bg hd ht hp ne))

theorem open_bench (_b : Batch f σ) : WideZ f.bench :=
  ⟨f.brush, fun p hp =>
    (_b.benched.brush hp .regular).trans (_b.stage.closed p hp)⟩

variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem PureAt.jets (a : b.PureAt d ℓ) (h : b.OK d) (ht : f.road.Tickets ℓ) :
    f.bench.EqOn (f.road.band ℓ (b.jets d)) 0 := by
  intro p hp
  have e : Filter.EventuallyEq (nhdsZ p) (f.road.band ℓ (b.M d)) (fun _ => 0) :=
    Filter.mem_of_superset (b.open_bench.near hp) fun _ hq => a.M hq
  rw [h.band_jets ht hp, f.c.pack_congr e (Filter.EventuallyEq.refl ..), f.c.pack_zero]
  rfl

variable [Bare.Theory] [TransferTheory] [FilterTheory]

theorem OK.absent (h : b.OK d) (ht : f.road.Tickets ℓ) (no : ¬ Origin f d ℓ) :
    b.PureAt d ℓ := by
  induction d using WellFoundedLT.induction generalizing ℓ with
  | ind d ih =>
    refine h.pureAt ht no fun p hp => ?_
    rw [h.listen_equation hp]
    refine add_eq_zero_iff_eq_neg.mpr ?_
    have ei : listen f ℓ p (b.issue d) = 0 := by
      change f.road.band ℓ _ p = _
      rw [band_issue]
      obtain rfl | hd := eq_or_ne d 0
      · rw [cash_zero, zero_smul]
      exact smul_eq_zero_of_right _ (by_contra fun ne =>
        no (source_income h.clear.issue hd ht hp ne))
    rw [ei, neg_zero]
    refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun u hu => ?_
    by_contra ne
    have hh (i) := h.mono (split_le hu i)
    have hm := (split_load hu).le.trans h.wall
    have hj (i) : f.Tunes (payload (u i)) (b.jets (u i)) :=
      (hh i).M_tunes.jet b.benched (hh i).wall
    obtain ⟨a, ha, total, nz⟩ := Gateway.band_voice_ne b.rock b.benched b.Λ hj hm hp ht ne
    apply no
    rw [← (mem_splits.mp hu).1, ← total]
    have sn := (Finset.mem_Icc.mp hn).1
    apply Origin.sum ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    intro i _
    by_contra he
    have hi := (((b.benched.chamber hp).mem_broad hm).mp ha i).toAllowed.mono (hh i).wall
    exact nz i ((ih _ (split_lt hu sn i) (hh i) hi he).jets (hh i) hi hp)

end Batch

omit [Request] [Design] [Forecast] [Zoom] in
theorem orient_size (a) : (orient a).natAbs = 1 := by cases a <;> rfl

theorem wall_pos (c : Chance) : 0 < c.wall := c.m.pos (by decide +kernel)

theorem note_tick (a) (j : f.Glider) : f.road.Tickets (noteOf a j) :=
  Road.allowed_primary (R := f.road) j (orient a) ((orient_size a).le.trans (wall_pos f.c))

theorem note_glide (a) (j : f.Glider) : (noteOf a j).Gliding :=
  ⟨rfl, rfl, Finsupp.single_eq_zero.not.mpr (orient_ne a)⟩

namespace Batch
variable [FourierTheory] [ArcTheory] [ElemTheory] [Bare.Theory]
variable (b : Batch f σ)

theorem sl_zero {i} (h : ¬ external i) (ℓ) : f.bench.EqOn (b.s.sl (token i) ℓ) 0 := by
  have ei : f.onBench.EqOn (b.s.S (token i)) 0 := by
    intro z hz
    rw [b.singleton i hz]
    by_contra ne
    exact h ((external_of_ambient ((b.step i).clear.issue.source hz ne)).2 i (by simp [token]))
  exact fun p hp => (Road.band_congr (R := f.road) ei ℓ hp).trans (listen f ℓ p).map_zero

theorem pin_datum (j : f.Glider) :
    f.bench.EqOn (b.s.yl (token .pin) (.primary j 1))
      (b.q.get false (.primary j 1) (0, b.rail.pin j)) ∧
    f.bench.EqOn (b.s.yl (token .pin) (.primary j (-1)))
      (star (b.q.get false (.primary j 1) (0, b.rail.pin j))) ∧
    b.s.tail (token .pin) j = b.q.ring (.primary j 1) (0, b.rail.pin j) := by
  have ez (ℓ) : b.s.gli (token .pin) ℓ = 0 := by
    funext p
    by_cases hp : p ∈ f.bench
    · rw [Sheet.gli, Set.indicator_of_mem hp, b.sl_zero (i := .pin) id _ hp]
    · rw [Sheet.gli, Set.indicator_of_notMem hp]
      rfl
  have hd := (b.step .pin).row
  have g : b.s.Glide b.q b.rail (token .pin) (.primary j 1) :=
    (hd.slot (note_tick true j)).glide (note_glide true j)
  have g' : b.s.Glide b.q b.rail (token .pin) (.primary j (-1)) :=
    (hd.slot (note_tick false j)).glide (note_glide false j)
  have st := (b.ready.prepped.ok.act.reply false g.ask).get_star
  have en : - (Register.Label.primary (r := f.register) j 1) = .primary j (-1) := by
    ext <;> simp
  simp [ez, Rail.gl_primary, en] at st
  rw [← st]
  exact ⟨by simpa [ez, Rail.gl_primary] using g.get, by simpa [ez, Rail.gl_primary] using g'.get,
    by simpa [ez, Rail.gl_primary] using g.tail rfl⟩

theorem inspect [TransferTheory] [FilterTheory] : Inspection b.s b.cap b.q b.rail where
  singleton := b.singleton
  sl_zero := b.sl_zero
  origin hs hc ht hn :=
    let a := OK.absent (b := b) ⟨hs, hc⟩ ht hn
    ⟨a.sl, a.silent⟩
  pin j := (b.pin_datum j).1
  pin_neg j := (b.pin_datum j).2.1
  tail j := (b.pin_datum j).2.2

end Batch

/-! ## Price scalings -/

theorem room_price (f : Gateway) :
    0 < f.c.ω ∧ 10 ^ 9 * f.c.ω ≤ priceKey f := by
  unfold priceKey
  constructor <;> eprice [f.c.y.pos]

theorem key_pos (f : Gateway) : 0 < priceKey f :=
  (mul_pos (by norm_num) (room_price f).1).trans_le (room_price f).2

theorem earnings_le (f : Gateway) : 20 * priceKey f ≤ earnings f := by
  unfold priceKey earnings
  eprice [f.c.y.pos]

theorem fund_boost {t : Token f.c} (hne : t ≠ .pin) :
    sharp (token (σ := σ) t) + 20 * priceKey f ≤ fund f t := by
  rw [sharp_token, ite_eq_right hne, fund, priceKey]
  eprice [f.c.y.pos]

namespace Batch
variable {b : Batch f σ} {ℓ : f.register.Label}

/-- Primary pricing and twist input. -/
structure Lit (b : Batch f σ) : Prop extends Focused b.q b.rail b.g where
  value : b.wt (token .pin) = f.c.p0

/-- At ambient and trace expenses the valuation uses the sharp charge. -/
structure Covered (b : Batch f σ) (d : Index f.c σ) : Prop where
  external : Uses Ambient d → b.wt d = sharp d
  trace : d = token .trace → b.wt d = sharp d

section
variable {V : Type} [AddCommGroup V] [Module KC V] [Prices V] [PriceSMul KC V]

theorem price_rate (b : Batch f σ) (d) (p : ℝ) (x : V) :
    Price p (b.rate d • x) ↔ Price (b.wt d + p) x := by
  have e : ExactPrice (-b.wt d) (b.rate d) := (ExactPrice.mon _).ofK
  constructor
  · intro h
    simpa only [inv_smul_smul₀ (b.rate_ne d), neg_neg] using e.inv.price.smul h
  · intro h
    simpa only [neg_add_cancel_left] using e.price.smul h

end

theorem Covered.income (hc : b.Covered d) {u} (h : Sheet.Income f d u)
    {z : Cyl} (hz : z ∈ f.onBench) :
    Price (20 * priceKey f) (b.cash d • u z) := by
  obtain rfl | hd := eq_or_ne d 0
  · rw [cash_zero, zero_smul]; exact .zero
  rw [b.cash_eq hd, b.price_rate]
  obtain e | ne := eq_or_ne (u z) 0
  · rw [e]; exact .zero
  rw [hc.external (h.source hz ne)]
  exact (h.price hd z hz).mono (by gcongr; exact earnings_le f)

theorem Covered.issue (hc : b.Covered d) (h : b.OK d) {z} (hz : z ∈ f.onBench) :
    Price (20 * priceKey f) (b.issue d z) :=
  hc.income h.clear.issue hz

theorem Covered.bg (hc : b.Covered d) (h : b.OK d) {z} (hz : z ∈ f.onBench) :
    Price (20 * priceKey f) (b.cash d • b.s.bg d z) :=
  hc.income h.clear.bg hz

theorem Covered.ed (hc : b.Covered d) (h0 : ℓ.D = 0) :
    Price (b.wt d + 20 * priceKey f) (b.rail.ed d ℓ) := by
  classical
  obtain e | ne := eq_or_ne (b.rail.ed d ℓ) 0
  · rw [e]; exact .zero
  rcases Rail.ed_ne ne with ⟨l, _, (rfl|rfl), _⟩ | ⟨i, rfl, hℓ, _⟩
  · simp at h0
  · simp at h0
  rw [hc.trace rfl]
  have h : Price (sharp (token (σ := σ) (Token.trace (c := f.c))) + 20 * priceKey f)
      (b.rail.railTrace (.inr i)) :=
    (b.ready.funded.trace_price.apply i).mono (fund_boost (by simp))
  rcases hℓ with rfl | rfl <;> rw [Rail.ed_note, ite_eq_left rfl]
  · exact h
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, ite_true]
    exact fun z j => ((h.apply z).apply j).conj

theorem Lit.gl (hb : b.Lit) {r} (hr : d = token .pin → r ≤ 0.995 * priceKey f) (ℓ) :
    Price (b.wt d + r) (b.rail.gl d ℓ) := by
  classical
  obtain e | ne := eq_or_ne (b.rail.gl d ℓ) 0
  · rw [e]; exact .zero
  obtain ⟨j, rfl, hℓ, _⟩ := Rail.gl_ne ne
  rw [hb.value]
  have h : Price (f.c.p0 + r) (b.rail.pin j) :=
    (hb.price.apply j).mono (by gcongr; exact hr rfl)
  rcases hℓ with rfl | rfl <;> rw [Rail.gl_primary, ite_eq_left rfl]
  · exact h
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, ite_true]
    exact fun z => (h.apply z).conj

/-- Soft forcing reserve. -/
structure Soft (b : Batch f σ) (d : Index f.c σ) (r : ℝ) : Prop extends
    OK b d, Covered b d where
  le : r ≤ 20 * priceKey f
  pin : d = token .pin → r ≤ 0.995 * priceKey f
  pay {ℓ p} : f.road.Tickets ℓ → ℓ.D = 0 → p ∈ f.bench →
    Price r (f.road.band ℓ (b.S d) p)

variable {r : ℝ}

theorem Soft.sl (h : b.Soft d r) (ht : f.road.Tickets ℓ) (h0 : ℓ.D = 0)
    (p) (hp : p ∈ f.bench) : Price (b.wt d + r) (b.s.sl d ℓ p) :=
  (b.price_rate ..).mp (by rw [← band_S]; exact h.pay ht h0 hp)

theorem Soft.earn (h : b.Soft d r) (hb : b.Lit) (ht : f.road.Tickets ℓ)
    (h0 : ℓ.D = 0) : b.s.Earns d ℓ (b.wt d + (r - slotFee f)) := by
  rw [← add_sub_assoc]
  exact (h.row.slot ht).price (h.sl ht h0)
    ((h.ed h0).mono (by gcongr; exact h.le)) (hb.gl h.pin _)

theorem fee_pos (f : Gateway) : 0 < slotFee f :=
  mul_pos (by norm_num) (room_price f).1

theorem Soft.paid [FourierTheory] (h : b.Soft d r) (hb : b.Lit)
    (ht : f.road.Tickets ℓ) (h0 : ℓ.D = 0) {p} (hp : p ∈ f.bench) :
    Price (r - slotFee f) (f.road.band ℓ (b.M d) p) := by
  rw [band_M, smul_add]
  apply Price.add
  · let u := b.cash d • b.s.bg d
    have hw : f.Tunes (payload d) u :=
      h.row.bg.tunes.linear (b.cash d • LinearMap.id)
    have e : f.road.band ℓ u p = _ := (listen f ℓ p).map_smul (b.cash d) (b.s.bg d)
    change _ = _ • f.road.band ℓ _ p at e
    rw [← e]
    exact (hw.wheels.band_price hp (fun _ _ => h.bg h.toOK hp)).mono
      ((sub_le_self _ (fee_pos f).le).trans h.le)
  · obtain rfl | ne := eq_or_ne d 0
    · rw [cash_zero, zero_smul]; exact .zero
    rw [b.cash_eq ne, price_rate]
    exact (h.earn hb ht h0).yl p hp

theorem Soft.secure (h : b.Soft d r) (hb : b.Lit)
    (hr : sharp d ≤ b.wt d + (r - slotFee f)) : Secured b.s d := by
  have earns {ℓ} (ht : f.road.Tickets ℓ) (h0 : ℓ.D = 0) :
      b.s.Earns d ℓ (sharp d) :=
    let g := h.earn hb ht h0
    ⟨fun p hp => (g.yl p hp).mono hr, fun e => (g.tail e).mono hr,
     fun e j => (g.knot e j).mono hr⟩
  refine ⟨earns, ?_, ?_, ?_⟩
  · exact fun ht h0 p hp => (h.sl ht h0 p hp).mono (hr.trans
      (by gcongr; exact sub_le_self _ (fee_pos f).le))
  · exact fun j => (earns (note_tick true j) rfl).tail rfl
  intro k i n
  obtain e | ne := eq_or_ne (b.s.knot d k i n) 0
  · rw [e]; exact .zero
  · exact (earns ((h.row.seals.address ne).allowed.mono h.wall) rfl).knot rfl _

/-- Sharp valuation. -/
def Sanitizes (b : Batch f σ) := ∀ d, b.wt d = sharp d

theorem Sanitizes.covered (h : b.Sanitizes) (d) : b.Covered d :=
  ⟨fun _ => h d, fun _ => h d⟩

/-- Ticket valuation. -/
structure Shooting (b : Batch f σ) (launch : Launch f) : Prop where
  price : Price 0 launch
  plus (a l z) :
    let c : Index f.c σ := token (f.token l)
    let ℓ : f.register.Label := .beam l (orient a)
    b.rate c • b.rail.ed c ℓ z = ![launch a l z, 0]

theorem ticket_covered (b : Batch f σ) {t : Ticket f} (hd : d ≤ t.degree) : b.Covered d where
  external h := by rw [Ticket.external_zero (external_of_ambient h) hd, map_zero, sharp_zero]
  trace e := by
    subst d
    have hm := hd (.inl .trace)
    have : t.degree (σ := σ) (.inl .trace) ≠ 0 := by simp [token] at hm; omega
    rcases Ticket.degree_uses this with h | ⟨i, h⟩
    · cases h
    have he := t.leg_tokenAt i
    rw [← h] at he; cases he

theorem Sanitizes.ed (h : b.Sanitizes) (l n) :
    Price (20 * priceKey f) (b.rate d • b.rail.ed d (.beam l n)) := by
  classical
  rw [price_rate, h, Rail.ed_beam]
  split
  · subst d
    have hne : f.token l ≠ .pin := by
      intro e; exact leaf_leg _ l (e.symm ▸ rfl)
    have hh := (b.ready.funded.shoot_price l).mono (fund_boost (σ := σ) hne)
    split
    · exact hh
    split
    · exact fun z i => ((hh.apply z).apply i).conj
    exact .zero
  exact .zero

theorem Shooting.ed {launch} (h : b.Shooting launch) (l n) :
    Price 0 (b.rate d • b.rail.ed d (.beam l n)) := by
  classical
  intro z
  have ok (a) :
      Price 0 (b.rate (token (f.token l)) •
        b.rail.ed (σ := σ) (token (f.token l)) (.beam l (orient a)) z) := by
    rw [h.plus]
    intro i
    fin_cases i
    · exact h.price a l z
    · exact .zero
  by_cases he : d = token (f.token l) ∧ (n = 1 ∨ n = -1)
  · rcases he with ⟨rfl, rfl|rfl⟩
    · exact ok true
    · exact ok false
  have ez : b.rail.ed d (.beam l n) = 0 := by
    rw [Rail.ed_beam]; split_ifs <;> first | rfl | exact False.elim (he (by aesop))
  rw [ez, smul_zero]
  exact .zero

/-! ## Pin datum -/

theorem pin_covered (b : Batch f σ) : b.Covered (token .pin) where
  external h := ((show False from (external_of_ambient h).2 .pin (by simp [token]))).elim
  trace h := by cases tok_inj h

variable [FourierTheory] [ArcTheory] [ElemTheory] [Bare.Theory]

theorem pin_soft (b : Batch f σ) : b.Soft (token .pin) (0.995 * priceKey f) where
  toOK := b.step _
  toCovered := b.pin_covered
  le := by gcongr; exact (key_pos f).le; norm_num
  pin _ := le_rfl
  pay _ _ hp := by
    rw [band_S, b.sl_zero (i := .pin) id _ hp, Pi.zero_apply, smul_zero]; exact .zero

theorem Lit.note (hb : b.Lit) (a j) {p} (hp : p ∈ f.bench) :
    f.road.band (noteOf a j) (b.M (token .pin)) p = core b.q b.rail a j p := by
  have h := (b.step .pin).clear.bg
  have ez : f.road.band (noteOf a j) (b.s.bg (token .pin)) p = 0 := by
    by_contra ne
    exact (external_of_ambient (h.origin (note_tick a j) hp ne).1).2 .pin (by simp [token])
  let v : KC := mon (-f.c.p0)
  have ep : b.cash (token .pin) = v := by rw [cash_eq _ (tok_ne _), rate, hb.value]
  have e : b.q.get false (.primary j 1) (0, mon (-f.c.p0) • b.rail.pin j) =
      v • b.q.get false (.primary j 1) (0, b.rail.pin j) := by
    rw [← map_smul]
    congr 1
    exact Prod.ext (smul_zero v).symm (algebraMap_smul KC (mon (-f.c.p0)) (b.rail.pin j)).symm
  rw [band_M, ez, zero_add, ep]
  have es : star v = v := by exact KC.conj_ofK _
  simp only [core, e]
  cases a
  · rw [show noteOf (f := f) false j = .primary j (-1) from rfl,
      (b.pin_datum j).2.1 hp, ite_eq_right (by decide), star_smul, es]; rfl
  · rw [show noteOf (f := f) true j = .primary j 1 from rfl,
      (b.pin_datum j).1 hp]; rfl

variable [TransferTheory] [FilterTheory]

theorem pin_only (b : Batch f σ) (ht : f.road.Tickets ℓ) {p} (hp : p ∈ f.bench)
    (ne : f.road.band ℓ (b.M (token .pin)) p ≠ 0) :
    ∃ j a, ℓ = noteOf a j :=
  let h := b.step .pin
  have hor : Origin f (token (σ := σ) .pin) ℓ :=
    by_contra fun hn => ne ((h.absent ht hn).M hp)
  (hor.at_token rfl).only_pin rfl

end Batch

/-! ## Transfer of findings -/

theorem total_token {c : Chance} (w : Token c → ℝ) (i) :
    total (σ := σ) w (token i) = w i := MI.weight_basis ..

namespace Batch

theorem shooting {b : Batch f σ} {w launch} (h : Fired b.rail w launch)
    (hw : ∀ d, b.wt d = total w d) : b.Shooting launch where
  price := h.price
  plus a l z := by
    classical
    dsimp only
    rw [rate, hw, total_token, Rail.ed_beam, ite_eq_left rfl]
    have pair : (mon (-w (f.token l)) : KC) • b.rail.shoot l z =
        ![launch true l z, 0] :=
      (algebraMap_smul KC _ (b.rail.shoot l z)).trans (h.shoot l z)
    cases a
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), h.neg]
      have e := congrArg star pair
      have es : star (mon (-w (f.token l)) : KC) = _ := KC.conj_ofK _
      rw [star_smul, es] at e
      refine e.trans ?_
      funext i
      fin_cases i
      · rfl
      · exact star_zero KC
    · exact pair

theorem release [FourierTheory] [ArcTheory] [ElemTheory] [Bare.Theory]
    [TransferTheory] [FilterTheory]
    (safe : ∀ b : Batch f σ, b.Lit → b.Sanitizes → ∀ d, b.OK d → Secured b.s d)
    (law : ∀ b : Batch f σ, b.Lit → ∀ launch, b.Shooting launch → ∀ t : Ticket f,
      b.OK t.degree →
      ∃ v : Bid f, v.Law b.g t launch (f.road.band t.label (b.S t.degree)))
    {s : Sheet f σ} {cap Λp q a}
    (ready : s.Ready cap Λp q a) : Findings s cap q a where
  toInspection := inspect ⟨s, cap, Λp, q, a, ready, 0, ⟨0⟩⟩
  secure {g} hg {d} hd hc := by
    let b : Batch f σ := ⟨s, cap, Λp, q, a, ready, .mk' sharp sharp_add, g⟩
    refine safe b ⟨hg, ?_⟩ (fun _ => rfl) _ ⟨hd, hc⟩
    change sharp (token (σ := σ) _) = _
    simp [sharp_token, Token.gross]
  bid {g w launch} hg hf t ht := by
    let b : Batch f σ := ⟨s, cap, Λp, q, a, ready, .mk' (total w) (fun _ _ => MI.weight_add ..), g⟩
    have e : f.road.band t.label (b.S t.degree) =
        mon (-total w (t.degree (σ := σ))) • s.sl t.degree t.label :=
      funext fun p => (b.band_S t.degree t.label p).trans (algebraMap_smul KC _ _)
    rw [← e]
    exact law b ⟨hg, (total_token w _).trans hf.pin⟩ launch
      (shooting hf (fun _ => rfl)) t ⟨ht, t.clean_degree⟩

end Batch
end

/-! ## Splitting the spectrum by charge -/

open ZoomCalc
open Wave Spool Road Fees Bare
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]

abbrev Charges (f : Gateway) := Charge f.register
abbrev limit (f : Gateway) := f.c.wall / 2

variable {f : Gateway} {m n : ℕ} {q : Charges f} {ℓ : f.register.Label}
variable {P : Charges f → Prop} {z : Cyl} {p : Place}

abbrev Venue (f : Gateway) := f.road.Stage f.bench .regular

def stock (f : Gateway) (p : Place) : Finset (Charges f) :=
  ((f.road.roll p).filter (f.road.Plays (limit f) p)).image charge

theorem limit_le (f : Gateway) : limit f ≤ f.c.wall := Nat.div_le_self ..

theorem mem_stock (g : Venue f) (hp : p ∈ f.bench) :
    q ∈ stock f p ↔ ∃ a, f.road.Plays (limit f) p a ∧ charge a = q := by
  rw [stock, Finset.mem_image]
  refine exists_congr fun _ => ?_
  rw [Finset.mem_filter, and_iff_right_of_imp
    (fun h => (g.room p hp).mem_of h (limit_le _))]

theorem stock_zero (g : Venue f) (hp : p ∈ f.bench) : 0 ∈ stock f p :=
  (mem_stock g hp).mpr ⟨0, .zero, map_zero _⟩

section
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
variable {u v : Cyl → V}

abbrev Meter (f : Gateway) (n : ℕ) (u : Cyl → V) := f.road.Wheels f.bench .regular n u

structure Wire (f : Gateway) (n : ℕ) (P : Charges f → Prop) (u : Cyl → V) : Prop where
  meter : Meter f n u
  hears {a p} : f.road.Tickets a → p ∈ f.bench → f.road.band a u p ≠ 0 → P (charge a)

abbrev Line (f : Gateway) (n : ℕ) (q : Charges f) := Wire (V := V) f n (· = q)

/-- Extract at a single charge. -/
def chop (f : Gateway) (q : Charges f) : (Cyl → V) →ₗ[KC] (Cyl → V) where
  toFun u z := ∑ a ∈ f.road.roll z.2.2, if charge a = q then
      KC.phase (f.road.arg a z) • listen f a z.2.2 u else 0
  map_add' u v := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => by split <;> simp [smul_add]).trans
      Finset.sum_add_distrib
  map_smul' x u := by
    funext z
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, map_smul]
    exact Finset.sum_congr rfl fun _ _ => by split; exact smul_comm ..; rw [smul_zero]

theorem chop_apply (q : Charges f) (u : Cyl → V) (z : Cyl) :
    chop f q u z = ∑ a ∈ f.road.roll z.2.2, if charge a = q then
      KC.phase (f.road.arg a z) • f.road.band a u z.2.2 else 0 := rfl

theorem chop_congr (h : ∀ x : Cyl, x.2.2 = z.2.2 → u x = v x) (q : Charges f) :
    chop f q u z = chop f q v z := by
  have e (a) : f.road.band a u z.2.2 = f.road.band a v z.2.2 := listen_congr h a
  simp only [chop_apply, e]

theorem chop_ne (h : chop f q u z ≠ 0) :
    ∃ a ∈ f.road.roll z.2.2, charge a = q ∧ f.road.band a u z.2.2 ≠ 0 := by
  rw [chop_apply] at h
  obtain ⟨a, ha, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at ne
  · exact ⟨a, ha, by assumption, fun e => ne (by rw [e, smul_zero])⟩
  · contradiction

namespace Wire

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] in
theorem zero : Wire (V := V) f n P 0 where
  meter := ⟨fun _ _ => .zero, fun _ _ a _ =>
    (Hol.const 0).congr (fun x _ => (listen f a x).map_zero.symm)⟩
  hears {_ _} _ _ ne := (ne (listen f _ _).map_zero).elim

omit [IsScalarTower K KC V] in
theorem add (h : Wire f n P u) (k : Wire f n P v) : Wire f n P (u + v) where
  meter := h.meter.add k.meter
  hears {a x} ht hx ne := by
    by_contra hn
    have e : f.road.band a u x = 0 := by_contra fun h' => hn (h.hears ht hx h')
    have e' : f.road.band a v x = 0 := by_contra fun h' => hn (k.hears ht hx h')
    exact ne ((congrFun (band_add u v a) x).trans (by rw [e, e', zero_add]))

theorem sum {ι : Type*} {s : Finset ι} {w : ι → Cyl → V}
    (h : ∀ i ∈ s, Wire f n P (w i)) : Wire f n P (fun z => ∑ i ∈ s, w i z) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem const_smul (h : Wire f n P u) (a : KC) :
    Wire f n P (fun z => a • u z) where
  meter := h.meter.linear (a • LinearMap.id)
  hears {ℓ p} ht hp ne := h.hears ht hp fun ez => ne
    (((listen f ℓ p).map_smul a u).trans (smul_eq_zero_of_right _ ez))

end Wire

variable [FourierTheory]

theorem line_play (g : Venue f) {H : f.register.Label → Place → V}
    (hh : f.road.Bands f.bench .regular n H) (hn : n ≤ f.c.wall)
    (grade : ∀ {a p}, f.road.Tickets a → p ∈ f.bench → H a p ≠ 0 → charge a = q)
    (e : f.onBench.EqOn u (f.road.play H)) :
    Line f n q u ∧ ∀ a, f.road.Tickets a → f.bench.EqOn (f.road.band a u) (H a) :=
  let ⟨hu, hh⟩ := hh.synth g hn e
  ⟨⟨hu, fun ht hp ne => grade ht hp (fun ez => ne ((hh _ ht hp).trans ez))⟩, hh⟩

namespace Meter
variable (h : Meter f n u) (g : Venue f) (hn : n ≤ f.c.wall)
include h g hn

theorem chopped (q : Charges f) :
    Line f n q (chop f q u) ∧
    ∀ a, f.road.Tickets a → f.bench.EqOn (f.road.band a (chop f q u))
        (if charge a = q then f.road.band a u else 0) := by
  apply line_play g (H := fun a => if charge a = q then f.road.band a u else 0) _ hn
  · intro a x _ _
    split
    · exact fun _ => by assumption
    · exact fun ne => (ne rfl).elim
  · intro x _
    rw [chop_apply, play]
    exact Finset.sum_congr rfl fun _ _ => by
      split
      · rfl
      · simp [stage_def]
  · constructor
    · intro a x ht hx
      split
      · exact (h.bands g.toKeyed hn).plays ht hx
      · exact fun ne => (ne rfl).elim
    · intro x hx a ht
      split
      · exact h.hol x hx _ ht
      · exact .const _

theorem line (q) : Line f n q (chop f q u) := (h.chopped g hn q).1

theorem band_chop (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) (q) :
    f.road.band ℓ (chop f q u) p =
      if charge ℓ = q then f.road.band ℓ u p else 0 := by
  rw [(h.chopped g hn q).2 _ ht hp]; split <;> rfl

theorem same (ht : f.road.Tickets ℓ) (e : charge ℓ = q) :
    f.bench.EqOn (f.road.band ℓ (chop f q u)) (f.road.band ℓ u) :=
  fun _ hp => (h.band_chop g hn ht hp _).trans (ite_eq_left e)

/-- complementary packet -/
theorem rest (q) : Wire f n (· ≠ q) (u - chop f q u) where
  meter := by
    rw [sub_eq_add_neg]
    exact h.add ((h.line g hn q).meter.linear (-LinearMap.id))
  hears {a p} ht hp ne e := ne <|
    ((listen f a p).map_sub u (chop f q u)).trans (sub_eq_zero.mpr (h.same g hn ht e hp).symm)

end Meter

omit [FourierTheory] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V] in
theorem Meter.in_stock (h : Meter f n u) (g : Venue f) (hn : n ≤ limit f)
    (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) (ne : f.road.band ℓ u p ≠ 0) :
    charge ℓ ∈ stock f p :=
  (mem_stock g hp).mpr ⟨ℓ,
    ((h.bands g.toKeyed (hn.trans (limit_le _))).plays ht hp ne).mono
      (g.room p hp).braid (limit_le _) hn, rfl⟩

theorem Meter.gather (h : Meter f n u) (g : Venue f) (hn : n ≤ limit f)
    (hz : z ∈ f.onBench) :
    u z = ∑ q ∈ stock f z.2.2, chop f q u z := by
  simp only [chop_apply]
  rw [Finset.sum_comm, h.expand g (hn.trans (limit_le _)) hz, play]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [stage_def, Finset.sum_ite_eq]
  split
  · rfl
  · exact smul_eq_zero_of_right _ (by_contra fun ne =>
      ‹_ ∉ _› (h.in_stock g hn ((g.room _ hz).tickets ha) hz ne))

namespace Line
variable (hu : Line f n q u) (g : Venue f)
include hu g

theorem chop_eq (hn : n ≤ f.c.wall) (hz : z ∈ f.onBench) (q') :
    chop f q' u z = if q = q' then u z else 0 := by
  split
  · subst q'
    conv => rhs; rw [hu.meter.expand g hn hz]
    rw [chop_apply, play]
    refine Finset.sum_congr rfl fun a ha => ?_
    split
    · rfl
    · exact (smul_eq_zero_of_right _ (by_contra fun ne =>
        ‹¬_› (hu.hears ((g.room _ hz).tickets ha) hz ne))).symm
  · by_contra ne
    obtain ⟨a, ha, e, h⟩ := chop_ne ne
    exact ‹¬_› ((hu.hears ((g.room _ hz).tickets ha) hz h).symm.trans e)

theorem witness (hn : n ≤ f.c.wall) (hz : z ∈ f.onBench) (hne : u z ≠ 0) :
    ∃ a ∈ f.road.roll z.2.2, charge a = q ∧ f.road.band a u z.2.2 ≠ 0 :=
  chop_ne (by rwa [hu.chop_eq g hn hz q, ite_eq_left rfl])

theorem in_stock (hn : n ≤ limit f) (hz : z ∈ f.onBench) (hne : u z ≠ 0) :
    q ∈ stock f z.2.2 :=
  let ⟨_, ha, e, h⟩ := hu.witness g (hn.trans (limit_le _)) hz hne
  e ▸ hu.meter.in_stock g hn ((g.room _ hz).tickets ha) hz h

end Line

theorem line_const (g : Venue f) (x : V) : Line f n 0 (fun _ => x) where
  meter := .place (f := fun _ => x) g.toKeyed (fun _ _ => .const _)
  hears {a p} ht _ := by
    rw [band_place g.toKeyed ht (fun _ => x)]
    split
    · subst a; exact fun _ => map_zero _
    · exact fun ne => (ne rfl).elim

theorem Wire.smul [SMulCommClass K KC V] {x : Cyl → KC}
    (hu : Wire f n P u) (hx : Line f m 0 x) (g : Venue f) (hs : m + n ≤ f.c.wall) :
    Wire f (m + n) P (fun z => x z • u z) where
  meter := hx.meter.product (LinearMap.lsmul KC V) hu.meter g hs
  hears ht hp ne := by
    obtain ⟨a, b, ha, hb, e, h1, h2⟩ :=
      hx.meter.factors (LinearMap.lsmul KC V) hu.meter g hs ht hp ne
    change _ ≤ f.road.c.wall at hs
    rw [← e, charge_see, map_add, hx.hears (ha.toAllowed.mono (by omega)) hp h1, zero_add]
    exact hu.hears (hb.toAllowed.mono (by omega)) hp h2

theorem Line.pow {x : Cyl → KC} (hx : Line f m 0 x) (g : Venue f)
    (n : ℕ) (hn : n * m ≤ f.c.wall) :
    Line f (n * m) 0 (fun z => (x z) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact line_const g 1
  | succ n ih =>
    rw [Nat.succ_mul, add_comm] at hn ⊢
    simp only [pow_succ']
    exact (ih (by omega)).smul hx g hn

end

abbrev pinTag {c : Chance} {σ : Type} : Token c ⊕ σ := .inl .pin
abbrev inkCost (f : Gateway) := f.c.m.v 241.35

variable {σ : Type} [Finite σ] {d : Index f.c σ} {b : Batch f σ}

theorem Batch.OK.thru (h : b.OK d) : payload d ≤ limit f :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ((Nat.mul_comm ..).trans_le h.row.size)

theorem Batch.paying (_b : Batch f σ) : inkCost f ≤ limit f :=
  (payload_token _).symm.trans_le (_b.step .pin).thru

omit [Finite σ] in
theorem put_back {j} (hj : j ∈ Finset.range (d pinTag + 1)) :
    j • token .pin + (d - j • token .pin) = d := by
  apply add_tsub_cancel_of_le
  intro a
  by_cases e : a = pinTag
  · subst a; simpa [pinTag, token] using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  · simp [token, MI.basis_ne (show a ≠ .inl .pin from e)]

theorem split_cost {j} (hj : j ∈ Finset.range (d pinTag + 1)) :
    j * inkCost f + payload (d - j • token .pin) = payload d := by
  let k : Index f.c σ →+ ℕ := ⟨⟨payload, payload_zero⟩, payload_add⟩
  have h := congrArg k (put_back hj)
  rw [map_add, map_nsmul, show k (token .pin) = inkCost f from payload_token _] at h
  exact h

variable [FourierTheory]

theorem Line.divs {x : Cyl → KC} (hx : Line f m 0 x) (g : Venue f)
    (n : ℕ) (hn : n * m ≤ f.c.wall) :
    Line f (n * m) 0 (fun z => divided n (x z)) := by
  simp only [divided, div_eq_inv_mul]
  exact (hx.pow g n hn).const_smul _

section
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
  [SMulCommClass K KC V] {u : Index f.c σ → Cyl → V} {x : Cyl → KC}

def coil {a : Chance} (x : Cyl → KC) (u : Index a σ → Cyl → V) (d : Index a σ) (z : Cyl) : V :=
  shift pinTag (x z) (fun c => u c z) d

theorem wire_coil (h : b.OK d)
    (hu : ∀ {c}, b.OK c → Wire f (payload c) P (u c))
    (hx : Line f (inkCost f) 0 x) :
    Wire f (payload d) P (coil x u d) := by
  unfold coil shift
  apply Wire.sum
  intro j hj
  have hs := (split_cost hj).le.trans h.wall
  rw [← split_cost hj]
  exact (hu (h.mono (Under.sub hj).le)).smul
    (hx.divs b.stage j ((Nat.le_add_right ..).trans hs)) b.stage hs

theorem line_coil_chop (h : b.OK d)
    (hu : ∀ {c}, b.OK c → Meter f (payload c) (u c))
    (hx : Line f (inkCost f) 0 x) (q) :
    Line f (payload d) q (coil x (fun c => chop f q (u c)) d) :=
  wire_coil h (fun k => (hu k).line b.stage k.wall _) hx

theorem band_coil_chop (h : b.OK d)
    (hu : ∀ {c}, b.OK c → Meter f (payload c) (u c))
    (hx : Line f (inkCost f) 0 x) (ht : f.road.Tickets ℓ) (e : charge ℓ = q)
    (hp : p ∈ f.bench) :
    f.road.band ℓ (coil x (fun c => chop f q (u c)) d) p =
    f.road.band ℓ (coil x u d) p := by
  let A := fun c => chop f q (u c)
  let B := fun c => u c - A c
  have w : Wire f (payload d) (· ≠ q) (coil x B d) :=
    wire_coil h (fun k => (hu k).rest b.stage k.wall _) hx
  have hz : listen f ℓ p (coil x B d) = 0 := by_contra fun ne => w.hears ht hp ne e
  have id : coil x B d = coil x u d - coil x A d := by
    funext z; simp only [B, coil, Pi.sub_apply, shift, smul_sub, Finset.sum_sub_distrib]
  rw [id, map_sub, sub_eq_zero] at hz
  exact hz.symm

end

/-! ## Charged equation -/

variable [ArcTheory] [ElemTheory]

namespace Batch

variable (b)

def rawM (q : Charges f) (d) := chop f q (b.M d)
def rawJ (q : Charges f) (d) := chop f q (b.jets d)
def rawS (q : Charges f) (d) := chop f q (b.S d)

omit [FourierTheory] [ArcTheory] [ElemTheory] in
@[simp] theorem rawJ_zero (q) : b.rawJ q 0 = 0 := by simp [rawJ]

variable {b}

namespace OK
variable (h : b.OK d)
include h

omit [ArcTheory] [ElemTheory] in
theorem lineM (q) : Line f (payload d) q (b.rawM q d) :=
  Meter.line h.M_tunes.wheels b.stage h.wall q

omit [ArcTheory] [ElemTheory] in
theorem lineS (q) : Line f (payload d) q (b.rawS q d) :=
  Meter.line h.S_tunes.wheels b.stage h.wall q

theorem lineJ (q) : Line f (payload d) q (b.rawJ q d) :=
  Meter.line h.jets_wheels b.stage h.wall q

theorem jet_rawM (q) : f.onBench.EqOn (f.c.jet (b.rawM q d)) (b.rawJ q d) := by
  obtain ⟨hj, he⟩ := (h.lineM q).meter.jet b.stage h.wall
  refine hj.eq_of (h.lineJ q).meter b.stage h.wall h.wall fun a ht p hp => ?_
  rw [he a ht hp, rawJ, Meter.band_chop h.jets_wheels b.stage h.wall ht hp]
  have en := (Meter.chopped h.M_tunes.wheels b.stage h.wall q).2 a ht
  rw [rawM, f.c.pack_congr
    (Filter.mem_of_superset (b.open_bench.near hp) (fun _ hx => en hx) :
      Filter.EventuallyEq (nhdsZ p) _ _) (Filter.EventuallyEq.refl ..)]
  split
  · exact (h.band_jets ht hp).symm
  · exact f.c.pack_zero ..

omit [FourierTheory] [ArcTheory] [ElemTheory] in
theorem charge_issue : Line f (payload d) 0 (b.issue d) where
  meter := h.issue_tunes.wheels
  hears ht hp ne := charge_of_D _ (by_contra fun he => ne (h.no_ambient he ht hp).2)

end OK

def stove (b : Batch f σ) (z : Cyl) (x : f.Leaf → KC) :
    Brazier f.register (σ := Token f.c ⊕ σ) pinTag where
  Λ := b.Λ
  vol := f.c.volume z.2.2
  g := f.c.spot z.2.2
  table := stock f z.2.2
  stop := b.stop
  x := x
  raw q d := b.rawJ q d z

variable [Bare.Theory]

omit [ElemTheory] in
theorem line_voice (b : Batch f σ) {m : Fin n → ℕ} {u : Fin n → Cyl → Jet}
    {w : Fin n → Charges f}
    (hu : ∀ i, Line f (m i) (w i) (u i)) (hs : ∑ i, m i ≤ f.c.wall) :
    Line f (∑ i, m i) (∑ i, w i) (f.c.voice b.Λ u) where
  meter := Wheels.multilinear (f.c.vertex b.Λ)
    (fun _ hp => b.rock.multilinear _ (b.benched.rock hp))
    (fun _ hp _ hg => b.rock.hol_vertex _ (b.benched.rock hp)
      (b.benched.shoe .regular _ hp) hg)
    (fun i => (hu i).meter) b.stage hs
  hears {a p} ht hp ne := by
    have chamber := b.stage.room p hp
    have mul := b.rock.multilinear (n := n) b.Λ (b.benched.rock hp)
    unfold Chance.voice at ne
    rw [band_multilinear _ mul
      (fun i => (hu i).meter.hums p hp) chamber hs ht] at ne
    obtain ⟨c, hc, nh⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    split at nh
    case isFalse => contradiction
    subst a
    obtain ⟨M, e⟩ := mul
    rw [Road.total, charge_see, map_sum]
    refine Finset.sum_congr rfl fun i _ => (hu i).hears
      (((chamber.mem_broad hs).mp hc i).toAllowed.mono
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs))
      hp (fun ze => nh ?_)
    rw [e, M.map_coord_zero _ ze, smul_zero]

namespace OK
variable (h : b.OK d)
include h

theorem chopped_voice {u} (hu : u ∈ splits d n) (hz : z ∈ f.onBench)
    (x) (q) :
    chop f q (f.c.voice b.Λ (fun i => b.jets (u i))) z =
      ∑ w ∈ (b.stove z x).tuples q n,
        f.c.voice b.Λ (fun i => b.rawJ (w i) (u i)) z := by
  let s := Fintype.piFinset (fun _ : Fin n => stock f z.2.2)
  let v := fun w : Fin n → Charges f => f.c.voice b.Λ (fun i => b.rawJ (w i) (u i))
  have k i := h.mono (split_le hu i)
  calc
    _ = chop f q (∑ w ∈ s, v w) z := by
      refine chop_congr (fun y e => ?_) _
      have hy : y ∈ f.onBench := show y.2.2 ∈ f.bench from e.symm ▸ hz
      obtain ⟨M, hm⟩ := b.rock.multilinear (n := n) b.Λ (b.benched.rock hy)
      simp only [Finset.sum_apply, v, Chance.voice, hm]
      rw [funext (fun i => Meter.gather (k i).jets_wheels b.stage (k i).thru hy),
        M.map_sum_finset, e]
      rfl
    _ = _ := by
      rw [map_sum, Finset.sum_apply, Brazier.tuples, Finset.sum_filter]
      have hs := (split_load hu).le.trans h.wall
      exact Finset.sum_congr rfl fun w _ =>
        (b.line_voice (fun i => (k i).lineJ (w i)) hs).chop_eq b.stage hs hz q |>.trans
          (by split_ifs <;> rfl)

theorem fire (hz : z ∈ f.onBench) (x) (q) :
    b.rawS q d z =
      (b.stove z x).fire q d + (if q = 0 then b.issue d z else 0) := by
  calc
    _ = chop f q ((∑ n ∈ Finset.Icc 2 d.size, ∑ u ∈ splits d n,
        f.c.voice b.Λ (fun i => b.jets (u i))) + b.issue d) z :=
      chop_congr (fun y e => by
        rw [h.equation (z := y) (show y.2.2 ∈ f.bench from e.symm ▸ hz)]
        simp only [Pi.add_apply, Finset.sum_apply]) _
    _ = _ := by
      simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      rw [h.charge_issue.chop_eq b.stage h.wall hz,
        split_more _ h.stop, Brazier.fire]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ => ?_) (if_congr eq_comm rfl rfl)
      simp only [forge]
      rw [Finset.sum_comm (s := (b.stove z x).tuples q n)]
      exact Finset.sum_congr rfl fun u hu => h.chopped_voice hu hz x q

theorem coil_fire (hz : z ∈ f.onBench) (x) (q) :
    let stove := b.stove z x
    shift pinTag (stove.twist q) (fun c => b.rawS q c z) d =
      stove.many q d + stove.low q d + (if q = 0 then b.issue d z else 0) := by
  dsimp only
  rw [shift_congr (fun c k => (h.mono k.le).fire hz x q), shift_plus, Brazier.shift_fire]
  split
  · subst q
    simp [Brazier.twist]
  · rw [shift_nil (f := fun _ => (0 : KM)) (fun _ _ => rfl)]

end OK

end Batch

abbrev face (f : Gateway) (p : Place) := ED.gauge f.c true p

abbrev front (f : Gateway) (p : Place) := Pit.back (face f p).E

def tryAt (f : Gateway) (p : Place) : KM →ₗ[KC] KM :=
  IsLinearMap.mk' (face f p).test (SW.lin_test ..)

omit [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] [FourierTheory] in
theorem sum_slice {ι : Type*} {v : Fin 4 → KC} {s : Finset ι} {u : ι → KM}
    (h : ∀ i ∈ s, SW.Slice v (u i)) :
    SW.Slice v (∑ i ∈ s, u i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact SW.slice_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

namespace Batch

def linAt (b : Batch f σ) (p : Place) : Jet →ₗ[KC] KM :=
  Bare.linearMap b.Λ (f.c.volume p) (f.c.spot p)

namespace OK

variable (h : b.OK d)
include h

omit [ArcTheory] [ElemTheory] [FourierTheory] in
theorem slice_raw (hq : q ≠ 0) (hz : z ∈ f.onBench) :
    SW.Slice (front f z.2.2) (b.rawM q d z) := by
  rw [rawM, chop_apply]
  refine sum_slice fun a ha => ?_
  split
  · subst q
    have hn := mt (charge_of_D a) hq
    have ht := (b.stage.room _ hz).tickets ha
    rw [(h.no_ambient hn ht hz).1]
    have hs : SW.Slice (front f z.2.2) (b.s.yl d a z.2.2) :=
      ((h.row.slot ht).driven hn).slice _ ⟨hz, (b.stage.room _ hz).mem.mp ha⟩
    exact (hs.smul _).smul _
  · exact SW.slice_zero _

theorem band_test (hn : ℓ.D ≠ 0) (hp : p ∈ f.bench) (ha : ℓ ∈ f.road.roll p) :
    tryAt f p (b.linAt p (f.road.band ℓ (b.jets d) p) + f.road.band ℓ (b.S d) p) = 0 := by
  have hc := b.stage.room _ hp
  have ht := hc.tickets ha
  have hl := hc.mem.mp ha
  have g := (h.row.slot ht).driven hn
  have e : Filter.EventuallyEq (nhdsZ p) (f.road.band ℓ (b.M d))
      (fun x => b.rate d • b.s.yl d ℓ x) :=
    Filter.mem_of_superset (b.open_bench.near hp) fun _ hx => (h.no_ambient hn ht hx).1
  rw [h.band_jets ht hp, f.c.pack_congr e (Filter.EventuallyEq.refl ..),
    f.c.pack_const_smul ((g.hol p hp).atZ Stage.hood_near)
      ((b.stage.hol_momentum hp hl).atZ Stage.hood_near), band_S,
    map_smul, ← smul_add, map_smul]
  exact smul_eq_zero_of_right _ (g.test p ⟨hp, hl⟩)

theorem test_raw (hq : q ≠ 0) (hz : z ∈ f.onBench) :
    tryAt f z.2.2 (b.linAt z.2.2 (b.rawJ q d z) + b.rawS q d z) = 0 := by
  rw [rawJ, rawS, chop_apply, chop_apply, map_sum, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  split
  · subst q
    rw [map_smul, ← smul_add, map_smul, h.band_test (mt (charge_of_D a) hq) hz ha, smul_zero]
  · simp

theorem coil_test (hq : q ≠ 0) (hz : z ∈ f.onBench) (x : Cyl → KC) :
    SW.Slice (front f z.2.2) (coil x (b.rawM q) d z) ∧
    tryAt f z.2.2 (b.linAt z.2.2 (coil x (b.rawJ q) d z) +
      coil x (b.rawS q) d z) = 0 := by
  constructor
  · unfold coil shift
    exact sum_slice fun _ hj => ((h.mono (Under.sub hj).le).slice_raw hq hz).smul _
  · rw [coil, coil, map_shift, ← shift_plus, map_shift]
    exact shift_nil fun _ k => (h.mono k.le).test_raw hq hz

end OK

/-! ## Applying the twist

From here the twists are fixed by the glass. We'll still leave as
hypotheses the elementary properties used.
-/

section
variable (b)

/-- Cut off where we have no control; the stroke is used meaningfully
only when the corresponding leaf is near. -/
def stroke (z : Cyl) (l : f.Leaf) : KC :=
  if portico f l z.2.2 then b.g.ink z l else 0

/-- Local algebra. -/
def stoveAt (z : Cyl) : Brazier f.register (σ := Token f.c ⊕ σ) pinTag :=
  b.stove z (b.stroke z)

def ink (q : Charges f) (z : Cyl) : KC := (b.stoveAt z).twist q

def Z (q : Charges f) (d : Index f.c σ) : Cyl → KM := coil (b.ink q) (b.rawM q) d

def fuel (q : Charges f) (d : Index f.c σ) : Cyl → Jet := coil (b.ink q) (b.rawJ q) d

def urge (q : Charges f) (d : Index f.c σ) : Cyl → KM := coil (b.ink q) (b.rawS q) d

def force (q : Charges f) (d : Index f.c σ) (z : Cyl) : KM :=
  b.linAt z.2.2 (b.fuel q d z - f.c.jet (b.Z q d) z) + b.urge q d z

def lane (d : Index f.c σ) (ℓ : f.register.Label) : Place → KM := f.road.band ℓ (b.Z (charge ℓ) d)

def press (d : Index f.c σ) (ℓ : f.register.Label) : Place → KM :=
  f.road.band ℓ (b.force (charge ℓ) d)

/-- Elementary properties of the twist at each charge. -/
structure Wicks : Prop where
  ink (q : Charges f) : Line f (inkCost f) 0 (b.ink q)
  price (q : Charges f) {z : Cyl} : z ∈ f.onBench → Price (-10 * f.c.ω) (b.ink q z)
  lifts {ℓ : f.register.Label} : ℓ.PureD →
    LiftsOn (b.ink (charge ℓ)) (onCyl {p | ED.Here f.road ℓ p})
  launch {l : f.Leaf} {n : ℤ} {z : Cyl} : n ≠ 0 → ED.Here f.road (.beam l n) z.2.2 →
    f.c.DeckY (z.2.2.2.2 - f.start l) → b.ink (charge (.beam l n)) z = 0

omit [ArcTheory] [ElemTheory] [FourierTheory] in
@[simp] theorem ink_zero : b.ink 0 = 0 := funext fun _ => by simp [ink, Brazier.twist]

end

namespace OK
variable (h : b.OK d)
include h

theorem fuel_value (hz : z ∈ f.onBench) (q) :
    (b.fuel q d z).1 = b.Z q d z := by
  let L : Jet →ₗ[KC] KM := LinearMap.fst ..
  rw [fuel, Z, coil, coil]
  refine (map_shift _ _ _ _ L).trans (shift_congr fun c k => ?_)
  rw [← (h.mono k.le).jet_rawM q hz]
  rfl

theorem slice (hq : q ≠ 0) (hz : z ∈ f.onBench) :
    SW.Slice (front f z.2.2) (b.Z q d z) :=
  (h.coil_test hq hz (b.ink q)).1

theorem test (hq : q ≠ 0) (hz : z ∈ f.onBench) :
    tryAt f z.2.2 (b.linAt z.2.2 (b.fuel q d z) + b.urge q d z) = 0 :=
  (h.coil_test hq hz (b.ink q)).2

theorem equation_Z (hq : q ≠ 0) (hz : z ∈ f.onBench) :
    tryAt f z.2.2 (b.linAt z.2.2 (f.c.jet (b.Z q d) z) + b.force q d z) = 0 := by
  rw [force, ← add_assoc, ← map_add, add_sub_cancel, h.test hq hz]

theorem urge_eq [Bare.Theory] (hz : z ∈ f.onBench) (q) :
    b.urge q d z = (b.stoveAt z).many q d + (b.stoveAt z).low q d +
      (if q = 0 then b.issue d z else 0) :=
  h.coil_fire hz (b.stroke z) q

omit [ArcTheory] [ElemTheory] in
theorem lineZ (g : b.Wicks) (q) : Line f (payload d) q (b.Z q d) :=
  wire_coil h (fun k => k.lineM q) (g.ink q)

theorem lineFuel (g : b.Wicks) (q) : Line f (payload d) q (b.fuel q d) :=
  wire_coil h (fun k => k.lineJ q) (g.ink q)

omit [ArcTheory] [ElemTheory] in
theorem lineUrge (g : b.Wicks) (q) : Line f (payload d) q (b.urge q d) :=
  wire_coil h (fun k => k.lineS q) (g.ink q)

theorem hums (g : b.Wicks) (hp : p ∈ f.bench) (q) :
    f.road.Hums (payload d) p (f.road.wheel (b.force q d) p) := by
  have hj := ((h.lineZ g q).meter.jet b.stage h.wall).1
  have hs : Meter f (payload d) (b.fuel q d - f.c.jet (b.Z q d)) := by
    rw [sub_eq_add_neg]
    exact (h.lineFuel g q).meter.add (hj.linear (-LinearMap.id))
  exact ((hs.hums p hp).linear (b.linAt p)).add ((h.lineUrge g q).meter.hums p hp)

omit [ArcTheory] [ElemTheory] in
theorem lane_lifts (g : b.Wicks) (he : ℓ.PureD) :
    LiftsOn (b.lane d ℓ) {p | ED.Here f.road ℓ p} := by
  let u := coil (b.ink (charge ℓ)) b.M d
  have hu : LiftsOn u (onCyl {p | ED.Here f.road ℓ p}) := by
    unfold u coil shift
    apply LiftsOn.sum
    intro j hj
    unfold divided
    have k := h.mono (Under.sub hj).le
    simp only [div_eq_mul_inv]
    exact (((g.lifts he).pow _).mul (.const _)).smul
      (k.M_tunes.lift.mono (fun _ hz => hz.1))
  have hv : LiftsOn (f.road.band ℓ u) {p | ED.Here f.road ℓ p} := by
    refine b.benched.lift_band (v := fun _ => u) (.const ℓ) .id ?_
    exact hu.comp (f := fun z : Place × K × K => (z.2.1, z.2.2, z.1))
      (.pair (.fst (.snd .id)) (.pair (.snd (.snd .id)) (.fst .id))) (fun _ hz => hz.1)
  exact hv.congr fun _ hp => (band_coil_chop h (fun k => k.M_tunes.wheels)
    (g.ink _) hp.2.toAllowed rfl hp.1).symm

omit [ArcTheory] [ElemTheory] in
theorem lane_launch (g : b.Wicks) {l n} (hn : n ≠ 0) (he : ℓ = .beam l n)
    (hp : ED.Here f.road ℓ p) (hd : f.c.DeckY (p.2.2 - f.start l)) :
    ED.readD f.c (b.lane d ℓ) p = b.rate d • b.rail.ed d ℓ (p.1, p.2.1) := by
  have ht := hp.2.toAllowed
  have e : b.lane d ℓ p = f.road.band ℓ (b.rawM (charge ℓ) d) p :=
    listen_congr (u := b.Z _ d) (fun z hz => by
      subst ℓ; subst p
      rw [Z, coil, g.launch hn hp hd, shift_zero]) ℓ
  have ne : ℓ.D ≠ 0 := by simp [he, hn]
  rw [rawM, Meter.same h.M_tunes.wheels b.stage h.wall ht rfl hp.1,
    (h.no_ambient ne ht hp.1).1] at e
  rw [ED.readD, e, ← (h.row.slot ht).launch hn he hp.1 hd]
  exact (Pit.linear_read _).map_smul _ _

omit [ArcTheory] [ElemTheory]

theorem rich_raw (hz : z ∈ f.onBench) (q) :
    Price (minimum f - b.wt d) (b.rawM q d z) := by
  have hu (x : Cyl) (hx : x ∈ f.onBench) : Price (minimum f - b.wt d) (b.M d x) := by
    obtain rfl | ne := eq_or_ne d 0
    · rw [M_zero]; exact .zero
    rw [M, cash_eq _ ne, Pi.smul_apply, price_rate, add_sub_cancel]
    exact h.row.pay.M ne x hx
  rw [rawM, chop_apply]
  refine Price.sum fun a _ => ?_
  split
  · simpa only [zero_add] using (Price.phase (f.road.arg a z)).smul
      (h.M_tunes.wheels.band_price (ℓ := a) hz (fun _ _ => hu _ hz))
  · exact .zero

theorem rich (g : b.Wicks) (q) :
    ∃ r, ∀ z ∈ f.onBench, Price r (b.Z q d z) := by
  let t := Finset.range (d pinTag + 1)
  let r (j : ℕ) := j * (-10 * f.c.ω) + (minimum f - b.wt (d - j • MI.basis pinTag))
  refine ⟨t.inf' ⟨0, by simp [t]⟩ r, fun z hz => ?_⟩
  unfold Z coil shift
  refine Price.sum fun j hj => Price.mono ?_ (Finset.inf'_le r hj)
  refine Price.smul ?_ ((h.mono (Under.sub hj).le).rich_raw hz q)
  simpa [divided, div_eq_mul_inv] using ((g.price q hz).pow j).mul
    (Price.complex (j.factorial : ℂ)⁻¹)

end OK
end Batch

/-! ## Projecting the equations -/

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Module KC V] [IsScalarTower K KC V]
  {W : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Module KC W] [IsScalarTower K KC W]

omit [ArcTheory] [ElemTheory] [FourierTheory]

theorem map_listen (L : V →ₗ[KC] W) (u : Cyl → V) :
    L (listen f ℓ p u) = listen f ℓ p (fun z => L (u z)) :=
  (congrFun (band_linear L u) p).symm

theorem listen_nil {u : Cyl → V} (h : ∀ z : Cyl, z.2.2 = p → u z = 0) :
    listen f ℓ p u = 0 :=
  (listen_congr (v := fun _ => 0) h _).trans (listen f ℓ p).map_zero

theorem listen_symm {u : Cyl → KM} (hs : ∀ z : Cyl, z.2.2 = p → (u z).IsSymm) :
    (listen f ℓ p u).IsSymm :=
  (map_listen (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) KC KC).toLinearMap u).trans
    (listen_congr hs ℓ)

theorem listen_slice {u : Cyl → KM} {v} (hs : ∀ z : Cyl, z.2.2 = p → SW.Slice v (u z)) :
    SW.Slice v (listen f ℓ p u) := by
  let L : KM →ₗ[KC] (Fin 4 → KC) :=
    { toFun := (Matrix.mulVec · v)
      map_add' := fun _ _ => Matrix.add_mulVec ..
      map_smul' := fun _ _ => Matrix.smul_mulVec .. }
  exact ⟨listen_symm (fun z h => (hs z h).1),
    (map_listen L _).trans (listen_nil (fun z h => (hs z h).2))⟩

end

/-- Liftability on the orbit at a single place; enough for transferring prices
even to combinations not shaped like bench waves. -/
abbrev Local (f : Gateway) (p : Place) {V SV : Type} [Reps V SV] (u : Cyl → V) :=
  Lifts (f.road.wheel u p)

section
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
  {W SW : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Reps W SW] [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW]
  [Module KC W] [IsScalarTower K KC W]
variable {u v : Cyl → V}

namespace Local
section
omit [ArcTheory] [ElemTheory] [FourierTheory] [Module KC V] [IsScalarTower K KC V]

theorem add (hu : Local f p u) (hv : Local f p v) : Local f p (u + v) :=
  LiftsOn.add hu hv

theorem sub (hu : Local f p u) (hv : Local f p v) : Local f p (u - v) :=
  LiftsOn.sub hu hv

theorem sum {ι : Type*} {s : Finset ι} {w : ι → Cyl → V}
    (h : ∀ i ∈ s, Local f p (w i)) : Local f p (fun z => ∑ i ∈ s, w i z) :=
  LiftsOn.sum h

end

omit [ArcTheory] [ElemTheory]

omit [FourierTheory] in
theorem linear (hu : Local f p u) (L : V →ₗ[KC] W) : Local f p (fun z => L (u z)) :=
  LiftsOn.linear hu (L.restrictScalars K)

theorem price [PriceSMul KC V] {r} (hu : Local f p u)
    (h : ∀ z : Cyl, z.2.2 = p → Price r (u z)) :
    Price r (listen f ℓ p u) := by
  have k : Price r (f.road.chime (f.road.wheel u p) ℓ) :=
    price_fourierCoeffZ (hu.mono (Set.subset_univ _)) (fun _ _ => h _ rfl) _
  change Price _ (f.road.band _ _ _)
  rw [band_sound, sound]
  simpa only [zero_add] using (Price.phase (-f.road.tuning (origin p) ℓ)).smul k

end Local

omit [ArcTheory] [ElemTheory] [FourierTheory]
  [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V] in
theorem Meter.localAt (h : Meter f n u) (hp : p ∈ f.bench) : Local f p u :=
  (h.hums p hp).lifts

end

namespace Batch.OK
variable (h : b.OK d) (g : b.Wicks)
include h g

omit [ArcTheory] [ElemTheory] in
theorem bands : f.road.Bands f.bench .regular (payload d) (b.lane d) where
  plays {a _} ht hp := ((h.lineZ g (charge a)).meter.bands b.stage.toKeyed h.wall).plays ht hp
  hol p hp a := (h.lineZ g (charge a)).meter.hol p hp a

theorem listen_jet (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) :
    listen f ℓ p (f.c.jet (b.Z (charge ℓ) d)) =
      f.c.pack (f.road.momentum ℓ) (b.lane d ℓ) p :=
  ((h.lineZ g _).meter.jet b.stage h.wall).2 ℓ ht hp

theorem driven (ht : f.road.Tickets ℓ) (hn : ℓ.D ≠ 0) :
    ED.Driven f.road ℓ b.Λ (b.lane d ℓ) (b.press d ℓ) := by
  have hq : charge ℓ ≠ 0 := (charge_eq_zero ℓ ht.clear).not.mpr hn
  refine
    { allowed := ht
      hol := fun p hp => (h.bands g).hol p hp ℓ ht
      live := fun p hp ne =>
        ((h.bands g).plays ht hp ne).mono (b.stage.room _ hp).braid le_rfl h.wall
      rich := ?_, slice := ?_, test := ?_ }
  · obtain ⟨r, hr⟩ := h.rich g (charge ℓ)
    exact ⟨r, fun _ hp => (h.lineZ g _).meter.band_price hp (fun _ _ => hr _ hp)⟩
  · intro p hp
    change SW.Slice (front f p) (listen f ℓ p (b.Z _ d))
    refine listen_slice fun z e => ?_
    subst p; exact h.slice hq hp.1
  · intro p hp
    change tryAt f p (b.linAt p (f.c.pack _ (b.lane d ℓ) p) +
      listen f ℓ p (b.force (charge ℓ) d)) = 0
    rw [← h.listen_jet g ht hp.1, map_listen, ← map_add, map_listen]
    refine listen_nil fun z e => ?_
    subst p; exact h.equation_Z hq hp.1

theorem force_local (q) (hp : p ∈ f.bench) : Local f p (b.force q d) :=
  (h.hums g hp q).lifts

theorem price_press {r} (hp : p ∈ f.bench)
    (hz : ∀ z : Cyl, z.2.2 = p → Price r (b.force (charge ℓ) d z)) :
    Price r (b.press d ℓ p) :=
  (h.force_local g _ hp).price hz

theorem price_press_linear (L : KM →ₗ[KC] KC) {r} (hp : p ∈ f.bench)
    (hz : ∀ z : Cyl, z.2.2 = p → Price r (L (b.force (charge ℓ) d z))) :
    Price r (L (b.press d ℓ p)) := by
  change Price _ (L (listen f ℓ p _))
  rw [map_listen]
  exact ((h.force_local g _ hp).linear L).price hz

end Batch.OK

/-! ## Reassembly -/

/-- At a place, subgroup of the cast compatible with a charge.
Here we restrict to half-wall payload. -/
def roster (f : Gateway) (q : Charges f) (p : Place) :=
  (f.road.roll p).filter fun a => charge a = q ∧ f.road.Plays (limit f) p a

section
omit [FourierTheory] [ArcTheory] [ElemTheory]

theorem mem_roster (g : Venue f) (hp : p ∈ f.bench) :
    ℓ ∈ roster f q p ↔ charge ℓ = q ∧ f.road.Plays (limit f) p ℓ := by
  rw [roster, Finset.mem_filter]
  exact and_iff_right_of_imp fun k => (g.room p hp).mem_of k.2 (limit_le _)

theorem of_roster (g : Venue f) (hp : p ∈ f.bench) (h : ℓ ∈ roster f q p) :
    charge ℓ = q ∧ f.road.Plays (limit f) p ℓ ∧ f.road.Tickets ℓ :=
  let ⟨he, hl⟩ := (mem_roster g hp).mp h
  ⟨he, hl, hl.toAllowed.mono (limit_le _)⟩

end

namespace Line
variable {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
variable {u : Cyl → V} (hu : Line f n q u) (g : Venue f)
variable (hn : n ≤ limit f)
include hu g hn

omit [ArcTheory] [ElemTheory]

omit [FourierTheory] [IsScalarTower K KC V]
  [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] in
theorem roster_mem (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench)
    (ne : f.road.band ℓ u p ≠ 0) : ℓ ∈ roster f q p :=
  (mem_roster g hp).mpr ⟨hu.hears ht hp ne,
    ((hu.meter.bands g.toKeyed (hn.trans (limit_le _))).plays ht hp ne).mono
      (g.room p hp).braid (limit_le _) hn⟩

theorem assemble (hz : z ∈ f.onBench) :
    u z = ∑ a ∈ roster f q z.2.2, gleam f a z • f.road.band a u z.2.2 :=
  (hu.meter.expand g (hn.trans (limit_le _)) hz).trans
    (Finset.sum_subset (Finset.filter_subset ..)
      (fun _ ha e => smul_eq_zero_of_right _ (by_contra fun ne =>
        e (hu.roster_mem g hn ((g.room _ hz).tickets ha) hz ne)))).symm

end Line

theorem Line.jet (g : Venue f) (hw : WideZ f.bench) {u : Cyl → KM}
    (hu : Line f n q u) (hn : n ≤ f.c.wall) :
    Line f n q (f.c.jet u) where
  meter := (hu.meter.jet g hn).1
  hears {a p} ht hp ne := by
    by_contra e
    have he : Filter.EventuallyEq (nhdsZ p) (f.road.band a u) (fun _ => 0) :=
      Filter.mem_of_superset (hw.near hp) fun _ hx =>
        by_contra fun nz => e (hu.hears ht hx nz)
    exact ne (by rw [(hu.meter.jet g hn).2 a ht hp, f.c.pack_congr he
      (Filter.EventuallyEq.refl ..), f.c.pack_zero])

namespace Batch
namespace OK
variable (h : b.OK d) (g : b.Wicks)
include h g

omit [ArcTheory] [ElemTheory] in
theorem assemble (hz : z ∈ f.onBench) (q) :
    b.Z q d z = ∑ a ∈ roster f q z.2.2,
      gleam f a z • b.lane d a z.2.2 :=
  ((h.lineZ g q).assemble b.stage h.thru hz).trans
    (Finset.sum_congr rfl fun _ ha => by rw [lane, (of_roster b.stage hz ha).1])

theorem lineJet (q) : Line f (payload d) q (f.c.jet (b.Z q d)) :=
  (h.lineZ g q).jet b.stage b.open_bench h.wall

theorem assemble_jet (hz : z ∈ f.onBench) (q) :
    f.c.jet (b.Z q d) z = ∑ a ∈ roster f q z.2.2,
      gleam f a z • f.c.pack (f.road.momentum a) (b.lane d a) z.2.2 := by
  rw [(h.lineJet g q).assemble b.stage h.thru hz]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨rfl, _, ht⟩ := of_roster b.stage hz ha
  rw [← h.listen_jet g ht hz]; rfl

end OK

/-! Zero charge and zero twist -/

section
omit [FourierTheory] [ArcTheory] [ElemTheory]
variable (b)

theorem Z_soft (d) : b.Z 0 d = b.rawM 0 d := by
  funext z
  simp [Z, coil]

theorem fuel_soft (d) : b.fuel 0 d = b.rawJ 0 d := by
  funext z
  simp [fuel, coil]

theorem urge_soft (d) : b.urge 0 d = b.rawS 0 d := by
  funext z
  simp [urge, coil]

theorem Z_base (hd : d pinTag = 0) (q) : b.Z q d = b.rawM q d :=
  funext fun _ => by rw [Z, coil, shift_base hd]

theorem fuel_base (hd : d pinTag = 0) (q) : b.fuel q d = b.rawJ q d :=
  funext fun _ => by rw [fuel, coil, shift_base hd]

theorem urge_base (hd : d pinTag = 0) (q) : b.urge q d = b.rawS q d :=
  funext fun _ => by rw [urge, coil, shift_base hd]

end

namespace OK
variable (h : b.OK d)
include h

theorem fuel_soft (hz : z ∈ f.onBench) : b.fuel 0 d z = f.c.jet (b.Z 0 d) z := by
  rw [b.fuel_soft, b.Z_soft, h.jet_rawM 0 hz]

omit [ArcTheory] [ElemTheory]

theorem lane_soft (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) (he : charge ℓ = 0) :
    b.lane d ℓ p = f.road.band ℓ (b.M d) p := by
  rw [lane, he, b.Z_soft]
  exact Meter.same h.M_tunes.wheels b.stage h.wall ht he hp

theorem urge_soft (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) (he : charge ℓ = 0) :
    f.road.band ℓ (b.S d) p = f.road.band ℓ (b.urge 0 d) p := by
  rw [b.urge_soft]
  exact (Meter.same h.S_tunes.wheels b.stage h.wall ht he hp).symm

theorem lane_base (hd : d pinTag = 0) (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench) :
    b.lane d ℓ p = f.road.band ℓ (b.M d) p := by
  rw [lane, b.Z_base hd]
  exact Meter.same h.M_tunes.wheels b.stage h.wall ht rfl hp

end OK
end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
