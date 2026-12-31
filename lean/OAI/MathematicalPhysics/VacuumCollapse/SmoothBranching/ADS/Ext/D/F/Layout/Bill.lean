module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Launch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Designing phase payments

One transaction, with pre-laid template (velocity intercepts
and weights), rounded tones, and an invoice for slow phase to be
paid. We fit the rays to pay this invoice on a meeting chart. Rays
will only subsequently be promoted to `Arrows`, with tubes and
global deck convention; here increments from seat are used
throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Set RoadRates Pencil
open Geo (MeridianTheory Short)

variable [Zoom] [Request] [Design] [Forecast]
variable {c : Chance}
local notation "δ" => c.dSlope

abbrev count := 2 * ADS.c 26
abbrev Index := Fin count

theorem brass_small : Price (100 * c.ω) c.brass⁻¹ := by
  unfold Chance.brass
  rw [← c.m.agree (by decide)]
  dprice c.y.pos []

/-- Leg used to adjust after rounding. -/
def lead : Index :=
  ⟨0, mul_pos (by norm_num) (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) (Slot.lt_step _))
    (Design.spaced.start (by decide)))⟩

def heat (c : Chance) := c.b.pocketUnit * c.b.red

theorem heat_price (v : c.Valid) : Price (-c.ω) (heat c) :=
  (v.unit_price.mul v.red_exact.price).mono (by eprice [c.y.pos])

omit [Request] [Design] [Forecast] in
theorem sum_int {α : Type} [Fintype α] {f : α → K} (h : ∀ i, IntK (f i)) :
    IntK (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero (fun i _ => h i)

def heft (c : Chance) (t : K) := t * heat c * c.brass⁻¹

structure Load (c : Chance) extends Launch c where
  knob : Poly count
  tone : K
  offset : K

namespace Load

variable (l : Load c)

structure Good : Prop extends aimed : l.toLaunch.Good where
  small : Price (chirp c) l.knob
  mesh : IntK (l.tone / c.y.time.coarse)
  heavy : ExactPrice 0 (heft c l.tone)

abbrev job (z : Plane) := (l.knob,z)
abbrev tempo := l.tone * heat c

/-- Leg phase (before decking). -/
def phase (z : Plane) := l.tempo * l.G (l.job z) + l.offset

structure Family {I T : Type} [Reps I T] (S : Set I) (L : I → Load c) : Prop where
  launch : Launch.Family S (fun i => (L i).toLaunch)
  good : ∀ i ∈ S, (L i).Good
  knob : LiftsOn (fun i => (L i).knob) S
  tone : LiftsOn (fun i => (L i).tone) S
  offset : LiftsOn (fun i => (L i).offset) S

end Load

/-- Template+invoice, with rounded tone estimates. -/
structure Bill (c : Chance) where
  d : Bench c
  u : Index → K
  w : Index → K
  approx : Index → K
  owed : K
  target : Plane → K

abbrev form (c : Chance) := 0.1 * c.ω
abbrev fitPrice (c : Chance) := 0.195 * c.ω
abbrev smallStep (c : Chance) := κ * c.ω

namespace Bill

variable (b : Bill c)

abbrev leg (i : Index) : Launch c := ⟨b.d,b.u i⟩

structure Good : Prop where
  leg (i) : (b.leg i).Good
  sep {i j} : i ≠ j → Low 0 (b.u i - b.u j)
  unit (i) : ExactPrice 0 (b.w i)
  sum : ∑ i, b.w i = 0
  first : ∑ i, b.w i * b.u i = 0
  second : ∑ i, b.w i * b.u i ^ 2 = 0
  approx (i) : IntK (b.approx i / c.y.time.coarse)
  round (i) : Price c.ω (heft c (b.approx i) - b.w i)
  mesh : IntK (b.owed / c.y.time.coarse)
  cheap : Price (-3*c.ω) b.owed
  hol : Hol b.target (pool (form c))
  drift {z} : High (form c) z → Price (-3*c.ω) (b.target z - b.target 0)

def adjust := b.owed - ∑ i, b.approx i

def tone (i) := b.approx i + if i = lead then b.adjust else 0

def μ (i) := heft c (b.tone i)

theorem tone_sum : ∑ i, b.tone i = b.owed := by
  simp [tone,adjust,Finset.sum_add_distrib]

local macro "fee" : tactic => `(tactic| eprice [c.y.pos])

namespace Good
variable {b} (h : b.Good)
include h

theorem spot : b.d.Tangent := (h.leg lead).toTangent

theorem tone (i) : IntK (b.tone i / c.y.time.coarse) := by
  rw [Bill.tone, add_div]
  apply (h.approx i).add
  split
  · rw [adjust, sub_div, Finset.sum_div]
    exact h.mesh.sub (sum_int h.approx)
  · rw [zero_div]; exact IntK.zero

theorem adjust : Price c.ω (heft c b.adjust) := by
  have r : Price c.ω (∑ i, (heft c (b.approx i) - b.w i)) := Price.sum fun i _ => h.round i
  rw [Finset.sum_sub_distrib,h.sum,sub_zero] at r
  have k := heat_price h.spot.valid
  have a : Price c.ω (heft c b.owed) := by
    unfold heft
    zprice [brass_small (c := c),k,h.cheap,rate c]
  simpa [Bill.adjust,heft,sub_mul,Finset.sum_mul] using a.sub r

theorem accuracy (i) : Price c.ω (b.μ i - b.w i) := by
  rw [μ,Bill.tone]
  split
  · convert (h.round i).add h.adjust using 1; unfold heft; ring
  · rw [add_zero]; exact h.round i

theorem μ (i) : ExactPrice 0 (b.μ i) := by
  dprice c.y.pos [h.accuracy i,h.unit i]

end Good

/-! ## Meeting chart -/

abbrev chart (c : Chance) (z : Plane) : Plane :=
  (c.dSlope ^ 2 * z.1, c.dSlope * z.2)

def pupil (i) := b.d.k * b.u i

def knob (i : Index) (B : Batch count) : Poly count := (b.μ i)⁻¹ • B i

abbrev drive (i) (B : Batch count) (z : Plane) :=
  (b.knob i B, chart c z)

def g (i) (B) (z) := b.μ i * (b.leg i).G (b.drive i B z)

def demand (z) := (b.target (chart c z) - b.target 0) * c.brass⁻¹

def due (B) (z) := ((∑ i, b.g i B z) - b.demand z) * (δ^3)⁻¹

def probe (B) (z) (i) := normDepth c ((b.leg i).R (b.drive i B z))

theorem chart_hol {S} : Hol (chart c) S :=
  ((Hol.const _).mul Hol.id.fst).pair ((Hol.const _).mul Hol.id.snd)

theorem chart_cost {z} (hz : Price 0 z) :
    Price (deep c) (chart c z).1 ∧ Price c.dWidth (chart c z).2 := by
  dsimp only [chart]
  dprice c.y.pos [hz.1,hz.2]

theorem chart_high {z} (hz : Price 0 z) : High (form c) (chart c z) :=
  ((chart_cost hz).1.high (by fee)).pair ((chart_cost hz).2.high (by fee))

namespace Good
variable {b} (h : b.Good)
include h

theorem k : ExactPrice 0 b.d.k := (h.leg lead).k

theorem pupil : Pencil.Good b.pupil := by
  refine ⟨fun i => ?_,fun e => ?_⟩
  · exact (h.k.price.mul (h.leg i).price_u).mono (by simp)
  · rw [Bill.pupil,Bill.pupil,← mul_sub]
    exact (h.k.low.mul (h.sep e)).mono (by simp)

theorem zone (i) {z} (hz : Price 0 z) : (b.leg i).Zone (chart c z) := by
  obtain ⟨x,y⟩ := chart_cost (c := c) hz
  refine ⟨y.mono (by fee), ?_⟩
  unfold Launch.E
  dprice c.y.pos [x,y,(h.leg i).k,(h.leg i).price_u]

theorem knob (i) {B} (p : Price (chirp c) B) : Price (chirp c) (b.knob i B) :=
  ((h.μ i).low.inv.smul (p i)).mono (by simp)

theorem drive (i) {B z} (p : High (chirp c) B) (hz : High 0 z) :
    b.drive i B z ∈ (b.leg i).jobs count :=
  ⟨h.knob i p.price,h.zone i hz.price⟩

theorem demand {z} (hz : High 0 z) : Price c.ω (b.demand z) :=
  ((h.drift (chart_high hz.price)).mul brass_small).mono (by fee)

variable [MeridianTheory] [Short] [ArcTheory]

theorem hol_scale {B} (p : High (chirp c) B) : Hol (b.due B) (pool 0) := by
  have g (i) : Hol (b.g i B) (pool 0) :=
    (Hol.const _).mul ((h.leg i).hol_G.comp ((Hol.const _).pair chart_hol)
      (fun _ => h.drive i p))
  have d : Hol b.demand (pool 0) :=
    ((h.hol.comp chart_hol (fun _ hz => chart_high (High.price hz))).sub
      (.const _)).mul (.const _)
  exact ((Hol.sum (fun i _ => g i)).sub d).mul (.const _)

theorem hol_coeff {z} (hz : High 0 z) : Hol (b.due · z) (pool (chirp c)) := by
  have g (i) : Hol (b.g i · z) (pool (chirp c)) :=
    (Hol.const _).mul ((h.leg i).hol_G.comp
      (((Hol.const _).smul (Hol.id.apply i)).pair (.const _))
      (fun _ p => h.drive i p hz))
  exact ((Hol.sum (fun i _ => g i)).sub (.const _)).mul (.const _)

variable {z : Plane} (hz : High 0 z)
include hz

variable {B : Batch count} (p : High (chirp c) B)
include p

theorem probe : Price 0 (b.probe B z) :=
  fun i => normDepth_price ((h.leg i).intercept (h.drive i p hz))

theorem probe_proj (hp : High (smallStep c) z) (i) :
    Price (2*smallStep c) (b.probe B z i - Pencil.proj (b.pupil i) z) := by
  have e := (h.leg i).discrepancy (h.drive i p hz)
  have a : Price (2*smallStep c)
      (b.d.k * z.2^2 / 2) := by dprice c.y.pos [h.k,hp.price.2]
  have j := (e.mul (show Price (-(deep c)) ((δ^2)⁻¹) by dprice c.y.pos [])).mono
    (show 2*smallStep c ≤ _ by fee)
  convert j.add a using 1
  unfold Bill.probe normDepth Pencil.proj Bill.pupil Launch.E Bill.drive chart Bill.leg
  dsimp only
  have : δ ≠ 0 := (mon_pos _).ne'
  field_simp; ring

attribute [local irreducible] HasDifZ -- defeq cost

theorem response (i d) :
    HasDifZ (b.g i · z) B d (val (d i) (b.probe B z i) * δ^3) := by
  have v : HasDifZ (b.drive i · z) B d ((b.μ i)⁻¹ • d i,0) :=
    ((HasDifZ.id.apply i).const_smul _).pair (.const _)
  have m := h.drive i p hz
  have g := v.comp ((h.leg i).at_job (h.leg i).hol_G m)
  rw [((h.leg i).jet m _).difZ] at g
  refine ((HasDifZ.const _).mul g).congr_value ?_
  simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,zero_add,val_smul,Bill.probe]
  field_simp [(h.μ i).low.ne_zero]

theorem coef (d) :
    difZ (b.due · z) B d = ∑ i, val (d i) (b.probe B z i) := by
  refine (((HasDifZ.sum (fun i _ => h.response hz p i d)).sub
    (.const _)).mul (.const _)).congr_value ?_ |>.difZ
  rw [← Finset.sum_mul,sub_zero,mul_zero,add_zero,mul_inv_cancel_right₀
    (pow_ne_zero 3 (mon_pos _).ne')]

omit p

/-! ### Start cost -/

end Good

def model (z : Plane) (i) :=
  b.w i * (b.d.G ((0,z.1),z.2) +
    (b.leg i).q * (z.1 - b.d.deltaX ((b.leg i).q/2) z.2))

namespace Good
variable {b} (h : b.Good)
include h

theorem model (z) : ∑ i, b.model z i = 0 := by
  let Q := -(δ*b.d.k) / b.d.A
  have e (i) :
      b.model z i = b.w i * b.d.G ((0,z.1),z.2) +
        b.w i * b.u i * (Q * (z.1 + b.d.k*z.2^2/2)) -
        b.w i * b.u i^2 * (Q^2 * b.d.A * z.2/2) := by
    unfold Bill.model Bench.deltaX Launch.q Bill.leg Q
    dsimp only; ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.sum_mul,
    h.sum,h.first,h.second, zero_mul,add_zero,sub_zero]

variable [MeridianTheory] [Short] [ArcTheory]
variable {z : Plane} (hz : High 0 z)
include hz

theorem start_leg (i) :
    Price (0.796*c.ω) (b.g i 0 z - b.model (chart c z) i) := by
  obtain ⟨x,y⟩ := chart_cost (c := c) hz.price
  have m := h.spot.G_price
    ((((h.leg i).q_price.pair (x.mono (by fee))).pair y).high (by fee))
  have e := h.spot.phase_error (by fee) (h.leg i).q_price y (by fee) (x.mono (by fee))
  have e' := ((h.unit i).price.mul e).mono (show 0.796*c.ω ≤ _ by fee)
  have a := ((h.accuracy i).mul m).mono (show 0.796*c.ω ≤ _ by fee)
  unfold g Bill.drive Bill.knob
  rw [Pi.zero_apply,smul_zero,(h.leg i).G_base (h.zone i hz.price)]
  have j := a.add e'
  rw [sub_mul,mul_sub, ← add_sub_assoc, sub_add_cancel] at j
  exact j

theorem start : Price (fitPrice c) (b.due 0 z) := by
  have e := Price.sum (s := Finset.univ) (fun i _ => h.start_leg hz i)
  rw [Finset.sum_sub_distrib,h.model,sub_zero] at e
  unfold due
  have p : Price (-(3*c.dWidth)) ((δ^3)⁻¹) := by zprice []
  exact ((e.sub ((h.demand hz).mono (by fee))).mul p).mono (by fee)

omit hz

theorem sheet : Sheet b.pupil b.due (smallStep c) (chirp c) (fitPrice c) where
  good := h.pupil
  pos := by fee
  margin := by fee
  hol := by rw [← pool_eq, ← pool_eq]; exact h.hol_scale
  knobs := by rw [← pool_eq, ← pool_eq]; exact h.hol_coeff
  start := by rw [← pool_eq]; exact h.start
  intercept := by
    rw [← pool_eq, ← pool_eq, ← pool_eq]
    intro B z p hz
    exact ⟨_,h.probe hz p,h.probe_proj hz p,h.coef hz p⟩

end Good

def script := run b.pupil b.due count

/-- Configure the legs for paying this invoice. -/
def load (i : Index) : Load c where
  toLaunch := b.leg i
  knob := b.knob i b.script
  tone := b.tone i
  offset := if i = lead then b.target 0 else 0

theorem phase (z) (i) :
    (b.load i).phase (chart c z) =
      b.g i b.script z * c.brass + (b.load i).offset := by
  have e : c.brass ≠ 0 := (mon_pos _).ne'
  unfold Load.phase load Load.tempo Load.job g μ heft drive
  dsimp only
  field_simp

theorem due_phase (z) :
    (∑ i, (b.load i).phase (chart c z)) - b.target (chart c z) =
      b.due b.script z * δ^3 * c.brass := by
  have k : ∑ i, (b.load i).offset = b.target 0 := by simp [load]
  simp only [phase, Finset.sum_add_distrib, ← Finset.sum_mul, k]
  rw [due, demand,mul_assoc _ ((δ^3)⁻¹),inv_mul_cancel₀ (pow_ne_zero _ (mon_pos _).ne'),
    mul_one,sub_mul,mul_assoc _ c.brass⁻¹,inv_mul_cancel₀ (mon_pos _).ne',mul_one]
  ring

namespace Good

variable [MeridianTheory] [Short] [ArcTheory] {b} (h : b.Good)
include h

theorem load (i) : (b.load i).Good :=
  ⟨h.leg i,h.knob i ((h.sheet.coefficients count).mono (by fee)),h.tone i,h.μ i⟩

theorem earned {z} (hz : High (smallStep c) z) :
    Price (10*c.ω) ((∑ i, (b.load i).phase (chart c z)) - b.target (chart c z)) := by
  rw [due_phase]
  have p := h.sheet.gains le_rfl z (disc0.mpr hz)
  refine ((p.mul (show Price 0 (δ^3) by ezprice [c.y.pos])).mul
    (show Price (-(c.ω * ADS.c 25)) c.brass by zprice [])).mono ?_
  rw [count, ← c.m.agree (q := 25) (by decide), ← c.m.agree (q := 26) (by decide),
    Nat.cast_mul, Nat.cast_ofNat]
  have k : (10:ℝ) + c.m.v 25 ≤ 2 * c.m.v 26 * κ := by eprice []
  unfold fitPrice smallStep
  linear_combination mul_le_mul_of_nonneg_right k (rate c).le + 0.195 * rate c

/-- Local payment accuracy through the meeting scales. -/
theorem pays {z : Plane} (hx : Price c.beamWidth z.1) (hy : Price c.bellWidth z.2) :
    Price (10*c.ω) ((∑ i, (b.load i).phase z) - b.target z) := by
  have ne : δ ≠ 0 := (mon_pos _).ne'
  have e : chart c (z.1/δ^2,z.2/δ) = z :=
    Prod.ext (mul_div_cancel₀ _ (pow_ne_zero _ ne)) (mul_div_cancel₀ _ ne)
  rw [← e]
  exact h.earned (by dprice c.y.pos [hx,hy])

end Good

variable {I T J U : Type} [Reps I T] [Reps J U]

structure Family (S : Set I) (f : I → Bill c) : Prop where
  good : ∀ i ∈ S, (f i).Good
  frame : Bench.Family S (fun i => (f i).d)
  u : LiftsOn (fun i => (f i).u) S
  approx : LiftsOn (fun i => (f i).approx) S
  owed : LiftsOn (fun i => (f i).owed) S
  target : LiftsOn (fun p => (f p.1).target p.2) (S ×ˢ pool (form c))

namespace Family

variable {S : Set I} {f : I → Bill c} (F : Family S f)
include F

open ZoomCalc.LiftsOn renaming id → lid

theorem reindex {S' : Set J} {p} (hp : LiftsOn p S') (m : MapsTo p S' S) :
    Family S' (f ∘ p) :=
  ⟨fun _ h => F.good _ (m h),F.frame.reindex hp m,F.u.comp hp m,F.approx.comp hp m,
    F.owed.comp hp m,F.target.comp
      ((hp.comp lid.fst (fun _ h => h.1)).pair lid.snd) (fun _ h => ⟨m h.1,h.2⟩)⟩

theorem leg (i) : Launch.Family S (fun j => (f j).leg i) :=
  ⟨F.frame,fun j h => (F.good j h).leg i, F.u.apply i⟩

theorem tone (i) : LiftsOn (fun j => (f j).tone i) S := by
  refine (F.approx.apply i).add ?_
  by_cases e : i = lead
  · simp only [ite_eq_left e]; exact F.owed.sub (LiftsOn.sum (fun i _ => F.approx.apply i))
  · simp only [ite_eq_right e]; exact .const _

theorem μ (i) : LiftsOn (fun j => (f j).μ i) S :=
  ((F.tone i).mul (.const _)).mul (.const _)

theorem knob (i) {B} (l : LiftsOn B S) :
    LiftsOn (fun j => (f j).knob i (B j)) S :=
  ((F.μ i).inv (fun j h => ((F.good j h).μ i).low.ne_zero)).smul (l.apply i)

theorem initial : LiftsOn (fun j => (f j).target 0) S :=
  F.target.comp (lid.pair (.const _)) (fun _ h => ⟨h,High.zero⟩)

variable [MeridianTheory] [Short] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory]

theorem due {B z} (l : LiftsOn B S) (m : MapsTo B S (pool (chirp c)))
    (z' : LiftsOn z S) (mz : MapsTo z S (pool 0)) :
    LiftsOn (fun j => (f j).due (B j) (z j)) S := by
  have ch : LiftsOn (fun j => chart c (z j)) S :=
    ((LiftsOn.const _).mul z'.fst).pair ((LiftsOn.const _).mul z'.snd)
  have g (i) : LiftsOn (fun j => (f j).g i (B j) (z j)) S :=
    (F.μ i).mul ((F.leg i).G ((F.knob i l).pair ch)
      (fun j h => (F.good j h).drive i (m h) (mz h)))
  have d : LiftsOn (fun j => (f j).demand (z j)) S :=
    ((F.target.comp (lid.pair ch) (fun _ h => ⟨h,chart_high (High.price (mz h))⟩)).sub
      F.initial).mul (.const _)
  exact ((LiftsOn.sum (fun i _ => g i)).sub d).mul (.const _)

theorem script : LiftsOn (fun j => (f j).script) S := by
  refine lift_run (fun j h => (F.good j h).sheet) (.pi fun i => F.frame.k.mul (F.u.apply i)) ?_ _
  rw [← pool_eq, ← pool_eq]
  exact (F.reindex lid.fst (fun _ h => h.1)).due lid.snd.fst (fun _ h => h.2.1)
    lid.snd.snd (fun _ h => h.2.2)

end Family
end Bill

variable {I T : Type} [Reps I T] {S : Set I}

omit [Zoom] [Request] [Design] [Forecast] in
theorem lift_dial {D A R : Type} [Reps D D] [StandardZ D] [Reps A R]
    {k} (l : LiftsOn k S) (f : D → I → A)
    (h : ∀ d, LiftsOn (f d) S) : LiftsOn (fun i => f (k i) i) S :=
  ⟨fun x => (h (l.model x)).model x,fun i hi x r =>
    ((h (k i)).models hi r).congr ((l.models hi r).ev_standard.mono fun e =>
      congrArg (fun d => (h d).model x) e.symm)⟩

theorem Bill.Family.load
    [MeridianTheory] [Short] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory]
    {f : I → Bill c} (F : Bill.Family S f) {i} (l : LiftsOn i S) :
    Load.Family S (fun j => (f j).load (i j)) where
  launch := ⟨F.frame,fun i h => (F.good i h).leg _,
    lift_dial l (fun i j => (f j).u i) F.u.apply⟩
  good j h := (F.good j h).load _
  knob := lift_dial l (fun i j => ((f j).load i).knob) (fun i => F.knob i F.script)
  tone := lift_dial l (fun i j => (f j).tone i) F.tone
  offset := (l.eq (.const lead)).if_then_else F.initial (.const 0)

/-! ## Rounding tone templates -/

open Ultra

section
omit [Request] [Design] [Forecast]

theorem reads_round {a : K} {x : Hy ℝ} (h : Reads a x) :
    ∃ b : K, Reads b ↑(round x) ∧ |a-b| ≤ 1/2 := by
  have d : Ev (|x-round x| ≤ 1/2) := .of_forall (abs_sub_round _)
  have m : Moderate (x-round x) :=
    (Moderate.const (1/2)).of_bound (.of_abs_le (by simpa using d))
  have s := h.moderate.sub m
  simp only [sub_sub_cancel] at s
  obtain ⟨b,k⟩ := s.exists_value
  exact ⟨b,k,(h.sub k).abs.le (Reads.one.div (.ofNat _) two_ne_zero) d⟩

theorem round_family [DiscreteZ I] {f : I → K} (l : Lifts f) :
    ∃ a : I → K, Lifts a ∧ ∀ i, IntK (a i) ∧ |f i-a i| ≤ 1/2 := by
  obtain ⟨g,h⟩ := l
  choose z hz hp using fun i => reads_round (h trivial (.rep i))
  exact ⟨z,⟨fun x => ↑(round (g x)),fun i _ _ r =>
      (hz i).congr (((Reads.rep i).ev_eq r).mono (fun e =>
        congrArg (fun x => (↑(round (g x)) : ℝ)) e))⟩,
    fun i => ⟨⟨_,hz i⟩,hp i⟩⟩

end

/-- Jointly liftable tone approximation over any discrete
family of leg weights. -/
theorem quote_family [DiscreteZ I] (v : c.Valid) {w : I → K} (l : Lifts w) :
    ∃ t : I → K, Lifts t ∧ ∀ i, IntK (t i / c.y.time.coarse) ∧
      Price c.ω (heft c (t i) - w i) := by
  obtain ⟨_,time⟩ := v.time
  let step := heft c c.y.time.coarse
  have nz : step ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero time.coarse_pos.ne'
        (mul_ne_zero v.regular.pocketUnit_pos.ne' v.regular.red_pos.ne'))
      (inv_ne_zero (mon_pos _).ne')
  have p : Price c.ω step :=
    ((time.coarse_exact.price.mul (heat_price v)).mul brass_small).mono (by eprice [c.y.pos])
  obtain ⟨a,r,m⟩ := round_family (l.mul (.const step⁻¹))
  refine ⟨_,r.mul (.const c.y.time.coarse), fun i => ⟨?_,?_⟩⟩
  · simpa only [mul_div_cancel_right₀ _ time.coarse_pos.ne'] using (m i).1
  · have b : Price 0 (w i * step⁻¹ - a i) :=
      Price.one.of_abs_le ((m i).2.trans (by norm_num))
    have e := b.sub_symm.mul p
    rw [zero_add,sub_mul,mul_assoc _ step⁻¹,inv_mul_cancel₀ nz,mul_one] at e
    simpa only [step,heft,mul_assoc] using e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
