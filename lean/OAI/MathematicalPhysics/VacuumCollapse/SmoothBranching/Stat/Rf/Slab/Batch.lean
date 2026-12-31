module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Scores
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Coin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCrossWire

/-!
# Field estimates on a batch

Proof of `ScoreAPI`.

We use `VertexRule` for Q and C interactions and the arithmetic checks
of `Slab.Tones`.

* Loose estimates: the pay scale for each grade (`Loose.scale`) depends on
  orientation and whether we are estimating a source or its response.
  We show how paying for sources and responses leads to paying for
  fields and their relative derivatives. Then grade-by-grade estimates,
  including the extra nodes in the residual bill.
* Sharp estimates for A.
* Sharp estimates with interest.

Reading tips:

* In estimates, the inputs are usually given as `Feed`s (rate on a field,
  with an extra Boolean saying whether we're requesting a velocity rate
  too). The goal on the output is often a `Tally`, i.e., wins at all times
  and frequencies for the specified observation of the source with an output cut.
  `q : Probe` tells whether we want to observe the response or the raw source.
  Once we can win like this on a grade we'll derive a `Line` (rates
  for the field, its potential interaction alone, and its velocity).
* We label noise slots usually by u,v,w, the spatial slot of the output
  by x, all Booleans (true = arrow going out of the array).
  In the applications of `zip` etc., at a binary vertex one has to
  verify a seat (`Seat.Valid`). For instance to pay on the right-hand input
  requires the orientation from the left-hand input to match x (thus
  the corresponding orientation at the vertex, its negation, differs
  from x). The rates for the inputs depend on their orientations too!
* The interaction estimates are proved in namespace `Batch.Active`.
  For instance on V³ one has `v3_tally` for the interactions with
  varying output cuts; `v3` the resulting line; and `v3_feed` for using
  the field in further interactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped FilterAll MGrow

open Micro Ultra Set
open Freq (N)
open Mode

variable [Freq]

/-! ## Loose pay scales -/

namespace Loose

/-- Rates on all grades and orientations controlled in the seed.
`g` true for fields, false for velocities. -/
def scale (g : Bool) (b : Grade) : b.lbl Bool → Bool → RateCard :=
  match b with
  | .a => fun _ _ => wave
  | .z => fun m _ => if m.1 = m.2 then zOut .hi g else mixedOut .hi g
  | .h1 => fun _ _ => h
  | .h3 => fun m x => if m.1 = x then costly else h
  | .v1 | .v3 => fun _ _ => v
  | .w1 | .w3 | .w5 => fun _ _ => w

variable (b : Grade) (m : b.lbl Bool) (x : Bool) (p : Tone)

theorem band (g : Bool) : (scale g b m x).onBand p ↔ p.Active b := by
  cases b <;> simp only [scale]
  all_goals try split
  all_goals rfl

theorem field_fee :
    Ev ((scale true b m x).fee p = b.fee N p.p m x) := by
  refine .of_forall ?_
  intro _
  cases b <;> simp only [scale, Grade.fee]
  all_goals try split
  all_goals rfl

theorem velocities : (scale true b m x).Gives subpow (scale false b m x) := by
  intro p hp
  refine ⟨(band ..).mpr ((band ..).mp hp), ?_⟩
  cases b <;> try exact .rfl
  simp only [scale]
  split
  · change zFee N p.p ≲ₛ p.p * zFee N p.p
    fgrow [p.one]
  · change mixedFee N p.p ≲ₛ p.p * mixedFee N p.p
    fgrow [p.one]

theorem stable [Later] (q : Tone) (hp : (scale true b m x).onBand p) (hn : p.Near q) :
    (scale true b m x).onBand q ∧
      (scale true b m x).fee p ≲ₛ (scale true b m x).fee q := by
  refine ⟨(band ..).mpr (((band ..).mp hp).mono hn), ?_⟩
  cases b <;> try exact .rfl
  · simp only [scale]
    split
    · change zFee N p.p ≲ₛ zFee N q.p
      mgrow [hn.soft, p.pos, q.pos] unfolding [zFee]
    · exact .rfl
  · simp only [scale]
    split <;> exact .rfl

end Loose

private theorem ntame (s : ℝ) : Tame (N ^ s) :=
  Freq.tame.rpow_posBase Freq.huge.pos s

private theorem base_tame : Tame (baseFee N) := ntame _

private theorem fee_tame (b : Grade) (m : b.lbl Bool) (x : Bool) (p : Tone) :
    Tame (b.fee N p.p m x) := by
  cases b <;> simp only [Grade.fee]
  · exact base_tame
  · split
    · exact base_tame.div p.tame
    · exact base_tame.div Freq.tame
  all_goals try split
  all_goals exact base_tame.mul (ntame _)

private theorem size_tame (i : Piece) (p : Tone) :
    Tame (i.size N p.p) := by
  cases i
  · exact .one
  · exact (p.tame.rpow_posBase p.pos _).mul (ntame _)
  · exact ntame _
  · exact (p.tame.rpow_posBase p.pos _).mul (ntame _)
  · exact (p.tame.rpow_posBase p.pos _).mul (ntame _)

public theorem View.tame (v : View) (p : Tone) :
    Tame (v.rate N p.p) := by
  have hb : Tame (bern p.p) := p.tame.rpow_posBase p.pos _
  cases v with
  | state b => exact (size_tame b.piece p).div hb
  | change b =>
    simp only [rate, Piece.dsize]
    split
    · exact (p.tame.mul (size_tame _ p)).div hb
    · exact (size_tame _ p).div hb
  | side _ _ => exact (ntame _).mul (p.tame.rpow_posBase p.pos _)

namespace Loose

/-- White noise slots. -/
def allIn : (b : Grade) → b.lbl Bool
  | .a | .h1 | .v1 | .w1 => false
  | .z => (false, false)
  | .h3 | .v3 | .w3 => (false, false, false)
  | .w5 => (false, false, false, false, false)

private def statePrice (i : Piece) (N p : ℝ) : ℝ :=
  match i with
  | .a => baseFee N
  | .z => zFee N p
  | .h => improve (-0.73) N p
  | .v => improve (-0.94) N p
  | .w => improve (-1.19) N p

private def view (g : Bool) (b : Grade) :=
  if g then View.state b else View.change b

theorem white_band {p : Tone} (g : Bool) (b : Grade) (h : p.Active b) :
    (view g b).InBand p.p := by
  cases g <;> cases b <;> first | exact h | exact ⟨h.2, h.1⟩

private theorem state_bd (p : Tone) (i : Piece) (hp : p.Upper) :
    statePrice i N p.p ≲ₛ i.size N p.p / bern p.p := by
  cases i <;> simp only [statePrice, Piece.size]
  all_goals
    mgrow [hp, p.pos, Freq.huge.pos]
      unfolding [Tone.Upper, zFee, improve, baseFee, bern]

theorem white_bd (p : Tone) (g : Bool) (b : Grade) (hp : p.Upper) :
    (scale g b (allIn b) true).fee p ≲ₛ (view g b).rate N p.p := by
  have h := state_bd p b.piece hp
  cases g <;> cases b <;> try exact h
  exact ((Budget.Bound.refl p.p).mul h).trans
    (.of_ev_eq (.of_forall (mul_div_assoc ..).symm))

end Loose

variable {I : Type} {X : Indices}

/-! ## Paying via LP inputs -/

section

variable {P A : Hy Type}
variable {z : Family (Table P A I)}

theorem band_zone (p : Tone) :
    Ev (On (zone p.p) (send (lpBand p.p) z)) :=
  p.one.mono fun hp _ _ => (supported_lpBand hp _).mono (ann3_zone hp)

theorem lp_cap (hs : Ev (On (cap N) z)) :
    Ev (∑ p ∈ dyads N, send (lpBand p) z = z) := by
  filter_upwards [hs, Freq.huge.one_lt] with _ hs hn
  exact funext₂ fun i j => by
    simp only [Finset.sum_apply]
    exact sum_dyads_lpBand hn.le (hs i j)

theorem via_lp [MaskTheory] [Later]
    {m : Mode} {a : Face A} {L : Prop} {f : Hy ℝ}
    {o : Tone} {T : Family (P → FOp 3 I I)}
    (hs : Ev (On (cap N) z))
    (h : ∀ p : Tone,
      Paid m a (look o.p (push T (send (lpBand p.p) z))) L (m.reduce p f)) :
    Paid m a (look o.p (push T z)) L f := by
  refine (Paid.sum_dyads (x := fun p => look o.p (push T (send (lpBand p) z))) h).congr
    ((lp_cap hs).mono fun e => ?_)
  rw [← push_sum, ← push_sum, e]

end

/-! ## Batch notation -/

/-- Wrap the finite enumeration for instance inference under more binders. -/
class Noise (K : Hy Type) where
  fin : ∀ [UIdx], Fintype K

attribute [instance_reducible, local instance 180] Noise.fin

/-- A stage with statistical fields on it. -/
structure Batch [Engine] (I : Type) [Fintype I] (X : Indices) (P K : Hy Type)
    [Noise K] extends Stage I X P where
  F : Family (P → ℝ → Blocks I K)
  fields : Ev (∀ i, IsFields s N T (r i) (F i))
  seed : Seed (fun i => F i 0)

variable [Fintype I] {P K : Hy Type} [Noise K]

namespace Batch

variable [Engine] (B : Batch I X P K) (b : Grade)

abbrev snap : Family (ℝ → P → Snapshot I K X) :=
  fun t i => B.s.snap N t (B.r i t) (B.F i t)

abbrev f : Family (Current P Unit I) := fun t i _ => (B.snap t i).f

abbrev state : Family (Current P (b.lbl K) I) := fun t i => B.F i t b

abbrev source : Family (Current P (b.lbl K) I) := fun t i => (B.snap t i).source b

abbrev speed : Family (Current P (b.lbl K) I) :=
  fun t i => B.s.fieldD N t (B.r i t) (B.F i t) b

abbrev pot : Family (Current P (b.lbl K) I) :=
  fun t i k => B.s.ins N b.flavor t (B.r i t) (B.F i t b k)

theorem runs : Ev (Runs N B.T (B.state b)) :=
  B.fields.mono fun h => ⟨fun i => (h i).col b, fun _ ht i => (h i).capped ht b⟩

theorem cap_state {t : Hy ℝ} (ht : B.During t) :
    Ev (On (cap N) (B.state b t)) :=
  filter_all _i => (¡(B.runs b)).2 _ ¡ht

theorem tempo : Ev (Tempo B.s N B.T (B.state b) (B.speed b)) :=
  B.fields.mono fun h i => (h i).deriv_lin b

theorem speed_eq : Ev (B.speed b = B.pot b + B.source b) :=
  .of_forall (funext₃ fun _ _ _ => Sys.fieldD_apply ..)

abbrev stage := B.toStage

def Active (m : Mode) : Prop := B.stage.Active m

end Batch

namespace Face

variable {A : Hy Type}

abbrev grade (b : Grade) (m : b.lbl Bool) (x : Bool) : Face (b.lbl A) := ⟨b.port m, x⟩

abbrev one (u x : Bool) : Face A := ⟨Stat.mask u, x⟩

abbrev two (u v x : Bool) : Face (A × A) := ⟨mask2 u v, x⟩

abbrev three (u v w x : Bool) : Face (A × A × A) := ⟨mask3 u v w, x⟩

end Face

namespace Batch

variable [Engine] (B : Batch I X P K) (b : Grade) (m : b.lbl Bool) (x : Bool)

/-! ## Loose transmission from field prices to velocities -/

open Loose (scale)

/-- Field and velocity estimates on a specified grade, orientation. -/
structure Line : Prop where
  state : Rated B.stage loose (.grade b m x) (B.state b) (scale true b m x)
  pot : Rated B.stage loose (.grade b m x) (B.pot b) (scale true b m x)
  speed : Rated B.stage loose (.grade b m x) (B.speed b) (scale false b m x)

theorem duhamel (o : Tone) {t : Hy ℝ} (ht : B.During t) :
    Ev (shot (B.G (.pert b.flavor)) o.p t 0 (B.state b 0) +
      inspect (fun i => (Probe.response (.pert b.flavor)).op loose B.s N (B.r i))
        o.p t (B.source b) =
      look o.p (B.state b t)) := by
  filter_upwards [B.fields, B.history, B.base, Freq.huge.one_lt, ht] with _ hf hr hb hn ht
  unfold shot inspect
  rw [← push_add]
  refine congrArg (look _) (funext₂ fun i k => ?_)
  simp only [Pi.add_apply, Probe.op, Mode.rate, Mode.factor, collect_normal]
  exact ((hf i).duhamel hb (hr i).continuousOn hn.le ht b k).symm

theorem wave_eq (o : Tone) {t : Hy ℝ} (ht : B.During t) :
    Ev (shot (B.G (.pert .hard)) o.p t 0 (B.state .a 0) =
      look o.p (B.state .a t)) := by
  filter_upwards [B.fields, B.history, B.base, Freq.huge.one_lt, ht] with _ hf hr hb hn ht
  exact congrArg (look _)
    (funext₂ fun i k => ((hf i).eq_prop_a hb (hr i).continuousOn hn.le ht k).symm)

variable [MaskTheory] [Light K] [∀ [UIdx], Nonempty P]

/-- Pay at time zero if in the active band. -/
theorem initial (p : Tone) {a : Face (b.lbl K)} {mode : Mode} {L : Prop} {f : Hy ℝ}
    (h : p.Active b → Paid mode a (send (lpBand p.p) (B.state b 0)) L f) :
    Paid mode a (send (lpBand p.p) (B.state b 0)) L f := by
  by_cases hp : p.Active b
  · exact h hp
  exact Paid.free p.slim (band_zone p)
    (fun i k => ((B.seed.soft b).tail p.p p.dyad hp i k).to_fuzz)

theorem initial_loose (need : b.Need m x) (p : Tone) :
    Paid loose (.grade b m x) (send (lpBand p.p) (B.state b 0))
      ((scale true b m x).onBand p) ((scale true b m x).fee p) :=
  B.initial b p fun hp => Paid.pay
    (Paid.of_open ((B.seed.soft b).cost _ m x p.dyad need) (fee_tame ..).1
      ((Loose.band ..).mpr hp))
    (.of_ev_eq ((Loose.field_fee ..).mono Eq.symm))

variable [Later] [EnergyAPI] [OpenEnergyAPI]

/-- Source estimates suffice for a line. -/
theorem line (ha : B.Active loose) (need : b.Need m x)
    (h : ∀ q : Probe, Scored B.stage loose q (.grade b m x) (B.source b)
      (scale q.isResponse b m x)) :
    B.Line b m x := by
  have step : Rated B.stage loose (.grade b m x) (B.state b) (scale true b m x) := by
    intro o t ht
    refine Paid.congr (Paid.add ?_ (((h (.response (.pert b.flavor))).win o).check ht))
      (B.duhamel b o ht)
    have h0 := ht.day.mono fun h => left_mem_Icc.mpr h.1
    exact via_lp (B.cap_state b B.start) fun p =>
      (Stage.Active.carry_zone ha ht h0 (band_zone p) (B.initial_loose b m x need p)
        (RateCard.upper _)).trans fun h => Loose.stable b m x p o h.1 h.2
  have pots : Rated B.stage loose (.grade b m x) (B.pot b) (scale true b m x) := by
    intro o t ht
    exact via_lp (T := B.ins b.flavor t) (B.cap_state b ht) fun p =>
      (Stage.grow_loose ht b.flavor (band_zone p) (step.band p ht)
        (RateCard.upper _) o).trans fun h => Loose.stable b m x p o h.1 h.2
  exact ⟨step, pots, ((pots.gives (Loose.velocities b m x)).add (h .raw)).congr
    ((B.speed_eq b).mono fun e _ _ => congrFun e.symm _)⟩

end Batch

/-! ## Paying for the low history input -/

theorem Batch.low_feed [Engine] (B : Batch I X P K) [MaskTheory] [Testable P] :
    Feed B.stage loose false (.white Unit) B.f Loose.low := by
  have hμ := Freq.huge.one_lt.mono fun h => Flavor.hard.mu_one h.le
  apply Feed.plain
  · filter_upwards [B.history, Freq.huge.one_lt] with _ hr hn
    exact ⟨fun i _ => (continuous_low ..).comp_continuousOn (hr i).continuousOn,
      fun _ _ _ _ => capped_low _ hn.le _⟩
  intro p t ht
  change Paid loose (.white Unit) (look p.p (B.f t)) p.Upper (N * p.p ^ (0.505 : ℝ))⁻¹
  by_cases hp : p.Upper
  · refine Paid.of_open ?_ (Freq.tame.mul (p.tame.rpow_posBase p.pos _)).inv.1 hp
    have bound (i : Family P) :
        OBall subpow 1 (look p.p (B.f t) i ()) (N * p.p ^ (0.505 : ℝ))⁻¹ := by
      have h := ((Pass.low hμ).obd subpow _).ap (.of_ball
        (filter_all _j => (¡(B.adm i)).ball t ¡ht))
      refine ((h.proj (zone p.p)).ann_down (by norm_num)
        (.of_forall <| supported_projOp (zone p.p) _)).trans ?_
      mgrow [p.pos, Freq.huge.pos, radius_soft.1]
    exact (Open.of_output (f := fun i => look p.p (B.f t) i ()) bound).reindex (Equiv.punitProd _)
  · have sep : Ev (3 * Flavor.hard.mu N < p.p / 2048) := by
      simp only [Flavor.mu]
      mgrow [hp, Freq.large, Freq.huge.pos, p.pos] unfolding [Tone.Upper]
    refine Paid.zero.congr ?_
    filter_upwards [sep, hμ] with _ sep hn
    symm
    funext i j
    exact (inSupp_projOp.read (y := 0) fun k hk =>
      supported_lpLow hn _ k fun hb =>
        sep.not_ge ((mem_ann.mp hk).1.trans (mem_fball.mp hb))).trans (map_zero _)

/-! ## Helpers for common wirings -/

omit [Freq] in
private theorem noGain {q : Probe} : false = true → q.isResponse = true := by
  rintro ⟨⟩

omit [Freq] in
private theorem opp {u x : Bool} (h : u ≠ x) : u = (!x) := by
  cases u <;> cases x <;> simp_all

omit [Freq] in
private theorem flip (x : Bool) : x ≠ (!x) := (Bool.not_ne_self x).symm

omit [Freq] in
private theorem opposed {u v : Bool} (h : u ≠ v) (x : Bool) :
    u ≠ x ∨ v ≠ x := by
  by_cases e : v = x
  · exact .inl (e ▸ h)
  exact .inr e

theorem Feed.weaken [Engine] {σ : Stage I X P} {A : Hy Type} {u : Family (Current P A I)}
    {a : Face A} {α β : RateCard}
    (h : Feed σ loose false a u α) (k : α.Gives subpow β) :
    Feed σ loose false a u β :=
  .plain h.runs (h.scored.gives k)

/-- Part of the Z source from the low history. -/
abbrev Batch.low [Engine] (B : Batch I X P K) : Family (Current P (K × K) I) :=
  fun t i k => B.s.c N t (B.f t i ()) (B.F i t .a k.1) (B.F i t .a k.2)

omit [Freq] in
private theorem seat_out {u v x : Bool} (h : u ≠ v) : Seat.out.Valid (!!u) (!!v) x :=
  show (!!u) ≠ (!!v) from by simpa

omit [Freq] in
private theorem both_twice {u v x : Bool} (h : u ≠ x ∨ v ≠ x) :
    Seat.either.Valid (!!u) (!!v) x :=
  show _ ∨ _ from by simpa

omit [Freq] in
/-- Split a proper four-port mask into two proper three-port masks. -/
private theorem splitMask {u v w x : Bool} (h : u ≠ x ∨ v ≠ x ∨ w ≠ x) :
    ∃ y, (u ≠ x ∨ (!y) ≠ x) ∧ (v ≠ y ∨ w ≠ y) := by
  rcases h with h | h
  · exact ⟨!v, .inl h, .inl (flip v)⟩
  · exact ⟨x, .inr (Bool.not_ne_self x), h⟩

private def omitUnit {K : Type} : (Unit × K) × K ≃ K × K :=
  Equiv.prodCongr (.punitProd _) (.refl _)

namespace Batch.Active

variable [Engine] {B : Batch I X P K} [Light K] [∀ [UIdx], Nonempty P] [VertexRule] [Later]

section

variable {m : Mode} (ha : B.Active m)
  (q : Probe) {g : Bool} {l r out : Cut} {s : Seat} {α β γ : RateCard}

include ha
omit [Light K] [∀ [UIdx], Nonempty P] [VertexRule] [Later] in
theorem on_stage : B.stage.Active m := ha

variable (deal : QDeal m g l r out s α β γ) (hg : g = true → q.isResponse = true)
include deal hg

omit [Light K] in
/-- No contractions. -/
theorem zip {L R : Hy Type} [Light L] [Light R]
    {a : Face L} {b : Face R} {u : Family (Current P L I)} {v : Family (Current P R I)}
    (hu : Feed B.stage m g a u α) (hv : Feed B.stage m g b v β)
    (x : Bool) (hx : s.Valid (!a.spatial) (!b.spatial) x) :
    Tally B.stage m q out (a.mid b x)
      (fun t i k => B.s.q N t (l.trim N u t i k.1) (r.trim N v t i k.2)) γ :=
  (ha.on_stage.quadratic q deal hg hu hv _ Wire.zip
    ⟨.of_forall (Wire.zip_oriented ..), hx⟩).congr fun _ _ => by
      simp only [qLine, joinWire, Wire.zip_run, stage]

/-- One contraction between inputs of degrees one and two. -/
theorem cross [MaskTheory] (x : Bool)
    {u : Family (Current P K I)} {v : Family (Current P (K × K) I)}
    (hu : Feed B.stage m g (.one (!x) x) u α)
    (hv : ∀ b : Bool, Feed B.stage m g (.two b (!b) x) v β)
    (hx : s.Valid (!x) (!x) x) :
    Tally B.stage m q out (.one (!x) x)
      (fun t i => cross12₁ (fun k j => B.s.q N t (l.trim N u t i k) (r.trim N v t i j))) γ :=
  Tally.gather
    (fun t => ha.on_stage.quadratic q deal hg hu (hv _) _ _
      ⟨.of_forall (wire12₁_oriented t x), hx⟩) (fun _ _ => cross12₁_eq _)

end

private def link {K : Type} : Wire (K × K) K K K :=
  ⟨K, Unit, .refl _, .punitProd _, .prodPUnit _⟩

omit [Engine] [Freq] [Later] [VertexRule] in
private theorem link_ok {K : Type} (x : Bool) :
    (link (K := K)).Oriented (mask2 (!x) x) (mask (!x)) (mask (!x)) x x :=
  ⟨mask (!x), mask false, x, rfl, rfl, rfl, fun _ => rfl⟩

/-- C(A,A,A) with contraction on ports two and three. -/
theorem link_cubic {m : Mode} (ha : B.Active m) (q : Probe)
    {out : Cut} {s : Seat} {α β : RateCard}
    (deal : CDeal m out s s α α α β) (hs : s = .right ∨ s = .either)
    (h : ∀ y z : Bool, y ≠ z → Feed B.stage m false (.one y z) (B.state .a) α)
    (x : Bool) :
    Tally B.stage m q out (.one (!x) x)
      (fun t i k => ∑ j, B.s.c N t (B.F i t .a k) (B.F i t .a j) (B.F i t .a j)) β := by
  have seat (y : Bool) : s.Valid (!x) y x := by
    rcases hs with rfl | rfl
    · exact Bool.not_ne_self _
    · exact .inl (Bool.not_ne_self _)
  exact ha.on_stage.cubic q deal
    (h _ _ (Bool.not_ne_self x)) (h _ _ (flip x)) (h _ _ (Bool.not_ne_self x))
    x (seat _) _ link ⟨.of_forall (link_ok x), seat _⟩

variable [MaskTheory] [EnergyAPI] [OpenEnergyAPI]

section
variable (ha : B.Active loose)
include ha

/-! ## Leading wave -/

omit [VertexRule] in
theorem wave (u x : Bool) (h : u ≠ x) : B.Line .a u x :=
  B.line _ _ _ ha h fun _ => Scored.zero

omit [VertexRule] in
theorem wave_feed (g u x : Bool) (h : u ≠ x) :
    Feed B.stage loose g (.one u x) (B.state .a) Loose.wave :=
  ⟨B.runs _, (ha.wave u x h).state,
    fun _ => ⟨_, B.tempo _, (ha.wave u x h).speed.gives (fun _ hp =>
      ⟨hp, .of_ev_eq (.of_forall (one_mul _).symm)⟩)⟩⟩

/-! ## Quadratic field Z -/

theorem low_tally (q : Probe) (out : Cut)
    {u v x : Bool} (h : u ≠ x ∨ v ≠ x) :
    Tally B.stage loose q out (.two u v x) B.low (Loose.discounted out) :=
  (ha.on_stage.cubic q (Loose.z_cubic out) B.low_feed
    (ha.wave_feed _ _ _ (flip u)) (ha.wave_feed _ _ _ (flip v))
    (!u) (Bool.not_ne_self (!u)) (.two u v x) (.along omitUnit)
    ⟨.of_forall (Wire.along_oriented _ _ _ _ rfl _ _), both_twice h⟩).congr
      fun _ _ => by simp only [cLine, Wire.along_run]; rfl

theorem z_tally (q : Probe) (out : Cut)
    {u v x : Bool} (h : u ≠ x ∨ v ≠ x) :
    Tally B.stage loose q out (.two u v x)
      (fun t i => (B.snap t i).z) (Loose.zOut out q.isResponse) :=
  (ha.zip q (Loose.z_pair out _) id
    (ha.wave_feed _ _ _ (flip u)) (ha.wave_feed _ _ _ (flip v)) x
    (both_twice h)).add
      (((ha.low_tally q out h).gives (Loose.discounted_z out _)).smul 3)

theorem z_line (u v x : Bool) (h : u ≠ x ∨ v ≠ x) : B.Line .z (u, v) x := by
  refine B.line _ _ _ ha h fun q => ?_
  simp only [Loose.scale]
  split
  · exact (ha.z_tally q .hi h).scored
  · rename_i h'
    exact ((ha.zip q (Loose.z_mixed .hi _) id
      (ha.wave_feed _ _ _ (flip u)) (ha.wave_feed _ _ _ (flip v)) x
      (seat_out h')).add
        (((ha.low_tally q .hi h).gives (Loose.discounted_mixed .hi _)).smul 3)).scored

theorem z_feed (u v x : Bool) (h : u ≠ x ∨ v ≠ x) :
    Feed B.stage loose false (.two u v x) (B.state .z) Loose.z := by
  have hz := (ha.z_line u v x h).state
  refine .plain (B.runs _) ?_
  simp only [Loose.scale] at hz
  split at hz
  · exact hz
  · exact hz.gives Loose.mixed_z

theorem z_mixed (u v x : Bool) (h : u ≠ v) :
    Feed B.stage loose false (.two u v x) (B.state .z) Loose.mixed := by
  have hz := (ha.z_line u v x (opposed h x)).state
  simp only [Loose.scale, ite_eq_right h] at hz
  exact .plain (B.runs _) hz

/-! ## The higher interactions -/

/-- H¹ source: a contraction across A, Z⁻. We get an extra saving
(`unitary`). -/
theorem h_single (q : Probe) (x : Bool) :
    Scored B.stage loose q (.one (!x) x) (B.source .h1) Loose.unitary :=
  (ha.cross q Loose.h_unitary noGain x (ha.wave_feed _ _ _ (Bool.not_ne_self x))
    (fun b => ha.z_mixed _ _ _ (flip b)) (Bool.not_ne_self x)).full.smul 2

theorem h1 (u x : Bool) (h : u ≠ x) : B.Line .h1 u x := by
  obtain rfl := opp h
  exact B.line _ _ _ ha h fun q => (ha.h_single q x).gives Loose.unitary_h

theorem h1_feed (x : Bool) :
    Feed B.stage loose false (.one (!x) x) (B.state .h1) Loose.h :=
  .plain (B.runs _) (ha.h1 _ _ (Bool.not_ne_self x)).state

theorem h3 (u v w x : Bool) (h : u ≠ x ∨ v ≠ w) : B.Line .h3 (u, v, w) x := by
  refine B.line _ _ _ ha h fun q => ?_
  simp only [Loose.scale]
  split
  · -- Use mixed estimate on Z.
    rename_i he
    exact (ha.zip q Loose.h_costly noGain (ha.wave_feed _ _ _ (flip u))
      (ha.z_mixed v w x (h.resolve_left (not_not.mpr he))) x
      (.inr (Bool.not_ne_self x))).full.smul 2
  · -- Can pay volume on Z.
    rename_i he
    exact (ha.zip q Loose.h_good noGain (ha.wave_feed _ u x he)
      (ha.z_feed v w _ (.inl (flip v))) x (Bool.not_ne_self x)).full.smul 2

theorem h3_good (u v w x : Bool) (h : u ≠ x) :
    Feed B.stage loose false (.three u v w x) (B.state .h3) Loose.h := by
  have hh := (ha.h3 u v w x (.inl h)).state
  simp only [Loose.scale, ite_eq_right h] at hh
  exact .plain (B.runs _) hh

theorem h3_costly (u v w x : Bool) (h : u ≠ x ∨ v ≠ w) :
    Feed B.stage loose false (.three u v w x) (B.state .h3) Loose.costly := by
  have hh := (ha.h3 u v w x h).state
  refine .plain (B.runs _) ?_
  simp only [Loose.scale] at hh
  split at hh
  · exact hh
  · exact hh.gives Loose.h_cost

theorem v1_tally (q : Probe) (out : Cut) (x : Bool) :
    Tally B.stage loose q out (.one (!x) x)
      (fun t i => (B.snap t i).v1) (Loose.vOut out) :=
  ((ha.cross q (Loose.v_pair out) noGain x (ha.wave_feed _ _ _ (Bool.not_ne_self x))
    (fun b => ha.z_feed _ _ _ (opposed (flip b) x)) (.inl (Bool.not_ne_self x))).smul 2).add
    ((ha.link_cubic q (Loose.v_cubic out) (.inr rfl) (ha.wave_feed false) x).smul 3)

theorem v1 (u x : Bool) (h : u ≠ x) : B.Line .v1 u x := by
  obtain rfl := opp h
  exact B.line _ _ _ ha h fun q => (ha.v1_tally q .hi x).scored

theorem v1_feed (x : Bool) :
    Feed B.stage loose false (.one (!x) x) (B.state .v1) Loose.v :=
  .plain (B.runs _) (ha.v1 _ _ (Bool.not_ne_self x)).state

theorem v3_tally (q : Probe) (out : Cut)
    (u v w x : Bool) (h : u ≠ x ∨ v ≠ x ∨ w ≠ x) :
    Tally B.stage loose q out (.three u v w x)
      (fun t i => (B.snap t i).v3) (Loose.vOut out) := by
  obtain ⟨y, hy, hz⟩ := splitMask h
  have pairSeat : Seat.either.Valid (!!u) (!y) x := by rw [Bool.not_not]; exact hy
  have pair := ha.zip q (Loose.v_pair out) noGain (ha.wave_feed _ _ _ (flip u))
    (ha.z_feed v w y hz) x pairSeat
  obtain ⟨j, hw, hj⟩ := splitMask (or_comm.mp (or_assoc.mpr h))
  have seat : Seat.either.Valid (!j) (!!w) x := by rw [Bool.not_not]; exact Or.symm hw
  have cub := ha.on_stage.cubic q (Loose.v_cubic out)
    (ha.wave_feed _ _ _ (flip u)) (ha.wave_feed _ _ _ (flip v))
    (ha.wave_feed _ _ _ (flip w)) j (both_twice hj) (.three u v w x)
    Wire.assoc ⟨.of_forall (Wire.assoc_oriented ..), seat⟩
  exact ((pair.smul 2).add cub).congr fun t i => by
    simp only [Pi.add_apply, cLine, Wire.assoc_run]
    rfl

theorem v3 (u v w x : Bool) (h : u ≠ x ∨ v ≠ x ∨ w ≠ x) : B.Line .v3 (u, v, w) x :=
  B.line _ _ _ ha h fun q => (ha.v3_tally q .hi u v w x h).scored

theorem v3_feed (u v w x : Bool) (h : u ≠ x ∨ v ≠ x ∨ w ≠ x) :
    Feed B.stage loose false (.three u v w x) (B.state .v3) Loose.v :=
  .plain (B.runs _) (ha.v3 u v w x h).state

/-! ## Completing W

Only the white orientation. Always pay on Z. For the single contractions
we can charge the better H price too. The double contractions are more
expensive; we go up to `Loose.costly` throughout for uniformity.
-/

theorem w1 : B.Line .w1 false true := by
  refine B.line _ _ _ ha ⟨rfl, rfl⟩ fun q => ?_
  have single := ha.cross q Loose.w_right noGain true ((ha.h1_feed true).weaken Loose.h_cost)
    (fun b => ha.z_feed _ _ _ (opposed (flip b) _)) (Bool.not_ne_self true)
  have both (t : Fin 6) := ha.on_stage.quadratic q Loose.w_left noGain
    (ha.z_feed false false true (.inl (by decide)))
    (ha.h3_costly _ _ _ _ (wire23₁bits_ok t))
    (.white K) (wire23₁ t)
    ⟨.of_forall (wire23₁_oriented t), Bool.not_ne_self true⟩
  exact ((single.add (Tally.gather both (fun _ _ => cross23₁_eq _))).smul 2).full

theorem w3 : B.Line .w3 (false, false, false) true := by
  refine B.line _ _ _ ha ⟨rfl, rfl⟩ fun q => ?_
  have free := ha.zip q Loose.w_right noGain ((ha.h1_feed true).weaken Loose.h_cost)
    (ha.z_feed false false true (.inl (by decide))) true (Bool.not_ne_self true)
  have one (t : Fin 6) := ha.on_stage.quadratic q Loose.w_left noGain
    (ha.z_feed _ _ true (opposed (flip (wire23₃bit t)) _))
    (ha.h3_costly false false false true (.inl (by decide))) (.white _) (wire23₃ t)
    ⟨.of_forall (wire23₃_oriented t), Bool.not_ne_self true⟩
  exact ((free.add (Tally.gather one (fun _ _ => cross23₃_eq _))).smul 2).full

theorem w5 : B.Line .w5 (false, false, false, false, false) true := by
  refine B.line _ _ _ ha ⟨rfl, rfl⟩ fun q => ?_
  have free := ha.on_stage.quadratic q Loose.w_left noGain
    (ha.z_feed false false true (.inl (by decide)))
    (ha.h3_costly false false false true (.inl (by decide))) (.white _) Wire.assoc
    ⟨.of_forall (Wire.assoc_oriented (mask false) (mask false) (mask false) ..),
      Bool.not_ne_self true⟩
  exact ((free.smul 2).congr (fun _ _ => by
    simp only [Pi.smul_apply, qLine, joinWire, Wire.assoc_run]
    rfl)).full

/-- In particular, the white bounds. -/
theorem white (b : Grade) : B.Line b (Loose.allIn b) true := by
  cases b
  · exact ha.wave _ _ (by decide)
  · exact ha.z_line false false true (.inl (by decide))
  · exact ha.h1 _ _ (by decide)
  · exact ha.h3 false false false true (.inl (by decide))
  · exact ha.v1 _ _ (by decide)
  · exact ha.v3 false false false true (.inl (by decide))
  · exact ha.w1
  · exact ha.w3
  · exact ha.w5

/-! ## Side interactions

Pay at either seat in Q(A,H or V). For H³ we use the good fee,
possible as we've left out the pairing with the single slot.
-/

theorem cross4 (q : Probe) :
    Tally B.stage loose q .residual (.white _) (fun t i => (B.snap t i).cross4) Loose.cross := by
  have u : false ≠ true := by decide
  have a := ha.wave_feed false _ _ u
  have h := (ha.h3_good false false false true u).weaken Loose.h_partner
  have v := (ha.v3_feed false false false true (.inl u)).weaken Loose.v_partner
  exact ((ha.zip q Loose.residual noGain a h true (.inl u)).add
    (ha.zip q Loose.residual noGain a v true (.inl u))).smul 2

theorem cross2 (q : Probe) :
    Tally B.stage loose q .residual (.white _) (fun t i => (B.snap t i).cross2) Loose.cross := by
  have u : false ≠ true := by decide
  have a := ha.wave_feed false _ _ u
  have h := ha.zip q Loose.residual noGain a
    ((ha.h1_feed true).weaken Loose.h_partner) true (.inl u)
  have v := ha.zip q Loose.residual noGain a
    ((ha.v1_feed true).weaken Loose.v_partner) true (.inl u)
  have head := ha.on_stage.quadratic q Loose.residual noGain a
    ((ha.v3_feed true false false true (.inr (.inl u))).weaken Loose.v_partner)
    (.white _) wire13₂head ⟨.of_forall wire13₂head_oriented, .inl u⟩
  have restH (t : Bool) := ha.on_stage.quadratic q Loose.residual noGain a
    ((ha.h3_good false t (!t) true u).weaken Loose.h_partner)
    (.white _) (wire13₂rest t) ⟨.of_forall (wire13₂rest_oriented t), .inl u⟩
  have restV (t : Bool) := ha.on_stage.quadratic q Loose.residual noGain a
    ((ha.v3_feed false t (!t) true (.inl u)).weaken Loose.v_partner)
    (.white _) (wire13₂rest t) ⟨.of_forall (wire13₂rest_oriented t), .inl u⟩
  exact h.add (Tally.gather restH (fun _ _ => cross13₂rest_eq _))
    |>.add v |>.add head |>.add (Tally.gather restV (fun _ _ => cross13₂rest_eq _)) |>.smul 2

theorem side (q : Probe) (b : Side) :
    Scored B.stage loose q (.white _) (fun t i => (B.snap t i).side b)
      (Loose.side q.isResponse) := by
  have u : false ≠ true := by decide
  cases b
  · exact (ha.v1_tally q .lo true).scored.gives (Loose.v_side _)
  · exact ((ha.z_tally q .lo (u := false) (v := false) (.inl u)).scored.gives
      (Loose.z_side _)).add ((ha.cross2 q).scored.gives (Loose.cross_side _))
  · exact (ha.v3_tally q .lo false false false true (.inl u)).scored.gives (Loose.v_side _)
  · exact (ha.cross4 q).scored.gives (Loose.cross_side _)

end

end Batch.Active

/-! ## Sharp wave bounds

For A we give sharp estimates not needing activity even in loose mode.
Instead we use frequency-dependent clustering, and pay the small
inflation factor from open propagation.
-/

private abbrev rapid (p : Tone) (j : ℝ) : Hy ℝ :=
  baseFee N * wt N p.p ^ j

private theorem rapid_tame (p : Tone) (j : ℝ) : Tame (rapid p j) :=
  base_tame.mul (p.dyad.wpow j)

private theorem rapid_bd (p : Tone) (j : ℝ) :
    ∃ n : ℕ, baseFee N / wt N p.p ^ n ≲[sharp] rapid p j := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-j)
  refine ⟨n, ?_⟩
  simp only [rapid, div_eq_mul_inv]
  refine Budget.Bound.mul .rfl (.of_le
    (p.dyad.wpos.mono fun h => by positivity) ?_)
  exact p.dyad.wlower.mono fun h => by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans h)]
    exact Real.rpow_le_rpow_of_exponent_le h (neg_le.mp hn.le)

private theorem rapid_step [Later] (p o : Tone) (j : ℝ)
    (h : p.p ≐[sharp] o.p) :
    rapid p (j + -0.02) ≲[sharp] tight.discount N p.p * rapid o j := by
  refine (Budget.Bound.of_ev_eq ?_).trans
    (Budget.Bound.mul .rfl (Budget.Bound.mul .rfl
      (wt_rpow_same p.pos o.pos Freq.huge.pos h j).1))
  unfold rapid
  simp only [discount]
  exact p.dyad.wpos.mono fun h => by rw [Real.rpow_add h]; ring

namespace Batch
variable [Engine] (B : Batch I X P K)
variable [MaskTheory] [Light K] [∀ [UIdx], Nonempty P]

theorem sharp_initial (p : Tone) (j : ℝ) (x : Bool) :
    Paid tight (.one (!x) x) (send (lpBand p.p) (B.state .a 0)) p.Hard (rapid p j) := by
  obtain ⟨n, hn⟩ := rapid_bd p j
  exact B.initial _ p fun hp =>
    Paid.of_open ((B.seed.sharpA p.p p.dyad x n).trans hn) (rapid_tame ..).1 hp

variable [Later] [EnergyAPI] {t : Hy ℝ}

/-- For a wave estimate at o, it suffices to transmit at the
allowed loss from p sharply comparable to o. -/
theorem wave_price (ht : B.During t) (o : Tone) (x : Bool) (j : ℝ)
    (loss : Hy ℝ)
    (carry : ∀ p : Tone, p.p ≐[sharp] o.p → ∀ a : Hy ℝ, ∀ z : Family (Table P K I),
      Ev (On (zone p.p) z) →
      Paid tight (.one (!x) x) z p.Hard a →
      Paid tight (.one (!x) x) (push (B.go (.pert .hard) t 0) z) p.Hard (loss * a)) :
    Paid tight (.one (!x) x) (look o.p (B.state .a t)) o.Hard (rapid o j * loss) := by
  refine Paid.congr (via_lp (B.cap_state .a B.start) ?_) (B.wave_eq o ht)
  intro p
  have hs := B.sharp_initial p (j + -0.02) x
  refine Stage.travel ht (ht.day.mono fun h => left_mem_Icc.mpr h.1)
    (band_zone p) hs fun hp hn => ?_
  have e := hn.sharp hp.high
  refine ((carry p e _ _ (band_zone p) hs).see o.p).trans fun hp => ⟨hp.mono hn, ?_⟩
  refine (Budget.Bound.mul .rfl (rapid_step p o j e)).trans (.of_ev_eq ?_)
  simp only [reduce]
  exact .of_forall (by intro; ring)

theorem Active.wave_sharp {B : Batch I X P K} (ha : B.Active tight)
    (ht : B.During t) (o : Tone) (x : Bool) (j : ℝ) :
    Paid tight (.one (!x) x) (look o.p (B.state .a t)) o.Hard (rapid o j) := by
  have h₀ := ht.day.mono fun h => left_mem_Icc.mpr h.1
  refine (B.wave_price ht o x j 1 ?_).pay (.of_ev_eq (.of_forall (mul_one _)))
  exact fun _ _ _ _ _ h => h.param (Stage.go_solo ht h₀ ha _ _) .rfl

theorem wave_cluster [OpenEnergyAPI] (ht : B.During t) (o : Tone)
    (h : B.Grouped (max 1 (o.p / N))) (j : ℝ) :
    Paid tight (.white K) (look o.p (B.state .a t)) o.Hard (rapid o j * inflation N) := by
  refine B.wave_price ht o true j _ fun p e _ _ hz hp => ?_
  have h₀ := ht.day.mono fun h => left_mem_Icc.mpr h.1
  have hr : 2048 * p.p ≲[sharp] max 1 (o.p / N) * N := by
    mgrow [e, o.pos, Freq.huge.pos]
  refine (hp.param (h.go (.of_forall (le_max_left ..)) ht h₀ .hard hr _)
    (inflation_soft.mono subpow_le_poly)).congr ?_
  exact hz.mono fun hz => congrArg (push (B.go _ _ _)) (hz.mono (ann_subset_fball ..)).proj

end Batch

/-! ## Sharp payment with interest -/

private theorem rapid16 (p : Tone) :
    rapid p (-16) ≲[sharp] Tight.wave N p.p := by
  mgrow [p.dyad.wpos] unfolding [rapid, Tight.wave]

namespace Batch.Active

variable [Engine] {B : Batch I X P K} (ha : B.Active tight)
include ha

theorem relax : B.Active loose := Stage.Active.loose ha

variable [Light K] [∀ [UIdx], Nonempty P] [Later] [MaskTheory] [EnergyAPI] [OpenEnergyAPI]

theorem tight_a (g u x : Bool) (h : u ≠ x) :
    Feed B.stage tight g (.one u x) (B.state .a) Tight.waveQ := by
  obtain rfl := opp h
  exact ⟨B.runs _, fun p _ ht => (ha.wave_sharp ht p x _).pay (rapid16 p),
    fun _ => ⟨_, B.tempo _, (ha.relax.wave _ _ h).speed.boost
      (fun _ hp => ⟨hp, Tight.wave_boost hp⟩)⟩⟩

variable [VertexRule]

/-- The velocity of Z in the mixed orientation can be paid at `fuel`.
For its source, focus on the Q term. -/
theorem tight_z_src (u v x : Bool) (h : u ≠ v) :
    Rated B.stage tight (.two u v x) (B.source .z) Tight.fuelQ := by
  have low : Tally B.stage tight .raw .hi (.two u v x) B.low Tight.fuelQ :=
    (ha.relax.low_tally .raw .hi (opposed h x)).scored.boost
      fun _ hp => ⟨hp, Tight.fuel_boost' hp⟩
  exact ((ha.zip .raw Tight.deal_zz noGain (ha.tight_a _ _ _ (flip u))
    (ha.tight_a _ _ _ (flip v)) x (seat_out h)).add (low.smul 3)).scored

/-- Mixed Z input at the diluted fuel price, velocity at fuel. -/
theorem tight_z (u v x : Bool) (h : u ≠ v) :
    Feed B.stage tight true (.two u v x) (B.state .z) Tight.diluted := by
  have z := ha.relax.z_line u v x (opposed h x)
  have state := z.state
  have pot := z.pot
  simp only [Loose.scale, ite_eq_right h] at state pot
  have fuel : Rated B.stage tight (.two u v x) (B.pot .z) Tight.fuelQ :=
    pot.boost fun _ hp => ⟨hp, Tight.fuel_boost' hp⟩
  have speed := (fuel.add (ha.tight_z_src u v x h)).congr
    ((B.speed_eq .z).mono fun e _ _ => congrFun e.symm _)
  refine ⟨B.runs _, state.boost (fun _ hp => ⟨hp, Tight.fuel_boost hp⟩),
    fun _ => ⟨_, B.tempo _, speed.gives fun p hp => ⟨hp, .of_ev_eq ?_⟩⟩⟩
  exact tight.tame.nz.mono fun h => (mul_div_cancel₀ _ h).symm

/-- V¹: estimate for the normalized response. -/
theorem rebate :
    Scored B.stage tight (.response (.pert .soft)) (.white K) (B.source .v1) Tight.settleQ :=
  ((ha.cross _ Tight.deal_v (fun _ => rfl) true
    (ha.tight_a _ _ _ (Bool.not_ne_self true))
    (fun b => ha.tight_z _ _ _ (flip b)) (Bool.not_ne_self true)).smul 2).add
    ((ha.link_cubic _ Tight.deal_c (.inl rfl) (ha.tight_a false) true).smul 3)
    |>.scored

end Batch.Active

/-! ## Extracting the prices -/

omit [Fintype I] in
theorem Paid.white {L : Hy Type} {z : Family (Table P L I)} {m : Mode} {f : Hy ℝ} {R : Prop}
    (h : Paid m (.white _) z R f) (hf : Tame f) :
    White m.budget z f := by
  rw [White]
  exact h.out hf.2

omit [Freq] [Noise K] in
private theorem white_face (b : Grade) :
    Face.grade (A := K) b (Loose.allIn b) true = .white _ := by
  cases b <;> rfl

private theorem settle_tame (p : Tone) : Tame (Tight.settle N p.p) :=
  (tight.tame_discount p).div (Freq.tame.mul (p.tame.rpow_posBase p.pos _))

variable [Later]

omit [Later] in
private theorem unitary_rapid (p : Tone) (j : ℝ) (h : p.Hard) :
    Loose.unitary.fee p ≺ₛ rapid p j * N ^ (-1.01 : ℝ) := by
  have k := wt_rpow_same_one Freq.huge.pos p.pos h j
  change Loose.improve (-1.015) N p.p ≺ₛ _
  mgrow [Freq.huge.pos, Freq.large, k] unfolding [Loose.improve, rapid, baseFee]

private theorem inflation_tame : Tame (inflation N) :=
  ⟨inflation_soft.mono subpow_le_poly,
    .of_le (.of_forall zero_le_one) inflation_ge⟩

namespace Batch

abbrev scenes [Engine] (B : Batch I X P K) : Family (P → Scene I K) :=
  fun i => ⟨B.r i, B.F i⟩

namespace Active

variable [Engine] [Light K] [∀ [UIdx], Nonempty P]
variable [MaskTheory] [EnergyAPI] [OpenEnergyAPI] [VertexRule]
variable {B : Batch I X P K} {t : Hy ℝ}

theorem display (ha : B.Active loose) (ht : B.During t) (v : View) (p : Tone) :
    Paid loose (.white _) (look p.p (fun i => (B.scenes i).showAt B.s N t v))
      (v.InBand p.p) (v.rate N p.p) := by
  cases v with
  | state b =>
    have h := (ha.white b).state.read p ht
    rw [white_face] at h
    exact h.trans fun hp =>
      ⟨Loose.white_band true b ((Loose.band ..).mp hp),
        Loose.white_bd p true b (RateCard.upper _ hp)⟩
  | change b =>
    have h := (ha.white b).speed.read p ht
    rw [white_face] at h
    exact h.trans fun hp =>
      ⟨Loose.white_band false b ((Loose.band ..).mp hp),
        Loose.white_bd p false b (RateCard.upper _ hp)⟩
  | side b g =>
    cases g
    · exact ((ha.side .raw b).read p ht).loc fun _ => trivial
    · have h := ((ha.side (.response .lin) b).win p).check ht
      simp only [Probe.op, Mode.rate, Mode.factor, collect_normal] at h
      exact h.loc fun _ => trivial

theorem soft (ha : B.Active loose) (ht : B.During t) :
    SoftPrices B.s t B.scenes where
  view v _ hp :=
    let h := (ha.display ht v ⟨_, hp⟩).band
    ⟨h.white (v.tame ..), fun k => h.dust k⟩
  whole := by
    have h : Paid loose (.white K) (B.state .a t) True (baseFee N) :=
      Paid.congr
        (Paid.sum_dyads (x := fun p => send (lpBand p) (B.state .a t))
          fun p => ((ha.white .a).state.band p ht).loc fun _ => trivial)
        (lp_cap (B.cap_state .a ht))
    exact h.white base_tame

theorem solo (ha : B.Active tight) (ht : B.During t) (p : Tone) :
    SoloPrices B.s t p.p B.scenes where
  wave j := (ha.wave_sharp ht p true j).band.white (rapid_tame p j)
  charge j := by
    have h := (ha.relax.h_single .raw true).band p ht
    exact (h.boost (m' := tight) (fun hp => ⟨hp, unitary_rapid p j hp⟩)).white
      ((rapid_tame p j).mul (ntame _))
  rebate := ((ha.rebate.win p).check ht).band.white (settle_tame p)

theorem prices (ht : B.During t) : Prices B.s B.T t B.scenes where
  soft h₁ h₂ h := by
    rw [Clustered] at h
    exact soft ⟨_, h₁, h₂, h⟩ ht
  wave hp h j := by
    rw [Clustered] at h
    exact (B.wave_cluster ht ⟨_, hp⟩ h j).band.white ((rapid_tame ..).mul inflation_tame)
  solo h hp := solo h ht ⟨_, hp⟩

end Active

end Batch

end

/-- Deterministic field estimates. -/
public theorem scoreAPI [Engine] [GalAPI] [EnergyAPI] [OpenEnergyAPI] [MaskTheory] [VertexRule] :
    ScoreAPI := by
  constructor
  intro _ _ I _ X P K _ fin _ s T Z h t ht
  let : Noise K := ⟨fin⟩
  have := Light.of_card h.card
  let B : Batch I X P K := {
    s := s
    good := h.good
    T := T
    time := h.time
    r := fun i => (Z i).r
    history := h.honest.mono fun h i => (h i).hist
    base := h.good.genBase
    F := fun i => (Z i).F
    fields := h.honest.mono fun h i => (h i).fields
    seed := h.seed
  }
  exact Batch.Active.prices (B := B) ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Slab.scoreAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
