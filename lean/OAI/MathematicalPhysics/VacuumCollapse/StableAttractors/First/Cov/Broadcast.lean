module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstCovBill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation.CovRadiation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatPertAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas

/-!
# Broadcasting and correcting radiation

Launch a bank of beams with the spools of `Source`, according to the
adaptive inputs of the statistical argument. Correct with the D1
parametrix. Include an extra insertion, for testing response.

This is our coarse layer, in particular the noise prices. Compare
[V] D2 (especially D2.2.3).

* `Ticket` for coarse hypotheses; a family of tickets may be
  `Adaptive` if extra insertion held fixed.
* `adjust` is the two-part spool update. For `Adaptive.cheap`
  we pay the low update by the clip coefficient reserve; for
  the high update we use dyads.
* Waves (fields per real noise label). `model`: exact comparator,
  unitary modulation, not corrected. `bare`: Picard instead.
  `release`: corrected; what we use in the end.
* Correction estimate: `Fund.repair` for a geometric recurrence.
  Prices on both wave and ε times its L image (`GraphPrice`).
  Use for base prices (`Adaptive.released` and `Adaptive.reduced`),
  response to extra insertion (`Request.answered`), comparison
  allowing transfer of high precision (`Ticket.compare_model`).
* `Venue`: tickets issued on a domain (at one macro parameter).
  `Venue.law` assembles requirement of `Radiation` on corrected waves,
  reducing to stress and lines. Extra insertion test by interpolation!
* `Promoter`: macro disk data. Later we'll choose parameters to
  provide venues on the disk; we show this gives continuity and
  other family requirements (`Promoter.stable`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance StableAttractors.Price
open Beam Stat Roll
open Poly renaming Map → Deg
open Poly (delta slopeWeight)
open scoped Accelerate
attribute [local instance] Run.curr slot_nonempty finite_mat4

/-! ## Building the spools

Low clip bandwidth exponent `lip`. High clip bandwidth `H` of subpower
cost. `liftFee` will be the update price after paying all fees.
-/

def lip : ℝ := 1e-16
def liftFee : ℝ := -1 - 8e-13

/-- Studio settings for the full broadcast, with dyadic split exponent τ. -/
structure Studio (τ : ℝ) extends Stage where
  H : ℝ

abbrev Input := Inlet × Met

section
variable [Trial]

def lowWidth : ℝ := freq ^ lip

def lowCell (τ : ℝ) : Inlet →ₗ[ℝ] Cell where
  toFun p := (baseAt τ p, p.launch, 0, 0)
  map_add' x y := by
    simp [baseAt, Inlet.piece, Inlet.launch, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [baseAt, Inlet.piece, Inlet.launch, Finset.smul_sum]

def lowMetric (τ : ℝ) : Inlet →ₗ[ℝ] Met :=
  LinearMap.fst _ _ _ ∘ₗ lowCell τ

/-- Metric insertion: through I, plus extra. -/
def material : Input →ₗ[ℝ] Met :=
  (lowMetric Iexp).coprod LinearMap.id

/-- High metric insertion (above low split, plus extra). -/
def high (τ : ℝ) : Input →ₗ[ℝ] Met :=
  material - lowMetric τ ∘ₗ LinearMap.fst _ _ _

variable {τ : ℝ}

def adjust (s : Studio τ) (i : ℤ) : Input →ₗ[ℝ] Spool :=
  wash s.toStage lowWidth i ∘ₗ lowCell τ ∘ₗ LinearMap.fst _ _ _ +
  paint s.toStage s.H i ∘ₗ high τ

/-- The full spool. Low update via `wash`, high via `paint`. -/
def whole (s : Studio τ) (x : Input) (i : ℤ) : Spool :=
  dye s.toStage i + adjust s i x

lemma material_extra (r : Met) : material (0, r) = r := by
  change lowMetric Iexp 0 + r = r
  rw [LinearMap.map_zero, zero_add]

lemma adjust_extra (s : Studio τ) (i : ℤ) (r : Met) :
    adjust s i (0, r) = paint s.toStage s.H i r := by
  have hh : high τ (0, r) = r := by
    change material (0, r) - lowMetric τ 0 = r
    rw [material_extra, LinearMap.map_zero, sub_zero]
  change wash _ _ _ (lowCell τ 0) + paint _ _ _ (high τ (0, r)) = _
  rw [LinearMap.map_zero, LinearMap.map_zero, zero_add, hh]

lemma lowCell_cont (τ : ℝ) : Continuous fun p => lowCell τ p :=
  (continuous_baseAt τ).prodMk (continuous_snd.prodMk continuous_const)

lemma material_cont : Continuous fun x => material x :=
  (continuous_base.comp continuous_fst).add continuous_snd

lemma high_cont (τ : ℝ) : Continuous fun x => high τ x :=
  material_cont.sub ((continuous_baseAt τ).comp continuous_fst)

end

section
variable [Run]

lemma low_power : N.Mag lip lowWidth := by
  simp only [lowWidth]
  dominance only [nfreq]

lemma low_size : Clip.Bandwidth lowWidth lip :=
  ⟨by unfold lip; price, low_power.1⟩

end

lemma I_nn : 0 ≤ Iexp := by unfold Iexp; price
lemma I_one : Iexp < 1 := by unfold Iexp; price
lemma I_top [Cut] : Iexp ≤ Uexp := by unfold Iexp Uexp; price

structure Splits (τ : ℝ) : Prop where
  pos : 0 < τ
  hi : τ ≤ Iexp

section
variable [Run] {τ : ℝ}

structure Fund (s : ℋ (Studio τ)) : Prop where
  ready : Ready s.toStage
  split : Splits τ
  width : Clip.Bandwidth s.H 0

/-- One extra metric insertion for testing the response. May also be used at tiny
amplitude for continuity tests, so we allow all lower frequencies. -/
def Extra (r : ℋ Met) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ Iexp ∧ Cost 0 i .sup (-1.5 - 0.5*i) r

lemma Extra.zero : Extra 0 :=
  ⟨0, le_rfl, I_nn, .zero⟩

lemma Extra.smul {r : ℋ Met} (h : Extra r) (t : ℝ) : Extra (t • r) := by
  obtain ⟨i, hi, hi', hr⟩ := h
  exact ⟨i, hi, hi', hr.mul_real t⟩

lemma Extra.cost {r : ℋ Met} (h : Extra r) : Cost 0 Iexp .sup radExp r := by
  obtain ⟨i, hi, hi', hr⟩ := h
  exact hr.mono le_rfl hi' (by unfold radExp; price)

variable [Cut]

/-- Hypotheses for coarse costs throughout; also enough for rough comparison. -/
structure Ticket (s : ℋ (Studio τ)) (x : ℋ Input) : Prop extends Fund s where
  feeds : Feeds s.b.g x.1
  reserve (i : ℋ ℤ) (m : ℋ (Clip.Mode lowWidth)) :
    N.Bd (radExp + lip) (shade s.toStage i m (lowCell τ x.1))
  extra : Extra x.2

variable {P : ℋ Type}

structure Adaptive (s : ℋ (Studio τ)) (x : ℋ (P → Input)) : Prop where
  ticket (p : ℋ P) : Ticket s (x p)
  fixed : Ev (∀ p q, (x p).2 = (x q).2)

lemma Ticket.party {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x) :
    Adaptive s (fun _ : Unit => x) :=
  ⟨fun _ => h, by evt []; intros; rfl⟩

end

/-! ## Cost and regularity of the spool -/

section
variable [Run] [Cut] {g : ℋ Met} {p : ℋ Inlet}

lemma varies {t : ℋ ℝ} {z : ℝ} (hp : Feeds g p) (hz : 0 ≤ z)
    (ht : Ev (cut t ≤ Ktop)) (hc : Cost 0 z .sup radExp (baseAt t p)) :
    Variation (lowCell t p) (freq ^ z) (freq ^ radExp) := by
  refine inputs ?_ (by dominance only [nfreq, hz]) (fun _ hx => hc.packet.sym hc.bd hx)
    ?_ hc.packet.echo hc.packet.zero
  · intro a
    refine ⟨(hp.launch a).1, ?_⟩
    change N.g.Dom (Gear.norm per a p.launch) _
    dominance only [(hp.launch a).2, nfreq]
  evt [hp.sym, ht] with hs htop
  intro x _ i j
  simp only [lowCell, LinearMap.coe_mk, AddHom.coe_mk, Cell.g, baseAt, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l hl => hs l (le_trans ?_ htop) x i j
  simpa [Nat.lt_succ_iff] using hl

lemma varies_split {τ : ℝ} (hp : Feeds g p) (h : Splits τ) :
    Variation (lowCell τ p) (freq ^ τ) (freq ^ radExp) :=
  varies hp h.pos.le (cut_top (h.hi.trans I_top)) (hp.baseAt h.pos.le (h.hi.trans I_top))

end

section
variable [Run] [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input} (hx : Ticket s x)
include hx

lemma Ticket.material_cost : Cost 0 Iexp .sup radExp (material x) :=
  hx.feeds.base.add hx.extra.cost

lemma Ticket.high_cost : Cost 0 Iexp .sup radExp (high τ x) :=
  hx.material_cost.sub
    ((hx.feeds.baseAt hx.split.pos.le (hx.split.hi.trans I_top)).mono le_rfl hx.split.hi le_rfl)

lemma Ticket.echo : Ev (∀ i, adjust s (i+per) x = adjust s i x) := by
  have hlo : Inputs (freq ^ τ) (freq ^ radExp) _ _ := varies_split hx.feeds hx.split
  evt [hx.ready.steady, hlo.per_g, hlo.per_β, hx.high_cost.packet.echo] with hs h₁ h₂ h₃
  intro i
  exact congrArg₂ (· + ·) (hs.wash (j := lowCell τ x.1) ⟨h₁, h₂⟩ _ i)
    (hs.paint h₃ _ i)

end

def rowset [Trial] (τ : ℝ) : Finset ℕ :=
  Finset.range (cut Iexp+1) \ Finset.range (cut τ+1)

lemma rowset_card [Run] (τ : ℝ) :
    N.Bd 0 (Nat.cast (R := ℝ) (rowset τ).card) := by
  apply (cut_range Iexp).mono_left
  evt []
  rw [Real.norm_natCast, Real.norm_natCast, Nat.cast_le]
  exact Finset.card_le_card Finset.sdiff_subset

lemma high_rowset [Run] {τ : ℝ} (ht : Splits τ) :
    Ev (∀ x : Input, high τ x = (∑ k ∈ rowset τ, x.1.piece k) + x.2) := by
  evt [cut_mono ht.hi] with h
  intro x
  change base x.1 + x.2 - baseAt τ x.1 = _
  rw [← sub_add_eq_add_sub, rowset, Finset.sum_sdiff_eq_sub]
  · rfl
  · exact Finset.range_mono (Nat.succ_le_succ h)

lemma rowset_mag [Run] [Cut] {τ : ℝ} (ht : Splits τ) {k : ℋ ℕ} (hk : Ev (k ∈ rowset τ)) :
    Ev (k ≤ Ktop) ∧ ∃ b, τ ≤ b ∧ b ≤ Iexp ∧ N.Mag b (DSS.level k) := by
  have h : Ev (cut τ ≤ k ∧ k ≤ cut Iexp) := by
    evt [hk] with hk
    simp only [rowset, Finset.mem_sdiff, Finset.mem_range] at hk
    omega
  refine ⟨?_, cut_interval ht.pos.le I_nn h⟩
  evt [h, cut_top I_top] with h h'
  exact h.2.trans h'

lemma lift_ge : radExp ≤ liftFee := by unfold radExp liftFee; price

lemma lift_small : liftFee < -1 := by unfold liftFee; price

namespace Adaptive
variable [Run] [Cut] {τ : ℝ} {P : ℋ Type} [∀ [Cur], Nonempty P]
variable {s : ℋ (Studio τ)} {x : ℋ (P → Input)} (hx : Adaptive s x)
include hx

lemma boost : Boost Iexp radExp (fun p => material (x p)) := by
  let p₀ : ℋ P := Classical.ofNonempty
  refine (Boost.base (p := fun p => (x p).1) (fun p => (hx.ticket p).feeds)).add ?_
  refine (Boost.fixed I_nn P (hx.ticket p₀).extra.cost).congr ?_
  exact hx.fixed.mono fun h => funext (h p₀)

lemma fund : Fund s := (hx.ticket Classical.ofNonempty).toFund

lemma cheap_low (i : ℋ ℤ) :
    Cheap liftFee (fun p => wash s.toStage lowWidth i (lowCell τ (x p).1)) :=
  Cheap.up (cheap_wash low_size (by unfold lip; price)
    (fun m p => (hx.ticket p).reserve i m)) (by unfold radExp liftFee lip; price)

lemma cheap (i : ℋ ℤ) : Cheap liftFee (fun p => adjust s i (x p)) := by
  refine Cheap.add (hx.cheap_low i) ?_
  let p₀ : ℋ P := Classical.ofNonempty
  have hsumm := Cheap.sum (q := radExp)
    (D := fun k p => paint s.toStage s.H i ((x p).1.piece k))
    (rowset_card τ) (fun k hk => by
      obtain ⟨ht, b, hb, hb', hl⟩ := rowset_mag hx.fund.split hk
      have hn := hx.fund.split.pos.le.trans hb
      exact Cheap.up (cheap_paint hx.fund.ready hx.fund.width i hn (lt_of_le_of_lt hb' I_one)
        (fun p => (hx.ticket p).feeds.size ht hl)) (by price))
  have hfix := cheap_fixed (P := P) hx.fund.ready hx.fund.width i I_one (hx.ticket p₀).extra.cost
  refine Cheap.congr (Cheap.add (Cheap.up hsumm (by simpa using lift_ge)) (Cheap.up hfix lift_ge)) ?_
  evt [hx.fixed, high_rowset hx.fund.split] with h h'
  funext p
  change _ = paint _ _ _ (high τ (x p))
  rw [h p₀ p, h', map_add, map_sum]

lemma full (i : ℋ ℤ) : Cheap 0 (fun p => whole s (x p) i) :=
  Cheap.add (hx.fund.ready.cheap P i) (Cheap.up (hx.cheap i) (by unfold liftFee; price))

end Adaptive

lemma Fund.fabric [Run] {τ : ℝ} {s : ℋ (Studio τ)} (hs : Fund s) (x : ℋ Input) (i : ℋ ℤ) :
    Ev (Woven (whole s x i)) := by
  evt [wound_woven (hs.ready.dye i), wash_woven, paint_woven] with h w p
  exact h.add ((w _ _ _ _).add (p _ _ _ _))

/-! ## Mixing down -/

def projection : Mat 4 →L[ℝ] Mat 4 :=
  (Tay.sym_linear.mk' (Tay.sym (R := ℝ))).toContinuousLinearMap

def down : Tay.MX ℂ →L[ℝ] Mat 4 :=
  ((Complex.reLm.compLeft _).compLeft _).toContinuousLinearMap

def readout := projection.comp down

section
variable [Trial]

/-- Assemble patch waves, taking real part and symmetrizing. -/
def mix : (ℤ → RollOut) →ₗ[ℝ] Met :=
  readout.toLinearMap.compLeft _ ∘ₗ assemble 2

lemma mix_cont : Continuous fun f => mix f :=
  continuous_pi fun x => readout.continuous.comp
    ((continuous_apply x).comp (continuous_assemble 2))

end

section
variable [Run]
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
variable [∀ [Cur], Fintype A] [∀ [Cur], Nonempty A]
variable [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]

lemma mix_price {m : Mode} {q : ℝ} {f : ℋ (P → A → B → ℤ → RollOut)}
    (h : ∀ i : ℋ ℤ, PriceT N 1 1 m q (fun p a b => f p a b i))
    (he : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B),
      Ev (∀ i, f p a b (i+per) = f p a b i)) :
    Price 1 1 m q (fun p a b => mix (f p a b)) := by
  refine (Price.assemble (f := f) 2 (fun i => (h i).congr ?_) ?_).clm readout
  · have hp : Ev (∀ p a b, Torus.Per (f p a b i)) :=
      Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun a =>
      Ev.forall_dep.mpr fun b => ((h i).band p a b).reg.per
    evt [hp] with hp
    funext p a b
    exact (tile_id (hp p a b)).symm
  · exact Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun a => Ev.forall_dep.mpr (he p a)

end

section
variable [Trial] {τ : ℝ}

def takeout (D : ℤ → Spool) (j : Channel) (i : ℤ) : RollOut :=
  emit (D i) (album (D i) (label i) j)

/-- Exact broadcast from an arbitrary spool field (spools indexed by patches). -/
def signal (D : ℤ → Spool) (j : Channel) : Met :=
  mix (takeout D j)

variable (s : Studio τ)

/-- Exact uncorrected comparator; not required to be polynomial. -/
def model (x : Input) (j : Channel) : Met :=
  signal (whole s x) j

def track (i : ℤ) (j : Channel) (n : ℕ) (x : Input) : Song :=
  loop (dye s.toStage i) (adjust s i x) (label i) j n

def localBeam (j : Channel) (x : Input) (i : ℤ) : RollOut :=
  emit (whole s x i) (track s i j steps x)

/-- The uncorrected beam. Uses the truncated modulation for polynomiality. -/
def bare (j : Channel) (x : Input) : Met := mix (localBeam s j x)

lemma bare_symm (j : Channel) (x : Input) : (bare s j x).Symm :=
  fun _ => Tay.sym_swap _

lemma bare_zero (j : Channel) : bare s j 0 = signal (dye s.toStage) j := by
  apply congrArg mix
  funext i
  rw [localBeam, whole, track, LinearMap.map_zero, loop_zero, add_zero]
  rfl

end

lemma Ticket.local_echo [Run] [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input}
    (hx : Ticket s x) :
    Ev (∀ j i, localBeam s j x (i+per) = localBeam s j x i) := by
  evt [hx.echo, hx.ready.steady] with he h
  intro j i
  unfold localBeam track whole
  rw [label_echo, he, h.dye]

section
variable [Run]
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
variable [∀ [Cur], Fintype A] [∀ [Cur], Nonempty A]
variable [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]
variable {m : Mode} {v : ℋ (A → B → Channel)}

lemma Cable.signal_price (hv : Cable P m v)
    {D : ℋ (ℤ → Spool)} (h : ∀ i : ℋ ℤ, Cheap 0 (fun _ : P => D i))
    (he : Ev (∀ i, D (i+per) = D i)) :
    Price 1 1 m (-2.5) (fun (_ : P) a b => signal D (v a b)) := by
  refine mix_price (f := fun (_ : P) a b => takeout D (v a b)) (fun i => ?_) ?_
  · have hr := hv.record (h i) (label i)
    exact (Cheap.play (h i) hv.fewA hv.fewB hv.mode hr).1.up (by price)
  · intros
    evt [he] with he
    intro i
    rw [takeout, label_echo, he]
    rfl

variable [Cut] {τ : ℝ} {s : ℋ (Studio τ)}

namespace Adaptive
variable {x : ℋ (P → Input)} (hx : Adaptive s x)
include hx

lemma track_tp (hv : Cable P m v) (i : ℋ ℤ) (n : ℕ) :
    TP m (-2.5) (fun p a b => track s i (v a b) n (x p)) :=
  hv.bare (hx.fund.ready.cheap P i) (Cheap.up (hx.cheap i) lift_small.le) (label i) n

lemma raw (hv : Cable P m v) :
    Price 1 1 m (-2.5) (fun p a b => bare s (v a b) (x p)) := by
  refine mix_price (f := fun p a b => localBeam s (v a b) (x p)) (fun i => ?_) ?_
  · exact (Cheap.play (hx.full i) hv.fewA hv.fewB hv.mode
      (hx.track_tp hv i steps)).1.up (by price)
  · exact fun p a b => ((hx.ticket p).local_echo).mono (fun he => he _)

lemma saved (hv : Cable P m v) :
    Price 1 1 m (-2.5 + liftFee + 1) (fun p a b => bare s (v a b) (x p) - bare s (v a b) 0) := by
  refine (mix_price (f := fun p a b => localBeam s (v a b) (x p) - takeout (dye s.toStage) (v a b))
    (fun i => hv.saving (hx.fund.ready.cheap P i)
      (hx.cheap i) lift_small.le (label i) steps) ?_).congr ?_
  · intro p a b
    evt [(hx.ticket p).local_echo, hx.fund.ready.steady] with he hh
    intro i
    simp only [Pi.sub_apply, takeout, label_echo, he, hh.dye]
  · evt []
    funext p a b
    rw [map_sub, bare_zero]
    rfl

end Adaptive

lemma Ticket.accuracy {x : ℋ Input} (hx : Ticket s x) (hv : Cable Unit m v) :
    Price 1 1 m (-2000) (fun (_ : Unit) a b => bare s (v a b) x - model s x (v a b)) := by
  refine (mix_price (f := fun (_ : Unit) a b =>
      takeout (whole s x) (v a b) - localBeam s (v a b) x)
    (fun i => (hv.accurate (hx.ready.cheap Unit i) (hx.party.cheap i)
      lift_small.le (hx.fabric x i) (label i) steps).up ?_) ?_).neg.congr ?_
  · rw [steps_eq]; unfold liftFee; price
  · intro _ a b
    evt [hx.local_echo, hx.ready.steady, hx.echo] with he hh ht
    intro i
    simp only [Pi.sub_apply, he, takeout, label_echo, whole, ht, hh.dye]
  · evt []
    funext _ a b
    change -mix _ = _
    rw [map_sub, neg_sub]
    rfl

end

/-! ## Polynomial response -/

section
variable {F G H : Type} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- First variation in extra. -/
def vibrate (f : Input → F) (x : Input) : Met →ₗ[ℝ] F :=
  delta f x ∘ₗ LinearMap.inr _ _ _

lemma vibrate_deg {f : Input → F} {n : ℕ} (hf : Deg n f) :
    Deg n (vibrate f) :=
  hf.delta_deg.linear ((LinearMap.inr ℝ Inlet Met).lcomp ℝ F)

/-- Unified degree and first variation assertion, to streamline calculations. -/
structure Bend (x : Input) (r : Met) (n : ℕ) (f : Input → F) (a : F) : Prop where
  deg : Deg n f
  eq : vibrate f x r = a

namespace Bend
variable {x : Input} {r : Met} {n m : ℕ}
variable {f g : Input → F} {a b : F}

lemma auto (hf : Deg n f) (x : Input) (r : Met) :
    Bend x r n f (vibrate f x r) :=
  ⟨hf, rfl⟩

lemma congr (hf : Bend x r n f a) (he : a = b) : Bend x r n f b := he ▸ hf

lemma mono (hf : Bend x r n f a) (h : n ≤ m) : Bend x r m f a :=
  ⟨hf.deg.mono h, hf.eq⟩

lemma const (z : F) : Bend x r n (fun _ => z) 0 :=
  ⟨.const z, Deg.delta_const ..⟩

lemma basic (L : Input →ₗ[ℝ] F) (x : Input) (r : Met) :
    Bend x r 1 L (L (0, r)) :=
  ⟨.of_linear L, Deg.delta_of_linear ..⟩

lemma map (hf : Bend x r n f a) (L : F →ₗ[ℝ] G) :
    Bend x r n (fun y => L (f y)) (L a) :=
  ⟨hf.deg.linear L, (hf.deg.delta_linear L x (0, r)).trans (congrArg L hf.eq)⟩

lemma add (hf : Bend x r n f a) (hg : Bend x r n g b) :
    Bend x r n (fun y => f y + g y) (a+b) :=
  ⟨hf.deg.add hg.deg, (hf.deg.delta_add hg.deg x (0, r)).trans
    (congrArg₂ (· + ·) hf.eq hg.eq)⟩

lemma sub (hf : Bend x r n f a) (hg : Bend x r n g b) :
    Bend x r n (fun y => f y - g y) (a-b) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.map (-LinearMap.id))

lemma smul (hf : Bend x r n f a) (c : ℝ) :
    Bend x r n (fun y => c • f y) (c • a) :=
  hf.map (c • LinearMap.id)

lemma shift (hf : Bend x r n f a) (z : F) :
    Bend x r n (fun y => z + f y) a :=
  ((const z).add hf).congr (zero_add _)

lemma bil (hf : Bend x r n f a) {k : Input → G} {d : G} (hk : Bend x r m k d)
    (B : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    Bend x r (n+m) (fun y => B (f y) (k y)) (B a (k x) + B (f x) d) := by
  rw [← hf.eq, ← hk.eq]
  exact ⟨hf.deg.bilinear hk.deg B, hf.deg.delta_bilinear hk.deg B x (0, r)⟩

lemma eval {L : Input → G →ₗ[ℝ] F} {dL : G →ₗ[ℝ] F}
    (hL : Bend x r n L dL) {k : Input → G} {d : G} (hk : Bend x r m k d) :
    Bend x r (n+m) (fun y => L y (k y)) (dL (k x) + L x d) :=
  hL.bil hk LinearMap.id

lemma pi {ι : Type} {f : Input → ι → F} {a : ι → F}
    (hf : ∀ i, Bend x r n (fun y => f y i) (a i)) :
    Bend x r n f a := by
  have hd : Deg n f := Deg.pi fun i => (hf i).deg
  refine ⟨hd, funext fun i => ?_⟩
  exact ((auto hd x r).map (LinearMap.proj i)).eq.symm.trans (hf i).eq

lemma sum {ι : Type} [Fintype ι] {f : ι → Input → F} {a : ι → F}
    (hf : ∀ i, Bend x r n (f i) (a i)) :
    Bend x r n (fun y => ∑ i, f i y) (∑ i, a i) := by
  simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using
    (pi (f := fun y i => f i y) hf).map (∑ i, LinearMap.proj i)

lemma samples {p : Inlet} (hf : Bend (p, 0) r n f a) :
    a = ∑ i, slopeWeight (Poly.node n) 0 i • f (p, Poly.node n i • r) := by
  have he := hf.eq.symm.trans (hf.deg.delta_eq (Poly.node_injective _) (p, 0) (0, r))
  have h (t : ℝ) : ((p, 0) : Input) + t • ((0, r) : Input) = (p, t • r) := by
    apply Prod.ext <;> simp
  simpa only [h] using he

end Bend
end

section
variable [Trial] {τ : ℝ} (s : Studio τ) (j : Channel) (x : Input) (r : Met)

/-- Explicit variation of Picard state. -/
def warble (i : ℤ) : ℕ → Song
  | 0 => 0
  | n+1 => march (drive (dye s.toStage i)) 0
      (aim (paint s.toStage s.H i r) (track s i j n x) +
       aim (adjust s i x) (warble i n))

lemma bend_adjust (i : ℤ) :
    Bend x r 1 (adjust s i) (paint s.toStage s.H i r) :=
  (Bend.basic (adjust s i) x r).congr (adjust_extra ..)

lemma bend_track (i : ℤ) (n : ℕ) :
    Bend x r n (track s i j n) (warble s j x r i n) := by
  induction n with
  | zero =>
    rw [warble]
    exact Bend.const (album (dye s.toStage i) (label i) j)
  | succ n ih =>
    rw [warble]
    have he : track s i j (n+1) = fun y =>
        album (dye s.toStage i) (label i) j +
        march (drive (dye s.toStage i)) 0 (aim (adjust s i y) (track s i j n y)) :=
      funext fun _ => by rw [track, loop]; rfl
    rw [he]
    exact (bend_adjust s x r i).bil ih aim |>.mono (by omega) |>.map _ |>.shift _

def waver (i : ℤ) : RollOut :=
  emit (paint s.toStage s.H i r) (track s i j steps x) +
  emit (whole s x i) (warble s j x r i steps)

lemma bend_raw :
    Bend x r (1+steps) (bare s j) (mix (waver s j x r)) :=
  (Bend.pi (f := localBeam s j) (a := waver s j x r)
    (fun i => ((bend_adjust s x r i).shift (dye s.toStage i)).bil
      (bend_track s j x r i steps) emit)).map mix

lemma deg_bare : Deg (1+steps) (bare s j) := (bend_raw s j 0 0).deg

lemma waver_echo (hs : Steady s.toStage) (he : ∀ i, adjust s (i+per) x = adjust s i x)
    (hr : DSS.Per per r) (i : ℤ) :
    waver s j x r (i+per) = waver s j x r i := by
  have hh (n : ℕ) : warble s j x r (i+per) n = warble s j x r i n := by
    induction n with
    | zero => rw [warble, warble]
    | succ n ih =>
      simp only [warble, track, hs.dye, hs.paint hr, label_echo, he, ih]
  simp only [waver, whole, track, hs.paint hr, hs.dye, label_echo, he, hh]

end

/-! ## Cost of the response

Derivative spools are charged as matrices (`Bill`), with the differentiated
channel index packed into columns of the insertion. Keep the channel sum on
the outside so that multilinearity readily transports through the iteration.
-/

section
variable [Run]
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
variable [∀ [Cur], Fintype A] [∀ [Cur], Nonempty A]
variable [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]

/-- Positive-white insertion for response test; one output label
will be contracted with noise. -/
structure Request (z t : ℝ) (r : ℋ (P → A → B × Channel → Met)) : Prop where
  fewA : Few N A
  fewB : Few N B
  low : 0.46 ≤ z
  high : z ≤ Iexp
  price : Price z z .pos t r

variable [Cut]
namespace Request
variable {τ t z : ℝ} {s : ℋ (Studio τ)} {x : ℋ (P → Input)}
  (hx : Adaptive s x)
  {r : ℋ (P → A → B × Channel → Met)} (hr : Request z t r)
include hr

omit [Cut] [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B] in
lemma lanes : Few N (B × Channel) := hr.fewB.prod channel_few

omit [Cut] in
lemma order (hs : Fund s) (i : ℋ ℤ) :
    Bill (t+1.5*z) (fun p a k => paint s.toStage s.H i (r p a k)) :=
  bill_paint hs.ready hs.width i hr.fewA hr.lanes (le_trans (by price) hr.low)
    (lt_of_le_of_lt hr.high I_one) hr.price

include hx

lemma warbled (i : ℋ ℤ) (n : ℕ) :
    TP .pos (-1.5+t+1.5*z) (fun p a b => ∑ j, warble s j (x p) (r p a (b, j)) i n) := by
  have hm := (cables P).1.mode
  induction n with
  | zero => simp only [warble, Finset.sum_const_zero]; exact TP.zero
  | succ n ih =>
    have hp := (hr.order hx.fund i).collect hr.fewB
      (r := fun p j => track s i j n (x p)) (hx.track_tp (cables P).1 i n)
    have hq := Cheap.play (hx.cheap i) hr.fewA hr.fewB hm ih
    refine (hp.2.up ?_).add (hq.2.up ?_)
      |>.duh hm ((hx.fund.ready.cheap P i).power) |>.congr ?_
    · price
    · unfold liftFee; price
    · evt []
      funext p a b
      simp only [warble, map_add, map_sum, Finset.sum_add_distrib]

lemma wavered (i : ℋ ℤ) :
    PriceT N 1 1 .pos (-1.5+t+1.5*z) (fun p a b =>
      ∑ j, waver s j (x p) (r p a (b, j)) i) := by
  have hp := (hr.order hx.fund i).collect hr.fewB
    (r := fun p j => track s i j steps (x p)) (hx.track_tp (cables P).1 i steps)
  have hq := Cheap.play (hx.full i) hr.fewA hr.fewB
    (cables P).1.mode (hr.warbled hx i steps)
  refine ((hp.1.up ?_).add (hq.1.up ?_)).congr ?_
  · price
  · price
  · evt []
    funext p a b
    simp only [waver, map_sum, Finset.sum_add_distrib]
    rfl

lemma vibrates :
    Price 1 1 .pos (-1.5+t+1.5*z) (fun p a b =>
      ∑ j, vibrate (bare s j) (x p) (r p a (b, j))) := by
  refine (mix_price (f := fun p a b => ∑ j, waver s j (x p) (r p a (b, j)))
    (fun i => (hr.wavered hx i).congr ?_) ?_).congr ?_
  · evt []
    funext p a b
    rw [Finset.sum_apply]
  · intro p a b
    have he : Ev (∀ j, DSS.Per per (r p a (b, j))) :=
      Ev.forall_dep.mpr fun j => (hr.price.packet p a (b, j)).echo
    evt [he, hx.fund.ready.steady, (hx.ticket p).echo] with he hh ht
    intro i
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => waver_echo _ _ _ _ hh ht (he j) i
  · evt []
    funext p a b
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (bend_raw ..).eq.symm

end Request
end

/-! ## Correction

We enforce the packet equation to very high accuracy by the specified
perturbative right inverse. The polynomial need only behave correctly on
the good inputs; for manifest symmetry on *all* inputs we symmetrize again
at the very end.
-/

def clean : MOp := projection.toLinearMap.compLeft _

lemma clean_symm (f : Met) : (clean f).Symm :=
  fun x => Tay.sym_swap (f x)

lemma cleaned {f : Met} (h : f.Symm) : clean f = f :=
  funext fun x => Tay.sym_eq (h x)

lemma cleaned_symm {f : Met} (h : clean f = f) : f.Symm :=
  h ▸ clean_symm f

section
variable [Trial] {τ : ℝ} (s : Studio τ)

abbrev Studio.L : MOp := Tay.Lop s.b.g s.b.g
abbrev Studio.R : MOp := raySolve s.b.g
abbrev Studio.K (x : Input) : MOp := KOp s.b.g s.op (material x)
abbrev Studio.D (x : Input) : MOp := s.L + s.K x
abbrev Studio.W (x : Input) : Met →ₗ[ℝ] MOp := Qw s.b.g (material x)

def edit (k : ℕ) (j : Channel) (x : Input) : Met :=
  bare s j x - pert k s.R (s.K x) (s.D x (bare s j x))

/-- Corrected, polynomial wave (per real noise label j). -/
def release (j : Channel) (x : Input) : Met := clean (edit s steps j x)

lemma edit_zero (j : Channel) : edit s 0 j = bare s j := by
  funext x; simp [edit, pert_zero]

def fade : MOp := LinearMap.id - s.R ∘ₗ s.L

lemma edit_step (k : ℕ) (j : Channel) : edit s (k+1) j =
    fun x => fade s (bare s j x) - s.R (s.K x (edit s k j x)) := by
  funext x
  simp only [edit, fade, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, pert_succ_apply, map_sub, Studio.D, LinearMap.add_apply, map_add]
  abel

lemma deg_K : Deg 2 s.K := (Deg.of_linear material).KOp s.b.g s.op

lemma deg_edit (k : ℕ) (j : Channel) : Deg (1+steps+2*k) (edit s k j) := by
  induction k with
  | zero => rw [edit_zero, Nat.mul_zero, Nat.add_zero]; exact deg_bare s j
  | succ k ih =>
    rw [edit_step]
    have h := (deg_bare s j).linear (fade s)
    have h' := ((deg_K s).bilinear ih LinearMap.id).linear s.R
    exact (h.mono (by omega)).sub (h'.mono (by omega))

end

def releaseDeg : ℕ := 1+steps+2*steps

lemma deg_release [Trial] {τ : ℝ} (s : Studio τ) (j : Channel) :
    Deg releaseDeg (release s j) :=
  (deg_edit s steps j).linear clean

section
variable [Trial] {τ : ℝ} (s : Studio τ) (x : Input) (r : Met)

lemma bend_mat : Bend x r 1 material r :=
  (Bend.basic material x r).congr (material_extra r)

lemma bend_W : Bend x r 1 s.W ((3 : ℝ) • Tay.Top s.b.g r) :=
  (bend_mat x r).map _ |>.smul _ |>.shift _

lemma Studio.W_comm (hc : Tay.SymVerts s.b.g) (u v : Met) :
    s.W x u v = s.W x v u := by
  rw [Studio.W, Qw_apply, Qw_apply, hc.Q_comm u v, hc.T_right _ u v]

lemma bend_K (hc : Tay.SymVerts s.b.g) :
    Bend x r 2 s.K ((2 : ℝ) • s.W x r) := by
  have hw := bend_mat x r
  have hq := (hw.map (Tay.Qop s.b.g)).smul 2
  have ht := (hw.bil hw (Tay.Top s.b.g)).smul 3
  refine ((hq.mono (by decide)).add ht).add (Bend.const s.op) |>.congr ?_
  ext u : 1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_zero,
    Studio.W, Qw_apply]
  rw [hc.T_left r]
  module

lemma bend_D (hc : Tay.SymVerts s.b.g) :
    Bend x r 2 s.D ((2 : ℝ) • s.W x r) :=
  (bend_K s x r hc).shift _

lemma edit_wind (hc : Tay.SymVerts s.b.g) (k : ℕ) (j : Channel) :
    vibrate (edit s (k+1) j) x r =
    fade s (vibrate (bare s j) x r) - s.R
      ((2 : ℝ) • s.W x (edit s k j x) r + s.K x (vibrate (edit s k j) x r)) := by
  rw [edit_step, Studio.W_comm s x hc _ r]
  have h := (Bend.auto (deg_bare s j) x r).map (fade s)
  have h' := (bend_K s x r hc).eval (Bend.auto (deg_edit s k j) x r)
  exact ((h.mono (by omega)).sub (h'.map s.R)).eq

lemma released_wind (j : Channel) :
    vibrate (release s j) x r = clean (vibrate (edit s steps j) x r) :=
  ((Bend.auto (deg_edit s steps j) x r).map clean).eq

end

section
variable [Run] {τ : ℝ} {s : ℋ (Studio τ)}
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable {m : Mode} {q : ℝ} {f g : ℋ (P → A → B → Met)}

/-- Price on wave and with `ε L`. -/
structure GraphPrice (s : ℋ (Studio τ)) (m : Mode) (q : ℝ) (f : ℋ (P → A → B → Met)) : Prop where
  field : Price 1 1 m q f
  wave : Price 1 1 m (q + 1) (fun p a b => s.L (f p a b))

lemma GraphPrice.congr (h : GraphPrice s m q f) (he : Ev (f = g)) : GraphPrice s m q g :=
  ⟨h.field.congr he, h.wave.congr (by evt [he]; rw [he])⟩

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
variable (hs : Fund s)
include hs

lemma GraphPrice.project (h : GraphPrice s m q f) :
    GraphPrice s m q (fun p a b => clean (f p a b)) := by
  have he : Ev (∀ p a b, s.L (clean (f p a b)) = clean (s.L (f p a b))) :=
    Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun a => Ev.forall_dep.mpr fun b =>
      (h.field.packet p a b).Lop_sym hs.ready.bg
  exact ⟨h.field.clm projection, (h.wave.clm projection).congr
    (by evt [he]; funext p a b; exact (he p a b).symm)⟩

variable (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup)
include hA hB hm

/-- Graph estimate for one correction step.
We use D1 also for `1 − R L` (not estimating L separately for field price). -/
lemma Fund.link (h : Price 1 1 m q f) (h' : Price 1 1 m (q+1) g) :
    GraphPrice s m q (fun p a b => fade s (f p a b) - s.R (g p a b)) := by
  constructor
  · have hf := h.raySolve_L hs.ready.bg hA hB hm (by price) (by price)
    have hg := h'.raySolve hs.ready.bg hA hB hm (by price) (by price)
    exact (h.sub hf).sub (hg.up (by price))
  · have he := (h.Lop hs.ready.bg hA hB).add (h'.up (by price))
    have herr := he.raySolve_error hs.ready.bg hA hB hm (by price) (by price)
    refine (h'.neg.sub (herr.up (by price))).congr ?_
    evt []
    funext p a b
    change -g p a b - (s.L (s.R (s.L (f p a b) + g p a b)) - (s.L (f p a b) + g p a b))
      = s.L (f p a b - s.R (s.L (f p a b)) - s.R (g p a b))
    rw [sub_sub, ←map_add, map_sub]
    abel

/-- One estimate covers the correction recurrence, its differentiated
and difference versions, and comparison with `model`.

Initial `y 0`; step `y (k+1) = (1 − R L) (y 0) − R g`,
provided `g` costs at most one derivative. Get graph price at the end. -/
lemma Fund.repair (y : ℋ (ℕ → P → A → B → Met)) (hz : Price 1 1 m q (y 0))
    (hn : ∀ k, Price 1 1 m q (y k) → ∃ g : ℋ (P → A → B → Met), Price 1 1 m (q+1) g ∧
      Ev (∀ p a b, y (k+1) p a b = fade s (y 0 p a b) - s.R (g p a b))) :
    (∀ k, Price 1 1 m q (y k)) ∧ GraphPrice s m q (y steps) := by
  have next k (h : Price 1 1 m q (y k)) : GraphPrice s m q (y (k+1)) := by
    obtain ⟨g, hg, he⟩ := hn k h
    exact (hs.link hA hB hm hz hg).congr (by evt [he]; funext p a b; exact (he p a b).symm)
  have all k : Price 1 1 m q (y k) := by
    induction k with
    | zero => exact hz
    | succ k ih => exact (next k ih).field
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show steps ≠ 0 by rw [steps_eq]; positivity)
  exact ⟨all, hk.symm ▸ next k (all k)⟩

end

section
variable [Run] [Cut] {τ : ℝ} {s : ℋ (Studio τ)}
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
variable [∀ [Cur], Fintype A] [∀ [Cur], Nonempty A]
variable [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]

namespace Adaptive
variable {x : ℋ (P → Input)} (hx : Adaptive s x)
include hx

lemma light : Light 1 (fun p => s.K (x p)) :=
  Light.KOp hx.fund.ready.bg hx.fund.ready.good hx.fund.ready.op hx.boost

variable {m : Mode} {v : ℋ (A → B → Channel)} (hv : Cable P m v)
include hv

lemma edited :
    (∀ k, Price 1 1 m (-2.5) (fun p a b => edit s k (v a b) (x p))) ∧
    GraphPrice s m (-2.5) (fun p a b => edit s steps (v a b) (x p)) := by
  refine hx.fund.repair hv.fewA hv.fewB hv.mode.ns (fun k p a b => edit s k (v a b) (x p)) ?_ ?_
  · simp only [edit_zero]
    exact hx.raw hv
  · intro k ih
    refine ⟨fun p a b => s.K (x p) (edit s k (v a b) (x p)),
      (hx.light.price hv.fewA hv.fewB ih).up (by price), ?_⟩
    evt []; intros
    rw [edit_step, edit_zero]

lemma released :
    GraphPrice s m (-2.5) (fun p a b => release s (v a b) (x p)) :=
  (hx.edited hv).2.project hx.fund

lemma reduced (hz : Ticket s 0) :
    GraphPrice s m (-2.5 + liftFee + 1)
      (fun p a b => release s (v a b) (x p) - release s (v a b) 0) := by
  refine ((hx.fund.repair hv.fewA hv.fewB hv.mode.ns
    (fun k p a b => edit s k (v a b) (x p) - edit s k (v a b) 0) ?_ ?_).2.project hx.fund).congr
    (by evt []; funext p a b; rw [map_sub]; rfl)
  · simp only [edit_zero]; exact hx.saved hv
  · intro k _
    -- Difference is cheaper: each K term separately is cheaper.
    have hy : Adaptive s (fun _ : P => 0) := ⟨fun _ => hz, by evt []; intros; rfl⟩
    have h₁ := hx.light.price hv.fewA hv.fewB ((hx.edited hv).1 k)
    have h₂ := hy.light.price hv.fewA hv.fewB ((hy.edited hv).1 k)
    refine ⟨fun p a b => s.K (x p) (edit s k (v a b) (x p)) - s.K 0 (edit s k (v a b) 0),
      (h₁.sub h₂).up (by unfold liftFee; price), ?_⟩
    evt []; intros
    rw [edit_step, edit_zero, map_sub, map_sub, sub_sub_sub_comm]

end Adaptive

namespace Request
variable {t z : ℝ} {x : ℋ (P → Input)}
  (hx : Adaptive s x)
  {r : ℋ (P → A → B × Channel → Met)} (hr : Request z t r)
include hx hr

/-- Term from varying the perturbation operator. Vertex fee can
be paid at the frequency of the variation. -/
lemma gust (k : ℕ) :
    Price 1 1 .pos (-0.5+t+1.5*z) (fun p a b =>
      ∑ j, s.W (x p) (edit s k j (x p)) (r p a (b, j))) := by
  have hz := hr.high
  have := I_one
  have hz₀ := hr.low
  have hq := Price.Qw hx.fund.ready.bg hx.boost RawV.ppp hr.fewA hr.fewB hr.lanes
    zero_le_one (show 0 ≤ z by price) (by price)
    (show TriLower 1 0 Iexp 1 1 z z by unfold TriLower; price)
    (noise_gates (r := fun p j => edit s k j (x p)) ((hx.edited (cables P).1).1 k)) hr.price
  refine (hq.mono le_rfl (by price) (by price)).congr ?_
  evt []
  funext p a b
  exact gate_sum (fun u => (s.W (x p)).flip (r p a u)) (fun j => edit s k j (x p)) b

lemma answered :
    GraphPrice s .pos (-1.5+t+1.5*z) (fun p a b =>
      ∑ j, vibrate (release s j) (x p) (r p a (b, j))) := by
  let y : ℋ (ℕ → P → A → B → Met) := fun k p a b =>
    ∑ j, vibrate (edit s k j) (x p) (r p a (b, j))
  refine ((hx.fund.repair hr.fewA hr.fewB (by decide) y ?_ ?_).2.project hx.fund).congr ?_
  · simp only [y, edit_zero]; exact hr.vibrates hx
  · intro k ih
    have hc := ((hr.gust hx k).mul_real 2).add
      ((hx.light.price hr.fewA hr.fewB ih).up (by price))
    refine ⟨fun p a b =>
      (2 : ℝ) • (∑ j, s.W (x p) (edit s k j (x p)) (r p a (b, j))) +
      s.K (x p) (y k p a b),
      hc.up (by price), ?_⟩
    evt [hx.fund.ready.bg.sym_verts] with hc
    intro p a b
    simp only [y, edit_zero, edit_wind s _ _ hc, map_sum, Finset.smul_sum, map_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · evt []
    funext p a b
    simp only [y, released_wind, map_sum]

end Request
end

/-! ## Deterministic consequences -/

section
variable [Run] [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input}
namespace Ticket
variable (hx : Ticket s x)
include hx

lemma packet_mat : Packet 0 2 (material x) :=
  hx.material_cost.packet.mono le_rfl (by price [I_one])

lemma packet_bare (j : ℋ Channel) : Packet 0 2 (bare s j x) :=
  ((hx.party.raw (cables Unit).1).packet () j ()).mono (by price) (by price)

lemma solid : Solid (s.K x) :=
  Solid.KOp hx.ready.bg hx.ready.good hx.ready.op hx.packet_mat

lemma solidD : Solid (s.D x) := by
  refine ⟨(fun hf => (hf.Lop hx.ready.bg).add (hx.solid.packet hf)), ?_⟩
  intro f hf hsym
  have hl : Ev (s.L (clean f) = clean (s.L f)) := hf.Lop_sym hx.ready.bg
  evt [hl, hsym, hx.solid.symm hf hsym] with hl h h'
  apply cleaned_symm
  change clean (_ + _) = s.L f + s.K x f
  rw [map_add, ←hl, cleaned h, cleaned h']

lemma same : Ev (∀ j, release s j x = edit s steps j x) := by
  refine Ev.forall_dep.mpr fun j => ?_
  have hD := hx.solidD
  have he := (hx.solid.pert hx.ready.bg steps).symm
    (hD.packet (hx.packet_bare j))
    (hD.symm (hx.packet_bare j) (by evt []; exact bare_symm s j x))
  evt [he] with he
  change clean (bare s j x - pert steps s.R (s.K x) (s.D x (bare s j x))) = _
  rw [map_sub, cleaned (bare_symm s j x), cleaned he]
  rfl

lemma equation (j : ℋ Channel) :
    Cost 1 1 .slice (-100) (s.D x (release s j x)) := by
  have hv := (cables Unit).1
  have h := hx.party.raw hv
  have hl := hx.party.light
  have hd : Price 1 1 .pos 0 (fun (_ : Unit) j (_ : Unit) => s.D x (bare s j x)) :=
    ((h.Lop hx.ready.bg hv.fewA hv.fewB).up (by price)).add
      ((hl.price hv.fewA hv.fewB h).up (by price))
  have he := hd.pert_error hx.ready.bg hl hv.fewA hv.fewB hv.mode.ns
  refine he.neg.bernPos channel_few zero_le_one
    |>.toSlice.cost () j () |>.up (by price) |>.congr ?_
  evt [hx.same] with hh
  rw [hh, edit, map_sub]
  exact neg_sub ..

/-- Comparator principle for an exact model close to the uncorrected beam,
with suitably small defect. This is the key estimate letting us compare
coherent states before rather than after correction. -/
lemma compare_model {q : ℝ} (hq : -500 ≤ q)
    (hd : Price 1 1 .slice (q+1) (fun (_ : Unit) j (_ : Unit) => s.D x (model s x j))) :
    GraphPrice s .slice q (fun (_ : Unit) j (_ : Unit) => release s j x - model s x j) := by
  have hv := (cables Unit).1
  refine (hx.repair hv.fewA hv.fewB (by decide)
    (fun k _ j _ => edit s k j x - model s x j) ?_ ?_).2.congr ?_
  · simp only [edit_zero]
    exact ((hx.accuracy hv).bernPos channel_few (by price)).toSlice.up (by price)
  · intro k ih
    have h := hx.party.light.price hv.fewA hv.fewB ih
    refine ⟨fun _ j _ => s.D x (model s x j) + s.K x (edit s k j x - model s x j),
      hd.add (h.up (by price)), ?_⟩
    evt []
    intro _ j _
    rw [edit_step, edit_zero]
    simp only [fade, Studio.D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.add_apply, map_sub, map_add]
    abel
  · evt [hx.same] with hh; simp only [hh]

end Ticket
end

/-! ## Interpolation at the insertion -/

section
variable {n : ℕ} {f : ℋ (Input → Met)} {p : ℋ Inlet} {r y : ℋ Met}

lemma read_bend (P : (ℋ Met) → Prop)
    (hc : ∀ {a b : ℋ Met}, P a → Ev (a = b) → P b) (hz : P 0)
    (ha : ∀ {a b : ℋ Met}, P a → P b → P (a+b))
    (hs : ∀ {a : ℋ Met}, P a → ∀ t : ℝ, P (t • a))
    (hb : Ev (Bend (p, 0) r n f y)) (hp : ∀ t : ℝ, P (f (p, t • r))) :
    P y := by
  let sample : ℋ (Fin (n+1) → Met) :=
    fun i => slopeWeight (Poly.node n) 0 i • f (p, Poly.node n i • r)
  have hsum (s : Finset (Fin (n+1))) : P (∑ i ∈ s, sample i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s h ih =>
      simp only [Finset.sum_insert h]
      exact ha (hs (hp _) _) ih
  refine hc (hsum Finset.univ) ?_
  evt [hb]
  exact hb.samples.symm

lemma cost_bend [Run] (hb : Ev (Bend (p, 0) r n f y)) {m : Mode} {q : ℝ}
    (h : ∀ t : ℝ, Cost 1 1 m q (f (p, t • r))) :
    Cost 1 1 m q y :=
  read_bend (fun a => Cost 1 1 m q a) Cost.congr Cost.zero Cost.add Cost.mul_real hb h

lemma pass_bend [Run] [Cut] (hb : Ev (Bend (p, 0) r n f y)) {g : ℋ Met}
    (h : ∀ t : ℝ, Pass g (f (p, t • r))) :
    Pass g y :=
  read_bend (fun a => Pass g a) Pass.congr (Pass.zero _) Pass.add
    (fun ha t => ha.smul (N.const_bd t)) hb h

end

/-- Uniformly scale down a packet family to fit the extra slot. -/
lemma rescale [Run] {P : ℋ Type} {r : ℋ (P → Met)}
    (hr : ∀ p : ℋ P, Packet 0.46 Iexp (r p)) :
    ∃ a : ℋ ℝ, Ev (a ≠ 0) ∧ N.Modt a⁻¹ ∧
      ∀ p : ℋ P, Extra (a • r p) := by
  obtain ⟨b, hb⟩ := Scale.Modt.uniform (f := fun y : P × X 4 => r y.1 y.2)
    (Sat.const True) (fun p _ => (hr p.1).modt p.2)
  have hm : N.Mag (-2-b) (freq ^ (-2-b)) := by dominance only [nfreq]
  refine ⟨_, ?_, (hm.inv).1.modt, fun p => ?_⟩
  · evt []
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _ |>.ne'
  refine ⟨Iexp, I_nn, le_rfl, ?_⟩
  exact ((Cost.sup_iff.mpr ⟨(hr p).mono (by price) le_rfl,
    fun x => Scale.Bd.of_le (hb (p, x) trivial)⟩).smul hm.1).up (by unfold Iexp; price)

/-! ## Building the radiation law -/

section
variable [Trial] {τ : ℝ} (s : Studio τ)

def radio : Radiation Channel where
  A p j := release s j (p, 0)
  B p j := vibrate (release s j) (p, 0)

lemma radio_deg : Deg releaseDeg (radio s).A ∧ Deg releaseDeg (radio s).B :=
  ⟨Deg.pi (fun j => (deg_release s j).comp_one (Deg.id.prod (Deg.const _))),
    Deg.pi (fun j => (vibrate_deg (deg_release s j)).comp_one (Deg.id.prod (Deg.const _)))⟩

lemma radio_sym (p : Inlet) (j : Channel) :
    ((radio s).A p j).Symm ∧ ∀ r, ((radio s).B p j r).Symm := by
  refine ⟨clean_symm _, fun r => ?_⟩
  unfold radio
  dsimp only
  rw [released_wind]
  exact clean_symm _

def stress (x : Input) (a : Channel → Met) : Met :=
  ∑ j, s.W x (a j) (a j)

def loadMean [Cut] (x : Input) : Met :=
  stress s x (fun j => release s j x) + Red.G s.b + Red.dG s.b (Inlet.cell x.1)

lemma stress_bend (hc : Tay.SymVerts s.b.g) (x : Input) (r e : Met) :
    Bend x r (1+releaseDeg+releaseDeg)
      (fun y => stress s y (fun j => release s j y) + Red.G s.b + e)
      (∑ j, ((2 : ℝ) • s.W x (release s j x) (vibrate (release s j) x r) +
             (3 : ℝ) • Tay.Top s.b.g r (release s j x) (release s j x))) := by
  have hb (j : Channel) := Bend.auto (deg_release s j) x r
  refine Bend.sum (fun j => ((bend_W s x r).eval (hb j)).eval (hb j))
    |>.add (Bend.const _) |>.add (Bend.const _) |>.congr ?_
  rw [add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [Studio.W_comm s x hc (vibrate _ _ _), two_smul ℝ]
  abel

lemma defect_bend (hc : Tay.SymVerts s.b.g) (j : Channel) (x : Input) (r : Met) :
    Bend x r (2+releaseDeg) (fun y => s.D y (release s j y))
      (s.D x (vibrate (release s j) x r) + (2 : ℝ) • s.W x r (release s j x)) :=
  ((bend_D s x r hc).eval (Bend.auto (deg_release s j) x r)).congr (add_comm ..)

lemma idle (p : Inlet) : material (p, 0) = base p := add_zero _

end

section
variable [Run] [Cut] {τ : ℝ}

/-- Inputs for assembling the law at a fixed macro parameter. -/
structure Venue (s : ℋ (Studio τ)) (q : ℋ (Set Inlet)) : Prop where
  zero : ∀ [Cur], 0 ∈ q
  ticket (x : ℋ Input) : Ev (x.1 ∈ q) → Extra x.2 → Ticket s x

def ClearsMean (s : ℋ (Studio τ)) (q : ℋ (Set Inlet)) : Prop :=
  ∀ x : ℋ Input, Ev (x.1 ∈ q) → Extra x.2 → Pass s.b.g (loadMean s x)

def ClearsLine (s : ℋ (Studio τ)) : Prop :=
  ∀ᶠ x : ℋ (Channel → ℝ) in safe N Channel,
    Spectrum.GoodLine N (spectrum s.b) (freq • ∑ j, x j • release s j 0)

namespace Venue
variable {s : ℋ (Studio τ)} {q : ℋ (Set Inlet)} (h : Venue s q)
include h

lemma blank : Ticket s 0 := h.ticket 0 (Ev.all h.zero) Extra.zero

lemma guest (p : ℋ (↥q)) : Ticket s (p, 0) := h.ticket _ (Ev.all p.property) Extra.zero

lemma crowd {P : ℋ Type} (v : ℋ (P → ↥q)) : Adaptive s (fun p => (v p, 0)) :=
  ⟨fun p => h.guest (v p), by evt []; intros; rfl⟩

lemma packet_vibrate (p : ℋ (↥q)) (j : ℋ Channel)
    {r : ℋ Met} (hr : Packet 0.46 Iexp r) :
    Packet 1 1 (vibrate (release s j) (p, 0) r) := by
  obtain ⟨a, ha, hm, hs⟩ := rescale (r := fun _ : Unit => r) (fun _ => hr)
  have hb : Cost 1 1 .pos (-2.5) (vibrate (release s j) (p, 0) (a • r)) := by
    refine cost_bend (f := release s j) (p := p) (r := a • r)
      (n := releaseDeg) (by evt []; exact Bend.auto (deg_release s j) _ _) (fun t => ?_)
    have hy := (h.ticket (p, t • a • r) (Ev.all p.property) ((hs ()).smul t)).party
    exact (hy.released (cables Unit).1).field.cost () j ()
  refine (hb.packet.smul hm).congr ?_
  evt [ha]
  rw [map_smul, inv_smul_smul₀ ha]

/-- Assemble radiation law assuming stress test and line moments. -/
lemma law (hm : ClearsMean s q) (hl : ClearsLine s) :
    Radiation.Law s.b s.op q (radio s) := by
  have : ∀ [Cur], Nonempty (↥q) := fun [_] => ⟨⟨0, h.zero⟩⟩
  have ca := (cables (↥q)).1
  have cb := (cables (↥q)).2
  have hx := h.crowd (fun p => p)
  have ha := hx.released ca
  have hb := hx.released cb
  refine
    { Apos := ha.field
      Aneg := hb.field
      LApos := ha.wave.up (by price)
      LAneg := hb.wave.up (by price)
      small := ⟨_, ?_, (hx.reduced ca h.blank).field⟩
      response := ?_
      eqn := ?_
      mean := ?_
      insert := ?_
      Bpacket := fun p j _ => h.packet_vibrate p j
      line := hl }
  · unfold liftFee; price
  · intro P A B _ _ _ _ _ v z t r hA hB hz hz' hr
    have hq : Request z t r := ⟨hA, hB, hz, hz', hr⟩
    have ans := hq.answered (h.crowd v)
    exact ⟨ans.field, ans.wave.up (by price)⟩
  · intro p j
    refine ((h.guest p).equation j).congr ?_
    evt []
    rw [Studio.D, Studio.K, idle]; rfl
  · intro p
    have hp : Ev ((p : Inlet) ∈ q) := by evt []; exact p.2
    refine (hm (p, 0) hp Extra.zero).congr ?_
    evt []
    simp only [loadMean, stress, Studio.W, idle]
    rfl
  · intro p i r hi hi' hr
    have hp : Ev ((p : Inlet) ∈ q) := by evt []; exact p.2
    have hi₀ : 0 ≤ i := by price
    have hs : Extra r := ⟨i, hi₀, hi', hr.mono hi₀ le_rfl le_rfl⟩
    have hc := h.blank.ready.bg.sym_verts
    constructor
    · intro j
      refine cost_bend (n := 2+releaseDeg) (p := p) (r := r)
        (f := fun y => s.D y (release s j y)) ?_
        (fun t => (h.ticket (p, t • r) hp (hs.smul t)).equation j)
      evt [hc]
      refine (defect_bend s hc j (p, 0) r).congr ?_
      rw [Studio.D, Studio.K, Studio.W, idle]
      rfl
    · refine pass_bend (n := 1+releaseDeg+releaseDeg) (p := p) (r := r)
        (f := fun y => stress s y (fun j => release s j y) + Red.G s.b + Red.dG s.b (Inlet.cell p))
        ?_ (fun t => hm (p, t • r) hp (hs.smul t))
      evt [hc]
      refine (stress_bend s hc (p, 0) r _).congr ?_
      simp only [Studio.W, idle]
      rfl

end Venue
end

/-! ## Continuous dependence over the macro cube -/

open TopologicalSpace

def tune (τ H : ℝ) (d : Stage) : Studio τ := ⟨d, H⟩

section
variable [Run] [Cut]

structure Promoter (d : ℋ (X 4 → Stage)) (q : ℋ (X 4 → Set Inlet)) : Prop where
  bg {v : ℋ (X 4)} : Ev (v ∈ cube) → Background (d v).b
  family : Mass.Family (fun v => (d v).box) (fun v => (d v).op)
  cont : Ev (ContinuousOn (fun v => (d v).b) cube)
  admits : Admits (fun v => (d v).b.g) q
  banked (v : ℋ (X 4)) : Ev (v ∈ cube) → ∃ a : ℋ Red.Anchor, Red.Banked a (d v).b

variable {P : ℋ Type} [∀ [Cur], TopologicalSpace P] [∀ [Cur], Nonempty P]

lemma Parade.raw_cont {τ : ℝ} {H : ℋ ℝ} {d : ℋ (P → Stage)} {x : ℋ (P → Input)}
    (h : Parade d) (hc : Ev (Continuous x))
    (ht : ∀ p : ℋ P, Ticket (tune τ H (d p)) (x p)) (j : ℋ Channel) :
    Ev (Continuous (fun p => bare (tune τ H (d p)) j (x p))) := by
  have hl : Ev (Continuous (fun p => lowCell τ (x p).1)) :=
    hc.mono fun hc => (lowCell_cont τ).comp hc.fst
  have hs := ht Classical.ofNonempty
  have hj : JCell (fun p => lowCell τ (x p).1) :=
    inputs_joint (hl.mono fun h => h.fst) (hl.mono fun h => h.snd.fst)
      (fun p => varies_split (ht p).feeds hs.split)
  have hi := h.paint_cv hs.width (v := fun p => high τ (x p))
    (hc.mono fun hc => (high_cont τ).comp hc) (fun p => (ht p).high_cost)
  have hb : Ev (∀ i, Continuous (fun p => localBeam (tune τ H (d p)) j (x p) i)) := by
    refine Ev.forall_dep.mpr fun i => ?_
    evt [h.dye_cv i, h.wash_cv low_size hj i, hi i] with hb hlo hhi
    have hd : Sail (fun p => adjust (tune τ H (d p)) i (x p)) := by
      simp only [adjust, tune, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply]
      exact hlo.add hhi
    exact (hb.add hd).emit_cv (hb.loop_cv hd (label i) j steps)
  evt [hb]
  exact mix_cont.comp (continuous_pi hb)

namespace Promoter
variable {d : ℋ (X 4 → Stage)} {q : ℋ (X 4 → Set Inlet)} (h : Promoter d q)
include h

lemma ready {v : ℋ (X 4)} (hv : Ev (v ∈ cube)) :
    Ready (d v) :=
  ⟨h.bg hv, h.family.good hv, h.family.rep hv⟩

lemma parade {v : ℋ (P → X 4)}
    (hv : Ev (∀ p, v p ∈ cube)) (hc : Ev (Continuous v)) :
    Ev (Continuous (fun p => (d (v p)).b.g)) ∧ Parade (fun p => d (v p)) := by
  have hr (p : ℋ P) : Ready (d (v p)) := h.ready (hv.mono fun hv => hv _)
  have hcv : Ev (Continuous (fun p => (d (v p)).b)) := by
    evt [hv, hc, h.cont] with hv hc hd
    exact hd.comp_continuous hc hv
  have hg := hcv.mono fun h => h.fst
  refine ⟨hg, hr, inputs_joint hg (hcv.mono fun h => h.snd.fst)
    (fun p => (hr p).bg.inputs), ?_⟩
  evt [hv, hc, h.family.cont] with hv hc hd
  exact fun i k x hx ξ => (hd i k x hx ξ).comp_continuous hc hv

variable {τ : ℝ} {H : ℋ ℝ}
  (venues : ∀ v : ℋ (X 4), Ev (v ∈ cube) → Venue (tune τ H (d v)) (q v))
include venues

/-- Continuity test. Parameter in P gives point of macro disk,
inlet and extra. Use patch-spool continuity, then parametrix continuity. -/
lemma cv_release {z : ℋ (P → ↥(inletGraph q))} {r : ℋ (P → Met)}
    (hp : Ev (FirstCountableTopology P)) (hz : Ev (Continuous z))
    (hr : Ev (Continuous r)) (hb : ∀ p : ℋ P, Extra (r p)) :
    Ev (∀ j, Continuous (fun p => release (tune τ H (d (z p).1.1)) j ((z p).1.2, r p))) := by
  let v : ℋ (P → X 4) := fun p => (z p).1.1
  let s : ℋ (P → Studio τ) := fun p => tune τ H (d (v p))
  let x : ℋ (P → Input) := fun p => ((z p).1.2, r p)
  have hc : Ev (Continuous v) := hz.mono fun hz => (continuous_subtype_val.comp hz).fst
  have hv : Ev (∀ p, v p ∈ cube) := by evt []; exact fun p => (z p).2.1
  have hvn (p : ℋ P) : Venue (s p) (q (v p)) := venues _ (hv.mono fun hv => hv _)
  have hx : Ev (Continuous x) := by
    evt [hz, hr]
    exact (continuous_subtype_val.comp hz).snd.prodMk hr
  have ht (p : ℋ P) : Ticket (s p) (x p) :=
    (hvn p).ticket _ (Ev.all (z p).property.2) (hb p)
  obtain ⟨hg, parade⟩ := h.parade hv hc
  have hbg (p : ℋ P) := (ht p).ready.bg
  have hK : SolidFam (fun p => (s p).K (x p)) :=
    SolidFam.KOp hbg hg h.family hp hv hc (w := fun p => material (x p))
      (fun p => (ht p).packet_mat) (hx.mono fun h => material_cont.comp h)
  refine Ev.forall_dep.mpr fun j => ?_
  have ha (p : ℋ P) := (ht p).packet_bare j
  have hd (p : ℋ P) := (ht p).solidD.packet (ha p)
  have h₁ := parade.raw_cont hx ht j
  have h₂ : Ev (Continuous fun p => (s p).D (x p) (bare (s p) j (x p))) := by
    evt [continuous_Lop hbg hg ha h₁, hK.cont ha h₁] with hl hk
    exact hl.add hk
  evt [h₁, (hK.pert hbg hg hp steps).cont hd h₂] with h₁ h₃
  -- bare minus correction, then clean
  have cc : Continuous clean :=
    continuous_pi fun y => projection.continuous.comp (continuous_apply y)
  exact cc.comp (h₁.sub h₃)

omit h venues [Run] [Cut] in
lemma cv_wind [Trial] {A : Type} [TopologicalSpace A] (s : A → Studio τ)
    (y : A → Inlet) (r : A → Met) (j : Channel) (a : ℝ) (ha : a ≠ 0)
    (hc : ∀ i, Continuous (fun p =>
      release (s p) j (y p, Poly.node releaseDeg i • a • r p))) :
    Continuous (fun p => vibrate (release (s p) j) (y p, 0) (r p)) := by
  have hsum : Continuous (fun p => ∑ i, slopeWeight (Poly.node releaseDeg) 0 i •
      release (s p) j (y p, Poly.node releaseDeg i • a • r p)) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_const (y := slopeWeight (Poly.node releaseDeg) 0 i)).smul (hc i))
  refine (continuous_const (y := a⁻¹) |>.smul hsum).congr (fun p => ?_)
  have hb := Bend.auto (deg_release (s p) j) (y p, 0) (a • r p)
  exact (congrArg (a⁻¹ • ·) hb.samples.symm).trans (by rw [map_smul, inv_smul_smul₀ ha])

lemma stable : Radiation.Stable q (fun v => radio (tune τ H (d v))) := by
  refine ⟨⟨releaseDeg, ?_⟩, ?_, ?_, ?_⟩
  · evt []
    exact fun _ _ => radio_deg _
  · evt []
    exact fun _ _ => radio_sym _
  · have : ∀ [Cur], Nonempty (↥(inletGraph q)) :=
      fun [_] => ⟨⟨(0, 0), by simp [cube], h.admits.zero _⟩⟩
    have aux (X : Type) [TopologicalSpace X] (hm : MetrizableSpace X) :
        FirstCountableTopology X := inferInstance
    have hp := h.admits.metrizable.mono fun hm => aux _ hm
    evt [h.cv_release venues (z := fun p => p) (r := fun _ => 0) hp (by evt []; exact continuous_id)
      (by evt []; exact continuous_const) (fun _ => Extra.zero)] with he
    exact continuous_pi he
  · intro A _ _ z r hp hc hr
    obtain ⟨a, ha, _, hb⟩ := rescale hr
    have hs : Ev (∀ i j, Continuous (fun p =>
        release (tune τ H (d (z p).1.1)) j ((z p).1.2, Poly.node releaseDeg i • a • r p))) :=
      Ev.forall_finite.mpr fun i => h.cv_release venues hp (hc.mono fun h => h.1)
        (r := fun p => Poly.node releaseDeg i • a • r p)
        (hc.mono fun h => (continuous_const (y := Poly.node releaseDeg i)).smul
          ((continuous_const (y := a)).smul h.2))
        (fun p => (hb p).smul _)
    evt [ha, hs]
    exact fun j => cv_wind (fun p => tune τ H (d (z p).1.1)) (fun p => (z p).1.2)
      r j _ ha (fun i => hs i j)

end Promoter
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
