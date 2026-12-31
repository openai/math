module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Climb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpTail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability

/-!
# The far upgrade: propagation to later cuts

This is the triangular transport argument for CLK W5e.
We show that on bounded intervals of cuts, the Wide bounds suffice
to propagate strong-tier estimates if they hold on the earliest cut.
In particular the boost-2 component of Y times divided Weyl and
the LL Schouten component remain O(1/√Y), and the null second
fundamental form remains bounded.

* The lowest Weyl component is algebraically determined from better
  slices of other fields. All higher Weyl components admit incoming
  transport sourcing from lower and same levels.
* Then ascend in the Schouten components as well. Now the outgoing
  Riccati equation has integrable forcing.
* After bounding the connection coefficients one can run Weyl again,
  and has the strong-tier estimates on all fields. This is convenient
  for interface with the already-proved estimate for the second
  derivative of the metric.

We finish the upgrade (`WinAPI`) by checking also the local regularity
hypotheses for starting on the tail. This uses the Cotton identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

sb_fix_matrix
open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

open scoped FastInstances FastInstances.Elementwise
set_option genSizeOf false
set_option genInjectivity false

namespace Sys.Climb

def sCost (b : ℤ) : ℤ :=
  if 2 ≤ b then 8 else if b = 1 then 6 else if b = 0 then 0 else -16

def wCost (gain : Bool) (b : ℤ) : ℤ :=
  if 2 ≤ b then 24 else if b = 1 then 12 else if b = 0 then (if gain then 4 else 8)
  else if b = -1 then 1 else if b = -2 then 0 else -16

def fee (i : Slot) : ℤ := (i.q true : ℤ) - i.tier true

structure Start (P : Patch) (X : Data) extends Wide P X where
  initial (i : Slot) : ∃ C : ℝ, ∀ ⦃z⦄, P.start.has z →
    cnorm 20 (fun w => state true X w i) z ≤ C * η (z 0) ^ i.tier true

variable {P : Patch} {X : Data} {z : V 4} {n : ℕ} {a : Amp} {gain : Bool} {b : ℤ}

private lemma monoW (gain : Bool) : Monotone (wCost gain) := by
  apply monotone_int_of_le_succ
  intro i
  unfold wCost; omega

private lemma tW (gain : Bool) (hb : -1 ≤ b ∧ b ≤ 2) (r s : ℤ) (hr : -1 ≤ r) (he : r+s = b-1) :
    gCost gain r + wCost gain s ≤ wCost gain b := by
  unfold gCost
  split
  · next h =>
      rcases h with ⟨_, rfl⟩
      apply le_trans (add_le_add_right (monoW false (show s ≤ b - 2 by omega)) 8)
      obtain ⟨l, u⟩ := hb
      interval_cases b <;> decide
  · rw [zero_add]
    exact monoW gain (by omega)

private lemma tS (hb : 0 ≤ b ∧ b ≤ 2) (r s : ℤ) (hr : -1 ≤ r) (he : r+s = b-1) :
    gCost false r + sCost s ≤ sCost b := by
  unfold gCost sCost
  omega

def Sch (P : Patch) (X : Data) (n : ℕ) (a : Amp) (b : ℤ) : Prop :=
  ∀ i j, i.boost + j.boost = b → Band P.area n (sCost b) a (S i j X)

def Waves (P : Patch) (X : Data) (n : ℕ) (a : Amp) (gain : Bool) (b : ℤ) : Prop :=
  ∀ i j k l, boost4 i j k l = b → Band P.area n (wCost gain b) a (W i j k l X)

namespace Start

variable (h : Start P X)
include h

private lemma cdW (hz : P.area.has z) (i j k l) :
    ContDiffAt ℝ (↑(40:ℕ)) (W i j k l X) z := by
  have m : Coord.IsMetricAt 60 X.K z :=
    { (h.phys hz).met with contDiffAt := (h.framed hz).cd }
  have e i := (h.vec i).cd hz
  exact cd_ex.mul (cd_eval4 (T:=dStar X.K)
    ((cd_y.inv (h.phys hz).yn).smul (m.weyl_contDiffAt (by decide)))
    (e i) (e j) (e k) (e l))

omit h in
private lemma factor {Ω : Zone} {u : V 4 → ℝ} (hu : Band Ω n 0 1 u) (i : Slot) :
    Band Ω n 0 1 (i.factor ∘ u) :=
  hu.comp _ (fun _ => i.cd_factor.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)))

private lemma fee_start (i : Slot)
    (cd : ∀ {z}, P.area.has z → ContDiffAt ℝ (↑(20:ℕ)) (i.raw X) z) :
    Band P.start 20 (fee i) 1 (i.raw X) := by
  have l := (h.log.cut (Ω':=P.start) fun hz => hz.1).low (show 20 ≤ 40 by decide)
  have s : Band P.start 20 (-(i.tier true:ℤ)) 1 (fun z => state true X z i) := by
    obtain ⟨C, hc⟩ := h.initial i
    exact Band.simple (fun hz => (((cd_eta (P.start.pos hz)).pow _).mul
      ((factor l i).cd hz)).mul (cd hz.1)) C fun {z} hz => by
        rw [cost, neg_neg, zpow_natCast]; exact hc hz
  have j := (factor l.neg i).coeff ((Band.zpow (-(i.q true:ℤ))).mul s)
  refine (j.up (by unfold fee; omega)).congr fun {_} _ => Eventually.of_forall fun z => ?_
  simp only [state, Function.comp_apply, zpow_neg, zpow_natCast, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ (η_pos _).ne')]
  rw [← mul_assoc, i.factor_mul, one_mul]

variable [CurvatureAPI] [BianchiAPI]

private lemma sch_start (i j) (hb : 0 ≤ i.boost + j.boost) :
    Band P.start 20 (sCost (i.boost + j.boost)) 1 (S i j X) :=
  (h.fee_start (.sch i j) ((h.sch i j).low (by decide)).cd).up (by revert i j; decide)

omit [BianchiAPI] in
private lemma rows {Ω : Zone} (sub : ∀ {z}, Ω.has z → P.area.has z)
    (c : Bool) (hb : if c then -1 ≤ b else b ≤ 1)
    (hr : ∀ r t : Row, r.incoming = c → r.boost + t.boost = b →
      Band Ω n (wCost gain b) a (W r.fst r.snd t.fst t.snd X)) :
    ∀ i j k l, boost4 i j k l = b → Band Ω n (wCost gain b) a (W i j k l X) := by
  rintro i j k l rfl
  by_cases h₁ : i = j
  · subst j
    exact Band.zero.congr fun {_} hz => (h.phys (sub hz)).near.mono fun _ p =>
      (p.W_swap ..).trans (p.W_diag ..)
  by_cases h₂ : k = l
  · subst l
    exact Band.zero.congr fun {_} hz => (h.phys (sub hz)).near.mono fun _ p => p.W_diag ..
  obtain ⟨r, t, s, hc, he, eq⟩ := rep h₁ h₂ hb
  exact ((hr r t hc he).times s).congr fun {_} hz =>
    (h.phys (sub hz)).near.mono fun _ p => eq _ _ p

omit [BianchiAPI] in
private lemma w_start (gain : Bool) :
    ∀ i j k l, boost4 i j k l = b → Band P.start 20 (wCost gain b) 1 (W i j k l X) := by
  refine h.rows (fun hz => hz.1) (decide (b > 0)) (by split <;> simp_all <;> omega) ?_
  rintro r t hc rfl
  refine (h.fee_start (.weyl r t) (fun hz => (h.cdW hz _ _ _ _).of_le (by decide))).up ?_
  revert r t gain; decide

omit h [CurvatureAPI] [BianchiAPI] in
private lemma boost (r t : Row) : boost4 r.fst r.snd t.fst t.snd = r.boost + t.boost :=
  add_assoc _ _ _

omit [CurvatureAPI] [BianchiAPI] in
private lemma offset {q : ℤ} {u v : V 4 → ℝ}
    (bd : Band P.area n q a (fun z => u z - v z)) :
    Band P.area n q a u ↔ Band P.area n q a v := by
  constructor
  · intro b
    exact h.via (b.sub bd) fun z _ => by ring
  · intro b
    exact h.via (bd.add b) fun z _ => by ring

private lemma square (hb : 0 ≤ b ∧ b ≤ 2) (i j) (he : i.boost + j.boost = b) :
    Band P.area 40 (sCost b) 1 (fun z =>
      z 0 * ∑ p, p.sign * S i p.dual X z * S p j X z) := by
  simp only [Finset.mul_sum]
  apply Band.sum
  intro p
  cases p with
  | L =>
    apply h.via Band.zero
    intro z ph
    rw [Idx.dual, ph.S_N]
    ring
  | N =>
    apply h.via Band.zero
    intro z ph
    rw [ph.S_sym .N, ph.S_N]
    ring
  | S d =>
    subst b
    refine (Band.Y.mul (((h.sch i (.S d)).times _).mul (h.sch _ _))).up ?_
    revert i j d
    decide

/-- In the Schouten equation for boost b, meet Weyl at boost b-2.
Costs are organized so all other terms close at this level. -/
private lemma meet (hn : n ≤ 20) (hb : 0 ≤ b ∧ b ≤ 2)
    (s : ∀ c, c ≤ b → Sch P X n a c)
    (i j) (he : i.boost + j.boost = b) :
    Band P.area n (sCost b) a (diff .N (S i j) X) ↔
    Band P.area n (sCost b) a (W .N i .N j X) := by
  have hg : Conn P X n false := fun i j k => (h.gamma i j k).low (by omega)
  have hn' : n ≤ 40 := by omega
  have l : Band P.area n (sCost b) a (corr .N i (S · j) X) :=
    h.correct hn' hg (tS hb) fun p _ hc e =>
      s _ hc _ _ (by rw [p.dual_boost, e, boost3, Idx.boost]; omega)
  have r : Band P.area n (sCost b) a (corr .N j (S i) X) :=
    h.correct hn' hg (tS hb) fun p _ hc e =>
      s _ hc _ _ (by rw [p.dual_boost, e, boost3, Idx.boost]; omega)
  have t := ((h.ilapse.low hn').times ((i.boost+j.boost:ℤ):ℝ)).coeff (s _ le_rfl i j he)
  apply h.offset
  refine h.via (((((h.square hb i j he).low hn').amp.add l).add r).add t) ?_
  intro z ph
  rarith [ph.NS i j]

private lemma sch_low (hn : n ≤ 40) (hb : b ≤ 0) : Sch P X n 1 b := by
  rintro i j rfl
  exact ((h.sch i j).low hn).up (by revert i j; decide)

/-- Lowest Weyl level from the Schouten equation. -/
private lemma lowest (hn : n ≤ 20) (hb : b ≤ -2) : Waves P X n 1 gain b := by
  refine h.rows (fun hz => hz) false (by simp; omega) ?_
  rintro r t _ rfl
  have shape : ∃ i j, r = .ray false i ∧ t = .ray false j := by revert r t; decide
  rcases shape with ⟨i, j, rfl, rfl⟩
  exact (h.meet hn (b:=0) (by decide) (fun c => h.sch_low (by omega))
    (.S i) (.S j) rfl).mp
      (h.tang (by omega) (h.sch_low (by omega) le_rfl _ _ rfl) (by decide))

omit [CurvatureAPI] [BianchiAPI] in
private lemma incoming {J : Type} [Fintype J] {u : J → Field} {q : ℤ}
    (hn : n ≤ 20) (hq : 0 ≤ q)
    (cd : ∀ j {z}, P.area.has z → ContDiffAt ℝ (↑(40:ℕ)) (u j X) z)
    (data : ∀ j, Band P.start 20 q 1 (u j X))
    (src : ∀ d, (∀ j, Band P.area n q d (u j X)) →
      ∀ j, Band P.area n q d (diff .N (u j) X)) :
    ∀ j, Band P.area n q 1 (u j X) := by
  have hn' : n+1 ≤ 40 := by omega
  refine Patch.incoming hq h.speed (h.shift.low (by omega))
    (fun j _ hz => (cd j hz).of_le (by exact_mod_cast hn'))
    (fun j => (data j).low hn) ?_
  intro d hu j
  apply h.via ((h.lapse.low (by omega)).coeff (src d hu j))
  intro z ph
  change D _ _ (T X.K z) = _
  rw [ph.t_eq, D, map_smul]
  rfl

private lemma along (hb : -1 ≤ b ∧ b ≤ 2)
    (hn : n ≤ 40) (g : Conn P X n gain)
    (w : ∀ c, c ≤ b → Waves P X n a gain c)
    (m i j k l) (he : m.boost + boost4 i j k l = b - 1) :
    Band P.area n (wCost gain b) a (diff m (W i j k l) X) ↔
    Band P.area n (wCost gain b) a (DW m i j k l X) := by
  have hm : boost4 i j k l ≤ b := by have := m.boost_range; omega
  have ww := (w _ hm i j k l rfl).up (monoW gain hm)
  have t := ((((h.vec m).app 1).low hn).times
    ((i.boost+j.boost+k.boost+l.boost+1:ℤ):ℝ)).coeff ww
  apply h.offset
  suffices e : Band P.area n (wCost gain b) a (fun z =>
      corr m i (W · j k l) X z + corr m j (W i · k l) X z +
      corr m k (W i j · l) X z + corr m l (W i j k) X z) by
    exact h.via (e.add t) fun z ph => by rarith [ph.dW m i j k l]
  unfold boost4 at he
  refine Band.add (Band.add (Band.add ?_ ?_) ?_) ?_
  all_goals
    refine h.correct hn g (tW gain hb) fun p _ hc e => w _ hc _ _ _ _ ?_
    rw [e, boost4, boost3, p.dual_boost]; omega

/-- One step up in Weyl levels; lose one derivative. -/
private lemma climb (hb : -1 ≤ b ∧ b ≤ 2)
    (hn : n ≤ 20) (g : Conn P X n gain)
    (lo : ∀ c, c < b → Waves P X (n+1) 1 gain c) :
    Waves P X n 1 gain b := by
  have nq : 0 ≤ wCost gain b := by unfold wCost; omega
  have n' : n ≤ 40 := by omega
  let J := {p : Row × Row // p.1.incoming ∧ p.1.boost + p.2.boost = b}
  let u (p : J) := W p.val.1.fst p.val.1.snd p.val.2.fst p.val.2.snd
  have build (d) (hu : ∀ p, Band P.area n (wCost gain b) d (u p X)) :
      Waves P X n d gain b :=
    h.rows (fun hz => hz) true hb.1 fun r t hc he => hu ⟨(r, t), hc, he⟩
  refine build 1 (h.incoming hn nq (fun _ _ hz => h.cdW hz _ _ _ _)
    (fun p => h.w_start gain _ _ _ _ ((boost ..).trans p.property.2)) ?_)
  rintro d hu ⟨⟨r, t⟩, hc, he⟩
  change r.incoming = true at hc
  change r.boost + t.boost = b at he
  have w (c) (hcb : c ≤ b) : Waves P X n d gain c := by
    rcases hcb.eq_or_lt with rfl|hcb
    · exact build d hu
    · exact fun i j k l e => ((lo c hcb i j k l e).low (by omega)).amp
  apply (h.along hb n' g w .N _ _ _ _ (by rw [boost, he, Idx.boost]; omega)).mpr
  have value (c : A) :
      Band P.area n (wCost gain b) d
        (DW (.S c) (r.next c).fst (r.next c).snd t.fst t.snd X) := by
    have e : boost4 (r.next c).fst (r.next c).snd t.fst t.snd = b - 1 := by
      rw [boost, Row.next_boost, hc]
      change _ + (-1:ℤ) + _ = _
      omega
    apply (h.along hb n' g w (.S c) _ _ _ _ (by rw [e, Idx.boost, zero_add])).mp
    exact ((h.tang n' (lo (b-1) (by omega) _ _ _ _ e) (by simp)).up
      (monoW gain (by omega))).amp
  refine h.via (Band.sum fun c => (value c).times (r.coeff c)) fun z ph => ?_
  simpa only [hc, dir, ↓reduceIte] using ph.maxwell r t.fst t.snd

private lemma waves {N : ℕ} (hn : n+4 ≤ N) (hN : N ≤ 20) (g : Conn P X N gain)
    (b : ℤ) : Waves P X n 1 gain b := by
  by_cases high : 2 < b
  · refine h.rows (fun hz => hz) true (by simp; omega) fun r t _ e => ?_
    have r' := r.boost_range
    have t' := t.boost_range
    exfalso; omega
  suffices step : ∀ j n : ℕ, n+j ≤ N →
      ∀ b : ℤ, b ≤ 2 → b+2 ≤ j → Waves P X n 1 gain b from
    step 4 n hn b (by omega) (by omega)
  intro j
  induction j with
  | zero => intro n hn b _ hb; exact h.lowest (by omega) (by omega)
  | succ j ih =>
    intro n hn b hi hb
    by_cases e : b ≤ -2
    · exact h.lowest (by omega) e
    · exact h.climb ⟨by omega, hi⟩ (by omega)
        (fun i j k => (g i j k).low (by omega))
        fun c hc => ih (n+1) (by omega) c (by omega) (by omega)

private lemma first (b : ℤ) : Waves P X 16 1 false b :=
  h.waves (N:=20) (by decide) le_rfl (fun i j k => (h.gamma i j k).low (by decide)) b

/-- Schouten gets the final costs (even with the provisional Weyl costs). -/
private lemma sch_final (b : ℤ) : Sch P X 16 1 b := by
  by_cases high : 2 < b
  · intro i j he
    have hi := i.boost_range
    have hj := j.boost_range
    exfalso; omega
  have step (b : ℤ) (hb : 1 ≤ b ∧ b ≤ 2) (lo : ∀ c, c < b → Sch P X 16 1 c) :
      Sch P X 16 1 b := by
    have nq : 0 ≤ sCost b := by unfold sCost; omega
    let J := {p : Idx × Idx // p.1.boost + p.2.boost = b}
    let u (p : J) := S p.val.1 p.val.2
    have d (p : J) : Band P.start 20 (sCost b) 1 (u p X) :=
      (h.sch_start p.val.1 p.val.2 (by rw [p.property]; omega)).up (by rw [p.property])
    intro i j he
    refine h.incoming (by decide) nq (u:=u)
      (fun p _ hz => (h.sch ..).cd hz) d ?_ ⟨(i, j), he⟩
    intro a hu p
    have s (c) (hc : c ≤ b) : Sch P X 16 a c := by
      intro i j e
      rcases hc.eq_or_lt with rfl|l
      · exact hu ⟨(i, j), e⟩
      · exact (lo _ l i j e).amp
    apply (h.meet (by decide) ⟨by omega, hb.2⟩ s _ _ p.property).mpr
    have e := p.property
    exact ((h.first (b-2) _ _ _ _ (by unfold boost4; rw [Idx.boost]; omega)).up (by
      unfold sCost wCost; omega)).amp
  by_cases hb : b ≤ 0
  · exact h.sch_low (by decide) hb
  apply step b (by omega)
  intro c hc
  by_cases k : c ≤ 0
  · exact h.sch_low (by decide) k
  exact step c (by omega) fun _ _ => h.sch_low (by decide) (by omega)

private lemma riemann (i j k l) : Band P.area 16 8 1 (fun z =>
    Coord.riemannApply X.K z (e i X z) (e j X z) (e k X z) (e l X z)) := by
  have s (i j) : Band P.area 16 8 1 (S i j X) :=
    (h.sch_final _ i j rfl).up (by unfold sCost; omega)
  have w := (h.first _ i j k l rfl).up
    (show wCost false (boost4 i j k l) ≤ 24 by unfold wCost; omega)
  refine h.via ((Band.Y.mul w).add ?_) fun _ p => p.curv ..
  exact ((((s ..).times _).add ((s ..).times _)).sub ((s ..).times _)).sub ((s ..).times _)

/-- Upgrade the connection costs. Curvature has integrable cost 8 now;
in connection-times-connection terms use the integrable cost 8
on one factor and budget for having the other in the linear system. -/
private lemma connection : Conn P X 16 true := by
  let u (p : A × A) := Γ (.S p.1) .L (.S p.2) X
  have get (a) (hu : ∀ p, Band P.area 16 0 a (u p)) :=
    h.recover true (by decide)
      (((Band.Y.mul (h.sch_final _ .L .L rfl)).up (by decide)).amp)
      (fun b c => hu (b, c))
  refine get 1 (Patch.outgoing (fun p _ hz =>
    (((h.gamma ..).low (by decide)).cd hz)) ?_)
  rintro a hu ⟨b, c⟩
  have g i j k : Band P.area 16 8 1 (Γ i j k X) :=
    ((h.gamma ..).low (by decide)).up (by unfold gCost; omega)
  have f i j k : Band P.area 16 0 a (Γ i j k X) :=
    (get a hu i j k).up (by simp [gCost])
  refine h.via ((h.riemann (.S c) .L .L (.S b)).amp.add ?_)
    fun _ ph => ph.LΓ (.S b) .L c (by decide)
  refine Band.sum fun p => Band.times ?_ _
  exact ((((g ..).sub (g ..)).mul (f ..)).add ((g ..).mul (f ..))).sub ((g ..).mul (f ..))

private lemma raw (i) : Band P.area 12 (fee i) 1 (i.raw X) := by
  cases i with
  | weyl r t =>
    exact (h.waves (by decide) (by decide) h.connection _ _ _ _ _ (boost r t)).up
      (by revert r t; decide)
  | sch i j =>
    exact ((h.sch_final _ i j rfl).low (by decide)).up (by revert i j; decide)
  | gamma i j b =>
    exact ((h.connection ..).low (by decide)).up (by revert i j b; decide)
  | frame a b => exact (h.frame ..).low (by decide)
  | co a b => exact (h.cof ..).low (by decide)
  | lapse => exact h.log.low (by decide)
  | shift a => exact (h.shift.app a).low (by decide)

lemma packed (i : Slot) :
    Band P.area 12 (-(i.tier true:ℤ)) 1 (fun z => state true X z i) := by
  have z := Band.zpow (Ω:=P.area) (k:=12) (i.q true)
  simp only [zpow_natCast] at z
  exact ((z.mul (factor (h.log.low (by decide)) i)).mul (h.raw i)).up
    (by unfold fee; omega)

variable {src : Input → State}

private lemma twice (o : (profile true src).RegularOutput true (packing true)) :
    Band P.area 10 8 1 (pd 0 (pd 0 X.K)) := by
  let sharp := (profile true src).sharp (state true X)
  have sharp_ok : Band P.area 12 0 1 sharp := by
    refine Band.pi fun i =>
      (((Band.zpow (-(i.tier true:ℤ))).mul (h.packed i)).up (by omega)).congr fun {_} _ =>
        Eventually.of_forall fun _ => ?_
    dsimp only
    rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    rfl
  have eta : Band P.area 11 0 1 (fun z => η (z 0)) := by
    simpa only [zpow_one] using (Band.zpow 1).up (show (-1:ℤ) ≤ 0 by decide)
  obtain ⟨u, hu, eq⟩ := o
  let v s := (u s).2.2.2.2.2.2.2
  have hv : ContDiff ℝ (↑(11:ℕ)) v :=
    hu.snd.snd.snd.snd.snd.snd.snd.of_le (by decide)
  have result := (eta.pair ((sharp_ok.low (by decide)).pair sharp_ok.euler)).comp v
    (fun _ => hv.contDiffAt)
  apply h.via (((Band.zpow (-8)).smul result).low (by decide))
  intro z ph
  have ev := eq X.K X.E z ph.pos ph.framed
  have ee : v (η (z 0), sharp z, z 0 • pd 0 sharp z) =
      η (z 0) ^ 8 • pd 0 (pd 0 X.K) z :=
    congrArg (fun w => w.2.2.2.2.2.2.2) ev
  rw [ee, zpow_neg, zpow_ofNat, inv_smul_smul₀ (pow_ne_zero _ (η_pos _).ne')]

theorem result (o : (profile true src).RegularOutput true (packing true)) :
    ∃ C : ℝ, ∀ ⦃z⦄, P.area.has z → jnorm 2 X.K z ≤ C * cost 8 z := by
  have m := (h.met.low (show 11+1 ≤ 40 by decide)).up (show (0:ℤ) ≤ 8 by decide)
  have d (i) : Band P.area 11 8 1 (pd i X.K) :=
    Fin.cases (h.Ymet.low (by decide)) (m.tangent) i
  have dd (i j) : Band P.area 10 8 1 (pd i (pd j X.K)) := by
    induction i using Fin.cases with
    | succ i => exact (d j).tangent i
    | zero =>
      induction j using Fin.cases with
      | zero => exact h.twice o
      | succ j =>
        exact h.via ((d 0).tangent j) fun _ ph =>
          pd_comm ph.m2.contDiffAt ..
  have bd (w : Est.words I 2) : Band P.area 10 8 1 (pds w.val X.K) := by
    rcases w with ⟨(_|⟨i, _|⟨j, _|⟨_, _⟩⟩⟩), hw⟩
    · exact m.low (by decide)
    · exact (d i).low (by decide)
    · exact dd ..
    · simp at hw
  obtain ⟨C, -, hc⟩ := Band.uniform bd
  refine ⟨_, fun {z} hz => (Est.jnorm_le_of_pds
    ((h.phys hz).m2.contDiffAt) (M:=C*cost 8 z) ?_).trans (mul_assoc ..).ge⟩
  intro w hw
  apply le_trans (norm_le_cnorm 10 _ (P.area.pos hz))
  simpa [show (1:Amp) z = 1 from rfl] using hc ⟨w, Est.mem_words.mpr hw⟩ hz

end Start

/-! ## From local propagation to strip upgrade -/

private def RegularMetric (K : V 4 → M) (z : V 4) :=
  Shape (K z) (z 0) ∧ ContDiffAt ℝ 60 K z

open Coord.CurvatureFn in
private lemma reg_sch {K} (h : RegularMetric K z) :
    ContDiffAt ℝ (↑(40:ℕ)) (Coord.schouten K) z := by
  have hd := h.1.lorentz.det_ne
  refine ((cd_schouten (p:=j2 K z) hd).comp z
    (cd_j2 (h.2.of_le (by decide)))).congr_of_eventuallyEq ?_
  filter_upwards [h.2.eventually (by decide),
    h.2.matrix_det.continuousAt.eventually_ne hd] with w cw dw
  exact (schouten_j2 (cw.of_le (by decide)) dw).symm

private lemma compact_metric {T lo hi G : ℝ} {K}
    (reg : ∀ z ∈ box T lo hi 0 G, RegularMetric K z)
    (vanish : ∀ z ∈ box T lo hi 0 G, z 0 = 0 → bsh (K z) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ box T lo hi 0 G, z 0 < δ → ‖bsh (K z)‖ ≤ drift T (z 1) / 8 := by
  rcases (box T lo hi 0 G).eq_empty_or_nonempty with e|ne
  · rw [e]; exact ⟨1, zero_lt_one, fun _ hf => hf.elim⟩
  let test (z : V 4) := max (z 0) (drift T (z 1) / 8 - ‖bsh (K z)‖)
  have c : Continuous (fun z : V 4 => drift T (z 1)) :=
    (((continuous_apply _).sub continuous_const).div_const _).rexp.div_const _
  obtain ⟨z, hz, hmin⟩ := (compact_box ..).exists_isMinOn ne (f:=test) fun z hz =>
    ContinuousAt.continuousWithinAt
      (((continuous_apply 0).continuousAt).max ((c.continuousAt.div_const 8).sub
      (cd_b (reg z hz).2 (reg z hz).1.posDef.det_ne).continuousAt.norm))
  have pos : 0 < test z := by
    rcases hz.1.1.eq_or_lt with h|h
    · apply lt_max_of_lt_right; rw [vanish z hz h.symm, norm_zero, sub_zero]
      exact div_pos (drift_pos ..) (by norm_num)
    · exact lt_max_of_lt_left h
  refine ⟨_, pos, fun w hw h => ?_⟩
  exact sub_nonneg.mp (pos.le.trans ((le_max_iff.mp (hmin hw)).resolve_left h.not_ge))

private lemma wt_le {T ε t : ℝ} (hs : ε * wt false T ≤ 1/20) :
    ε * wt false t ≤ drift T t / 10 := by
  have e : wt false t = wt false T * (2 * drift T t) := by
    simp only [wt, rate, drift]
    norm_num
    rw [show t/2 = T/2 + (t-T)/2 by ring, Real.exp_add]
    ring
  rw [e]
  rarith [mul_le_mul_of_nonneg_right hs (drift_pos T t).le]

private lemma near_regular {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {K₀ K : V 4 → M} {k : ℕ} {ε : ℝ}
    (ht : P.hi ≤ P.endT) (hk : 40 ≤ k) (hs : ε * wt false P.endT ≤ 1/20)
    (ref0 : ∀ z ∈ box P.endT P.lo P.hi 0 P.top, RegularMetric K₀ z)
    (reg : ∀ {z}, P.area.has z → RegularMetric K z)
    (u : (V 4 → M) → V 4 → R) (q : ℕ)
    (cd : ∀ {m z}, RegularMetric m z → ContDiffAt ℝ (↑(40:ℕ)) (u m) z)
    (err : ∀ ⦃z⦄, P.area.has z →
      η (z 0)^q * cnorm k (u K - u K₀) z ≤ ε * wt false (z 1)) :
    Band P.area 40 q 1 (u K) := by
  have sub {z} (hz : P.area.has z) :
      z ∈ box P.endT P.lo P.hi 0 P.top := ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have c0 {z} (hz : P.area.has z) := cd (ref0 z (sub hz))
  obtain ⟨D, hd⟩ := (compact_box ..).bddAbove_image
    (fun z hz => (cd (ref0 z hz)).continuousAt_jnorm.continuousWithinAt)
  have r0 : Band P.area 40 0 1 (u K₀) :=
    Band.bounded c0 _ fun {z} hz =>
      (cnorm_le_jnorm hz.1.1 hz.1.2 (c0 hz)).trans
        (mul_le_mul_of_nonneg_left (hd ⟨z, sub hz, rfl⟩) (zoomFee_pos ..).le)
  have e : Band P.area 40 q 1 (u K - u K₀) := by
    refine Band.simple (fun hz => (cd (reg hz)).sub (c0 hz)) 1 fun {z} hz => ?_
    apply le_trans (cnorm_mono hk)
    rw [one_mul, cost, zpow_neg, zpow_natCast, ← one_div,
      le_div_iff₀' (pow_pos (η_pos _) _)]
    have hz' := hz.2.1.2.trans ht
    apply le_trans ((err hz).trans (wt_le hs))
    have := Real.exp_le_one_iff.mpr (show (z 1-P.endT)/2 ≤ 0 by rarith [hz'])
    rw [drift]; rarith [this]
  exact (e.add (r0.up (by positivity))).congr fun {_} _ => Eventually.of_forall fun _ =>
    (sub_add_cancel ..).symm

private lemma wide {ε : ℝ} {K₀ : V 4 → M} {k : ℕ}
    (ht : P.hi ≤ P.endT) (hk : 40 ≤ k) (hs : ε * wt false P.endT ≤ 1/20)
    (ref0 : ∀ z ∈ box P.endT P.lo P.hi 0 P.top, RegularMetric K₀ z)
    (shift : ∀ {z}, P.area.has z → ‖bsh (K₀ z)‖ ≤ drift P.endT (z 1) / 8)
    (frame : ∀ {z}, P.area.has z → Framed 60 X.K X.E z)
    (err : ∀ ⦃z⦄, P.area.has z → FarError k K₀ X.K z (ε * wt false (z 1)))
    {C : ℝ} (hc : 0 < C) (sky : ∀ {z}, P.area.has z → SkyEstAt k X.K z C) :
    Wide P X := by
  have reg {z} (hz : P.area.has z) : RegularMetric X.K z :=
    ⟨(frame hz).shape.self_of_nhds, (frame hz).cd⟩
  refine
    { framed := frame
      speed := ?_
      lower := ⟨_, inv_pos.mpr hc, fun {_} hz => ⟨(sky hz).lapse, (sky hz).det⟩⟩
      met := near_regular ht hk hs ref0 reg id 0 (fun h => h.2.of_le (by decide))
        (fun {_} hz => by rw [pow_zero, one_mul]; exact (err hz).jet)
      Ymet := near_regular ht hk hs ref0 reg (pd 0) 8 (fun h => h.2.pd _ (by decide))
        (fun {_} hz => by rw [η_pow_eight hz.1.1]; exact (err hz).normal)
      YY := near_regular ht hk hs ref0 reg Syy 24
        (fun h => (reg_sch h).matrix_elem 0 0) (fun {_} hz => by
          rw [show 24=16+8 from rfl, pow_add, η_pow hz.1.1, η_pow_eight hz.1.1]
          exact (err hz).yy)
      YA := near_regular ht hk hs ref0 reg Sya 9
        (fun h => contDiffAt_pi.mpr fun _ => (reg_sch h).matrix_elem _ _)
        (fun {_} hz => (err hz).ya)
      AA := near_regular ht hk hs ref0 reg Saa 0
        (fun h => cd_σ (reg_sch h))
        (fun {_} hz => by rw [pow_zero, one_mul]; exact (err hz).aa) }
  intro z hz
  apply le_trans (norm_le_norm_sub_add _ (bsh (K₀ z)))
  apply le_trans (add_le_add ((norm_le_cnorm k (bsh ∘ X.K - bsh ∘ K₀) hz.1.1).trans
    ((err hz).shift.trans (wt_le hs))) (shift hz))
  rarith [drift_pos P.endT (z 1)]

private lemma factor_angle (a : V 2) (h : 1 ≤ sph.factor a) : ‖a‖ ≤ 1 := by
  apply (norm_le_rad _).trans
  rw [sph.factor, le_div_iff₀ (sph.one_add_dot_pos _)] at h
  nlinarith [rad_sq a, rad_nonneg a]

variable {src : Input → State}
  {j k : ℕ} {T₀ T G Ymax ε C : ℝ} {href hgate h : V 4 → M}
  [CurvatureAPI] [BianchiAPI]

private lemma major (o : (profile true src).RegularOutput true (packing true))
    (hj : 100 ≤ j) (hk : 100 ≤ k) (hg : G ≤ 1) (hg' : G < Ymax) (ht : T ≤ T₀)
    (hr : Ref j href Ymax T₀)
    (hs : ε * wt false T ≤ 1/20)
    (hw : FarOutput k false href hgate h G T ε C)
    (b : Bool) (hb : Model.SharpTail (profile true src) (packing true) (localMetric b h) G T)
    (z₀ : V 4) (hy : z₀ 0 = 0) (hz : z₀ 1 < T) :
    ∃ D : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ w : V 4, 0 < w 0 → w 0 = z 0 → w 1 = z 1 →
      1 ≤ sph.factor (sp (sp w)) →
      jnorm 2 (localMetric b h) w ≤ D * cost 8 w := by
  obtain ⟨E, hE, r, -, D, -, est⟩ := hb
  obtain ⟨lo, h₁⟩ := exists_lt (min r (z₀ 1))
  obtain ⟨hi, h₂, h₃⟩ := exists_between hz
  let K₀ := localMetric b href
  have reg (z) (hz : z ∈ box T lo hi 0 G) : RegularMetric K₀ z := by
    have y : stereo b z 0 ∈ Ico 0 Ymax := ⟨hz.1.1, hz.1.2.trans_lt hg'⟩
    have t' : t (stereo b z) < T₀ := by
      rw [t_stereo]
      exact hz.2.1.2.trans_lt (h₃.trans_le ht)
    exact ⟨dn_iff_shape.mp (hr.dn _ (sp_stereo_ne_zero _ _) y t'),
      cd_localMetric ((hr.cd _ (sp_stereo_ne_zero _ _) y t').of_le
        (by exact_mod_cast (show 60 ≤ j by omega)))⟩
  obtain ⟨_, _, hbound⟩ := hr.bounds
  obtain ⟨δ, hδ, small⟩ := compact_metric reg fun z hz =>
    (hbound b z ⟨hz.1.1, hz.1.2.trans_lt hg'⟩ (hz.2.1.2.trans_lt (h₃.trans_le ht))
      ((angle_lt hz.2.2).trans (by norm_num))).shift
  obtain ⟨top, pt, tp⟩ := exists_between (lt_min hw.sky.G_pos hδ)
  obtain ⟨tg, td⟩ := lt_min_iff.mp tp
  let P : Patch := ⟨T, lo, hi, top, pt, tg.le.trans hg⟩
  let X : Data := ⟨localMetric b h, E⟩
  have yoo {z} (h : P.area.has z) : z 0 ∈ Ioo 0 G := ⟨h.1.1, h.1.2.trans_lt tg⟩
  have yoc {z} (h : P.area.has z) : z 0 ∈ Ioc 0 G := Ioo_subset_Ioc_self (yoo h)
  have tlt {z} (h : P.area.has z) : z 1 < T := h.2.1.2.trans_lt h₃
  have seed : Start P X := by
    refine ⟨wide h₃.le (by omega) hs (K₀:=K₀)
      (fun z h => reg z ⟨⟨h.1.1, h.1.2.trans tg.le⟩, h.2⟩)
      (fun h => small _ ⟨Ioc_subset_Icc_self (yoc h), h.2⟩ (h.1.2.trans_lt td))
      (fun h => hE _ (yoc h) (tlt h) (angle_lt h.2.2))
      (fun {_} h => hw.error b _ (yoc h) (tlt h) (angle_lt h.2.2))
      hw.sky.C_pos
      (fun h => hw.sky.bounds b _ (yoo h) (tlt h) (angle_lt h.2.2)), ?_⟩
    exact fun i => ⟨D, fun {_} h => est _ (yoc h.1)
      (h.2.le.trans_lt (lt_min_iff.mp h₁).1) (angle_lt h.1.2.2) i⟩
  obtain ⟨B, hB⟩ := seed.result o
  use B
  filter_upwards [(continuous_apply 1).continuousAt
    (Icc_mem_nhds (lt_min_iff.mp h₁).2 h₂),
    (continuous_apply 0).continuousAt (ge_mem_nhds (hy.trans_lt pt))]
    with z ht hy w hw ew et angle
  have hw' : w 1 ∈ Icc lo hi := by rw [et]; exact ht
  apply hB
  refine ⟨⟨hw, ew.le.trans hy⟩, hw', ?_⟩
  have : Real.exp ((w 1 - T)/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rarith [hw'.2, h₃])
  change cap T w ≤ 2
  rw [cap, drift]
  rarith [factor_angle _ angle, this]

theorem win_of [Model.TailAPI]
    (good : (profile true src).Good true)
    (pack : (profile true src).Supports (packing true))
    (soft : (profile true src).Soft (packing true))
    (o : (profile true src).RegularOutput true (packing true)) :
    WinAPI := by
  constructor
  filter_upwards [Model.TailAPI.step good pack soft, Ioc_mem_nhdsGT zero_lt_one]
    with G step hg F href hgate h j k Ymax T₀ T ε C reg tests gate hj hk hg' ht hr _ hs hw
  have tail := step reg tests gate (T:=T) fun x hx hy ht => by
    have hv := hw.vac x hx hy ht
    exact ⟨hv.cd.of_le (by exact_mod_cast (show 100 ≤ k+5 by omega)), hv.dn, hv.vacuum⟩
  intro b s a htime ha
  let z₀ : V 4 := tx 0 (tx s a)
  choose B bd using fun b' => major o hj hk hg.2 hg' ht hr hs hw b' (tail b') z₀ rfl htime
  obtain ⟨D, hD⟩ := Finite.exists_le B
  obtain ⟨L, hL, compare⟩ := estimate_from_major 2 2
  use L * D
  have hz₀ : ‖sp (sp z₀)‖ < 2 := by simpa [z₀] using ha
  have hy₀ : z₀ 0 < G := hg.1
  have ht₀ : z₀ 1 < T := htime
  filter_upwards [eventually_all.mpr bd, (continuous_sp.comp continuous_sp).norm.continuousAt
    (ge_mem_nhds hz₀), (continuous_apply _).continuousAt (ge_mem_nhds hy₀),
    (continuous_apply _).continuousAt (gt_mem_nhds ht₀)]
    with z bd' ha' hy ht' hz
  obtain ⟨b', w, -, ey, et, hangle, hcmp⟩ := compare b z ha'
  have hh := (hw.vac _ (sp_stereo_ne_zero b z) ⟨hz, hy⟩ (by rw [t_stereo]; exact ht')).cd
  have hw' := (bd' b' w (hz.trans_eq ey.symm) ey et hangle).trans
    (mul_le_mul_of_nonneg_right (hD _) (cost_pos ..).le)
  rw [cost, ey, zpow_neg, zpow_ofNat, η_pow_eight hz] at hw'
  have v := (hcmp (hh.of_le (by exact_mod_cast (show 2 ≤ k+5 by omega)))).trans
    (mul_le_mul_of_nonneg_left hw' hL.le)
  rw [← mul_assoc, ← div_eq_mul_inv] at v
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hz)).mp
    (((fderiv_le_jnorm (le_refl 1)).trans jnorm_fderiv_le).trans v)

end Sys.Climb

/-! ## Regularity of the strong system inputs, using Cotton -/

namespace Sys.Breeze
open scoped TensorRing.Gen

open Coord Coord.CurvatureFn

def Good (s : SoftJet) := Shape s.2.1.1 s.1

def inp (s : SoftJet) : Inputs :=
  (s.1, s.2.1.1, s.2.2.2.1,
    CurvatureFn.christ (lower s.2.1), s.2.2.2.2,
    CurvatureFn.weyl s.2.1, CurvatureFn.schouten s.2.1)

variable {s : SoftJet} {X : Data} {z : V 4}

lemma jet : ContDiffAt ℝ ∞ (fun s : SoftJet => s.2.1) s := contDiffAt_id.snd.fst

lemma Good.det (h : Good s) : (s.2.1.1).det ≠ 0 := Shape.lorentz h |>.det_ne

lemma liftjet {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] {f : J2 4 → R}
    (hf : ContDiffAt ℝ ∞ f s.2.1) : ContDiffAt ℝ ∞ (fun s : SoftJet => f s.2.1) s :=
  hf.fun_comp (f:=fun s : SoftJet => s.2.1) s jet

lemma cd_inp (h : Good s) : ContDiffAt ℝ ∞ inp s := by
  have ch := liftjet (s:=s) ((cd_christ (r:=lower s.2.1) h.det).fun_comp (f:=lower)
    s.2.1 cd_lower.contDiffAt)
  have w := liftjet (s:=s) (cd_weyl h.det)
  have sc := liftjet (s:=s) (cd_schouten h.det)
  exact contDiffAt_id.fst.prodMk (jet.fst.prodMk (contDiffAt_id.snd.snd.snd.fst.prodMk
    (ch.prodMk (contDiffAt_id.snd.snd.snd.snd.prodMk (w.prodMk sc)))))

def softX (X : Data) (z : V 4) := softJet X.K X.E z

lemma inp_X (hc : ContDiffAt ℝ 2 X.K z) (hd : (X.K z).det ≠ 0) :
    inp (softX X z) = Seed.jet X z := by
  dsimp only [inp, softX, softJet]
  rw [weyl_j2 hc hd, schouten_j2 hc hd]
  rfl

lemma inp_phys (h : Physical X z) : inp (softX X z) = Seed.jet X z :=
  inp_X h.m2.contDiffAt h.m2.det_ne

lemma inp_boundary (h : RegularBoundary X.K X.E z) : inp (softX X z) = Seed.jet X z :=
  inp_X (h.cd.of_le (by decide))
    ((h.shape.self_of_nhds h.boundary).1.lorentz.det_ne)

def nabS (i j k : I) (s : SoftJet) :=
  fderiv ℝ CurvatureFn.schouten s.2.1 (s.2.2.1 i) j k -
    ∑ p, (Seed.connection (inp s) p i j * Seed.sch (inp s) p k +
      Seed.connection (inp s) p i k * Seed.sch (inp s) j p)

lemma nabla_eq (h : Physical X z) (i j k) :
    nabS i j k (softX X z) = nabla X.K (Coord.schouten X.K) z i j k := by
  have germ : Coord.schouten X.K =ᶠ[𝓝 z] CurvatureFn.schouten ∘ j2 X.K :=
    h.near.mono fun _ hw => (schouten_j2 hw.m2.contDiffAt hw.m2.det_ne).symm
  have ds := (cd_schouten (p:=j2 X.K z) (k:=1) h.m2.det_ne).differentiableAt one_ne_zero
  have dj := (cd_j2 (k:=1) h.m3.contDiffAt).differentiableAt one_ne_zero
  rw [nabS, inp_phys h, nabla, germ.pd_eq, pd_comp ds dj]
  rfl

lemma cd_nab (h : Good s) (i j k) : ContDiffAt ℝ ∞ (nabS i j k) s := by
  have f := liftjet (s:=s) ((cd_schouten (k:=∞) h.det).fderiv_right le_rfl)
  have d := (cd_inp h).snd.snd.snd
  have c := cd3.mp d.fst
  have v := d.snd.snd.snd
  have dj : ContDiffAt ℝ ∞ (fun s : SoftJet => s.2.2.1 i) s :=
    contDiffAt_pi.mp contDiffAt_id.snd.snd.fst _
  exact ((f.clm_apply dj).matrix_elem j k).sub (ContDiffAt.sum fun p _ =>
    ((c p i j).mul (v.matrix_elem p k)).add ((c p i k).mul (v.matrix_elem j p)))

lemma cd_vec (h : Good s) (i) :
    ContDiffAt ℝ ∞ (fun s => Seed.vec i (inp s)) s :=
  cd_basis contDiffAt_id.fst jet.fst contDiffAt_id.snd.snd.snd.fst
    (Shape.posDef h).det_ne (Shape.f_pos h).ne' _

def SoftW (i j k l : Idx) : Prop :=
  ∃ u : SoftJet → ℝ, (∀ s, Good s → ContDiffAt ℝ ∞ u s) ∧
    ∀ X z, Physical X z → W i j k l X z = u (softX X z)

variable [CurvatureAPI] [BianchiAPI]

lemma soft_N (j k l) : SoftW .N j k l := by
  refine ⟨fun s => ∑ b, ∑ c, ∑ d, (nabS c b d s - nabS d b c s) *
    Seed.vec j (inp s) b * Seed.vec k (inp s) c * Seed.vec l (inp s) d,
    fun s h => ?_, ?_⟩
  · have v i := contDiffAt_pi.mp (cd_vec h i)
    exact ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
      ((((cd_nab h c b d).sub (cd_nab h d b c)).mul (v j b)).mul (v k c)).mul (v l d)
  · intro X z p
    have v i : Seed.vec i (inp (softX X z)) = e i X z := by rw [inp_phys p]; rfl
    have eq := p.einstein.cotton_divided p.yn (W:=dStar X.K z) rfl
    rw [p.grad] at eq
    unfold cotton at eq
    simp only [nabla_eq p, v, eq, Pi.smul_apply, W, e_N, eval4]
    tensor_ring!

section
omit [BianchiAPI]
variable {i j k l : Idx}

lemma SoftW.left (h : SoftW i j k l) : SoftW j i k l := by
  obtain ⟨u, c, e⟩ := h
  exact ⟨-u, fun s g => (c s g).neg, fun X z p => (p.W_left ..).trans
    (congrArg Neg.neg (e X z p))⟩

lemma SoftW.flip (h : SoftW i j k l) : SoftW k l i j := by
  obtain ⟨u, c, e⟩ := h
  exact ⟨u, c, fun X z p => (p.W_swap ..).trans (e X z p)⟩

lemma SoftW.right (h : SoftW i j k l) : SoftW i j l k := h.flip.left.flip

omit [CurvatureAPI] in
lemma trace (p : Physical X z) (j l) :
    ∑ i : Idx, i.sign * W i j i.dual l X z = 0 := by
  have inv a b := (p.inv_eq a b).symm
  simp only [W, dStar, eval4, Pi.smul_apply]
  tensor_ring! [inv, p.m2.trace_weyl]

end

lemma area (a b : A) (hab : a ≠ b) (l : Idx) :
    SoftW (.S a) (.S b) (.S a) l := by
  obtain ⟨u, c, e⟩ := soft_N (.S b) .L l
  obtain ⟨v, d, f⟩ := (soft_N l .L (.S b)).flip
  refine ⟨u + v, fun s g => (c s g).add (d s g), fun X z p => ?_⟩
  rw [Pi.add_apply, ← e X z p, ← f X z p]
  have t := trace p (.S b) l
  have diag : W (.S b) (.S b) (.S b) l X z = 0 :=
    (p.W_swap ..).trans (p.W_diag ..)
  rw [Idx.sum] at t
  simp only [Idx.dual, Idx.sign, one_mul, Fin.sum_univ_two] at t
  rcases show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) from (by decide : ∀ a b : A, a ≠ b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) a b hab with
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> rarith [diag, t]

lemma area_screen (a : A) (l) : SoftW (.S 0) (.S 1) (.S a) l := by
  fin_cases a
  · exact area 0 1 (by decide) l
  · exact (area 1 0 (by decide) l).left

lemma rho (c : Bool) (k l) : SoftW (Row.rho c).fst (Row.rho c).snd k l := by
  cases c
  · exact soft_N ..
  · exact (soft_N ..).left

lemma row_left (r t : Row) (hb : r.boost ≤ 0) :
    SoftW r.fst r.snd t.fst t.snd := by
  match r with
  | .ray false _ => exact soft_N ..
  | .ray true _ => change (1 : ℤ) ≤ 0 at hb; omega
  | .rho c => exact rho ..
  | .phi _ =>
    cases t with
    | ray => exact (area_screen ..).right
    | rho => exact (rho ..).flip
    | phi => exact area_screen ..

lemma row (r t : Row) (hb : r.boost + t.boost ≠ 2) :
    SoftW r.fst r.snd t.fst t.snd := by
  by_cases hr : r.boost ≤ 0
  · exact row_left r t hr
  · exact (row_left t r (by revert r t; decide)).flip

lemma smooth_raw (i : Slot) (hi : i.refPow true < i.tier true + 16) :
    ∃ u : SoftJet → ℝ, (∀ s, Good s → ContDiffAt ℝ ∞ u s) ∧
      ∀ X z, Physical X z → i.raw X z = u (softX X z) := by
  by_cases w : i.wave = false
  · refine ⟨Seed.value i ∘ inp, fun s h => (Seed.cd_value i (inp s)
      (Shape.posDef h).det_ne (Shape.f_pos h)).comp s (cd_inp h), fun X z p => ?_⟩
    rw [Function.comp_apply, inp_phys p, Seed.value_reg p.dE i w]
  · cases i with
    | weyl r t => exact row r t (by revert r t; decide)
    | _ => exact (w rfl).elim

lemma soft (src : Input → State) : (profile true src).Soft (packing true) := by
  intro i
  rcases lt_or_ge (i.refPow true) (i.tier true + 16) with hi|hi
  · obtain ⟨u, c, e⟩ := smooth_raw i hi
    let val (s : SoftJet) := Real.log (f s.2.1.1)
    have le : i.refPow true ≤ i.q true := by
      unfold Slot.refPow at hi ⊢
      have := i.tier_le_q true
      split_ifs at hi ⊢ <;> omega
    refine ⟨_, fun s => i.factor (val s) * u s, i.tier_le_q true,
      fun s h => ?_, fun K E z hz hh => ?_, .inl le⟩
    · have cv : ContDiffAt ℝ ∞ val s := (cd_f jet.fst).log h.f_pos.ne'
      exact (i.cd_factor.contDiffAt.comp s cv).mul (c s h)
    · rw [packing, state, mul_assoc, e _ _ (Physical.mk' hz hh)]
      rfl
  · let a := i.refPow true - 16
    have ge : i.tier true ≤ a := by dsimp [a]; omega
    have eq : i.refPow true = a + 16 := by dsimp [a]; omega
    refine ⟨a, Seed.num i ∘ inp, ge,
      fun s h => (Seed.cd_num i (inp s) h.posDef.det_ne h.f_pos).comp s (cd_inp h),
      fun K E z hz hh => ?_, .inr ⟨eq.le, fun K E z hh => ?_⟩⟩
    · have p : Physical ⟨K, E⟩ z := Physical.mk' hz hh
      rw [packing, Seed.num_eq p, eq, pow_add, η_pow hz]
      rw [show softJet K E z = softX ⟨K, E⟩ z from rfl, Function.comp_apply, inp_phys p]
      rw [div_eq_iff hz.ne']
      ring
    · rw [show softJet K E z = softX ⟨K, E⟩ z from rfl, Function.comp_apply,
        inp_boundary hh, Seed.num_zero hh]

end Sys.Breeze

open Sys

public theorem makeWin [CurvatureAPI] [BianchiAPI] [Model.TailAPI] : WinAPI := by
  obtain ⟨s, h, g⟩ := exists_profile true
  exact Climb.win_of g (supports h) (Breeze.soft s) (regular_output true s)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.makeWin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
