module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicFold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# The thin antenna (Logic.3)

Each antenna specializes the product circuit of Fold. Its inputs: the
base signals of Pencil. Its output lights a thin strip of labels.

* `signal`: Correct the product to retain localization on the entire
  large LF ball. Subtract the same product applied to the changes
  from nominal (so conceptually the remaining terms always have a
  nominal factor). Needn't actually transmit the correction; it's
  affordable on the smaller ball.
* `aerial`: For the central calculation extract an antenna profile
  with literal strip support (subpower window in the thin coordinate
  `arg`) and calibrated by the unit-mass Gaussian there.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Dominance EvRW

open Scale
open Ep (K)
open scoped Relay

variable [Epoch]

theorem Flight.sub {E : Mode} {T : Trail E} {d : ℝ} {s : ℋ Socket} {z : ℋ (X 3)}
    {x y : ℋ (ℝ → Profile)}
    (h : Flight T d s z x) (h' : Flight T d s z y) :
    Flight T d s z (x-y) :=
  ⟨fun t ht => (h.ball t ht).sub (h'.ball t ht), fun p => (h.travels p).sub (h'.travels p)⟩

namespace Thin
section
variable [Cur] (m : Thin)

/-- Central color, via the fold. -/
def pattern : Scalar := m.fold.mask N * ∏ i ∈ Finset.range N, m.color i

/-- Fresh base input arriving when the Fold starts. -/
def fresh (f : LF) (k : ℤ) (i : ℕ) : Profile := m.spark i f (k-δ)

def change (f : LF) (k : ℤ) (i : ℕ) : Profile := m.fresh f k i - m.fresh 0 k i

/-- Pared signal when starting the fold at epoch k. The correction
term uses the **same LF within the product circuit**, not nominal. -/
def signal (f : LF) (k : ℤ) : Profile :=
  m.fold.eval N f k (m.fresh f k) - m.fold.eval N f k (m.change f k)

end

namespace Live
open scoped Price
variable {E : Mode} {A : Audience} {m : ℋ Thin} (H : Live A E m)
include H

variable [Ladder] [Shop] {f : ℋ LF}

theorem product : Fold.Good A E m.fold N :=
  Fold.good H.staged.right n_pos

private theorem pure_change (hf : GoodLF E f) (k : ℋ ℤ) (i : ℕ) (hi : i < N) :
    Pure E E.d ⟨m.port i, unit⟩ (m.change f k i) 0 := by
  have t := (H.spark_pure hi hf (k-δ)).sub (H.spark_pure hi (.zero E) (k-δ))
  simp only [sub_self] at t
  exact t

private theorem pure_pattern (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d ⟨m.dst, unit⟩ (m.signal f k) m.pattern := by
  have a := H.product.pure hf k (x := m.fresh f k) (φ := m.color)
    (fun i hi => H.spark_pure hi hf (k-δ))
  have b := H.product.pure hf k (φ := fun _ => 0) (H.pure_change hf k)
  have p := a.sub b
  have e : (∏ _ ∈ Finset.range N, (0 : Scalar)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr n_pos) rfl
  simp only [e, mul_zero, sub_zero] at p
  exact p

theorem ball (hf : GoodLF E f) (k : ℋ ℤ) :
    Ball E E.d m.dst (m.signal f k) :=
  (H.pure_pattern hf k).ball

/-- Flights parallel to strip. Apply Fold rule to both terms;
the nominal ingredients just need a flight over zero LF. -/
theorem flight {T : Trail E} {z : ℋ (X 3)}
    (hv : Velocity T.kind E.v z) (hz : Ev (z 2 = 0)) (k : ℋ ℤ) :
    Flight T E.d m.dst z (fun t => m.signal (T.f t) k) := by
  have r (x : ℋ (ℝ → ℕ → Profile))
      (h : ∀ i < N, Flight T E.d (m.port i) z (fun t => x t i)) :
      Flight T E.d m.dst z (fun t => m.fold.eval N (T.f t) k (x t)) := by
    evrw [← Ev.all (Mat.one_mv z)] at h
    evrw [← Ev.all (Mat.one_mv z)]
    exact H.product.flying hv k h
  have g (i : ℕ) (hi : i < N) := H.flight_spark hi hv hz (k-δ)
  refine (r (fun t => m.fresh (T.f t) k) g).sub (r (fun t => m.change (T.f t) k) ?_)
  intro i hi
  refine (g i hi).sub (y := fun _ => m.spark i 0 (k-δ)) ?_
  have p := H.flight_spark (T := (GoodLF.zero E).trail T.kind) hi hv hz (k-δ)
  exact ⟨p.ball, p.travels⟩

/-! ## Localization on the large LF ball -/

/-- Compare the two products locally where each nominal base
vanishes in powers, using Fold's local rule (Twins). -/
theorem localized (hf : GoodLF E f) (k : ℋ ℤ)
    {p : ℋ (X 3)} (hp : ¬ K.Bd 0 (m.arg p)) :
    K.Negl (m.signal f k p) := by
  have e (i : ℕ) (hi : i < N) :
      Twins (hf.pair p) E.d (m.fold.src i) k 1 (m.fresh f k i) (m.change f k i) := by
    refine .one (H.spark_ball hi hf _) (H.pure_change hf k i hi).ball (fun _ z hz => ?_)
    simp only [Thin.change, Pi.sub_apply, sub_sub_cancel]
    refine H.focused hi _ z (fun h => hp ?_)
    simpa only [arg_sub, sub_sub_cancel] using! h.sub (H.arg_bd hz)
  have a := (H.product.twins (hf.shift p k) e).compare (Ep.RefTime.here_has _)
  exact a

theorem sync {P : Pairing E} {k k' : ℋ ℤ}
    (hs : Shift P k k') (hk : P.τ.has (Ep.mark (k+m.fold.ticks))) :
    K.Similar (m.signal P.f k) (m.signal P.g k') := by
  have t (Q : Pairing E) (hs : Shift Q k k') (i : ℕ) (hi : i < N)
      (hk : Q.τ.has (Ep.mark k)) :
      K.Similar (m.fresh Q.f k i) (m.fresh Q.g k' i) :=
    H.sync_spark hi (hs.sub δ) (by simpa only [sub_add_cancel] using hk)
  let Q : Pairing E := ⟨0, 0, .zero _, .zero _, P.τ, .zero, 0⟩
  unfold signal
  apply Similar.sub
  · intro p
    have a := H.product.twins (P := { P with point := p }) hs (fun i hi =>
      .one (H.spark_ball hi P.left _) (H.spark_ball hi P.right _) (fun ht z _ => t P hs i hi ht z))
    exact a.compare hk
  · intro p
    have b := H.product.twins (P := { P with point := p }) hs (fun i hi =>
      .one (H.pure_change P.left _ i hi).ball (H.pure_change P.right _ i hi).ball
        (fun ht z _ => ((t P hs i hi ht).sub (t Q hs i hi ht)) z))
    exact b.compare hk

/-! ## Paying for the correction

The correction is affordable on the smaller `FullLF` ball by its
high degree:

* Each base change gains .008 b there by LF plot interpolation
  (`lf_small` via `flight_spark`, then renewing the fit cost).
* Scale up **all** Fold inputs by this gain and use Twins to compare
  going back down. This gives an N-th power saving — we don't need
  any stronger multilinearity than joint homogeneity in powers. -/

private theorem change_fit (hf : FullLF E.v f) (k : ℋ ℤ) {i : ℕ} (hi : i < N) :
    Fit (m.port i) E.sh E.d (0.008*Ep.b) (m.change f k i) := by
  have small : K.Pays (0.009*Ep.b) (m.change f k i) := by
    refine lf_small (O := fun g => m.spark i g (k-δ)) hf
      (fun _ h => ((H.spark_ball hi h _).top E.dtop).pays) ?_
    intro g h p
    have t := H.flight_spark hi (T := ⟨.arc, g, h, p⟩) .zero (Ev.all rfl) (k-δ)
    exact (travels_zero (Ev.all rfl)).mp t.travels
  exact (H.pure_change (sharp hf) k i hi).ball.renew_pays small
    (by price only) (by price only [E.shift])

private theorem correction (hf : FullLF E.v f) (k : ℋ ℤ) :
    K.Pays (300*Ep.s) (m.fold.eval N f k (m.change f k)) := by
  let a := 0.008*Ep.b
  let z : ℋ ℂ := Complex.ofReal (K.val ^ a)
  have hz : K.Mag a z :=
    Mag.of_norm (by simpa only [z, Complex.norm_real] using (K.pow_mag a).norm)
  let y : ℋ (ℕ → Profile) := fun i => z • m.change f k i
  have ball (i : ℕ) (hi : i < N) : Ball E E.d (m.port i) (y i) := by
    simpa only [a, sub_self] using! (H.change_fit hf k hi).smul hz.bd
  have g : GoodLF E f := sharp hf
  intro p
  have e := H.product.twins (g.shift p k)
    (z := z⁻¹) (x := m.change f k) (y := y) (fun i hi =>
      ⟨(H.pure_change g k i hi).ball, ball i hi, hz.inv.bd.mono (by unfold a; price only),
        fun _ t _ => Negl.zero.congr (by
          evt [hz.lo.ne_zero] with hn
          simp only [y, Pi.smul_apply, inv_smul_smul₀ hn, sub_self])⟩)
  have w := e.center (Ep.RefTime.here_has _)
  refine ((w (-(300*Ep.s))).add ?_).congr (Ev.all (sub_add_cancel ..))
  exact ((hz.inv.bd.pow N).smul (e.right.rapid.pays p)).mono (by unfold a; price only)

/-- Thus the execution approximates the corrected signal too. -/
theorem deliver (R : Performance E A) (k : ℋ ℤ) :
    Delivered R E.d m.dst (k+m.fold.ticks) (m.signal R.r.lf k) := by
  have d := H.product.deliver (R := R) (k := k) (x := m.fresh R.r.lf k) (fun i hi => by
    have b := (H.deliver_spark hi R (k-δ)).given
    simp only [sub_add_cancel] at b
    exact b)
  refine ⟨H.ball R.good k, d.sent.change ?_⟩
  simp only [signal, sub_sub_cancel]
  exact H.correction R.lf k

end Live

/-! ## Exact central antenna

Start with any epoch (say zero) and take positive readout of
the nominal pared signal; call it `seed`. Trim it, for later
literal support arguments.

At fixed n, tapering in a power window costs ≤ K^(−n) eventually,
uniformly (`Test`). Indeed it doesn't touch the subpower strip,
and off the strip even the seed is negligible.
Push n to infinity slowly by finite maximization, to get
a genuine subpower cutoff with negligible error. We don't
require the final taper to be one on the entire subpower strip.
-/

section
variable [Cur] (m : Thin)

/-- POS nominal pared signal read. -/
def seed : Scalar := m.dst.pos (m.signal 0 0)

def bound (n : ℕ) : ℝ := K.val ^ (1 / ((n : ℝ)+1))

def taper (n : ℕ) (y : X 3) : ℝ := max 0 (min 1 (bound n - |m.arg y|))

def Test (m : Thin) (n : ℕ) :=
  ∀ y, ‖m.seed y - m.taper n y • m.seed y‖ ≤ K.val ^ (-(n : ℝ))

open Classical in
def level : ℕ := Nat.findGreatest m.Test ⌈K.val⌉₊

def reach : ℝ := bound m.level

/-- Seed trimmed to literal support |arg| < reach (nonzero set). -/
def aerial (y : X 3) : ℂ := m.taper m.level y • m.seed y

theorem reach_pos : 0 < m.reach := Real.rpow_pos_of_pos K.pos _

theorem outside {y : X 3} (hy : m.reach ≤ |m.arg y|) : m.aerial y = 0 := by
  unfold reach at hy
  rw [aerial, taper, max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hy)), zero_smul]

end

namespace Live
variable [Ladder] [Shop] {A : Audience} {E : Mode} {m : ℋ Thin} (H : Live A E m)
include H

theorem pos_local {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ) {y : ℋ (X 3)}
    (hy : ¬ K.Bd 0 (m.arg y)) : K.Negl (m.dst.pos (m.signal f k) y) :=
  fun p => (Socket.read_negl m.dst (H.localized hf k hy) p).coord .pos

private theorem test (n : ℕ) : Ev (m.Test n) := by
  unfold Test
  refine Ev.forall_iff.mpr fun y => ?_
  by_cases h : K.Bd 0 (m.arg y)
  · have he : Ev (1 + |m.arg y| ≤ bound n) := by
      unfold bound
      dominance only [h]
    evt [he]
    rw [taper, min_eq_left (le_sub_iff_add_le.mpr he), max_eq_right zero_le_one,
      one_smul, sub_self, norm_zero]
    exact Real.rpow_nonneg K.pos.le _
  · have g : K.Negl (m.seed y) := H.pos_local (.zero E) 0 h
    have a : Ev (0 ≤ m.taper n y) := Ev.all (le_max_left _ _)
    have b : Ev (m.taper n y ≤ 1) := Ev.all (max_le zero_le_one (min_le_left _ _))
    dominance only [g, a, b]

private theorem found (n : ℕ) : Ev (n ≤ m.level ∧ m.Test m.level) := by
  classical
  evt [H.test n, K.large n] with h hk
  have he : n ≤ ⌈K.val⌉₊ := by exact_mod_cast hk.trans (Nat.le_ceil _)
  exact ⟨Nat.le_findGreatest he h, Nat.findGreatest_spec he h⟩

theorem reach_bd : K.Bd 0 m.reach := by
  intro c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  evt [H.found n] with h
  rw [reach, bound, Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  refine Real.rpow_le_rpow_of_exponent_le K.one_lt.le ((one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.succ_le_succ h.1)).trans hn.le)

private theorem sim : K.Similar m.seed m.aerial := by
  intro y _ c _
  obtain ⟨n, hn⟩ := exists_nat_gt (-c)
  evt [H.found n] with h
  have hm : -c ≤ (m.level : ℝ) := hn.le.trans (by exact_mod_cast h.1)
  exact (h.2 y).trans
    (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mp hm))

private theorem seed_rapid : K.Rapid E.d 0 m.seed :=
  (H.ball (.zero E) 0).rapid_pos

theorem cont : Ev (Continuous m.aerial) := by
  evt [rapid_cont H.seed_rapid] with h
  exact (show Continuous (m.taper m.level) by unfold taper arg; fun_prop).smul h

/-- Fine plots survive the cutoff by power equivalence. -/
theorem trace {v : ℋ (X 3)} (hv : K.Fine E.d v) (y : ℋ (X 3)) :
    K.Plot .arc (fun t => m.aerial (y + t • v)) := by
  refine (twists_plain.mp (H.seed_rapid.twists E.dlo hv) y).congr_negl fun t _ => ?_
  exact H.sim (y + t • v)

private theorem aerial_error (y : ℋ (X 3)) :
    K.Bd (-bonus) (m.pattern y - m.aerial y) := by
  have r := (H.pure_pattern (.zero E) 0).read y
  simp only [unit, Mat.one_mv] at r
  change K.Bd _ (m.seed y - _) at r
  simpa only [Pi.sub_apply, neg_sub, sub_add_sub_cancel] using r.neg.add (H.sim y _)

/-- Every LF and epoch share this central model. Indeed, their
signals are pure with color `pattern`; this also links the pattern
to the seed at bonus accuracy, hence to the trimmed antenna. -/
theorem pure {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d ⟨m.dst, unit⟩ (m.signal f k) m.aerial :=
  (H.pure_pattern hf k).change (fun y => H.aerial_error y)

end Live
end Thin

/-! ## Calibration

Compare the pattern to the product of N Gaussian roots. Carry
the quadratic weight with one factor. Transfer to the antenna
on the subpower strip (bonus accuracy survives this weight
up to subpower loss); outside use literal support. -/

namespace Fades

omit [Epoch]
variable {t : ℋ ℝ} {p : Prop}

private theorem unweight {a b : ℋ ℂ}
    (h : Fades p (wt t • a) (wt t • b)) : Fades p a b := by
  have hinv : Ev ((wt t)⁻¹ ∈ Set.Icc (0 : ℝ) 1) :=
    Ev.all ⟨(inv_pos.mpr (wt_pos t)).le, inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (sq_nonneg _))⟩
  obtain ⟨_, _, c⟩ := exists_cv_mem isCompact_Icc hinv
  have m := (Fades.full c.ofReal c.ofReal).mul h
  simpa only [← Complex.real_smul, inv_smul_smul₀ (wt_pos _).ne'] using m

private theorem weighted_prod {u v : ℋ (ℕ → ℂ)}
    {n : ℕ} (hn : 0 < n)
    (h : ∀ i < n, Fades p (wt t • u i) (wt t • v i)) :
    Fades p (wt t • ∏ i ∈ Finset.range n, u i)
      (wt t • ∏ i ∈ Finset.range n, v i) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h 0 (by omega)
  | succ n _ ih =>
    simp only [Finset.prod_range_succ, ← smul_mul_assoc]
    exact (ih (fun i hi => h i (by omega))).mul (unweight (h n (by omega)))

end Fades

namespace Thin.Live
variable [Ladder] [Shop] {A : Audience} {E : Mode} {m : ℋ Thin}
  (H : Live A E m) {y : ℋ (X 3)}
include H

private theorem pattern_cal (y : ℋ (X 3)) :
    Fades (Cv y 0) (wt (m.arg y) • m.pattern y)
      (wt (m.arg y) • (bell (m.arg y) : ℂ)) := by
  have h := Fades.weighted_prod n_pos (fun i hi => H.calibrated hi y)
  have a := (H.product.cal.peak y).mul h
  simpa only [pattern, Pi.mul_apply, Finset.prod_apply, Finset.prod_const, Finset.card_range,
    ← Complex.ofReal_pow, Pencil.root_pow, mul_smul_comm, one_mul] using a

theorem off (h : ¬ K.Bd 0 (m.arg y)) : Ev (m.aerial y = 0) := by
  have e : Ev (m.reach ≤ |m.arg y|) := by dominance only [h, H.reach_bd]
  exact e.mono fun he => m.outside he

/-- Weighted limiting Gaussian envelope; full calibration
when broad label y is infinitesimal. -/
theorem cal (y : ℋ (X 3)) :
    Fades (Cv y 0) (wt (m.arg y) • m.aerial y)
      (wt (m.arg y) • (bell (m.arg y) : ℂ)) := by
  by_cases hb : K.Bd 0 (m.arg y)
  · refine (H.pattern_cal y).change ?_
    have g := (wt_bd hb).smul (H.aerial_error y).neg
    simp only [zero_add, neg_sub, smul_sub] at g
    exact g.cv_of_neg (neg_neg_of_pos bonus_pos)
  · evrw [H.off hb]
    simp only [smul_zero]
    exact .full cv_const (bell_far (fun h => hb (bd_fin h)))

end Thin.Live

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
