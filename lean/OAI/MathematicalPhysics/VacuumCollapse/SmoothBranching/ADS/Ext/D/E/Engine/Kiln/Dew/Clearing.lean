module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Mixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Current in a feedback solver

Part of clearing reserves (F.D9–10). We work with two solves for the same
setup, with different retention. To compare their mixed coefficients, we will
inject a correction in the seed, from testing the current of one against the
other. First we collect facts needed for this comparison, at the solver level:

* Back-solving for the seed is linear, stays in the grammar, has fixed cost,
  and respects missing modes.
* In a linearized solve at rest, modes not present in the seed stay zero.
  Care is needed since dropping other modes could leave the class on which
  the solver is contracting.
* For a pure seed input, the effective Hamiltonian has vanishing linear part.

The main result (`Sampled.transfer`) compares a mixed coefficient. Each
solver receives an affine injection in the knobs; we want to compare one
squarefree coefficient of an observable. Assume that if we back-solve
solver 2 for solver 1's signals on each proper face (the corresponding
squarefree coefficient pair y,F), we exactly get that face coefficient
of input 2. Then the difference at top order is **just** a linear
response to the discrepancy of back-solving at top order.

We do this via multi-affine cube interpolation: one can actually
back-solve on genuine solutions and get exact agreement, but as opposed
to just dealing with series or squarefree coefficients, the inputs to 2
will no longer be as prescribed. However, shrinking the cube of knob
settings, the interpolants of the back-solved inputs converge
coefficientwise to the prescribed inputs (up to top discrepancy). It
suffices now to take the response along these interpolants instead: on
the vertices we have not changed anything, and since we have uniform
analytic control even beyond the cube, we are computing the same
squarefree coefficient in the limit.

This is to avoid needing detailed rules on e.g. how the optical procedure
respects coefficient extraction, or a general theory of holomorphic maps
on function spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Raw

variable [Zoom] {i : Type} [Finite i]

section
variable (r : Rig i) (A : Ether) (P : Space (Site i)) (t : Ret)

structure Work : Prop where
  sound : r.Sound
  place : r.Place .bare A P t
  lit : (r.hearth A P).Lit (r.furnace t) .bare
  venue : (r.hearth A P).Accepts (r.furnace t) .bare r.oracle.venue

def back (y F : Air → MP i) : Air → MP i :=
  fun a => y a - ((r.dock.ops t).C (y a) - (r.dock.ops t).T (Clock.osc (F a)))
end

variable {r : Rig i} {A : Ether} {P : Space (Site i)} {t : Ret}
  {y F d : Air → MP i} {p : ℝ}

theorem back_eq_iff :
    back r t y F = d ↔ ∀ a,
      y a = d a + (r.dock.ops t).C (y a) - (r.dock.ops t).T (Clock.osc (F a)) := by
  simp only [funext_iff (f := back r t y F), back, sub_eq_iff_eq_add, add_sub_assoc]

private theorem osc_smul (c : KC) (x : MP i) :
    Clock.osc (c • x) = c • Clock.osc x := by
  rw [Clock.osc, Clock.osc, smul_sub, ← Clock.mode_DC, Clock.mode_smul, ← Clock.mode_DC]
  rfl

namespace Work

variable (W : Work r A P t)
include W

def drain : ((Air → MP i) × (Air → MP i)) →ₗ[KC] (Air → MP i) where
  toFun f := back r t f.1 f.2
  map_add' x y := by
    funext a
    simp only [back, Pi.add_apply, Prod.fst_add, Prod.snd_add, Clock.osc_add,
      (W.sound.safe.linearC t).map_add, (W.sound.safe.linearT t).map_add]
    rw [add_sub_add_comm _ _ ((r.dock.ops t).T _), add_sub_add_comm]
  map_smul' c x := by
    funext a
    simp only [back, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, osc_smul,
      (W.sound.safe.linearC t).map_smul, (W.sound.safe.linearT t).map_smul,
      smul_sub, RingHom.id_apply]

theorem width (hy : (r.hearth A P).Has y) (a) : UniformZ r.oracle.w (y a) :=
  let hu : UniformZ r.oracle.w (Function.uncurry y) :=
    .matrix (fun j k => W.lit.full.width (hy j k))
  hu.fix_fst a

theorem has_sub (hy : (r.hearth A P).Has y) (hf : (r.hearth A P).Has F) :
    (r.hearth A P).Has (y - F) :=
  fun j k => W.lit.full.stable.sub
    (f := fun _ (z : Site i) => y z.1 z.2 j k) (g := fun _ (z : Site i) => F z.1 z.2 j k)
    (hy j k) (hf j k)

theorem sub (hy : (r.hearth A P).Wave y) (hf : (r.hearth A P).Wave F) :
    (r.hearth A P).Wave (y - F) where
  has := W.has_sub hy.has hf.has
  mean a := by rw [Pi.sub_apply, Clock.mean_sub, hy.mean, hf.mean, sub_self]
  sliced a := (hy.sliced a).sub (hf.sliced a)

theorem mean_zero {g} (hg : r.dock.plan.Basic g) : Clock.mean g = 0 := by
  rw [← Clock.mode_DC]
  exact hg.spectrum 0 .zero W.sound.safe.dc

theorem pos : 0 < r.oracle.w := W.lit.valid.pos

theorem bg (a) : r.dock.plan.zone.gw (r.oracle.venue a) := W.lit.background W.venue a

theorem contracts (a) :
    (r.dock.ops t).Contracts r.dock.plan.zone r.oracle.Λ r.oracle.w r.gain
      ((r.hearth A P).wt a) :=
  W.lit.contracts a

theorem sane (hy : (r.hearth A P).Wave y) (a) : r.dock.plan.zone.saneY (y a) :=
  ⟨W.lit.wave_fine hy a, hy.sliced a⟩

theorem sane_driver (hy : (r.hearth A P).Wave y) (a) :
    r.dock.plan.Basic (driver r.oracle.Λ r.oracle.venue y a) :=
  (W.contracts a).sane (W.bg a) (W.sane hy a)

theorem osc_driver (hy : (r.hearth A P).Wave y) (a) :
    Clock.osc (driver r.oracle.Λ r.oracle.venue y a) =
      driver r.oracle.Λ r.oracle.venue y a :=
  Clock.osc_of_mean_zero (W.mean_zero (W.sane_driver hy a))

section
variable [Axis.Theory]

theorem basic (hy : (r.hearth A P).Wave y) (a) : r.dock.plan.Basic (y a) :=
  (W.sane hy a).1.fineM_basic

theorem basic_osc (hf : (r.hearth A P).Has F) (a) : r.dock.plan.Basic (Clock.osc (F a)) :=
  (W.lit.fine hf a).fineM_basic

theorem waveC (hy : (r.hearth A P).Wave y) :
    (r.hearth A P).Wave (fun a => (r.dock.ops t).C (y a)) where
  has := by
    have H : (r.hearth A P).Has (fun a => (r.dock.ops t).C (Clock.osc (y a))) :=
      W.place.C hy.has
    simpa only [hy.osc] using H
  mean a := W.mean_zero (W.lit.C a (W.basic hy a)).1
  sliced a := (W.lit.C a (W.basic hy a)).2

theorem waveT (hf : (r.hearth A P).Has F) :
    (r.hearth A P).Wave (fun a => (r.dock.ops t).T (Clock.osc (F a))) where
  has := W.place.T hf
  mean a := W.mean_zero (W.lit.T a (W.basic_osc hf a)).1
  sliced a := (W.lit.T a (W.basic_osc hf a)).2

theorem wave_back (hy : (r.hearth A P).Wave y) (hf : (r.hearth A P).Has F) :
    (r.hearth A P).Wave (back r t y F) :=
  W.sub hy (W.sub (W.waveC hy) (W.waveT hf))

end

theorem priceT {g} (hg : r.dock.plan.Basic g) (hp : Price p g) :
    Price (p - r.oracle.w) ((r.dock.ops t).T g) :=
  (W.contracts 0).pay ((W.contracts 0).T hg (hp.mono (sub_add_cancel p _).le))

theorem price_driver [RawTheory] (hy : (r.hearth A P).Wave y) (hp : Price p y) :
    Price (p - 10000 * r.oracle.w) (driver r.oracle.Λ r.oracle.venue y) :=
  fun a z => RawTheory.L_price (W.sound.valid.patch a z.2) W.sound.valid.lambda
    (((W.width hy.has a).freeze z.1).hol z.2) (fun x _ => hp a (z.1, x))

theorem priceC [RawTheory] (hy : (r.hearth A P).Wave y) (hp : Price p y) (a) :
    Price (p - 10001 * r.oracle.w) ((r.dock.ops t).C (y a)) := by
  let f := driver r.oracle.Λ r.oracle.venue y a
  have hw : (r.hearth A P).wt a (p - r.oracle.w) (y a) :=
    (W.contracts a).of_pay ((hp a).mono (sub_add_cancel p _).le)
  rw [← sub_add_cancel ((r.dock.ops t).C (y a)) ((r.dock.ops t).T f)]
  refine Price.add ?_ ?_
  · exact ((W.contracts a).pay
      ((W.contracts a).contract (W.bg a) (W.sane hy a) hw)).mono (by
        linarith only [W.pos, W.sound.gain])
  · exact (W.priceT (W.sane_driver hy a) (W.price_driver hy hp a)).mono (by linarith)

theorem price_mode [ClockTheory] (hf : (r.hearth A P).Has F) (hp : Price p F) (a k) :
    Price p (Clock.mode (F a) k) :=
  fun x => ClockTheory.price_mode (W.width hf a).lifts (fun t => hp a (t, x)) k

theorem price_back [RawTheory] [ClockTheory] [Axis.Theory]
    (hy : (r.hearth A P).Wave y) (hf : (r.hearth A P).Has F)
    (py : Price p y) (pf : Price p F) :
    Price (p - 10001 * r.oracle.w) (back r t y F) := by
  intro a
  have h : Price p (Clock.osc (F a)) := by
    refine (pf a).sub ?_
    rw [← Clock.mode_DC]
    exact fun z => W.price_mode hf pf a 0 z.2
  exact ((py a).mono (by linarith only [W.pos])).sub
    ((W.priceC hy py a).sub ((W.priceT (W.basic_osc hf a) h).mono (by
      linarith only [W.pos])))

/-! ## Missing mode -/

section
variable [GraftTheory] {g g' : MP i} {k : Clock i}

theorem mode_trim (hg : r.dock.plan.Basic g) (hg' : r.dock.plan.Basic g') (hk : CartInt k)
    (h : Clock.mode g k = Clock.mode g' k) :
    Clock.mode (r.dock.trim t g) k = Clock.mode (r.dock.trim t g') k := by
  rw [Dock.trim, Dock.trim, Clock.mode_sub, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply,
    W.sound.safe.mode_buzz t hg hk, W.sound.safe.mode_buzz t hg' hk, h]

variable [Axis.Theory]

theorem modeC (hg : r.dock.plan.Basic g) (hg' : r.dock.plan.Basic g') (hk : CartInt k)
    (h : Clock.mode g k = Clock.mode g' k) :
    Clock.mode ((r.dock.ops t).C g) k = Clock.mode ((r.dock.ops t).C g') k := by
  have e := W.sound.safe.calibrated
  apply W.mode_trim (e.C_response hg).1 (e.C_response hg').1 hk
  rw [e.mode_C hg hk, e.mode_C hg' hk, h]

theorem modeT (hg : r.dock.plan.Basic g) (hg' : r.dock.plan.Basic g') (hk : CartInt k)
    (h : Clock.mode g k = Clock.mode g' k) :
    Clock.mode ((r.dock.ops t).T g) k = Clock.mode ((r.dock.ops t).T g') k := by
  have e := W.sound.safe.calibrated
  apply W.mode_trim (e.T_response hg).1 (e.T_response hg').1 hk
  rw [e.mode_T hg hk, e.mode_T hg' hk, h]

theorem mode_back_zero (hy : (r.hearth A P).Wave y) (hf : (r.hearth A P).Has F)
    (hk : CartInt k) (a)
    (ey : Clock.mode (y a) k = 0) (ef : Clock.mode (F a) k = 0)
    (e₀ : Clock.mode (F a) 0 = 0) :
    Clock.mode (back r t y F a) k = 0 := by
  have eo : Clock.osc (F a) = F a := Clock.osc_of_mean_zero ((Clock.mode_DC _).symm.trans e₀)
  rw [back, Clock.mode_sub, Pi.sub_apply, ey, Clock.mode_sub, Pi.sub_apply,
    W.modeC (W.basic hy a) .zero hk (by rw [ey, Clock.mode_zero, Pi.zero_apply]),
    W.modeT (W.basic_osc hf a) .zero hk (by rw [eo, ef, Clock.mode_zero, Pi.zero_apply]),
    (W.sound.safe.linearC t).map_zero, (W.sound.safe.linearT t).map_zero, sub_self, sub_self]

end

section
variable [Axis.Theory] [GraftTheory] [ClockTheory] [AfterTheory]

/-- Iterate the contracting feedback without the seed; at a missing mode
nothing then changes on the first iterate, nor (the iteration being
modewise) on subsequent ones. Must go to zero. The iterates remain in
grammar; a mode projection needn't have. -/
theorem mode_linear (h : (r.hearth A P).Feedback (r.furnace t) d y F)
    (he : F = driver r.oracle.Λ r.oracle.venue y) (py : Price p y) (a)
    {k : Clock i} (hk : CartInt k) (hz : Clock.mode (d a) k = 0) :
    Clock.mode (y a) k = 0 := by
  subst F
  have hy := h.wave
  let L := driver (i := i) r.oracle.Λ r.oracle.venue
  have fixed : y a = d a + (r.dock.ops t).C (y a) - (r.dock.ops t).T (L y a) := by
    have e := h.fixed a
    rw [W.osc_driver hy] at e
    exact e
  have iter (n : ℕ) : ∃ z, (r.hearth A P).Wave z ∧
      (∀ b, (r.hearth A P).wt b (p - r.oracle.w + n * r.gain) (z b)) ∧
      Clock.mode (z a) k = Clock.mode (y a) k := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨y, hy, fun b => (W.contracts b).of_pay
        ((py b).mono (sub_add_cancel p _).le), rfl⟩
    | succ n ih =>
      obtain ⟨z, hw, hp, hm⟩ := ih
      let f := L z
      refine ⟨fun b => (r.dock.ops t).C (z b) - (r.dock.ops t).T (f b), ?_, ?_, ?_⟩
      · apply W.sub (W.waveC hw)
        have hf : (r.hearth A P).Has (driver r.oracle.Λ r.oracle.venue z) :=
          W.lit.warm.has_driver W.venue hw.has (W.lit.wave_symm hw)
            (p := p - r.oracle.w + n * r.gain) (fun b => (W.contracts b).pay (hp b))
        simpa only [W.osc_driver hw] using W.waveT hf
      · intro b
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact (W.contracts b).contract (W.bg b) (W.sane hw b) (hp b)
      · have hL : Clock.mode (f a) k = Clock.mode (L y a) k := by
          unfold f L driver
          rw [ClockTheory.mode_lin (W.width hw.has a),
            ClockTheory.mode_lin (W.width hy.has a), hm]
        rw [fixed, Clock.mode_sub, Clock.mode_sub, Clock.mode_add, Pi.sub_apply,
          Pi.sub_apply, Pi.add_apply, hz, zero_add,
          W.modeC (W.basic hw a) (W.basic hy a) hk hm,
          W.modeT (W.sane_driver hw a) (W.sane_driver hy a) hk hL]
  exact zero_of_price fun q => by
    obtain ⟨n, hn⟩ := exists_nat_gt ((q - (p - r.oracle.w)) / r.gain)
    have hq := (div_lt_iff₀ W.sound.gain).mp hn
    obtain ⟨z, hw, hp, hm⟩ := iter n
    rw [← hm]
    exact (W.price_mode hw.has
      (p := p - r.oracle.w + n * r.gain)
      (fun b => (W.contracts b).pay (hp b)) a k).mono (by linarith only [hq])

theorem mode_linearF [RawTheory] (h : (r.hearth A P).Feedback (r.furnace t) d y F)
    (he : F = driver r.oracle.Λ r.oracle.venue y) (py : Price p y) (a)
    {k : Clock i} (hk : CartInt k) (hz : Clock.mode (d a) k = 0) :
    Clock.mode (F a) k = 0 := by
  rw [he, driver, ClockTheory.mode_lin (W.width h.wave.has a),
    W.mode_linear h he py a hk hz, RawTheory.L_zero]

end

/-! ## Optical gain -/

variable [BoilerTheory] [Avg.PassageTheory]

/-- Gain in optical output for a solve with no metric input (only seed).
The auxiliary width allows restricting the momentum range if needed. -/
theorem price_J {v : ℝ} (hv : r.oracle.w ≤ v) (hp : 10 ^ 5 * v ≤ p)
    (h : (r.hearth A P).Paid (r.furnace t) .bare (r.oracle.venue, d))
    (hd : Price (p + r.oracle.w) d) (a) {z}
    (hz : z ∈ r.oracle.Ω) (hvz : Price (-v) z.2) :
    Price (p + p / 10) ((r.solve t .bare (r.oracle.venue, d)).J a z -
      Score.Q (r.oracle.venue a) z) := by
  have tv := W.lit.ticket h
  have vp : 0 < v := W.pos.trans_le hv
  have ht : 100 * v ≤ p / 4 := by linarith only [hp, vp]
  have pay := tv.y_price p hd
  have small := (tv.heat hd (Or.inl rfl)).2
  have pass := tv.pass (c := 2 * p / 3) (r := p / 4)
    (by linarith only [hp, vp])
    ((mul_le_mul_of_nonneg_left hv (by norm_num)).trans ht)
    fun b => (small b).mono (show
      2 * p / 3 + p / 4 + 1000 * r.oracle.w ≤ p - 100 * r.oracle.w by
      linarith only [hp, hv, vp])

  let Ω : Avg.Port := {x | x ∈ r.oracle.Ω ∧ Price (-v) x.2}
  have room : Avg.Passage.Room Ω v (p / 4) := by
    refine ⟨vp, ?_, ht⟩
    intro x hx y hy
    refine ⟨W.sound.valid.wide _ hx.1 (disc_anti hv hy), ?_⟩
    rw [← sub_add_cancel y.2 x.2]
    have hd := High.price hy
    exact ((hd.mono (by linarith only [vp] : -v ≤ v)).snd).add hx.2

  have fit : Avg.Passage.Fit Set.univ v (p / 4) (r.oracle.venue a)
      ((r.furnace t).solve .bare (r.oracle.venue, d) |>.y a) :=
    ⟨fun x _ => (W.sound.valid.patch a x).mono hv,
      tv.graded.y.mean a, (W.width tv.graded.y.has a).lifts,
      fun x _ => (pay a x).mono (by linarith only [hp, vp])⟩
  have ep : p + p / 10 ≤ 2 * p / 3 * (r.cap + 1) := by
    have hc : 1 ≤ (r.cap : ℝ) := by exact_mod_cast W.sound.cap
    calc p + p / 10
      _ ≤ 2 * p / 3 * (1 + 1) := by linarith only [hp, vp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hc 1) (by linarith only [hp, vp])

  have claim := (pass.claim a).restrict (Ω' := Ω) (fun _ hx => hx.1) hv le_rfl le_rfl
  have gain := claim.light_skip (Q := Score.Q) (Z := 0)
    room (Set.mapsTo_univ _ _) (fun _ hx => hx.2) (fun _ _ => rfl) fit
    (by linarith only [hp, vp]) (by linarith only [hp, vp]) ep (fun x _ => pay a x)
    (by
      intro θ
      rw [W.lit.bare_H, sub_zero, sub_self]
      exact .zero)
  rw [sub_zero] at gain
  exact gain z ⟨hz, hvz⟩

end Work
end

section

open ZoomCalc Butterfly
open scoped Classical

variable [Zoom] {σ A B : Type}

/-! ## Multi-affine interpolation -/

def corner (q : ℝ) (I : Finset σ) : σ → K :=
  fun i => if i ∈ I then mon q else 0

theorem price_corner (q : ℝ) (I : Finset σ) : Price q (corner q I) := by
  intro i
  unfold corner
  split
  · exact .mon _
  · exact .zero

theorem corner_mem_disc {q r : ℝ} (h : r < q) (I : Finset σ) :
    corner q I ∈ disc r (0 : σ → K) := by
  simpa [disc] using (price_corner q I).high h

theorem corner_empty (q : ℝ) : corner (σ := σ) q ∅ = 0 := by
  funext i; simp [corner]

theorem corner_insert (q : ℝ) {I : Finset σ} {i : σ} (hi : i ∉ I) :
    corner q (insert i I) = corner q I + mon q • unit i := by
  funext j; by_cases e : j = i
  · simp [corner, e, hi]
  · simp [corner, e, unit_of_ne]

def factor (z : σ → K) (I : Finset σ) := ∏ i ∈ I, z i

section
variable [AddCommGroup A] [Module K A]

/-- Multi-affine polynomial with coefficients a. -/
def paint [Fintype σ] (a : Finset σ → A) (z : σ → K) : A :=
  ∑ I, factor z I • a I

def diff (I : Finset σ) (f : Finset σ → A) : A :=
  ∑ J ∈ I.powerset, ((-1 : K) ^ (I.card - J.card)) • f J

/-- Mixed quotient extracting a coefficient of the interpolant on the
{0, mon q}-cube. -/
def sift (q : ℝ) (I : Finset σ) (f : (σ → K) → A) : A :=
  mon (-(I.card * q)) • diff I (fun J => f (corner q J))

theorem diff_sub (I : Finset σ) (f g : Finset σ → A) :
    diff I (fun J => f J - g J) = diff I f - diff I g := by
  simp [diff, smul_sub, Finset.sum_sub_distrib]

theorem diff_insert {I : Finset σ} {i} (hi : i ∉ I) (f : Finset σ → A) :
    diff (insert i I) f = diff I (fun J => f (insert i J) - f J) := by
  rw [diff, diff, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have sub := Finset.mem_powerset.mp hJ
  have hj : i ∉ J := mt (@sub i) hi
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
    Nat.succ_sub_succ_eq_sub, Nat.succ_sub (Finset.card_le_card sub), pow_succ]
  rw [mul_neg, mul_one, neg_smul, smul_sub, sub_eq_add_neg]; exact add_comm ..

theorem reconstruct (I : Finset σ) (f : Finset σ → A) :
    ∑ J ∈ I.powerset, diff J f = f I := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i I hi ih =>
    rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (ih (fun J => f (insert i J)))
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hj : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
    rw [diff_insert hj, diff_sub, add_sub_cancel]

theorem mon_nat_mul (n : ℕ) (q : ℝ) : mon (n * q) = mon q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, mon_add, ih, pow_succ, one_mul]

theorem factor_corner (q : ℝ) (I J : Finset σ) :
    factor (corner q J) I = if I ⊆ J then mon (I.card * q) else 0 := by
  split_ifs with h
  · calc factor (corner q J) I
      _ = ∏ _i ∈ I, mon q := Finset.prod_congr rfl fun _ hi => ite_eq_left (h hi)
      _ = _ := by rw [Finset.prod_const, ← mon_nat_mul]
  · obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (ite_eq_right hj)

theorem paint_corner [Fintype σ] (q : ℝ) (I : Finset σ) (f : (σ → K) → A) :
    paint (fun J => sift q J f) (corner q I) = f (corner q I) := by
  unfold paint
  rw [← Finset.sum_subset (Finset.subset_univ I.powerset)]
  · refine Eq.trans ?_ (reconstruct I (fun J => f (corner q J)))
    refine Finset.sum_congr rfl fun J hJ => ?_
    dsimp only
    rw [factor_corner, ite_eq_left (Finset.mem_powerset.mp hJ), sift, smul_smul, ← mon_add,
      add_neg_cancel, mon_zero, one_smul]
  · intro J _ hJ
    rw [factor_corner, ite_eq_right (mt Finset.mem_powerset.mpr hJ), zero_smul]

theorem sift_congr (q : ℝ) (I : Finset σ) {f g : (σ → K) → A}
    (h : ∀ J, f (corner q J) = g (corner q J)) :
    sift q I f = sift q I g := by rw [sift, sift, funext h]

theorem sift_sub (q : ℝ) (I : Finset σ) (f g : (σ → K) → A) :
    sift q I (fun z => f z - g z) = sift q I f - sift q I g := by
  simp only [sift, diff_sub, smul_sub]

theorem map_sift [AddCommGroup B] [Module K B] (L : A →ₗ[K] B)
    (q : ℝ) (I : Finset σ) (f : (σ → K) → A) :
    L (sift q I f) = sift q I (fun z => L (f z)) := by simp [sift, diff]

theorem sift_empty (q : ℝ) (f : (σ → K) → A) : sift q ∅ f = f 0 := by
  simp [sift, diff, corner_empty]

def step (f : (σ → K) → A) (i : σ) (q : ℝ) (z : σ → K) :=
  mon (-q) • (f (z + mon q • unit i) - f z)

theorem sift_insert (f : (σ → K) → A) (q : ℝ) {I : Finset σ} {i} (hi : i ∉ I) :
    sift q (insert i I) f = sift q I (step f i q) := by
  rw [sift, sift, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, neg_add, mon_add, mul_smul, diff_insert hi]
  congr 1
  rw [diff, diff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hj : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
  rw [corner_insert _ hj, step, smul_comm]

theorem sift_singleton (f : (σ → K) → A) (q : ℝ) (i) :
    sift q {i} f = step f i q 0 := by
  rw [show ({i} : Finset σ) = insert i ∅ by simp, sift_insert _ _ (by simp), sift_empty]

/-! ## Estimate -/

variable [Prices A] [Arcs A] [Cart A] [Finite σ] [ArcTheory]
  {p r q : ℝ} {f : (σ → K) → A}

theorem price_sift_sub (hf : Hol f (disc r 0))
    (hp : ∀ z ∈ disc r 0, Price p (f z)) (hq : r < q) (I : Finset σ) :
    Price (p - I.card * r + (q - r)) (sift q I f - mixed I f) := by
  induction I using Finset.induction_on generalizing f p with
  | empty =>
    rw [sift_empty, mixed_empty, sub_self]
    exact .zero
  | @insert i I hi ih =>
    have increment (z : σ → K) :
        Price q ((z + mon q • unit i) - z) := by
      rw [add_sub_cancel_left]
      exact ((Price.mon q).smul (price_unit i)).mono (add_zero q).ge
    have shift (z : σ → K) : z + mon q • unit i ∈ disc r z := (increment z).high hq

    have hg : Hol (step f i q) (disc r 0) :=
      Hol.smul (.const _) ((hf.comp (.add .id (.const _)) (fun _ hz =>
        disc_subset hz (shift _))).sub hf)
    have pg (z) (hz : z ∈ disc r (0 : σ → K)) :
        Price (p - r) (step f i q z) :=
      ((Price.mon (-q)).smul
        (hf.price_sub_disc hp (disc_subset hz (shift z)) hz (increment z))).mono (by linarith)
    have df := hf.hol_difZ_const (.disc ..) (unit i)
    have pe (z) (hz : z ∈ disc r (0 : σ → K)) :
        Price (p - r + (q - r)) (step f i q z - difZ f z (unit i)) := by
      have h := hf.center hz
      have e := h.price_sub_difZ_disc (fun y hy => hp y (disc_subset hz hy)) (shift z) (increment z)
      rw [add_sub_cancel_left, (show HolAt f z from ⟨_, h⟩).difZ_dir_smul] at e
      have ee := (Price.mon (-q)).smul e
      rw [smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] at ee
      exact ee.mono (by linarith)

    rw [sift_insert f q hi, mixed_insert ⟨_, hf⟩ hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    apply ((ih hg pg).mono (by linarith)).sub_trans
    rw [← mixed_sub (show HolAt (step f i q) 0 from ⟨_, hg⟩)
      (show HolAt (fun z => difZ f z (unit i)) 0 from ⟨_, df⟩)]
    exact (price_mixed (hg.sub df) pe I).mono (by linarith)

theorem price_sift (hf : Hol f (disc r 0))
    (hp : ∀ z ∈ disc r 0, Price p (f z)) (hq : r < q) (I : Finset σ) :
    Price (p - I.card * r) (sift q I f) := by
  rw [← sub_add_cancel (sift q I f) (mixed I f)]
  exact ((price_sift_sub hf hp hq I).mono (by linarith)).add (price_mixed hf hp I)

end

open Filter

/-- Convergence as the cube shrinks. -/
def Cooled [Sub A] [Prices A] (f : ℝ → A) (x : A) : Prop :=
  ∀ p : ℝ, ∀ᶠ q in atTop, Price p (f q - x)

section

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [ArcTheory] [Finite σ] {r : ℝ} {f : (σ → K) → A}

theorem cooled_sift (hf : Hol f (disc r 0))
    {p : ℝ} (hp : ∀ z ∈ disc r 0, Price p (f z)) (I : Finset σ) :
    Cooled (fun q => sift q I f) (mixed I f) := by
  intro u
  filter_upwards [eventually_gt_atTop r, eventually_ge_atTop (u - (p - I.card * r) + r)]
    with q hq hq'
  exact (price_sift_sub hf hp hq I).mono (by linarith)

end

/-! ## Comparison by interpolation -/

variable [Fintype σ]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

/-- Domain on which a response is analytic. -/
structure Shop (X : Type) [AddCommGroup X] [Module K X] [Arcs X] where
  room : Submodule K X
  fee : ℝ
  add {x y : K → X} : Arc x → Arc y → Arc (fun t => x t + y t)
  smul {c : K → K} {x : K → X} : Arc c → Arc x → Arc (fun t => c t • x t)

namespace Shop

variable {s : Shop X} {f : X → A} {p : ℝ}

def Small (s : Shop X) (x : X) : Prop := x ∈ s.room ∧ Price s.fee x

structure Steady (s : Shop X) (f : X → A) : Prop where
  arc {g} : Arc g → (∀ t ∈ delta, s.Small (g t)) → Arc (fun t => f (g t))
  lip {x y p} : s.Small x → s.Small y → Price p (x - y) →
    Price (p - s.fee) (f x - f y)
  bd {x} : s.Small x → Price (-s.fee) (f x)

omit [Fintype σ] in
theorem arc_factor {z : K → σ → K} (hz : Arc z) (I : Finset σ) :
    Arc (fun t => factor (z t) I) := by
  unfold factor
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hz.apply i).mul ih

omit [Prices X] in
theorem arc_paint (s : Shop X) (a : Finset σ → X) {z : K → σ → K} (hz : Arc z) :
    Arc (fun t => paint a (z t)) := by
  unfold paint
  generalize (Finset.univ : Finset (Finset σ)) = u
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert I u hI ih =>
    simp only [Finset.sum_insert hI]
    exact s.add (s.smul (arc_factor hz _) (.const _)) ih

variable [PriceGroup X] [PriceSMul K X]
variable {a a' : Finset σ → X}

omit [Arcs X] in
theorem price_paint (h : Price p a) (hz : a ∅ = 0)
    {r : ℝ} (hr : 0 ≤ r) {z} (he : Price r z) :
    Price (r + p) (paint a z) := by
  refine Price.sum fun I _ => ?_
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [hz, smul_zero]; exact .zero
  have b : Price (∑ _i ∈ I, r) (factor z I) :=
    Price.prod fun i _ => he i
  have : 1 ≤ (I.card : ℝ) := by exact_mod_cast hI.card_pos
  rw [Finset.sum_const, nsmul_eq_mul] at b
  exact (b.mono (le_mul_of_one_le_left hr this)).smul (h I)

theorem small_paint (hm : ∀ I, a I ∈ s.room) (h : Price p a) (hz : a ∅ = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : s.fee ≤ r + p) {z}
    (he : z ∈ disc r (0 : σ → K)) : s.Small (paint a z) := by
  have e : Price r z := by simpa using High.price he
  refine ⟨Submodule.sum_mem _ (fun I _ => s.room.smul_mem _ (hm I)),
    (price_paint h hz hr e).mono hr'⟩

omit [Arcs X] [Prices X] [PriceGroup X] [PriceSMul K X] in
theorem paint_sub (a a' : Finset σ → X) (z) :
    paint (a - a') z = paint a z - paint a' z := by
  simp only [paint, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Input profile `d`, with a limiting interpolant. -/
structure Grain (s : Shop X) (d : (σ → K) → X) (b : Finset σ → X) : Prop where
  zero : d 0 = 0
  sample : ∃ r, ∀ z ∈ disc r 0, d z ∈ s.room
  empty : b ∅ = 0
  mem (I) : b I ∈ s.room
  bound : ∃ p, Price p b
  cool (I) : Cooled (fun q => sift q I d) (b I)

variable {d : (σ → K) → X}

variable [Cart A] [ArcTheory]

/-- Comparing cubes by the limiting interpolant. -/
theorem interpolate (hf : s.Steady f) (hd : s.Grain d a) (I : Finset σ)
    {g : (σ → K) → A} {R : ℝ}
    (hg : ∀ z ∈ disc R 0, s.Small (d z) → g z = f (d z)) :
    Cooled (fun q => sift q I g) (mixed I (f ∘ paint a)) := by
  obtain ⟨p, hp⟩ := hd.bound
  obtain ⟨r, hr, hs⟩ : ∃ r : ℝ, 0 ≤ r ∧ s.fee ≤ r + p :=
    ⟨max 0 (s.fee - p), le_max_left .., sub_le_iff_le_add.mp (le_max_right ..)⟩
  have ha : ∀ z ∈ disc r (0 : σ → K), s.Small (paint a z) :=
    fun _ => small_paint hd.mem hp hd.empty hr hs
  have hol (b : Finset σ → X) (hb : ∀ z ∈ disc r (0 : σ → K), s.Small (paint b z)) :
      Hol (f ∘ paint b) (disc r 0) :=
    fun _ h hrz => hf.arc (s.arc_paint _ h) (fun _ ht => hb _ (hrz ht))
  have hc := cooled_sift (hol a ha) (fun z hz => hf.bd (ha z hz)) I
  intro u
  obtain ⟨v, hv, hv'⟩ : ∃ v, p ≤ v ∧ u ≤ r + v - s.fee - I.card * r := by
    refine ⟨max p (u + s.fee + I.card * r - r), le_max_left .., ?_⟩
    linarith only [le_max_right p (u + s.fee + I.card * r - r)]
  obtain ⟨t, ht⟩ := hd.sample
  have ce : ∀ᶠ q in atTop, ∀ J, Price v (sift q J d - a J) :=
    eventually_all.mpr (fun J => hd.cool J v)

  filter_upwards [eventually_gt_atTop r, eventually_gt_atTop t, eventually_gt_atTop R,
    ce, hc u]
    with q hqr hqt hqR close e
  apply Price.sub_trans _ e
  let b := fun J => sift q J d
  have bz : b ∅ = 0 := (sift_empty q d).trans hd.zero
  have pr : Price v (b - a) := close
  have pb : Price p b := by simpa using (pr.mono hv).add hp
  have bm (J) : b J ∈ s.room :=
    s.room.smul_mem _ (s.room.sum_mem (fun L _ =>
      s.room.smul_mem _ (ht _ (corner_mem_disc hqt L))))
  have hb : ∀ z ∈ disc r (0 : σ → K), s.Small (paint b z) :=
    fun _ => small_paint bm pb bz hr hs
  have match_corner (J : Finset σ) : g (corner q J) = (f ∘ paint b) (corner q J) := by
    have eb := paint_corner q J d
    change paint b _ = _ at eb
    have sm := hb _ (corner_mem_disc hqr J)
    rw [eb] at sm
    rw [Function.comp_apply, eb]
    exact hg _ (corner_mem_disc hqR J) sm
  rw [sift_congr q I match_corner, ← sift_sub]
  refine (price_sift ((hol b hb).sub (hol a ha)) ?_ hqr I).mono hv'
  intro z hz
  refine hf.lip (hb z hz) (ha z hz) ?_
  rw [← paint_sub]
  exact price_paint pr (by simp [bz, hd.empty]) hr (by simpa using High.price hz)

/-- Piping the top monomial into an additional knob. At top
squarefree order we just add the linear response. (On the shrinking
cube only one vertex is affected; even there, the input change is
already top-degree small.) -/
theorem mixed_top {r : ℝ} (hr : 0 ≤ r) {G : (σ → K) × K → A}
    (hg : Hol G (disc r 0)) (hp : ∀ z ∈ disc r 0, Price p (G z))
    (I : Finset σ) (hI : I.Nonempty) :
    mixed I (fun z => G (z, factor z I)) =
      mixed I (fun z => G (z, 0)) + difZ G 0 (0, 1) := by
  let P (z : σ → K) := (z, factor z I)
  let Q (z : σ → K) := (z, (0 : K))
  have hcard : 1 ≤ (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hP : Set.MapsTo P (disc r 0) (disc r 0) := by
    intro z hz
    have : High r z := by simpa [disc] using hz
    obtain ⟨t, ht, pt⟩ := this
    have pf : Price (∑ _i ∈ I, t) (factor z I) :=
      Price.prod fun i _ => pt i
    rw [Finset.sum_const, nsmul_eq_mul] at pf
    have pp : Price t (P z) :=
      pt.pair (pf.mono (le_mul_of_one_le_left (hr.trans ht.le) hcard))
    simpa [disc] using pp.high ht
  have hQ : Set.MapsTo Q (disc r 0) (disc r 0) := by
    intro z hz
    have : High r z := by simpa [disc] using hz
    have : High r (Q z) := this.pair .zero
    simpa [disc] using this
  have holP : Hol P (disc r 0) := fun _ h _ => h.pair (arc_factor h _)
  have holQ : Hol Q (disc r 0) := .pair .id (.const _)
  let F := fun z => G (P z) - G (Q z)
  rw [add_comm, ← sub_eq_iff_eq_add,
    ← mixed_sub (show HolAt (fun z => G (z, factor z I)) 0 from ⟨_, hg.comp holP hP⟩)
      (show HolAt (fun z => G (z, 0)) 0 from ⟨_, hg.comp holQ hQ⟩)]
  have cool := cooled_sift (f := F) ((hg.comp holP hP).sub (hg.comp holQ hQ))
    (fun _ hz => (hp _ (hP hz)).sub (hp _ (hQ hz))) I
  let v : (σ → K) × K := (0, 1)
  have pv : Price 0 v := Price.zero.pair .one
  apply eq_of_price
  intro u
  obtain ⟨q, h, hq, hu⟩ :=
    ((cool u).and ((eventually_gt_atTop r).and (eventually_ge_atTop (u - p + 2 * r)))).exists
  let b : ℝ := I.card * q
  let z := corner q I
  let x := Q z
  let y := P z
  have qb : q ≤ b := le_mul_of_one_le_left (hr.trans hq.le) hcard
  have hx : x ∈ disc r (0 : (σ → K) × K) := hQ (corner_mem_disc hq I)
  have ey : y - x = mon b • v := Prod.ext (by simp [x, y, P, Q, v]) (by
    simp [x, y, P, Q, z, factor_corner, b, v])

  apply h.sub_symm.sub_trans
  refine Price.sub_trans (b := difZ G x v) ?_ ?_
  · have top : sift q I F = mon (-b) • (G y - G x) := by
      rw [sift, diff, Finset.sum_eq_single_of_mem I (Finset.mem_powerset.mpr (by rfl))]
      · rw [Nat.sub_self, pow_zero, one_smul]
      · intro J hJ ne
        have ns : ¬ I ⊆ J := fun e => ne (Finset.Subset.antisymm
          (Finset.mem_powerset.mp hJ) e)
        have h0 : P (corner q J) = Q (corner q J) :=
          Prod.ext rfl ((factor_corner q I J).trans (ite_eq_right ns))
        simp only [F, h0, sub_self, smul_zero]
    dsimp only
    rw [top]
    have py : Price b (y - x) := by
      rw [ey]; exact ((Price.mon b).smul pv).mono (add_zero b).ge
    have hyx : y ∈ disc r x := py.high (hq.trans_le qb)
    have e := (Price.mon (-b)).smul ((hg.center hx).price_sub_difZ_disc
      (fun _ hz => hp _ (disc_subset hx hz)) hyx py)
    rw [ey, (show HolAt G x from ⟨_, hg.center hx⟩).difZ_dir_smul,
      smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] at e
    exact e.mono (by linarith only [hu, qb])
  · have px : Price q (x - 0) := by rw [sub_zero]; exact (price_corner q I).pair .zero
    exact ((hg.hol_difZ_const (.disc ..) v).price_sub_disc
      (fun _ hz => hg.price_difZ_disc hp hz pv) hx mem_disc_self px).mono
      (by linarith only [hu])

variable {v : σ → X}
open Finset

omit [Arcs X] [Prices X] [PriceGroup X] [PriceSMul K X] [ArcTheory] in
theorem paint_slot (v : σ → X) (z) :
    paint (slot 0 v) z = affine 0 v z := by
  rw [paint, affine_eq, zero_add]
  symm
  refine sum_bij_ne_zero (fun i _ _ => {i}) (fun _ _ _ => mem_univ _)
    (fun i _ _ j _ _ h => singleton_injective h) ?_ (fun i _ _ => by simp [factor])
  intro I _ hi
  rcases I.eq_empty_or_nonempty with rfl | ne
  · simp at hi
  rcases (Nat.succ_le_of_lt ne.card_pos).eq_or_lt with he | he
  · obtain ⟨i, rfl⟩ := card_eq_one.mp he.symm
    exact ⟨i, mem_univ _, by simpa [factor] using hi, rfl⟩
  · rw [slot_large _ _ he, smul_zero] at hi
    exact absurd rfl hi

/-- At top order the full value on the cube is exact modulo a linearized
discrepancy. -/
theorem reissue (hf : s.Steady f) (hd : s.Grain d a)
    (hu : 1 < (univ : Finset σ).card)
    (ha : ∀ I ≠ univ, a I = slot 0 v I)
    {g : (σ → K) → A} {R : ℝ}
    (hg : ∀ z ∈ disc R 0, s.Small (d z) → g z = f (d z)) {x}
    (hx : Cooled (fun q => sift q univ g) x) :
    x = variation f 0 v univ + difZ f 0 (a univ) := by
  have k := interpolate hf hd univ hg
  have ex : x = mixed univ (f ∘ paint a) := by
    apply eq_of_price; intro t
    obtain ⟨_, h, h'⟩ := ((hx t).and (k t)).exists
    exact h.sub_symm.sub_trans h'

  let b := slot 0 v
  have bz : b ∅ = 0 := slot_empty ..
  have bt : b univ = 0 := slot_large _ _ hu
  let P (z : (σ → K) × K) := paint b z.1 + z.2 • a univ
  have ep (z) : P (z, factor z univ) = paint a z := by
    change paint b z + factor z univ • a univ = _
    rw [add_comm, ← eq_sub_iff_add_eq, ← paint_sub, paint,
      sum_eq_single_of_mem univ (mem_univ _)]
    · rw [Pi.sub_apply, bt, sub_zero]
    · intro I _ ne
      rw [Pi.sub_apply, show a I = b I from ha I ne, sub_self, smul_zero]
  have ez (z) : P (z, 0) = affine 0 v z := by simp only [P, b, paint_slot, zero_smul, add_zero]

  obtain ⟨p, hp⟩ := hd.bound
  obtain ⟨r, hr, hs⟩ : ∃ r : ℝ, 0 ≤ r ∧ s.fee ≤ r + p :=
    ⟨max 0 (s.fee - p), le_max_left .., sub_le_iff_le_add.mp (le_max_right ..)⟩
  have hb (I) : b I ∈ s.room ∧ Price p (b I) := by
    by_cases hi : I = univ
    · rw [hi, bt]; exact ⟨s.room.zero_mem, .zero⟩
    · rw [← show a I = b I from ha I hi]
      exact ⟨hd.mem _, hp _⟩
  have ps : ∀ z ∈ disc r 0, s.Small (P z) := by
    intro z hz
    have h : High r z := by simpa [disc] using hz
    have h1 : z.1 ∈ disc r 0 := by simpa [disc] using h.fst
    obtain ⟨hm, hp'⟩ := small_paint (fun I => (hb I).1) (fun I => (hb I).2) bz hr hs h1
    exact ⟨s.room.add_mem hm (s.room.smul_mem _ (hd.mem _)),
      hp'.add ((h.snd.price.smul (hp _)).mono hs)⟩
  let G := f ∘ P
  have hol : Hol G (disc r 0) :=
    fun _ hz he => hf.arc (s.add (s.arc_paint _ hz.fst) (s.smul hz.snd (.const _)))
      (fun _ ht => ps _ (he ht))
  have htop := mixed_top hr hol (fun z hz => hf.bd (ps z hz)) univ
    (card_pos.mp (by omega))
  have ed : difZ G 0 (0, 1) = difZ f 0 (a univ) :=
    difZ_congr_line (Eventually.of_forall (by
      intro t
      simp [G, P, b, paint_slot]))
  rw [ed] at htop
  simp only [G, Function.comp_apply, ep, ez] at htop
  rw [ex, variation_eq_mixed]
  exact htop

end Shop
end

open ZoomCalc Butterfly Filter
open scoped Classical

/-! ## Exchange -/

variable [Zoom] {i σ : Type} [Finite i]
variable {r : Rig i} {A : Ether} {P : Space (Site i)} {t t' : Ret}

abbrev Cord (i : Type) := Air → MP i

namespace Work
variable (W : Work r A P t)

def hasC : Submodule KC (Cord i) where
  carrier := {x | (r.hearth A P).Has x}
  zero_mem' := fun _ _ => W.lit.full.stable.zero
  add_mem' {x y} hx hy := by
    simpa only [zero_sub, sub_neg_eq_add, Set.mem_ofPred_eq] using W.has_sub hx
      (W.has_sub (y := 0) (fun _ _ => W.lit.full.stable.zero) hy)
  smul_mem' c x hx := fun j k =>
    W.lit.full.stable.smul (f := fun _ (z : Site i) => x z.1 z.2 j k) c (hx j k)

include W in
theorem zero : (r.hearth A P).Wave 0 where
  has := W.hasC.zero_mem
  mean _ := Clock.mean_zero
  sliced _ := .zero

variable [Axis.Theory]

def wavesC : Submodule KC (Cord i) where
  carrier := {x | (r.hearth A P).Wave x}
  zero_mem' := W.zero
  add_mem' hx hy := by
    simpa only [zero_sub, sub_neg_eq_add, Set.mem_ofPred_eq] using W.sub hx (W.sub W.zero hy)
  smul_mem' c x hx := by
    change (r.hearth A P).Wave x at hx
    refine ⟨W.hasC.smul_mem c hx.has, fun a => ?_,
      fun a => Axis.Theory.sliced_smul (hx.sliced a) c⟩
    rw [Pi.smul_apply, ← Clock.mode_DC, Clock.mode_smul, Pi.smul_apply, Clock.mode_DC,
      hx.mean, smul_zero]

def shop (c : ℝ) : Shop (Cord i) where
  room := W.wavesC.restrictScalars K
  fee := c
  add hx hy a z := Arc.add (hx a z) (hy a z)
  smul hc hx a z := hc.smul (hx a z)
end Work

def shot (r : Rig i) (t : Ret) (x : Cord i) : Output i :=
  r.solve t .bare (r.oracle.venue, x)

/-- Controller reading given input `x`. -/
def deltaSeed (r : Rig i) (t t' : Ret) (x : Cord i) : Cord i :=
  back r t' (shot r t x).y (shot r t x).F

variable [Axis.Theory]

/-- A priced and analytic observable. -/
def Reads (W : Work r A P t) (c : ℝ) (g : Output i → KC) : Prop :=
  (W.shop c).Steady (g ∘ shot r t)

/-- Basic controller data (interface to the priced calculus). -/
structure Console (W : Work r A P t) (c : ℝ) : Prop where
  paid {x} : (W.shop c).Small x →
    (r.hearth A P).Paid (r.furnace t) .bare (r.oracle.venue, x)
  y (a z j k) : Reads W c (fun Y => Y.y a z j k)
  F (a z j k) : Reads W c (fun Y => Y.F a z j k)

variable [Fintype σ]
variable {W : Work r A P t} {c p : ℝ}

/-- An admissible list of directions. -/
structure Inputs (W : Work r A P t) (c p : ℝ) (u : σ → Cord i) : Prop where
  mem (j) : u j ∈ (W.shop c).room
  price : Price p u

/-- Knobs for a scalar reading. -/
def measure (r : Rig i) (t : Ret) (u : σ → Cord i)
    (g : Output i → KC) (I : Finset σ) :=
  variation (g ∘ shot r t) 0 u I

variable {u : σ → Cord i} {g : Output i → KC}

theorem Inputs.small (h : Inputs W c p u) {z} (hz : z ∈ disc (c - p) 0) :
    (W.shop c).Small (affine 0 u z) := by
  rw [affine_eq, zero_add]
  have e : Price (c - p) z := by simpa using High.price hz
  exact ⟨(W.shop c).room.sum_mem fun j _ => (W.shop c).room.smul_mem _ (h.mem j),
    Price.sum fun j _ => ((e j).smul (h.price j)).mono (sub_add_cancel c _).ge⟩

theorem Inputs.hol (h : Inputs W c p u) (hg : Reads W c g) :
    Hol (fun z => g (shot r t (affine 0 u z))) (disc (c - p) 0) := by
  intro z hz hs
  refine hg.arc (g := fun x => affine 0 u (z x)) ?_ (fun _ ht => h.small (hs ht))
  simp_rw [← Shop.paint_slot]
  exact (W.shop c).arc_paint _ hz

theorem Inputs.approx [ArcTheory] (h : Inputs W c p u) (hg : Reads W c g) {q}
    (hq : c - p < q) (I) :
    Price (-c - I.card * (c - p) + (q - (c - p)))
      (sift q I (fun z => g (shot r t (affine 0 u z))) - measure r t u g I) := by
  rw [measure, variation_eq_mixed]
  exact price_sift_sub (h.hol hg) (fun _ hz => hg.bd (h.small hz)) hq I

/-- The squarefree readings of the two feedback signals. -/
structure Sampled (W : Work r A P t) (c p : ℝ) (u : σ → Cord i)
    (y F : Finset σ → Cord i) : Prop extends Inputs W c p u where
  yAt (I a z j k) : y I a z j k = measure r t u (fun Y => Y.y a z j k) I
  FAt (I a z j k) : F I a z j k = measure r t u (fun Y => Y.F a z j k) I
  wave (I) : (r.hearth A P).Wave (y I)
  has (I) : (r.hearth A P).Has (F I)

omit [Axis.Theory] in
private theorem share_aux (o : Oracle) (w w' : Air → Raw.Ops (Clock i))
    (d : Air → Avg.Device i) (cap : ℕ) :
    let f := Furnace.mk o w d cap
    let g := Furnace.mk o w' d cap
    f.serve = g.serve ∧ f.finish = g.finish :=
  ⟨rfl, rfl⟩

omit [Axis.Theory] in
private theorem share (r : Rig i) (t t' : Ret) :
    (r.furnace t).serve = (r.furnace t').serve ∧
    (r.furnace t).finish = (r.furnace t').finish :=
  share_aux r.oracle (fun _ => r.dock.ops t) (fun _ => r.dock.ops t')
    (fun _ => r.beacon.device) r.cap

namespace Console
variable (co : Console W c)
include co

variable [BoilerTheory]

theorem ticket {x} (h : (W.shop c).Small x) :
    (r.hearth A P).Ticket (r.furnace t) .bare (r.oracle.venue, x) (shot r t x) :=
  W.lit.ticket (co.paid h)

theorem swap {W' : Work r A P t'} (co' : Console W' c) {x}
    (hx : (W.shop c).Small x) (hd : (W'.shop c).Small (deltaSeed r t t' x)) :
    shot r t x = shot r t' (deltaSeed r t t' x) := by
  have h := co.paid hx
  have hstep : (r.furnace t').step .bare (r.oracle.venue, deltaSeed r t t' x)
      (shot r t x).y = (shot r t x).y := by
    funext a
    have e := (back_eq_iff.mp
      (show back r t' (shot r t x).y (shot r t x).F = deltaSeed r t t' x from rfl) a).symm
    have ef : (shot r t x).F = (r.furnace t).serve .bare r.oracle.venue (shot r t x).y :=
      (r.furnace t).solve_F .bare (r.oracle.venue, x)
    rw [ef, (share r t t').1] at e
    exact e
  have e : (shot r t x).y = (shot r t' (deltaSeed r t t' x)).y :=
    W'.lit.unique (co'.paid hd) (co.ticket hx).graded.y (W.lit.price_y h) hstep
  have finish (t₁ x₁) :
      shot r t₁ x₁ = (r.furnace t).finish .bare r.oracle.venue (shot r t₁ x₁).y := by
    rw [(share r t t₁).2]
    exact (r.furnace t₁).solve_finish .bare (r.oracle.venue, x₁)
  exact (finish t x).trans ((congrArg _ e).trans (finish ..).symm)

end Console

omit [Axis.Theory] [Finite i] [Fintype σ] in
private theorem sift_mem (S : Submodule K (Cord i)) (q : ℝ)
    {v : (σ → K) → Cord i} (hm : ∀ I, v (corner q I) ∈ S) (I) :
    sift q I v ∈ S :=
  S.smul_mem _ (S.sum_mem (fun J _ => S.smul_mem _ (hm J)))

omit [Axis.Theory] [Finite i] [Fintype σ] in
private theorem sift_at (q : ℝ) (I) (v : (σ → K) → Cord i) (a z j k) :
    sift q I v a z j k = sift q I (fun x => v x a z j k) :=
  map_sift (⟨⟨fun y : Cord i => y a z j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    Cord i →ₗ[K] KC) q I v

omit [Axis.Theory] [Fintype σ] in
theorem sift_back (W : Work r A P t) (q : ℝ) (I) (Y F : (σ → K) → Cord i) :
    sift q I (fun z => back r t (Y z) (F z)) =
      back r t (sift q I Y) (sift q I F) := by
  let v := fun z => (Y z, F z)
  have h : sift q I v = (sift q I Y, sift q I F) := Prod.ext
    (map_sift (LinearMap.fst K _ _) q I v) (map_sift (LinearMap.snd K _ _) q I v)
  have e := map_sift (W.drain.restrictScalars K) q I v
  rw [h] at e
  exact e.symm

variable {y F : Finset σ → Cord i} [ArcTheory]

namespace Sampled

variable (st : Sampled W c p u y F) (co : Console W c)
include st co

theorem bound (I : Finset σ) :
    Price (-c - I.card * (c - p)) (y I) ∧ Price (-c - I.card * (c - p)) (F I) := by
  have e (g) (hg : Reads W c g) : Price (-c - I.card * (c - p)) (measure r t u g I) := by
    rw [measure, variation_eq_mixed]
    exact price_mixed (st.toInputs.hol hg) (fun _ hz => hg.bd (st.toInputs.small hz)) I
  constructor
  · intro a z j k
    rw [st.yAt]
    exact e _ (co.y ..)
  · intro a z j k
    rw [st.FAt]
    exact e _ (co.F ..)

variable [RawTheory] [ClockTheory] [BoilerTheory]

theorem grain (W' : Work r A P t') (hz : back r t' (y ∅) (F ∅) = 0) :
    (W'.shop c).Grain (fun z => deltaSeed r t t' (affine 0 u z))
      (fun I => back r t' (y I) (F I)) where
  zero := by
    rw [affine_zero]
    have ey : y ∅ = (shot r t 0).y := by
      funext a z j k
      rw [st.yAt, measure, variation_empty]; rfl
    have ef : F ∅ = (shot r t 0).F := by
      funext a z j k
      rw [st.FAt, measure, variation_empty]; rfl
    rw [deltaSeed, ← ey, ← ef]
    exact hz
  sample := ⟨c - p, fun z hz =>
    let h := co.ticket (st.toInputs.small hz)
    W'.wave_back h.graded.y h.graded.F⟩
  empty := hz
  mem I := W'.wave_back (st.wave I) (st.has I)
  bound := by
    let r₀ (I : Finset σ) := -c - I.card * (c - p) - 10001 * r.oracle.w
    obtain ⟨b, hb⟩ := (Set.finite_range r₀).bddBelow
    exact ⟨b, fun I =>
      (W'.price_back (st.wave I) (st.has I)
        (st.bound co I).1 (st.bound co I).2).mono (hb (Set.mem_range_self I))⟩
  cool I v := by
    let Y := fun z => (shot r t (affine 0 u z)).y
    let G := fun z => (shot r t (affine 0 u z)).F
    let L := v + 10001 * r.oracle.w - (-c - I.card * (c - p)) + (c - p)
    filter_upwards [eventually_gt_atTop (c - p), eventually_ge_atTop L] with q hq hL
    have ih (J) := co.ticket (st.toInputs.small (corner_mem_disc hq J))
    have hw : (r.hearth A P).Wave (sift q I Y) :=
      sift_mem (W.shop c).room q (fun J => (ih J).graded.y) I
    have hh : (r.hearth A P).Has (sift q I G) :=
      sift_mem (W.hasC.restrictScalars K) q (fun J => (ih J).graded.F) I
    have py : Price (-c - I.card * (c - p) + (q - (c - p))) (sift q I Y - y I) := by
      intro a z j k
      change Price _ (sift q I Y a z j k - y I a z j k)
      rw [sift_at, st.yAt]
      exact st.toInputs.approx (co.y ..) hq I
    have pg : Price (-c - I.card * (c - p) + (q - (c - p))) (sift q I G - F I) := by
      intro a z j k
      change Price _ (sift q I G a z j k - F I a z j k)
      rw [sift_at, st.FAt]
      exact st.toInputs.approx (co.F ..) hq I
    change Price v (sift q I (fun z => back r t' (Y z) (G z)) - back r t' (y I) (F I))
    rw [sift_back W']
    change Price v (W'.drain (sift q I Y, sift q I G) - W'.drain (y I, F I))
    rw [← map_sub]
    exact (W'.price_back (W.sub hw (st.wave I)) (W.has_sub hh (st.has I)) py pg).mono
      (by unfold L at hL; linarith only [hL])

open Finset

/-- Back-solving matches the second solver's inputs at every proper
squarefree coefficient ⇒ top response discrepancy given solely by a
linear defect. -/
theorem transfer {W' : Work r A P t'} (co' : Console W' c)
    (hu : 1 < (univ : Finset σ).card)
    {v : σ → Cord i} (ha : ∀ I ≠ univ, back r t' (y I) (F I) = slot 0 v I)
    (hg : Reads W c g) (hg' : Reads W' c g) :
    measure r t u g univ =
      measure r t' v g univ +
        difZ (g ∘ shot r t') 0 (back r t' (y univ) (F univ)) := by
  have hz := (ha ∅ (by intro h; rw [← h, card_empty] at hu; omega)).trans (slot_empty ..)
  refine Shop.reissue hg' (st.grain co W' hz) hu ha
    (g := fun z => g (shot r t (affine 0 u z))) (R := c - p)
    (fun _ he hsm => congrArg g (co.swap co' (st.toInputs.small he) hsm)) ?_
  rw [measure, variation_eq_mixed]
  exact cooled_sift (st.toInputs.hol hg) (fun _ he => hg.bd (st.toInputs.small he)) univ

end Sampled

variable [BoilerTheory] [Avg.PassageTheory]

theorem Console.quiet (co : Console W c) {d : Cord i}
    (hd : (r.hearth A P).Wave d) (hp : Price p d)
    (a) {z} (hz : z ∈ r.oracle.Ω) (hg : Reads W c (fun Y => Y.J a z)) :
    difZ (fun x => (shot r t x).J a z) 0 d = 0 := by
  obtain ⟨v, hv, hvz⟩ : ∃ v, r.oracle.w ≤ v ∧ Price (-v) z.2 := by
    obtain ⟨b, hb⟩ := exists_price z.2
    refine ⟨max r.oracle.w (-b), le_max_left .., hb.mono ?_⟩
    exact neg_le.mp (le_max_right ..)
  let u := fun _ : Unit => d
  have h : Inputs W c p u := ⟨fun _ => hd, fun _ => hp⟩
  apply zero_of_price; intro k
  obtain ⟨q, hq, hk, h1, h2⟩ :
      ∃ q, c - p < q ∧ k ≤ -c - (c - p) + (q - (c - p)) ∧
        10 ^ 5 * v ≤ q + p - r.oracle.w ∧
        k ≤ -q + ((q + p - r.oracle.w) + (q + p - r.oracle.w) / 10) := by
    obtain ⟨q, h⟩ := exists_gt (max (max (c - p) (k + c + 2 * (c - p)))
      (max (10 ^ 5 * v - p + r.oracle.w) (10 * k + 11 * (r.oracle.w - p))))
    simp only [max_lt_iff] at h
    exact ⟨q, h.1.1, by linarith only [h.1.2], by linarith only [h.2.1],
      by linarith only [h.2.2]⟩
  have hJ (x : Cord i) (hx : x ∈ (W.shop c).room) (px : Price (q + p) x) :
      Price ((q + p - r.oracle.w) + (q + p - r.oracle.w) / 10)
        ((shot r t x).J a z - Score.Q (r.oracle.venue a) z) :=
    W.price_J hv h1 (co.paid ⟨hx, px.mono (show c ≤ q + p by linarith only [hq])⟩)
      (by rwa [sub_add_cancel]) a hz hvz
  let f := fun z₀ => (shot r t (affine 0 u z₀)).J a z
  have small : Price k (sift q {()} f) := by
    rw [sift_singleton, step]
    simp only [f, zero_add, affine_zero, affine_unit]
    have e := (hJ _ ((W.shop c).room.smul_mem (mon q) hd)
      ((Price.mon q).smul hp)).sub_trans (hJ 0 (W.shop c).room.zero_mem .zero).sub_symm
    exact ((Price.mon (-q)).smul e).mono h2
  have diff := h.approx hg hq {()}
  rw [measure, variation_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at diff
  have b := small.sub (diff.mono hk)
  change Price k (sift q {()} f - (sift q {()} f - _)) at b
  rw [sub_sub_cancel] at b
  exact b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew
