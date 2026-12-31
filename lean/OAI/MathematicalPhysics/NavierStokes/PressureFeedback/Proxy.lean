module

public import OAI.Analysis.AsymptoticField.MotionOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Almanac.Calendar


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript.Slice

open Analysis.AsymptoticField Set
open Orr NonlinearStack MovingDomain StressInverse
open PolarPhase (pr)
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-!
## Yard cancellations

Accounting for the horizontal refund in Q (Paper III §§RI, RQ).
After slicing a command we have a discrepancy stress on the active
yard. We will work modulo `Cancel`: a small stress, isotropic stresses,
and global roof-supported rebates whose receipts can be realized by
a pose. These include

* horizontal potentials (row curls — zero receipt),
* the negative recoil stress from a skew correction:
  the receipt is bought by the pose with its skew-divergence velocity.

Hence if the command and the sum of the sliced stresses are the same
modulo `Cancel`, they give the desired carry.

We work in K; on the active slab the late compact spatial marker
(roof) has product form (`belt`).
-/

section

variable [Params] {d : ProbeBudget}

/-- The roof on the active slab is this product. -/
abbrev belt (d : ProbeBudget) := d.late ×ˢ MovingDomain.fibre d.K d.act

structure PaidRoof (d : ProbeBudget) (S : Stress) : Prop where
  reg : RegularOn S d.D
  inside : MovingDomain.Inside d.D d.roof S

lemma PaidRoof.zero (d : ProbeBudget) : PaidRoof d 0 :=
  ⟨.const _, .zero⟩

lemma PaidRoof.add {S T} (hs : PaidRoof d S) (ht : PaidRoof d T) : PaidRoof d (S + T) :=
  ⟨hs.reg.add ht.reg, hs.inside.add ht.inside⟩

lemma PaidRoof.sub {S T} (hs : PaidRoof d S) (ht : PaidRoof d T) : PaidRoof d (S - T) :=
  ⟨hs.reg.sub ht.reg, hs.inside.sub ht.inside⟩

lemma PaidRoof.sum {ι : Type*} [Fintype ι] {S : ι → Stress}
    (hs : ∀ i, PaidRoof d (S i)) : PaidRoof d (∑ i, S i) :=
  Finset.sum_induction _ _ (fun _ _ => PaidRoof.add) (zero d) (fun i _ => hs i)

section

variable (c : d.Climate)
include c

lemma roof_belt {p} (hp : p ∈ d.yard) : p ∈ d.roof ↔ p ∈ belt d :=
  ⟨fun h => ⟨h.2.1, (c.layout.omega _ hp.1).2.le h.1⟩,
   fun h => ⟨(c.layout.omega _ hp.1).2.ge h.2, h.1, trivial⟩⟩

lemma to_belt {S : Stress} (h : MovingDomain.Inside d.D d.roof S) :
    MovingDomain.Inside d.yard (belt d) S :=
  fun _ hp hn => (roof_belt c hp).mp (h (c.yard_sub hp) hn)

lemma from_belt {X : Type} [Zero X] {f : ST → X} (hi : MovingDomain.Inside d.yard (belt d) f) :
    MovingDomain.Inside d.D d.roof (d.yard.indicator f) := by
  intro p _ hn
  have hp := mem_of_indicator_ne_zero hn
  rw [indicator_of_mem hp] at hn
  exact (roof_belt c hp).mpr (hi hp hn)

lemma floor_belt : d.floor ⊆ belt d :=
  prod_mono subset_rfl c.layout.body

lemma extend [HarmonicTransfer.FarApart] {S a} (h : MovingDomain.LineExtensionBound d.journal S a)
    (hi : MovingDomain.Inside d.yard (belt d) S) :
    PaidRoof d (d.yard.indicator S) :=
  ⟨(c.extend_lineExtensionBound h hi).reg c.sheet, from_belt c hi⟩

end

variable [HarmonicTransfer.Return.Baseline]

/-- Modulo global cancellations, through a fine price on the yard. -/
def Cancel (d : ProbeBudget) (S : Stress) :=
  ∃ C : Stress, PaidRoof d C ∧ MovingDomain.LineExtensionBound d.journal
    (deviator ∘ (S - C)) (1 / 2) ∧
    ∃ y, d.Money y 1 ∧ d.stress C = d.ρ y

namespace Cancel

variable {S T : Stress}

lemma congr_dev (h : Cancel d S) (he : ∀ p ∈ d.yard, deviator (T p) = deviator (S p)) :
    Cancel d T := by
  obtain ⟨C, hc, hl, he'⟩ := h
  refine ⟨C, hc, hl.congr (fun p hp => ?_), he'⟩
  simp only [Function.comp_apply, Pi.sub_apply, deviator_sub, he p hp]

lemma congr (h : Cancel d S) (he : EqOn T S d.yard) : Cancel d T :=
  h.congr_dev (fun _ hp => by rw [he hp])

lemma spherical (h : Cancel d S)
    (he : ∀ p ∈ d.yard, ∃ c : 𝓡, T p - S p = c • (1 : AsymptoticMatrix3)) :
    Cancel d T := by
  refine congr_dev h fun p hp => ?_
  obtain ⟨c, hc⟩ := he p hp
  rw [← sub_eq_zero, ← deviator_sub, hc, deviator_smul, deviator_one, smul_zero]

variable (o : d.Office)
include o

lemma small (h : MovingDomain.LineExtensionBound d.journal S (1 / 2)) : Cancel d S :=
  ⟨0, .zero _, by rw [sub_zero]; exact Loan.deviator h,
    0, o.pose.toLaws.zero' zero_le_one, by rw [o.ρ_zero, o.stress_zero]⟩

lemma zero : Cancel d 0 :=
  small o ((LineExtensionBound.zero _).mono (by norm_num))

lemma add (hs : Cancel d S) (ht : Cancel d T) : Cancel d (S + T) := by
  obtain ⟨C, hc, hl, x, hx, he⟩ := hs
  obtain ⟨C', hc', hl', x', hx', he'⟩ := ht
  refine ⟨C + C', hc.add hc', ?_, x + x', o.pose.add hx hx', ?_⟩
  · rw [add_sub_add_comm]
    exact ((hl.add hl').mono (max_self _).le).congr fun _ _ => deviator_add ..
  · rw [o.ρ_add hx.valid hx'.valid, o.stress_add hc.reg hc'.reg, he, he']

lemma sum {ι : Type*} [Fintype ι] {g : ι → Stress} (h : ∀ i, Cancel d (g i)) :
    Cancel d (∑ i, g i) :=
  Finset.sum_induction _ _ (fun _ _ => add o) (zero o) (fun i _ => h i)

variable [HarmonicTransfer.FarApart]

open Motor

/-- Upgrade yard cancellations to an actuator carry. -/
lemma carry (c : d.Climate) (k : d.tier = .K)
    (hs : PaidRoof d S) (ht : PaidRoof d T) (h : Cancel d (T - S)) :
    Carry d (d.stress S) T := by
  obtain ⟨C, hc, hl, y, hy, he⟩ := h
  refine ⟨ht.reg, y, hy, ?_⟩
  have m := (ht.sub hs).sub hc
  rw [← he, ← sub_sub, ← o.stress_sub ht.reg hs.reg, ← o.stress_sub (ht.sub hs).reg hc.reg,
    ← o.stress_dev m.reg]
  have hi : MovingDomain.Inside d.D d.roof (deviator ∘ (T - S - C)) :=
    m.inside.of_imp fun _ _ h => by rw [Function.comp_apply, h, deviator_zero]
  exact rebateFor c o (by rw [k]; decide)
    (c.lineExtensionBound_of_journal hl (hi.weaken inter_subset_right)) hi

/-- Skew cancellation by pose. -/
lemma kickback [StressInverse.Law] (w : d.World)
    {P : Stress}
    (hp : MovingDomain.LineExtensionBound d.journal P (d.tier.speed / d.tier.resolution ^ 2))
    (hi : MovingDomain.Inside d.yard (belt d) P)
    (hs : ∀ p ∈ d.yard, (P p)ᵀ = -P p) :
    Cancel d (-MovingDomain.recoilStress d.Y P) := by
  have c := w.toClimate
  obtain ⟨y, R, hy, hr, hy', i, eq⟩ :=
    w.bonus.kickback (c.extend_lineExtensionBound hp hi) (from_belt c hi) hs
  refine ⟨-R, ⟨hr.neg, i.neg⟩, ?_, y, hy, ?_⟩
  · apply Loan.deviator
    refine ((LineExtensionBound.zero _).mono (by norm_num)).congr fun p hp => ?_
    rw [Pi.sub_apply, Pi.neg_apply, Pi.neg_apply, eq hp, sub_self]
  · rw [hy', ← zero_sub, o.stress_sub (PaidRoof.zero d).reg hr, o.stress_zero, zero_sub]

/-- Cancel a stress by row curls. -/
lemma of_row (c : d.Climate)
    (h : ∀ i, ∃ v, MovingDomain.HasLineExtensionBound d.journal v ∧
      MovingDomain.Inside d.yard (belt d) v ∧
      MovingDomain.LineExtensionBound d.journal
        (fun p => S p i - MovingDomain.curlY d.Y v p) (1 / 2)) :
    Cancel d S := by
  choose v hv hi hl using h
  let w (i) := d.yard.indicator (v i)
  let C (i) := MovingDomain.curlY d.Y (w i)
  have hr (i) : RegularOn (w i) d.D := (c.extend_lineExtensionBound (hv i).loan (hi i)).reg c.sheet
  refine ⟨fun p i => C i p, ⟨?_, ?_⟩, ?_, 0, o.pose.toLaws.zero' zero_le_one, ?_⟩
  · exact RegularOn.of_entry (fun i j => (c.move.reg_curlY (hr i)).apply j)
  · intro p hp hn
    by_contra he
    exact hn (Matrix.ext fun i => congrFun
      (((from_belt c (hi i)).curlY c.diff_roof (Y := d.Y)).eq_zero hp he))
  · apply Loan.deviator
    refine LineExtensionBound.of_entry (by norm_num) fun i j => ?_
    have eq : EqOn (w i) (v i) d.yard := fun _ hp => indicator_of_mem hp _
    exact ((hl i).congr fun p hp => congrArg (S p i - ·) <| curlY_congr .rfl <|
      eq.eventuallyEq_of_mem (c.open_yard.isOpen.mem_nhds hp)).apply j
  · rw [o.ρ_zero, ← o.raw_zero]
    refine o.raw_congr fun p hp => ?_
    exact neg_eq_zero.mpr (funext (fun i => c.move.div_curlY (hr i) hp))

end Cancel

end

/-!
## Widths for the Q slice calculation

The calculation lives on the active yard (product). The narrow
rates are the magazine rates — actuator caps. The beacon amplitude
slice is run with the temporal rate at full buyer width throughout
the scan; “wide” joins these two. The proxy frame estimates, even
for the in-place comparisons, cover these directions.
-/

section

open LeadingFrame
variable [Params] {d : ProbeBudget}

abbrev narrow (d : ProbeBudget) := slowRun d d.omega

abbrev bandQ (d : ProbeBudget) := {v : 𝓡 | ‖v‖ ≤ (budget d.tier)⁻¹}

open scoped Classical in
/-- Envelope rates: narrow rates process ordinary commands;
wide also covers the masks in beacon sales. The proxy data have these rates
(the command itself can come with narrower widths). -/
def wide (d : ProbeBudget) : Run AsymptoticVector3 where
  time := ⟨d.days, fun t => if t ∈ scan then bandQ d else d.clock.width t⟩
  land := (narrow d).land

/-- K climate with beacon window. -/
structure Base (d : ProbeBudget) : Prop where
  c : d.Climate
  k : d.tier = .K
  runway : Runway d
  thin : (narrow d).Good
  thick : (wide d).Good

namespace Base

open Stamp.Almanac

variable [HarmonicTransfer.FarApart]

variable {t : 𝓡}

omit [HarmonicTransfer.FarApart] in
private lemma dir_on (ht : t ∈ scan) : (wide d).time.dir t = bandQ d := ite_eq_left ht

omit [HarmonicTransfer.FarApart] in
private lemma dir_off (ht : t ∉ scan) :
    (wide d).time.dir t = (narrow d).time.dir t := ite_eq_right ht

private lemma narrow_dir (c : d.Climate) (ht : t ∈ d.days) :
    (narrow d).time.dir t ⊆ bandQ d :=
  fun _ hv => (c.clock.norm_le ht.1 hv).trans ((c.span ht.1).trans (by ratify d.tier))

private lemma wide_dir (c : d.Climate) (ht : t ∈ d.days) :
    (wide d).time.dir t ⊆ bandQ d := by
  by_cases e : t ∈ scan
  · exact (dir_on e).le
  · rw [dir_off e]; exact narrow_dir c ht

private lemma mono_dir (c : d.Climate) (ht : t ∈ d.days) :
    (narrow d).time.dir t ⊆ (wide d).time.dir t := by
  by_cases e : t ∈ scan
  · rw [dir_on e]; exact narrow_dir c ht
  · exact (dir_off e).ge

private lemma fresh (c : d.Climate) (r : Runway d) (h : (narrow d).Good) :
    (wide d).time.OK where
  open_dom := h.time.open_dom
  zero ht := mono_dir c ht (h.time.zero ht)
  span := top_unique (h.time.span.ge.trans (Submodule.span_mono
    (fun _ hv t ht => mono_dir c ht (hv t ht))))
  move {t v} ht hv a ha := by
    have hm : ‖t + a • v - t‖ < (pr 300)⁻¹ :=
      (slit_add ha).trans_lt (lt_of_le_of_lt (wide_dir c ht hv) (pad_bound d))
    by_cases e : t ∈ scan
    · have e' := PortEnvironment.Watch.scan_near e hm
      exact ⟨r.days e', (dir_on e').trans (dir_on e).symm⟩
    · rw [dir_off e] at hv
      rw [dir_off (fun hs => e (PortEnvironment.Watch.scan_near hs
        ((norm_sub_rev ..).trans_lt hm))), dir_off e]
      exact h.time.move ht hv a ha

lemma make (c : d.Climate) (k : d.tier = .K) (r : Runway d) : Base d := by
  have old := c.magazine_ok.slice c.timing.act_days
  have hl : (lot d d.omega).OK := by
    rw [← ProbeBudget.yard_fibre c.timing.act_days]
    exact old
  have h := run_slow c.timing c.clock _ hl
  refine ⟨c, k, r, h, fresh c r h, h.land, h.ord, h.diameter, ?_⟩
  intro t ht v hv
  exact le_trans (wide_dir c ht hv) (by ratify d.tier)

variable (h : Base d)
include h

lemma merge : (narrow d).sheet.Sub (wide d).sheet :=
  ⟨subset_rfl, fun hp _ hv => hv.imp_left fun e => ⟨e.1, mono_dir h.c hp.1 e.2⟩⟩

lemma journal : d.journal.sheet.Sub (narrow d).sheet := h.c.journal_magazine

omit [HarmonicTransfer.FarApart] in
lemma fast : (fastRun d d.omega).sheet.Sub (wide d).sheet :=
  ⟨prod_mono h.runway.days subset_rfl,
    fun hp _ hv => hv.imp_left fun e => ⟨e.1, (dir_on hp.1).ge e.2⟩⟩

lemma armor : (wide d).sheet.Sub (PortEnvironment.thick d.tier) :=
  ⟨subset_univ _, fun hp _ hv =>
    (fast_thick d d.omega).dir (x := (_, _)) ⟨PortEnvironment.Watch.scan_a, hp.2⟩
      (hv.imp_left fun e => ⟨e.1, wide_dir h.c hp.1 e.2⟩)⟩

lemma reach (ht : t ∈ d.days) {v} (hv : v ∈ (wide d).time.dir t) :
    ‖v‖ < Ports.reach t / pr 541 := by
  by_cases e : t ∈ scan
  · have r := (PortEnvironment.Watch.scan_slot e).2.2
    exact lt_of_le_of_lt (wide_dir h.c ht hv) (by rw [h.k]; trop [r])
  rw [dir_off e] at hv
  refine (h.c.clock.norm_le ht.1 hv).trans_lt ((h.c.timing.dial.span_le t).trans_lt ?_)
  have g := h.c.timing.gap
  rw [h.k] at g
  trop [g, Ports.reach_pos t]

end Base

/-! ## Spatial prices through the anchor -/

/-- K desk anchor direction (label derivation through the late frame),
scaled by the vertical resolution. -/
def lever (d : ProbeBudget) (i : Fin 3) (x : AsymptoticVector3) :=
  (Geo.rod d.tier.Z)⁻¹ • (d.basis x *ᵥ asymptoticUnitVec i)

def levers (d : ProbeBudget) := range (lever d)

variable {Y : Type} [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] {a : ℝ}

private lemma at_lever (f : ST → Y) (p : ST) (i) :
    dirDerivWithin univ (0, lever d i p.2) f p = (Geo.rod d.tier.Z)⁻¹ • d.anchored i f p := by
  rw [ProbeBudget.anchored, ← dirDerivWithin_smul_dir]
  rw [lever, Prod.smul_mk, smul_zero]

variable [HarmonicTransfer.FarApart]

/-- Through the recharged frame we can take a physical curl at about
the vertical allowance. It's enough to recover the price in the
journal. -/
lemma Base.curl (h : Base d)
    {v : Vec} (hv : Watch (narrow d) (levers d) v a) :
    MovingDomain.LineExtensionBound d.journal (MovingDomain.curlY d.Y v)
      ((d.tier.Z * a) * d.tier.G) := by
  have z : 0 < d.tier.Z := Real.exp_pos _
  have nr := Geo.norm_rod z
  have nz := norm_ne_zero_iff.mp (nr.trans_ne z.ne')
  let F (p : ST) := MovingDomain.frame v p * d.basis p.2
  have f : MovingDomain.LineExtensionBound d.journal F (d.tier.Z * a) := by
    apply LineExtensionBound.of_entry (mul_nonneg z.le hv.bill.nonneg)
    intro i j
    have bj := (hv.space _ (mem_range_self j)).restrict h.journal
    refine ((((LineExtensionBound.const _ (Geo.rod d.tier.Z)).smul bj).apply i).mono
      (le_of_eq (by rw [nr]))).congr fun p hp => ?_
    beta_reduce
    rw [at_lever, smul_inv_smul₀ nz]
    have ok := h.c.journal_ok.sheet
    have reg := ((hv.bill.restrict h.journal).reg ok).regAt (ok.open_dom.mem_nhds hp)
    rw [ProbeBudget.anchored, ← MovingDomain.frame_mulVec reg,
      Matrix.mulVec_mulVec, asymptoticUnitVec, Matrix.mulVec_single_one]
    rfl
  refine axial_lineExtensionBound ((f.matMul h.c.frameInv_bill).congr fun p hp => ?_)
  change MovingDomain.frame v p * (MovingDomain.frame d.Y p)⁻¹ = _
  beta_reduce
  rw [ProbeBudget.frameLate, Matrix.mul_inv_rev]
  unfold F
  rw [mul_assoc, ← mul_assoc (d.basis p.2),
    Matrix.mul_nonsing_inv _ (h.c.basis_det hp.2).isUnit, one_mul]

end

/-!
## Proxy frame

In K we have to allow an oscillatory component in the actual
velocity gradient during the active days. The three-plane calculation
uses a proxy vacuum model over the same labels with old frame $F$
(see Seal).

* $D$ is symmetric trace free.
* $n=F^{-T} e_z$. We need the equations of motion of **horizontal
  columns** of $F$, and of $n$. These are the same if we add any
  multiple of $a⊗n$ to $D$ ($a$ tangent to $n$).
* Up to cheap stress errors, actual $A = D + χ a⊗n$,
  actual frame the same on horizontal columns, actual normal $n$.
* Profiles $χ$ (and the lane marks) are stationary functions of
  the vertical label of local mean one: we have a small primitive
  of profile minus one.

This is enough to use the proxy entirely in the original labels.
We express the relevant late reanchoring via `levers`;
we won't need prices on a first anchor derivative of any of the
comparison errors.
-/

section

variable [Params] {d : ProbeBudget}

def ways (d) := landWays (levers d)

def full (d) := insert (fun _ => (1, 0)) (ways d)

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] (b : Base d)

/-- Price through one anchor derivative (scaled) in addition to the
whole magazine sheet. -/
abbrev Base.Tag (f : ST → Y) := MovingDomain.Duty b.thin.ok (ways d) f

/-- Including temporal first derivative (no mixed derivative required). -/
abbrev Base.Dated (f : ST → Y) := MovingDomain.Duty b.thin.ok (full d) f

/-- Both, for the wide run. -/
abbrev Base.Gilt (f : ST → Y) := MovingDomain.Duty b.thick.ok (full d) f

variable {f : ST → Y} {a : ℝ} {s : MovingDomain.Sheet ST} {ok : s.OK}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Duty.tag
    (h : MovingDomain.Duty ok (full d) f a) : MovingDomain.Duty ok (ways d) f a :=
  ⟨h.loan, fun _ hv => h.rate _ (.inr hv)⟩

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Duty.pay_dot
    (h : MovingDomain.Duty ok (full d) f a) :
      MovingDomain.LineExtensionBound s (MovingDomain.dot f) a :=
  h.rate _ (.inl rfl)

lemma stamp (h : MovingDomain.Duty ok (ways d) f a)
    (t : MovingDomain.LineExtensionBound s (MovingDomain.dot f) a) :
    MovingDomain.Duty ok (full d) f a := by
  refine ⟨h.loan, ?_⟩
  rintro _ (rfl | hv)
  · exact t
  · exact h.rate _ hv

lemma stamp_anchor [ModelVectorSpace Y Y₀]
    (hf : MovingDomain.LineExtensionBound s f a)
    (ht : MovingDomain.LineExtensionBound s (MovingDomain.dot f) a)
    (hg : ∀ i, MovingDomain.LineExtensionBound s (d.anchored i f) (d.tier.Z * a)) :
    MovingDomain.Duty ok (full d) f a := by
  have h : 0 < d.tier.Z := Real.exp_pos _
  refine stamp ⟨hf, ?_⟩ ht
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine (((LineExtensionBound.const _ _).smul
    (hg i)).congr fun _ _ => at_lever ..).mono ?_
  rw [norm_inv, Geo.norm_rod h, inv_mul_cancel_left₀ h.ne']

lemma Base.trim [HarmonicTransfer.FarApart] {w}
    (h : MovingDomain.Duty b.thick.ok w f a) : MovingDomain.Duty b.thin.ok w f a :=
  ⟨h.loan.restrict b.merge, fun _ hv => (h.rate _ hv).restrict b.merge⟩

end

abbrev Signal := ST → 𝓡

structure Proxy where
  F : Stress
  D : Stress
  a : Vec
  χ : Signal

def Proxy.inv (p : Proxy) (z : ST) := (p.F z)⁻¹
def Proxy.n (p : Proxy) (z : ST) := (p.inv z)ᵀ *ᵥ asymptoticUnitVec 2
def Proxy.den (p : Proxy) (z : ST) := (p.n z ⬝ᵥ p.n z)⁻¹
def Proxy.wave (p : Proxy) (z : ST) := Matrix.vecMulVec (p.a z) (p.n z)
def actual (d : ProbeBudget) (z : ST) := ((MovingDomain.frame d.Y z)⁻¹)ᵀ *ᵥ asymptoticUnitVec 2

def Proxy.error (p : Proxy) (d : ProbeBudget) (z : ST) :=
  d.A z - (p.D z + p.χ z • p.wave z)

/-- Mean-one mark or wave profile: frozen, with a small vertical primitive
after centering. -/
structure Bell (d : ProbeBudget) (χ : Signal) : Prop where
  fee : MovingDomain.LineExtensionBound (wide d).sheet χ 1
  still : ∀ z ∈ d.yard, MovingDomain.dot χ z = 0
  primitive : ∃ f, MovingDomain.LineExtensionBound (wide d).sheet f (pr 800)⁻¹ ∧
    ∀ z ∈ d.yard, MovingDomain.labelGrad f z = (χ z - 1) • asymptoticUnitVec 2

abbrev ink := pr 539
abbrev dust := (pr 557)⁻¹

/-- Proxy vacuum equations needed below. No equation on the vertical
column itself. -/
structure Snapshot (p : Proxy) (z : ST) : Prop where
  det : (p.F z).det = 1
  trace : (p.D z).trace = 0
  symm : (p.D z)ᵀ = p.D z
  tangent : p.a z ⬝ᵥ p.n z = 0
  column (v : AsymptoticVector3) : v 2 = 0 →
    MovingDomain.dot p.F z *ᵥ v = p.D z *ᵥ (p.F z *ᵥ v)
  normal : MovingDomain.dot p.n z = -(p.D z *ᵥ p.n z)

/-- Data for slicing: proxy motion, wave profile χ, and comparisons
with the actual motion. The Seal will extract this from Atlas:
Snapshot uses the algebraic fields of Guide, the Gilt bounds also use
its bills, the errors use the Stamp. Packaging as Mock allows us to work
with just the vacuum equations, without reference to a specific source. -/
structure Mock (b : Base d) (p : Proxy) : Prop where
  snap : ∀ {z}, z ∈ d.yard → Snapshot p z
  frame : b.Gilt p.F ink
  inv : b.Gilt p.inv ink
  grad : b.Gilt p.D ink
  tangent : b.Gilt p.a ink
  den : b.Gilt p.den ink
  bell : Bell d p.χ
  normal : MovingDomain.LineExtensionBound (wide d).sheet (p.n - actual d) dust
  error : MovingDomain.LineExtensionBound (wide d).sheet (p.error d) dust

  axes (v : AsymptoticVector3) : v 2 = 0 → ‖v‖ ≤ 1 →
    MovingDomain.LineExtensionBound (wide d).sheet
      (fun z => (MovingDomain.frame d.Y z - p.F z) *ᵥ v) dust

section algebra
open Matrix

namespace Snapshot
variable {p : Proxy} {z : ST} (s : Snapshot p z)

omit [Params]
lemma inv_last (v : AsymptoticVector3) : p.n z ⬝ᵥ v = (p.inv z *ᵥ v) 2 := by
  rw [Proxy.n, dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  simp [asymptoticUnitVec]

include s

lemma unit : IsUnit (p.F z).det := by rw [s.det]; exact isUnit_one

lemma last (v : AsymptoticVector3) : p.n z ⬝ᵥ (p.F z *ᵥ v) = v 2 := by
  rw [inv_last, Proxy.inv, inv_mulVec _ s.unit]

lemma ne : p.n z ≠ 0 := by
  intro h
  have h' := s.last (asymptoticUnitVec 2)
  simp [h, asymptoticUnitVec] at h'

lemma square : p.n z ⬝ᵥ p.n z ≠ 0 := (asymptoticVector_dot_self_pos s.ne).ne'

end Snapshot

end algebra

variable {p : Proxy} {b : Base d}

namespace Mock
variable (m : Mock b p)
include m

lemma normal_price : b.Gilt p.n ink :=
  ((m.inv.transpose.mulVec (.const (asymptoticUnitVec 2))).mono
    (by rw [norm_asymptoticUnitVec, mul_one]))

lemma normal_fee [HarmonicTransfer.FarApart] : b.Dated p.n ink := b.trim m.normal_price

end Mock

namespace Bell
variable {χ : Signal} (q : Bell d χ)

include q

lemma ac : MovingDomain.LineExtensionBound (wide d).sheet (fun z => χ z - 1) 1 :=
  q.fee.sub_same ((LineExtensionBound.const _ 1).mono (by rw [norm_one]))

end Bell

end

end PressureFeedback.ApertureScript.Slice

end

end OAI.MathematicalPhysics.NavierStokes
