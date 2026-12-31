module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Restart.Validation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.MomentUpgradeOnInterval
import OAI.Analysis.AsymptoticField.ElemBasic


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments.Restart

open Chamber Set Filter
open scoped ContDiff FastVector

section

def wind (L σ : ℝ) (H w : VF) := H + σ • biotSavart L w

def gen (L ν σ : ℝ) (H w : VF) : VF :=
  ν • coordLaplacian w - lieTwo (wind L σ H w) w

/-- One restart's data (d is its short time unit). -/
structure Pick where
  (d center ν σ : ℝ)
  G : Movie

namespace Pick

/-- Slab coordinate to time. -/
def time (p : Pick) (s : ℝ) := p.center + p.d * s

def factor (p : Pick) := p.d * p.σ
def visc (p : Pick) := p.d * p.ν

def ambient (p : Pick) : Movie :=
  fun s => p.d • p.G (p.time s)

/-- Scale the corrected trajectory K as an approximate solution,
absorbing also the frozen speed σ into the vorticity. -/
def draft (p : Pick) (K : Movie) : Movie :=
  fun s => p.factor • K (p.time s)

def residue (p : Pick) (L : ℝ) (ν σ : ℝ → ℝ) (H J K : Movie) : Movie :=
  fun s =>
    let t := p.time s
    (p.d * p.factor) • (gen L (ν t) (σ t) (H t) (J t) - gen L p.ν p.σ (p.G t) (K t))

end Pick

structure Fits (p : Pick) (a b L : ℝ) : Prop where
  short : 0 < p.d
  pos : 0 < p.ν
  timing : MapsTo p.time slab (Ico a b)
  field : CxPer ∞ L p.G univ

variable {p : Pick} {a b L : ℝ} {H J K : Movie} {ν σ : ℝ → ℝ}

theorem Pick.der (p : Pick) (s : ℝ) : HasDerivAt p.time p.d s := by
  simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul p.d).const_add p.center

private theorem Fits.later (g : Fits p a b L) (s : ℝ) :
    MapsTo p.time (slab ∩ Ici s) (Ico a b ∩ Ici (p.time s)) :=
  fun _ ht => ⟨g.timing ht.1,
    add_le_add_right (mul_le_mul_of_nonneg_left ht.2 g.short.le) _⟩

private theorem Fits.after (g : Fits p a b L) {F : Movie} (h : CxRPer ∞ L F (Ico a b)) :
    CxRPer ∞ L (F ∘ p.time) slab where
  slice _ ht := h.slice _ (g.timing ht)
  bdd m hm := by
    obtain ⟨M, hM⟩ := h.bdd m hm
    exact ⟨M, fun _ ht => hM _ (g.timing ht)⟩
  tendsto m hm t ht :=
    (h.tendsto m hm _ (g.timing ht)).comp
      ((p.der t).continuousAt.continuousWithinAt.tendsto_nhdsWithin (g.later t))

theorem Pick.speed (p : Pick) (L K s) :
    induced L p.ambient (p.draft K) s =
      p.d • wind L p.σ (p.G (p.time s)) (K (p.time s)) := by
  change p.d • p.G (p.time s) + biotSavart L (p.factor • K (p.time s)) = p.d •
    (p.G (p.time s) + p.σ • biotSavart L (K (p.time s)))
  rw [biotSavart_smul, smul_add, factor, mul_smul]

private theorem match_gen (p : Pick) (L K s x) :
    p.visc • coordLaplacian (p.draft K s) x - lieTwo
      (induced L p.ambient (p.draft K) s) (p.draft K s) x =
      (p.d * p.factor) • gen L p.ν p.σ (p.G (p.time s)) (K (p.time s)) x := by
  rw [Pick.speed, Pick.visc, Pick.draft]
  have heat : coordLaplacian (p.factor • K (p.time s)) x =
    p.factor • coordLaplacian (K (p.time s)) x :=
    coordLaplacian_const_smul p.factor (K (p.time s)) x
  rw [heat, lieTwo_op.const_smul_left_pi, lieTwo_op.const_smul_right_pi]
  simp only [gen, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul]
  rw [mul_right_comm p.d p.ν]

variable [KernelTheory]

private theorem cxgen {I : Set ℝ} (hL : 0 < L) (hn : BRCOn ν I) (hs : BRCOn σ I)
    (h : CxRPer ∞ L H I) (g : CxRPer ∞ L J I) :
    CxRPer ∞ L (fun t => gen L (ν t) (σ t) (H t) (J t)) I := by
  have w : CxRPer ∞ L (fun t => wind L (σ t) (H t) (J t)) I :=
    h.add ((g.biotSavart hL).smul_time hs hL) hL
  refine (IsTransport.lieTwo.rhs (k := ∞) hL hn w g CxRPer.zero (by decide) (by decide)).congr ?_
  intro t _
  funext x
  exact (add_zero _).symm

private theorem cxresidue (r : Rolls a b L ν σ H J K) (g : Fits p a b L) :
    CxRPer ∞ L (p.residue L ν σ H J K) slab := by
  have hL := zero_lt_one.trans_le r.period
  have n : BRCOn ν (Ico a b) :=
    ⟨r.nu, 1, fun _ ht => by
      have b := (r.bounds _ ht).1
      rw [Real.norm_of_nonneg b.1.le]
      exact b.2⟩
  have s : BRCOn σ (Ico a b) :=
    ⟨r.speed, 2, fun _ ht => by
      have b := (r.bounds _ ht).2
      rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans b.1)]
      exact b.2⟩
  have old := cxgen hL n s r.ambient (r.vort.mono Ico_subset_Icc_self)
  have field := (g.field.mono (subset_univ _)).cxRPer hL (isCompact_Icc (a := a) (b := b))
  have reference := cxgen hL (.const p.ν) (.const p.σ) field (r.corr.cxRPer hL isCompact_Icc)
  exact (g.after (old.sub (reference.mono Ico_subset_Icc_self) hL)).smul_time
    (.const (p.d * p.factor)) hL

/-- Equation including the raw-vorticity and variable-coefficient
errors bundled into a single source, the residue. -/
theorem makeDraft (r : Rolls a b L ν σ H J K) (g : Fits p a b L) :
    Draft L p.visc p.ambient (p.draft K) (p.residue L ν σ H J K) := by
  have tcont : ContinuousOn p.time slab :=
    fun s _ => (p.der s).continuousAt.continuousWithinAt
  have fits : MapsTo p.time slab (Icc a b) :=
    g.timing.mono_right Ico_subset_Icc_self
  refine ⟨r.period, mul_pos g.short g.pos,
    (g.field.param _ tcont (mapsTo_univ ..)).smul_time (c := fun _ => p.d) continuousOn_const,
    (r.corr.param _ tcont fits).smul_time (c := fun _ => p.factor) continuousOn_const,
    ?_, cxresidue r g, ?_⟩
  · have init : (-2 : ℝ) ∈ slab := left_mem_Icc.mpr (by norm_num)
    funext x
    change coordDivergence (fun y => p.factor • K (p.time (-2)) y) x = 0
    rw [coordDivergence_op.const_smul, r.kdiv _ (fits init), Pi.zero_apply, smul_zero]
  · intro x
    have dt : HasDerivR (fun t => K t x) (fun t => gen L (ν t) (σ t) (H t) (J t) x)
        (Ico a b) :=
      (r.eqn x).mono Ico_subset_Icc_self
    refine ⟨(dt.cont.comp tcont g.timing).const_smul p.factor, ?_⟩
    intro s hs
    simp only [match_gen, Pick.residue, Pi.smul_apply, Pi.sub_apply]
    rw [smul_sub, add_sub_cancel, mul_comm p.d p.factor, mul_smul]
    exact ((dt.deriv _ (g.timing hs)).scomp s (p.der s).hasDerivWithinAt
      (g.later s)).const_smul p.factor

end

/-!
## Cheap scaled vorticity, velocity and gradient

The sole singular spatial estimate needed for the cost of the
comparison on the short restart is a one-log bound. Work on
unscaled slices.
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

private theorem free {A : RepresentativeSequence ℝ} (h : Rapid A) : Fee A 0 := by
  simpa using Fee.ofRep (represents_zero_iff.mpr h)

theorem inherit_fee {E : Type} [SeminormedAddCommGroup E] {u v : RepresentativeSequence E} {P : ℝ}
    (h : Fee (fun i => ‖u i‖) P) (e : Rapid (u - v)) : Fee (fun i => ‖v i‖) P := by
  refine (((free e.mag).add h).mono (max_le h.nonneg le_rfl)).of_norm_le ?_
  exact holds_of_all fun i => by
    rw [mag_apply, Pi.sub_apply, norm_sub_rev]; exact norm_le_norm_sub_add ..

theorem fee_log {A : RepresentativeSequence ℝ} (h : PolyGrowth A) (one : Ev i, 1 ≤ A i) :
    Fee (fun i => Real.log (A i)) 1 :=
  have r := DCol.represents_lift h
  have pos := zero_lt_one.trans_le (Represents.one.le r one)
  (Fee.ofRep (r.clog pos.ne')).mono (norm_clog_le _)

/-- Raw budget B (a power; valuation P²). -/
def ample (P : ℝ) := scalePower (Real.log (P ^ 2))
def Ample (P : ℝ) := cpowN (Real.log (P ^ 2))

theorem ample_represents (P : ℝ) : Represents (ample P) (Ample P) := represents_cpowN _

theorem ample_norm {P : ℝ} (h : 1 < P) : ‖Ample P‖ = P ^ 2 :=
  norm_cpowN_log (pow_pos (zero_lt_one.trans h) _)

theorem ample_top {P : ℝ} (h : 1 < P) : Tendsto (ample P) ultra atTop :=
  scalePower_tendsto (Real.log_pos (one_lt_pow₀ h (by decide)))

theorem ample_spend {P : ℝ} {A : RepresentativeSequence ℝ} (hp : 1 < P) (h : Fee A P) :
    Ev i, A i ≤ ample P i := by
  obtain ⟨_, r, h⟩ := h
  have p := zero_lt_one.trans hp
  exact (r.eventually_lt (r := Real.log (P ^ 2)) (by
    rw [Real.exp_log (by positivity)]
    exact h.trans_lt (lt_self_pow₀ hp (by decide)))).mono fun _ g => (le_abs_self _).trans g.le

theorem ample_fee {P : ℝ} (h : 1 < P) : Fee (ample P) (P ^ 2) :=
  (Fee.ofRep (ample_represents P)).mono (ample_norm h).le

omit [Scale] in
private theorem grad_moll [KernelTheory] {L C A : ℝ}
    (hL : 1 ≤ L) (hc : 1 ≤ C) {f : VF} (j : JetBoundOn 1 1 1 f univ C)
    (h : ∀ y, ‖f y‖ ≤ A) (x : R3) :
    ‖fderiv ℝ (biotSavart L f) x‖ ≤
      singularC 3 newtonC * ((1 + Real.log (L * C)) * A + 1) := by
  have cp := zero_lt_one.trans_le hc
  have seen : SeesAtMost L L f x := .self (zero_lt_one.trans_le hL)
  simpa only [div_inv_eq_mul, inv_mul_cancel₀ cp.ne'] using
    biotSavart_log j seen (inv_pos.mpr cp) ((inv_le_one_of_one_le₀ hc).trans hL) h

/-- Polynomial gradient costs only a log; one power to spare. -/
private theorem grad_cost [KernelTheory] {P : ℝ} (hp : 1 < P) {L : RepresentativeSequence ℝ}
    (hL : Ev i, 1 ≤ L i) (l : PolyGrowth L) {f : RepresentativeSequence VF} (h : Soft 1 f)
    (cost : ∀ x : RepresentativeSequence R3, Fee (fun i => ‖f i (x i)‖) P)
      (x : RepresentativeSequence R3) :
    Fee (fun i => ‖fderiv ℝ (biotSavart (L i) (f i)) (x i)‖) (P ^ 2) := by
  have val : Ev i, ∀ y, ‖f i y‖ ≤ ample P i :=
    holds_all_dep.mpr fun y => ample_spend hp (cost y)
  obtain ⟨B, b, h⟩ := h
  let C : RepresentativeSequence ℝ := fun i => 1 + ‖B i‖
  have c (i) : 1 ≤ C i := le_add_of_nonneg_right (norm_nonneg _)
  have lc := fee_log (l.mul (y := C) ((PolyGrowth.const 1).add b.poly.mag))
    (hL.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi (c _))
  have w := ((Fee.fixed 1).add lc).mono (max_le le_rfl le_rfl)
  have add := (w.mul (ample_fee hp)).add (Fee.fixed 1)
  refine ((add.mono (max_le (one_mul _).le (one_le_pow₀ hp.le))).const_mul
    (singularC 3 newtonC)).of_norm_le ?_
  filter_upwards [hL, h, val] with i hi j v
  exact grad_moll hi (c i) (j.weaken ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one))) v _

/-- Joint marks of logged J, K at one time. -/
structure Marks (J K : RepresentativeSequence VF) : Prop where
  j : Soft 20 J
  k : Soft 20 K
  corr (x : RepresentativeSequence R3) : Rapid (fun i => K i (x i) - J i (x i))

theorem marks {w : Reel} {t} (l : Logs w) (g : w.Has t) : Marks (slice w.J t) (slice w.K t) :=
  have p := l.rolls.mono fun _ u => zero_lt_one.trans_le u.period
  ⟨paid_of_periodic p ((l.rolls.and g).mono fun _ h => h.1.vort.slice _ h.2) (l.jpoly _ g),
   paid_of_periodic p ((l.rolls.and g).mono fun _ h => h.1.corr.slice _ h.2) (l.kpoly _ g),
   fun x => l.corr t x g⟩

/-- Data for the proof of `Moment.collect`. -/
structure Goal where
  w : Reel
  (P R : ℝ)
  (ν σ : 𝓡)
  r : RepresentativeSequence ℝ
  H : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3
  log : Logs w
  fees : Fees w P ν σ
  span : Short (Hyper.mk w.a) (Hyper.mk w.b)
  n : Terms P R r
  sky : Copies (Hyper.mk w.a) (Hyper.mk w.b) w.H H
  warp : WarpFee (Hyper.mk w.a) (Hyper.mk w.b) R P⁻¹ H P

namespace Goal

variable (z : Goal)

theorem length : Ev i, 1 ≤ z.w.L i := z.log.rolls.mono fun _ r => r.period

theorem pos : Ev i, 0 < z.w.L i := z.length.mono fun _ h => zero_lt_one.trans_le h

theorem shadowK {t} (ht : z.w.Has t) : Shadow 15 (slice z.w.J t) (slice z.w.K t) := by
  have m := marks z.log ht
  exact shadow m.j m.k (fun x =>
    (m.corr x).neg.congr (holds_of_all fun _ => neg_sub ..))

theorem softH {t} (ht : z.w.At t) : Soft 20 (slice z.w.H t) :=
  paid_of_periodic z.pos
    ((z.log.rolls.and ht).mono fun _ h => h.1.ambient.slice _ h.2) (z.log.hpoly _ ht)

theorem feeK {t} (ht : z.w.At t) (x : RepresentativeSequence R3) :
    Fee (fun i => ‖z.w.K i (t i) (x i)‖) z.P :=
  inherit_fee (z.fees.vort _ x ht)
    ((z.shadowK (t := t) (ht.mono fun _ h => Ico_subset_Icc_self h)).diff.gone x)

abbrev budget := ample z.P

theorem budget_top : Tendsto z.budget ultra atTop := ample_top z.n.pay

theorem budget_fee : Fee z.budget (z.P ^ 2) := ample_fee z.n.pay

end Goal

/-! ### Validation -/

-- Sequence notation; p : Ns Pick.
namespace Run

def time (p : RepresentativeSequence Pick) (s : RepresentativeSequence ℝ) :
    RepresentativeSequence ℝ := fun i => (p i).time (s i)
def externalField (p : RepresentativeSequence Pick) : RepresentativeSequence Movie := fun i => (p i).G

/-- Velocity computed from corrected vorticity with frozen data but still
in original units and original time. -/
def windward (z : Goal) (p : RepresentativeSequence Pick) : RepresentativeSequence Movie :=
  fun i t => wind (z.w.L i) (p i).σ ((p i).G t) (z.w.K i t)

def visc (p : RepresentativeSequence Pick) : RepresentativeSequence ℝ := fun i => (p i).visc
def ambient (p : RepresentativeSequence Pick) : RepresentativeSequence Movie := fun i => (p i).ambient
def draft (z : Goal) (p : RepresentativeSequence Pick) :
    RepresentativeSequence Movie := fun i => (p i).draft (z.w.K i)
def residue (z : Goal) (p : RepresentativeSequence Pick) : RepresentativeSequence Movie :=
  fun i => (p i).residue (z.w.L i) (z.w.ν i) (z.w.σ i) (z.w.H i) (z.w.J i) (z.w.K i)
/-- Exact solution in slab coordinates. -/
def actual (z : Goal) (p : RepresentativeSequence Pick) : RepresentativeSequence Movie :=
  restart z.w.L (visc p) (ambient p) (draft z p)

end Run

open Run

/-- Conditions needed for validation (material tests use more). -/
structure Active (z : Goal) (p : RepresentativeSequence Pick) (d : 𝓡) : Prop where
  fits : Ev i, Fits (p i) (z.w.a i) (z.w.b i) (z.w.L i)
  pos : 0 < d
  short : ‖d‖ * z.P ^ 5 < 1
  width : Represents (fun i => (p i).d) d
  nu : Represents (fun i => (p i).ν) z.ν
  speed : Represents (fun i => (p i).σ) z.σ
  ranges : Ev i, (p i).ν ≤ 1 ∧ (p i).σ ∈ Icc (1 / 2) 2
  compares {s} : Runtime s → Shadow 15 (slice z.w.H (time p s)) (slice (externalField p) (time p s))
  grad {s} : Runtime s → ∀ x : RepresentativeSequence R3,
    Fee (fun i => ‖fderiv ℝ ((p i).G ((p i).time (s i))) (x i)‖) (z.P ^ 4)

namespace Active

variable {z : Goal} {p : RepresentativeSequence Pick} {d : 𝓡} {s : RepresentativeSequence ℝ}

theorem atTime (a : Active z p d) (hs : Runtime s) : z.w.At (time p s) :=
  (a.fits.and hs).mono fun _ h => h.1.timing h.2

theorem hasTime (a : Active z p d) (hs : Runtime s) : z.w.Has (time p s) :=
  ((a.fits.and hs).mono fun _ h => Ico_subset_Icc_self (h.1.timing h.2))

theorem speed_fee (a : Active z p d) : Fee (fun i => (p i).σ) 1 :=
  (Fee.fixed 2).of_abs_le (a.ranges.mono fun _ h =>
    (abs_le.mpr ⟨(by norm_num : (-(2 : ℝ)) ≤ 1 / 2).trans h.2.1, h.2.2⟩).trans (le_abs_self _))

theorem factor (a : Active z p d) : Represents (fun i => (p i).factor) (d * z.σ) :=
  a.width.mul a.speed

theorem visc (a : Active z p d) : Represents (fun i => (p i).visc) (d * z.ν) :=
  a.width.mul a.nu

end Active

theorem Shadow.scale {k} {u v : RepresentativeSequence VF} (h : Shadow k u v)
    {a b : RepresentativeSequence ℝ} {x : 𝓡} (ha : Represents a x) (hb : Represents b x) :
    Shadow k (fun i => a i • u i) (fun i => b i • v i) :=
  h.smul ha.poly hb.poly ((ha.eq_iff hb).mp rfl)

/-- The short time rescaling cheapens the fields after freezing. -/
private theorem cheap {z : Goal} {p : RepresentativeSequence Pick} {d : 𝓡} (a : Active z p d)
    {f X : RepresentativeSequence ℝ} {k : ℕ} (le : k ≤ 5)
    (field : Fee X (z.P ^ k)) (factor : Fee f ‖d‖) :
    Ev i, |f i| * X i ≤ 1 / 4 := by
  have price : Fee (fun i => |f i|) ‖d‖ :=
    factor.of_abs_le (holds_of_all fun i => (abs_abs _).le)
  obtain ⟨_, r, h⟩ := (price.mul field).const_mul 4
  have lt := h.trans_lt ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ z.n.pay.le le) (norm_nonneg _)).trans_lt a.short)
  filter_upwards [r.eventually_lt (r := 0) (by rwa [Real.exp_zero])] with i hi
  rw [scalePower_zero, Pi.one_apply] at hi
  have e := (le_abs_self _).trans hi.le
  exact (le_div_iff₀' (by norm_num)).mpr e

variable [KernelTheory]

namespace Active

variable {z : Goal} {p : RepresentativeSequence Pick} {d : 𝓡} {s : RepresentativeSequence ℝ}

theorem wind_shadow (a : Active z p d) (hs : Runtime s) :
    Shadow 15 (slice z.w.vel (time p s)) (slice (windward z p) (time p s)) :=
  (a.compares hs).add (((z.shadowK (a.hasTime hs)).biot z.pos z.log.per).scale
    (z.fees.speed _ (a.atTime hs)) a.speed)

theorem wind_fee (a : Active z p d) (hs : Runtime s) (x : RepresentativeSequence R3) :
    Fee (fun i => ‖windward z p i (time p s i) (x i)‖) z.P :=
  inherit_fee (z.fees.vel _ x (a.atTime hs)) ((a.wind_shadow hs).diff.gone x)

private theorem wind_grad (a : Active z p d) (hs : Runtime s) (x : RepresentativeSequence R3) :
    Fee (fun i => ‖fderiv ℝ (windward z p i (time p s i)) (x i)‖) (z.P ^ 4) := by
  have k := (z.shadowK (a.hasTime hs)).last.weaken (j := 1) (by decide)
  have far := grad_cost z.n.pay z.length z.log.per k (z.feeK (a.atTime hs)) x
  have scalar : Fee (fun i => |(p i).σ|) 1 :=
    a.speed_fee.of_abs_le (holds_of_all fun i => (abs_abs _).le)
  refine (((a.grad hs x).add (scalar.mul far)).mono (max_le le_rfl ?_)).of_norm_le ?_
  · rw [one_mul]
    exact pow_le_pow_right₀ z.n.pay.le (by decide)
  · filter_upwards [a.fits, (k.biot z.pos z.log.per).smooth] with i f h
    have hd := h.differentiable (by decide) (x i)
    have hd' := (f.field.slice (time p s i) trivial).smooth.differentiable (by simp) (x i)
    change DifferentiableAt ℝ (biotSavart (z.w.L i) (z.w.K i (time p s i))) (x i) at hd
    rw [windward, wind, fderiv_add hd' (hd.const_smul _), fderiv_const_smul hd]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul]
    exact le_rfl

/-- Scaling down velocity, gradient (one-log cost), and vorticity. -/
theorem gentle (a : Active z p d) :
    Ev i, Gentle (z.w.L i) (p i).ambient ((p i).draft (z.w.K i)) := by
  suffices paid : Ev i, ∀ t ∈ slab, ∀ x,
      ‖(p i).draft (z.w.K i) t x‖ ≤ 1 / 4 ∧
      JetBoundAt 1 1 1 (induced (z.w.L i) (p i).ambient ((p i).draft (z.w.K i)) t) x 1 from
    paid.mono fun _ h => ⟨fun t ht x => (h t ht x).1, fun t ht x _ => (h t ht x).2⟩
  refine holds_all_dep.mpr fun s => holds_imp.mpr fun hs => holds_all_dep.mpr fun x => ?_
  have dfee := Fee.ofRep a.width
  have low := cheap a (k := 1) (by decide) ((z.feeK (a.atTime hs) x).mono (pow_one _).ge)
    ((dfee.mul a.speed_fee).mono (mul_one _).le)
  have sup := cheap a (k := 1) (by decide) ((a.wind_fee hs x).mono (pow_one _).ge) dfee
  have grad := cheap a (k := 4) (by decide) (a.wind_grad hs x) dfee
  filter_upwards [low, sup, grad, (a.wind_shadow hs).last.smooth] with i l v g m
  rw [Pick.speed]
  refine ⟨?_, ?_⟩
  · rw [Pick.draft, Pi.smul_apply, norm_smul]
    exact l
  · let u := windward z p i (time p s i)
    have sm : ContDiff ℝ (1 : ℕ) u := m.of_le (by decide)
    have j : JetBoundAt 1 1 1 u (x i) (jetNorm 1 1 1 u (x i)) := ⟨sm.contDiffAt, le_rfl⟩
    refine (j.const_smul (p i).d).weaken ?_
    rw [jetNorm_one, max_eq_right zero_le_one, one_mul, mul_add]
    exact (add_le_add v g).trans (by norm_num)

end Active

/-- Main validation conclusion. -/
theorem Active.win [VarPairTheory] [ViscousTheory]
    {z : Goal} {p : RepresentativeSequence Pick} {d : 𝓡}
    (a : Active z p d) :
    Win z.w.L (Run.visc p) (ambient p) (draft z p) (actual z p) := by
  apply Candidate.win (F := residue z p)
  refine ⟨(z.log.rolls.and a.fits).mono (fun _ g => makeDraft g.1 g.2),
    a.gentle, z.log.per, (a.visc.inv (mul_pos a.pos z.fees.nu_pos).ne').poly, ?_, ?_, ?_⟩
  · exact fun hs =>
      ((a.compares hs).last.weaken (j := 13) (by decide)).smul (p := false) a.width.poly
  · exact fun hs =>
      ((z.shadowK (a.hasTime hs)).last.weaken (j := 13) (by decide)).smul
        (p := false) a.factor.poly
  · intro s hs
    have k := z.shadowK (a.hasTime hs)
    -- Generator heats and drags match through order 13.
    have heat := (k.heat (k := 13)).scale (z.fees.nu _ (a.atTime hs)) a.nu
    have drag := ((a.wind_shadow hs).drag (k := 14) k).weaken (j := 13) (by decide)
    exact (heat.sub drag).diff.smul (p := false) (a.width.mul a.factor).poly

end

/-!
## Readout identification on the log

Echo NI on the closed strip using the right derivative estimate,
including the endpoint images (which may have many lifts in the
raw strip). Then local representative using the actual restart.
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

/-- Far-field reading on a single slice. -/
def far (L r : ℝ) (w : VF) := biotSavart L w - biotSavart r w

namespace Goal

variable (z : Goal)

abbrev a := Hyper.mk z.w.a
abbrev b := Hyper.mk z.w.b

abbrev strip : Set (𝓡 × AsymptoticVector3) := Icc z.a.col z.b.col ×ˢ univ
abbrev inside : Set (𝓡 × AsymptoticVector3) := Ioo z.a.col z.b.col ×ˢ univ

/-- Read at any raw time in the closed strip representing the
given Col time, at any lift of the point. -/
def Decodes (q : 𝓡 × AsymptoticVector3) (y : AsymptoticVector3) :=
  ∀ t, z.w.Has t → Represents t q.1 →
    ∀ x, VRep x q.2 → VRep (fun i => z.w.echo z.r i (t i) (x i)) y

def plate (q : 𝓡 × AsymptoticVector3) :=
  Classical.epsilon (z.Decodes q)

/-- Ambient in Col coordinates. -/
abbrev glass := sheet z.a z.b z.H

def radius := (Hyper.mk z.r).col

theorem rpoly : PolyGrowth z.r :=
  (PolyGrowth.const (1 : ℝ)).mono (z.n.hear.mono fun _ h => by
    rw [Real.norm_of_nonneg h.1.le, norm_one]; exact h.2)

theorem rrep : Represents z.r z.radius :=
  Hyper.projectsTo_mk.mp (Hyper.moderate_mk.mpr z.rpoly).represents

theorem rnz : z.radius ≠ 0 := by
  obtain ⟨y, hy, _⟩ := z.n.floor
  have e : z.radius * y = 1 :=
    ((z.rrep.mul hy).congr (z.n.hear.mono fun _ h => mul_inv_cancel₀ h.1.ne')).eq Represents.one
  exact left_ne_zero_of_mul (e.symm ▸ one_ne_zero)

theorem rsafe : z.P⁻¹ ≤ ‖z.radius‖ := by
  rw [inv_le_comm₀ (zero_lt_one.trans z.n.pay) (norm_pos_iff.mpr z.rnz), ← norm_inv]
  exact z.n.floor.bound (z.rrep.inv z.rnz)

theorem arep : Represents z.w.a z.a.col :=
  Hyper.projectsTo_mk.mp z.span.left.represents

theorem brep : Represents z.w.b z.b.col :=
  Hyper.projectsTo_mk.mp z.span.right.represents

theorem at_of_represents {t : RepresentativeSequence ℝ} {s : 𝓡} (h : Represents t s)
    (hs : s ∈ Ioo z.a.col z.b.col) : z.w.At t :=
  ((z.arep.lt h hs.1).and (h.lt z.brep hs.2)).mono fun _ g => ⟨g.1.le, g.2⟩

theorem a_at : z.w.At z.w.a :=
  (z.arep.lt z.brep z.span.pos).mono fun _ hi => ⟨le_rfl, hi⟩

private theorem faithful {u} (h : Soft 1 u) (X : AsymptoticVector3) :
    ∃ Y, ∀ x, VRep x X → VRep (fun i => u i (x i)) Y := by
  obtain ⟨a, ha⟩ := VRep.exists_rep X
  obtain ⟨b, hb⟩ := VRep.of_poly (polyGrowth_mag.mp (h.size a))
  obtain ⟨_, c, jet⟩ := h
  refine ⟨_, fun x hx => VRep.iff_represents.mpr (hb.rep.congr_rapid ?_)⟩
  have d := (hx.eq_iff ha).mp rfl
  apply (c.poly.mul_rapid d.mag).mono
  exact jet.mono fun _ j =>
    (j.norm_sub_le_unit le_rfl convex_univ trivial trivial).trans (le_abs_self _)

variable [KernelTheory]

private theorem source_soft {t} (ht : z.w.At t) :
    Soft 0 (fun i => gen (z.w.L i) (z.w.ν i (t i)) (z.w.σ i (t i))
      (z.w.H i (t i)) (z.w.J i (t i))) := by
  have sj := (z.shadowK (t := t) (ht.mono fun _ h => Ico_subset_Icc_self h)).first
  have v := ((z.softH ht).weaken (j := 15) (by decide)).add
    ((sj.biot z.pos z.log.per).smul (p := false) (z.fees.speed _ ht).poly)
  exact ((sj.heat (k := 13)).smul (p := false) (z.fees.nu _ ht).poly |>.sub
    ((v.drag (k := 14) sj).weaken (by decide))).weaken (by decide)

/-- Time continuity on Col lifts via corrected equation. -/
private theorem j_near {t s} (ht : z.w.Has t) (hs : z.w.Has s)
    (near : Rapid (t - s)) (x : RepresentativeSequence R3) :
    Rapid (fun i => z.w.J i (t i) (x i) - z.w.J i (s i) (x i)) := by
  obtain ⟨C, c, hc⟩ := envelope (s := fun i => Ico (z.w.a i) (z.w.b i))
    (f := fun i t => ‖gen (z.w.L i) (z.w.ν i t) (z.w.σ i t) (z.w.H i t) (z.w.J i t) (x i)‖)
    (z.a_at.mono fun _ h => ⟨_, h⟩) (fun _ h => (z.source_soft h).size x)
  have k : Rapid (fun i => z.w.K i (t i) (x i) - z.w.K i (s i) (x i)) := by
    apply (c.poly.mul_rapid near.mag).mono
    filter_upwards [z.log.rolls, hc, ht, hs] with i r h ht' hs'
    exact ((r.eqn (x i)).norm_sub h ht' hs').trans (le_abs_self _)
  refine ((k.sub (z.log.corr _ x ht)).add (z.log.corr _ x hs)).congr ?_
  exact holds_of_all fun i => by rw [Pi.add_apply, Pi.sub_apply]; abel

private theorem far_agree {u v : RepresentativeSequence VF}
    {x : RepresentativeSequence R3} {X : AsymptoticVector3}
    (hu : Ev i, Continuous (u i)) (hv : Ev i, Continuous (v i))
    (near : ∀ y : RepresentativeSequence R3, Rapid (fun i => u i (y i) - v i (y i)))
    (h : VRep (fun i => far (z.w.L i) (z.r i) (u i) (x i)) X) :
    VRep (fun i => far (z.w.L i) (z.r i) (v i) (x i)) X := by
  have biot {L : RepresentativeSequence ℝ} (pos : Ev i, 0 < L i) (l : PolyGrowth L) :
      Rapid (fun i => biotSavart (L i) (u i - v i) (x i)) := by
    obtain ⟨a, ha, cost⟩ := (Fee.ofRep (DCol.represents_lift l)).bs pos
      (f := u - v) (fun y => free (near y).mag) x
    rw [mul_zero, norm_le_zero_iff] at cost
    exact rapid_mag.mp (ha.zero_iff.mp cost)
  have rp := z.n.hear.mono fun _ hi => hi.1
  apply VRep.iff_represents.mpr
  refine h.rep.congr_rapid (((biot z.pos z.log.per).sub (biot rp z.rpoly)).neg.congr ?_)
  filter_upwards [hu, hv, z.pos, rp] with i hi gi p q
  simp only [Pi.neg_apply, Pi.sub_apply, far,
    biotSavart_sub hi gi (.inl p), biotSavart_sub hi gi (.inl q)]
  rw [sub_sub_sub_comm, neg_sub]

/-- The readout even agrees on lifts in the *closed* strip. -/
theorem plate_represents {t : RepresentativeSequence ℝ} {s : 𝓡} (ht : z.w.Has t) (h : Represents t s)
    {x X} (hx : VRep x X) :
    VRep (fun i => z.w.echo z.r i (t i) (x i)) (z.plate (s, X)) := by
  -- Spatial coherence from moderate jets; then time coherence.
  have u := (z.shadowK ht).first.weaken (j := 1) (by decide)
  obtain ⟨y, hy⟩ := faithful ((u.biot z.pos z.log.per).sub
    (u.biot (z.n.hear.mono fun _ g => g.1) z.rpoly)) X
  have cont {v} (hv : z.w.Has v) : Ev i, Continuous (z.w.J i (v i)) :=
    (z.log.rolls.and hv).mono fun _ g => (g.1.vort.slice _ g.2).continuous
  suffices price : ∃ y, z.Decodes (s, X) y from
    Classical.epsilon_spec price t ht h x hx
  exact ⟨y, fun _ hv r _ hp => z.far_agree (cont ht) (cont hv)
    (z.j_near ht hv ((h.eq_iff r).mp rfl)) (hy _ hp)⟩

theorem ni : NearlyInternalOn z.plate z.strip := by
  let clamp := fun i t => max (z.w.a i) (min t (z.w.b i))
  refine ⟨fun i x => (z.w.echo z.r i (clamp i x.1) (WithLp.toLp 2 x.2)).ofLp, ?_⟩
  intro y x hx hy
  have has : z.w.Has (fun i => clamp i (y i).1) :=
    z.log.rolls.mono fun _ hi => ⟨le_max_left .., max_le hi.hab (min_le_right ..)⟩
  have ct := z.arep.max (hy.fst.min z.brep)
  rw [min_eq_left hx.1.2, max_eq_right hx.1.1] at ct
  exact z.plate_represents has ct hy.snd

theorem sup {s} (hs : s ∈ Ioo z.a.col z.b.col) (X) : ‖z.plate (s, X)‖ ≤ z.P := by
  obtain ⟨t, ht⟩ := exists_represents s
  obtain ⟨x, hx⟩ := VRep.exists_rep X
  have live := z.at_of_represents ht hs
  have has : z.w.Has t := live.mono fun _ hi => Ico_subset_Icc_self hi
  exact (z.fees.echo z.log z.n.hear live x).vec (z.plate_represents has ht hx)

end Goal

variable [KernelTheory]

open Run

/-- Up to the scaling factor on vorticity, we may read with
the exact restart. -/
theorem Active.read {z : Goal} {p : RepresentativeSequence Pick} {d : 𝓡} (a : Active z p d)
    (win : Win z.w.L (Run.visc p) (ambient p) (draft z p) (actual z p))
    {s} (hs : Runtime s) {t} (rt : Represents (time p s) t) {x X} (hx : VRep x X) :
    VRep (fun i => far (z.w.L i) (z.r i) (actual z p i (s i)) (x i))
      ((d * z.σ) • z.plate (t, X)) := by
  have ht := a.hasTime hs
  let u := fun i => (p i).factor • z.w.J i (time p s i)
  apply z.far_agree (u := u)
  · filter_upwards [z.log.rolls, ht] with i hi hi'
    exact (hi.vort.slice _ hi').continuous.const_smul _
  · filter_upwards [win.valid, hs] with i hi hi'
    exact (hi.cx.slice _ hi').continuous
  · intro y
    have rapid := a.factor.poly.smul_rapid ((z.shadowK ht).diff.gone y)
    refine (rapid.add (win.diff y hs)).congr (holds_of_all fun i => ?_)
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, smul_sub]
    exact sub_add_sub_cancel _ ((p i).factor • z.w.K i (time p s i) (y i)) _
  · refine ((z.plate_represents ht rt hx).smul a.factor).congr (holds_of_all fun i => ?_)
    dsimp [u]
    rw [far, biotSavart_smul, biotSavart_smul, ← smul_sub]
    rfl

end

end StableCascade.ExchangeMoments.Restart

end

end OAI.MathematicalPhysics.NavierStokes
