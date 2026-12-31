module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Restore.Sweep
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Shannon.Restore
open Relay

open Analysis.AsymptoticField PressureFeedback Set Filter
open Real (exp)
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [param : Params]
variable {e : Ship} {g : Deck} {b h : ℝ} {f : Pt → AsymptoticVector3}

open FinalInsertion.Master
section

omit [Params] in
/-- Period 1 and rate strictly less than one imply constancy:
reduce to unit interval and improve any oscillation bound by interpolation. -/
private lemma rigid {f : 𝓡 → AsymptoticVector3} (r : Regular f) (hp : Function.Periodic f 1)
    {B A : ℝ} (hB : 1 < B) (j : ∀ x, JetBound (Metric.closedBall 0 B) f x A)
    (x) : f x = f 0 := by
  let a x := f x - f 0
  have ja x := (j x).sub (JetBound.const (f 0))
  have ra : Regular a := r.sub (.const _)
  apply sub_eq_zero.mp
  refine norm_le_zero_iff.mp ((AbsorptionTest.bounds (fun y => ‖a y‖)).absorb_zero
    (inv_lt_one_of_one_lt₀ hB) ⟨_, fun y => (ja y).norm⟩ ?_ x)
  intro P hP cost y
  have new := ra.interp isOpen_univ subset_rfl JetThick.univ.step
    (fun y _ => ja y) (fun y _ => cost y)
  obtain ⟨z, hz, e⟩ := exists_Ico_period r.ni hp one_pos 0 y
  unfold a
  rw [e]
  have lip := ra.lip_of_cjet (x := 0) (y := z) isOpen_univ (fun _ _ => trivial)
    (zero_lt_one.trans hB) new
  simp [a] at lip
  have : ‖z‖ ≤ 1 := by simpa using norm_mono hz.1 hz.2.le
  exact lip.trans (by trop [this, hP, hB])

/-- Horizontal direction of the lanes. -/
def wind (e : Ship) (x : 𝓡) : AsymptoticVector3 := mk3 (e.reed.axis x) 0

def drift (e : Ship) (k : 𝓡 → 𝓡) : Sweep where
  l := 0
  weight := k
  move := wind e
  shake := freq

def ψ (z : 𝓡) := window (aperture * z)

/-- Primitive sweep (negative cutoff). -/
def T (e : Ship) := drift e (-ψ)
/-- Smoother remainder (derivative weight). -/
def M (e : Ship) := drift e (dirDerivWithin univ 1 ψ)

private lemma ψ_regular : Regular ψ :=
  window_regular.after ((RegularOn.const _).mul RegularOn.id)

private lemma ψ_one {z} (hz : ‖z‖ < D) : ψ z = 1 :=
  window_one (by trop [norm_aperture, hz])

private lemma ψ_far {z} (hz : ‖z - radius‖ < D) : ψ z = 0 :=
  window_rim aperture_pos (.inr (by rwa [norm_aperture]))

private lemma ψ_jet (z) : JetBound {v | ‖v‖ ≤ D} ψ z 1 :=
  (scaled_window_jet _ z).mono_set fun v (hv : ‖v‖ ≤ D) =>
    show ‖v‖ * ‖aperture‖ ≤ _ from by trop [norm_aperture, hv]

private lemma rim {z} (hz : ‖z - 0‖ < D ∨ ‖z - radius‖ < D) :
    dirDerivWithin univ 1 ψ z = 0 := by
  obtain ⟨c, eq⟩ : ∃ c, ψ =ᶠ[𝓝 z] fun _ => c := by
    have op x : IsOpen {y : 𝓡 | ‖y - x‖ < D} :=
      isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
    rcases hz with h | h
    · exact ⟨1, ((op _).eventually_mem h).mono fun _ hx => ψ_one (by simpa using hx)⟩
    · exact ⟨0, ((op _).eventually_mem h).mono fun _ => ψ_far⟩
  rw [dirDerivWithin_congr_near eq, dirDerivWithin_const]

omit [Params] in
lemma wind_z (e : Ship) (x) : wind e x 2 = 0 := rfl

variable (rg : Range e g b)
include rg

lemma wind_regular : Regular (wind e) := RegOn.mk3 rg.reed.reg (.const _)
lemma wind_unit (x) : wind e x ⬝ᵥ wind e x = 1 := by simp [wind, rg.reed.unit]

lemma wind_bound (x) : ‖wind e x‖ ≤ 1 := by
  simpa [wind, norm_mk3] using (rg.reed.jet x).norm

private lemma valid_drift {k} (r : Regular k) : (drift e k).Valid where
  left := norm_zero.trans_le (inv_pos.mpr (Real.exp_pos _)).le
  weight := r
  move := wind_regular rg
  size := wind_bound rg

lemma validT : (T e).Valid := valid_drift rg ψ_regular.neg
lemma validM : (M e).Valid := valid_drift rg (ψ_regular.cd uniqueDiffOn_univ 1)

variable [Separated param]

/-- The horizontal total derivative undoes the primitive, modulo
a smoother average. -/
lemma undo (hf : RegularOn f (g.labels b)) {p} (hp : p ∈ g.labels b) :
    dirDerivWithin univ ((T e).dir (p.2.1 2)) ((T e).run f) p = f p + (M e).run f p := by
  let d := (T e).dir (p.2.1 2)
  let τ := (T e).shift p
  let F z := -ψ z • f (τ z)
  let k z := -ψ z • dirDerivWithin univ d f (τ z) - dirDerivWithin univ 1 ψ z • f (τ z)
  have ni : NearlyInternalOn F (uIcc 0 radius) := ((validT rg).has rg hf hp).ni
  have pass : HasCI 0 radius k (dirDerivWithin univ d ((T e).run f) p - (M e).run f p) :=
    ((validT rg).dirDerivWithin_has rg hf hp d (dirDerivWithin_zero_dir ..)).sub
      ((validM rg).has rg hf hp)
  have Dpos : 0 < D := inv_pos.mpr (Real.exp_pos _)
  have end0 : F 0 = -f p := by simp [F, ψ_one (z := 0) (by simpa using Dpos), τ, Sweep.shift_eq]
  have end1 : F radius = 0 := by simp [F, ψ_far (z := radius) (by simpa using Dpos)]
  apply sub_eq_iff_eq_add.mp
  rw [← pass.eq, pass.ni.intervalIntegral_eq_sub ni, end0, end1, zero_sub, neg_neg]
  intro z hz
  have ht : HasRegularDerivAlongAt z 1 τ d := by
    unfold τ; rw [funext ((T e).shift_eq p)]
    exact ((HasRegularDerivAlongAt.const _).add
      (HasRegularDerivAlongAt.id.smul (.const _))).of_eq (by simp [d])
  have mem := (validT rg).labels rg hp (uIoo_subset_uIcc_self hz)
  have df := ht.after _ (hf.regAt ((g.isOpen_labels rg.toYard.openW b).mem_nhds mem))
  apply HasRegularDerivAlongAt.hasDerivAt
  exact (((ψ_regular.regAt univ_mem).cdat _).neg.smul df).of_eq
    (by simp [k, sub_eq_add_neg, add_comm])

def Inside (g : Deck) (b : ℝ) (f : Pt → AsymptoticVector3) : Prop :=
  ∀ p ∈ g.labels b, p.2.1 ∉ g.lanes → f p = 0

omit [Separated param] in
lemma wind_lanes {p : Pt} (hp : p.2.1 ∈ g.lanes) :
    ∀ᶠ q : Pt in 𝓝 p, wind e (q.2.1 2) = wind e (p.2.1 2) := by
  have cont : Continuous (fun q : Pt => q.2.1 2) := by fun_prop
  filter_upwards [cont.continuousAt (x := p) (Metric.ball_mem_nhds _ (Real.exp_pos (-Ship.boom)))]
    with q hq
  rw [wind, wind, rg.sector _ hp _ ((dist_eq_norm ..).symm.trans_le (Metric.mem_ball.mp hq).le)]

private lemma off (hi : Inside g b f) {p} (hp : p ∈ g.labels b)
    (hx : p.2.1 ∉ g.lanes) {z} (hz : z ∈ (T e).I) : f ((T e).shift p z) = 0 :=
  have v := validT rg
  hi _ (v.labels rg hp hz) (v.maps rg.lanes.compl hx (v.reach hz))

lemma insideT (hi : Inside g b f) : Inside g b ((T e).run f) :=
  fun _ hp hx => intervalIntegral_eq_zero_of_uIcc fun _ hz => by rw [off rg hi hp hx hz, smul_zero]

omit rg [Separated param] in
lemma weightT (z) : ‖(T e).weight z‖ ≤ 1 := by
  exact (norm_neg _).trans_le (ψ_jet z).norm

lemma vectorT (hf : g.Vector b h f) (hi : Inside g b f) :
    g.Vector b h ((T e).run f) := by
  apply (validT rg).vector rg hf
  obtain ⟨C, j⟩ := hf.jet
  refine ⟨‖radius - (T e).l‖ * (1 * C), fun p hp => ?_⟩
  have op := g.isOpen_labels rg.toYard.openW b
  refine JetBound.ci ((validT rg).joints rg hf.reg) op hp (fun z hz =>
    ((JetBound.const _).mono (weightT z)).smul ?_)
  -- On lanes ordinary fixed translations locally; off lanes zero.
  by_cases x : p.2.1 ∈ g.lanes
  · have jp := j _ ((validT rg).labels rg hp hz)
    rw [(T e).shift_eq] at jp
    refine (along (fun q => q + z • (T e).dir (p.2.1 2)) id jp
      (fun _ _ _ => add_right_comm ..) (mapsTo_id _)).congr ?_
    filter_upwards [wind_lanes rg x] with q hq
    simp [Sweep.shift_eq, Sweep.dir, T, drift, hq]
  · refine ((JetBound.const 0).mono (norm_zero.trans_le (j p hp).nonneg)).congr ?_
    filter_upwards [op.mem_nhds hp, continuous_snd.fst.continuousAt
      (rg.lanes.compl.isOpen.mem_nhds x)] with q hq hx
    exact off rg hi hq hx hz

lemma debtT (hf : RegularOn f (g.labels b)) {d} (hd : 0 ≤ d) (h : g.Debt f d) :
    g.Debt ((T e).run f) d := by
  apply ((validT rg).debt rg hf h (fun z _ => weightT z)).mono
  trop [hd, norm_radius, (validT rg).left]

/-! ## Erasing angles on a drift average

On an angular line moving angle `j` and all faster ones, translate
the integration variable to expose low-rate jets. Since the moves
of faster angles can be ignored by descending induction, periodicity
then forces a constant by `rigid`.
-/

private def jump (j : Index) : Ang :=
  fun i => if i < j then 0 else freq i / freq j

variable [Law]

omit rg [Separated param] in
private lemma jump_j (j) : jump j j = 1 := by
  have nz := norm_pos_iff.mp ((Real.exp_pos _).trans_le (Law.order.lo j))
  simp [jump, nz]

private lemma touch_ok {v : 𝓡} (hv : ‖v‖ ≤ ShearAmplifier.cap 795) (x j) :
    ‖-(v / freq j)‖ ≤ D ∧
      ((0, 0, v • jump j) : Pt) + (-(v / freq j)) • (0, wind e x, freq) ∈ Deck.cap b h := by
  constructor
  · trop [Law.order.lo j, hv]
  refine ⟨⟨?_, fun k => ?_⟩, fun i => ?_⟩
  · simpa using (Real.exp_pos (-b)).le
  · by_cases hz : k = 2
    · simpa [hz, wind_z] using (Real.exp_pos (-h)).le
    simp [hz]
    trop [hv, Law.order.lo j, (norm_le_pi_norm _ k).trans (wind_bound rg x)]
  · by_cases hi : i < j
    · simp [jump, hi]
      by_cases h : i.val < 17
      · simp only [Deck.angleRate, h, ite_true]
        trop [Law.order.wide hi h, hv]
      simp only [Deck.angleRate, h, ite_false]
      trop [Law.order.gap hi, hv]
    · simpa [mul_assoc, jump, hi, div_eq_mul_inv, mul_comm (freq i)]
        using (Real.exp_pos (-Deck.angleRate i)).le

private lemma jump_quiet {t x} (ht : t ∈ g.sea b) (hx : x ∈ g.W) (θ j)
    (hf : g.Symbol b h f)
    (per : Function.Periodic (fun y => (M e).run f (t, x, θ + y • jump j)) (1 : 𝓡))
    (y : 𝓡) : (M e).run f (t, x, θ + y • jump j) = (M e).run f (t, x, θ) := by
  let p (y : 𝓡) := (t, x, θ + y • jump j)
  have pm y : p y ∈ g.labels b := ⟨ht, hx, trivial⟩
  have p0 : p 0 = (t, x, θ) := by simp [p]
  rw [← p0]
  let L (u : 𝓡) : Pt := (0, 0, u • jump j)
  have aff : IsAffine p L := by
    intro y v u; simp [p, L, add_smul, mul_smul, add_assoc]
  have v := validM rg
  have reg := (v.reg rg hf.reg).comp aff.reg (fun _ _ => pm _)
  have w z := (ψ_jet z).dirDerivWithin_of_smul_mem (v := (1 : 𝓡))
    (inv_pos.mpr aperture_pos).ne' (by rw [smul_eq_mul, mul_one]; exact norm_radius.le)
  obtain ⟨C, jet⟩ := hf.jet
  let c (u : 𝓡) := -(u / freq j)
  have lin : IsAffine c c := by intro _ _ _; simp [c]; ring
  exact rigid reg per (show 1 < ShearAmplifier.cap 795 by trop []) (fun a =>
    v.slide rg (fun _ => rim) w hf.reg jet p L (pm a) aff
      (0, wind e (x 2), freq) (fun _ => rfl) c lin
      (fun _ hu => touch_ok rg (mem_closedBall_zero_iff.mp hu) (x 2) j)) y

/-- The primitive's error has no angle dependence. -/
lemma erases (hf : g.Symbol b h f) {t x} (ht : t ∈ g.sea b) (hx : x ∈ g.W)
    (θ η : Ang) : (M e).run f (t, x, θ) = (M e).run f (t, x, η) := by
  let f' (θ) := (M e).run f (t, x, θ)
  have per θ i : f' (θ + Pi.single i 1) = f' θ := by
    have hp : (t, x, θ) ∈ g.labels b := ⟨ht, hx, trivial⟩
    unfold f'
    rw [show (t, x, θ + Pi.single i 1) = (t, x, θ) + (0, 0, Pi.single i 1) by simp]
    exact intervalIntegral_congr fun z hz => by rw [(M e).angle,
      hf.periodic i _ ((validM rg).labels rg hp hz)]
  suffices H : ∀ n ≤ 19, ∀ θ η : Ang, (∀ i, i.val < n → θ i = η i) → f' θ = f' η from
    H 0 (by decide) θ η (by simp)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro θ η h; exact congrArg _ (funext fun i => h i i.isLt)
  | of_succ k hk ih =>
    intro θ η h
    let j : Index := ⟨k, hk⟩
    have low (i) (hi : i < j) : jump j i = 0 := ite_eq_left hi
    have pj : Function.Periodic (fun y : 𝓡 => f' (θ + y • jump j)) 1 := by
      intro y
      refine Eq.trans (ih _ _ ?_) (per _ j)
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ j from Nat.lt_succ_iff.mp hi) with l | rfl
      · simp [low i l, l.ne]
      · simp [jump_j, add_assoc]
    refine (jump_quiet rg ht hx θ j hf pj (η j - θ j)).symm.trans (ih _ _ ?_)
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ j from Nat.lt_succ_iff.mp hi) with l | rfl
    · simp [low i l, h i l]
    · simp [jump_j]

end

/-!
## Reconstructing the commutator

Vertical low pass almost preserves the div-curl constraints.
Here we express its exact error through a commutator. The
commutator has the structure of an angle derivative (hence admits
a horizontal primitive). Also it only picks up on high tails,
which leads to its estimate in terms of the defect.
-/

variable (rg : Range e g b)

def ang (j : Index) : Pt := (0, 0, asymptoticUnitVec j)

include rg

lemma at_label (hf : g.Symbol b h f) {p} (hp : p ∈ g.labels b) : RegularAt f p :=
  hf.reg.regAt ((g.isOpen_labels rg.toYard.openW b).mem_nhds hp)

lemma vector_dirDerivWithin (hf : g.Vector b h f) (d) : g.Vector b h (dirDerivWithin univ d f) where
  toSymbol := hf.toSymbol.cd rg.toYard.openW rg.lanes.isClosed d
  tame p hp i := by
    have eq : (fun ξ => Deck.cycle (dirDerivWithin univ d f) p ξ i) =
        Deck.cycle (dirDerivWithin univ d (fun z => f z i)) p := by
      funext ξ
      exact ((at_label rg hf.toSymbol (p := Deck.roll p ξ)
        ⟨hp.1, hp.2.1, trivial⟩).cdr.dirDerivWithin_apply i d).symm
    rw [eq]
    exact Deck.band_cycle_dirDerivWithin (g.isOpen_labels rg.toYard.openW b)
      (fun _ => g.add_angle_mem_labels) (hf.reg.apply i) (fun z hz => hf.tame z hz i) hp d

variable [Separated param]

private lemma sharpen {p} (hp : p ∈ g.labels b)
    (rf : RegularOn f (g.labels b)) {B X : ℝ}
    (jet : ∀ q ∈ g.labels b, JetBound (Deck.cap b h) f q B)
    (val : ∀ θ, ‖f (p.1, p.2.1, θ)‖ ≤ X) (j) :
    ‖dirDerivWithin univ (ang j) f p‖ ≤ ShearAmplifier.cap 800 * X := by
  have op := g.isOpen_labels rg.toYard.openW b
  let r := cpowN (-param.B 800)
  have v : r • ang j ∈ Deck.cap b h := by
    refine ⟨by simp [ang]; exact zero_mem_dirs, fun i => ?_⟩
    by_cases hi : i = j
    · simp [hi, ang, asymptoticUnitVec, r, norm_cpowN]
      unfold Deck.angleRate; split <;> separate
    · simpa [hi, ang, asymptoticUnitVec] using (Real.exp_pos (-Deck.angleRate i)).le
  rcases p with ⟨t, x, θ⟩
  have point (s : 𝓡) : (t, x, θ) + s • r • ang j ∈ g.labels b := by
    simpa [ang] using g.add_angle_mem_labels hp _
  have e := rf.interp_segment op (fun s _ _ => point s)
    (fun s _ _ => (jet _ (point s)).mono_set (singleton_subset_iff.mpr v))
    (A := X) (fun _ _ _ => by simp [ang]; exact val _) 0 le_rfl (by simp)
  rw [zero_smul, add_zero] at e
  simpa [r, ShearAmplifier.cap, norm_cpowN, Real.exp_neg, mul_comm] using
    (e.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' (mem_singleton _)).norm

/-- Probe mean commutes with angle differentiation. Applying `sharpen`
to mean and residual separately thus propagates debt at loss [800]. -/
lemma debt_ang (hf : g.Symbol b h f) {d} (cost : g.Debt f d) (j) :
    g.Debt (dirDerivWithin univ (ang j) f) (ShearAmplifier.cap 800 * d) := by
  let m p := intervalIntegral 0 1 (Deck.cycle f p)
  have op := g.isOpen_labels rg.toYard.openW b
  obtain ⟨C, jet⟩ := hf.jet
  have fam : RegularOn (fun z : Pt × 𝓡 => Deck.cycle f z.1 z.2) (g.labels b ×ˢ uIcc 0 1) :=
    hf.reg.comp Deck.regular_roll.onSet (fun _ h => ⟨h.1.1, h.1.2.1, trivial⟩)
  have reg : RegularOn m (g.labels b) := fam.intervalIntegral_const_open op
  have mj p (hp : p ∈ g.labels b) : JetBound (Deck.cap b h) m p C := by
    rw [show C = ‖(1 : 𝓡) - 0‖ * C by simp]
    exact JetBound.ci fam op hp fun ξ _ =>
      along (fun z => Deck.roll z ξ) id (jet _ ⟨hp.1, hp.2.1, trivial⟩)
        (fun _ _ _ => by simp [Deck.roll_eq]; abel) (mapsTo_id _)
  apply Deck.Costs.debt _ rg.ok ((hf.reg.cds_univ op [ang j]).ni.mono (g.here_labels b))
  intro t ht x hx θ
  let p := (t, x, θ)
  have hp : p ∈ g.labels b := g.here_labels b ⟨ht, hx, trivial⟩
  have commute : dirDerivWithin univ (ang j) m p = intervalIntegral 0 1
    (Deck.cycle (dirDerivWithin univ (ang j) f) p) :=
    (fam.cds_intervalIntegral_const_open op hp [ang j]).trans
      (intervalIntegral_congr fun ξ _ => Deck.dirDerivWithin_roll ..)
  simp only [cds_singleton, show (t, x, θ) = p from rfl, ← commute]
  refine ⟨sharpen rg hp reg mj (fun η => (cost.costs t ht x hx η).1) j, ?_⟩
  have nh := op.mem_nhds hp
  rw [← (hf.reg.regAt nh).cdr.dirDerivWithin_sub (reg.regAt nh).cdr, mul_left_comm]
  exact sharpen rg hp (hf.reg.sub reg) (fun q hq => (jet q hq).sub (mj q hq))
    (fun η => (cost.costs t ht x hx η).2) j

omit rg

/-- A static scalar: multiplier smooth at the geometry rates. -/
structure Guard (g : Deck) (a : AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  reg : Regular a
  jet (x) : x ∈ g.W → JetBound FinalInsertion.Master.window a x A

def act (a : AsymptoticVector3 → 𝓡) (f : Pt → AsymptoticVector3) (p : Pt) := a p.2.1 • f p

variable {a : AsymptoticVector3 → 𝓡} {A : ℝ}

private lemma Guard.symbol (s : Guard g a A) (b) (hh : lo ≤ h) :
    g.Symbol b h (fun p => a p.2.1) where
  reg := s.reg.after RegularOn.id.snd.fst
  jet := by
    refine ⟨A, fun p hp => along _ (fun q => q.2.1) (s.jet _ hp.2.1)
      (fun _ _ _ => rfl) ?_⟩
    intro v hv
    have low : param.B 810.2 ≤ h := le_trans (by separate) hh
    refine ⟨?_, (hv.1.2 2).trans (Real.exp_le_exp.mpr (neg_le_neg low))⟩
    refine (norm_hor_le _).trans ?_
    rw [pi_norm_le_iff_of_nonneg one_pos.le]
    refine fun i => (hv.1.2 i).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    split
    · exact le_trans (by separate) low
    · separate
  periodic _ _ _ := by simp
  quiet _ _ _ _ _ _ := rfl

lemma Guard.vector (s : Guard g a A) (hh : lo ≤ h) (hf : g.Vector b h f) :
    g.Vector b h (act a f) where
  toSymbol := (s.symbol b hh).smul hf.toSymbol
  tame z hz i := StdBandR.mul (StdBandR.const (a z.2.1)) (hf.tame z hz i)

omit [Separated param] in
lemma Guard.debt (s : Guard g a A) {d} (hf : g.Debt f d) :
    g.Debt (act a f) (A * d) :=
  fun p hp => ((hf p hp).smul _).mono
    (mul_le_mul_of_nonneg_right (s.jet _ hp.2.1).norm (hf p hp).nonneg)

include rg

lemma windGuard (i) : Guard g (fun x => wind e (x 2) i) 1 where
  reg := ((wind_regular rg).after (RegularOn.id.apply 2)).apply _
  jet x _ := by
    refine JetBound.apply ?_ i
    unfold wind
    have axis : JetBound FinalInsertion.Master.window
      (fun x : AsymptoticVector3 => e.reed.axis (x 2)) x 1 :=
      along _ (fun z => z 2) (rg.reed.jet _) (fun _ _ _ => rfl)
        (fun _ hz => hz.2.trans (Real.exp_le_exp.mpr (by separate)))
    exact (CJet.mk3 axis (.const (0 : 𝓡))).mono (by simp)

/-- Vertical phase slopes. -/
def beta (e : Ship) (j : Index) (x : AsymptoticVector3) := e.sail 2 x j

lemma betaGuard [Law] (j) : Guard g (beta e j) (ShearAmplifier.cap 837) where
  reg := (rg.toYard.works.grad_regular j).apply _
  jet x hx := by
    refine ((rg.toYard.works.grad_jet j (rg.radius x hx)).apply 2).mono ?_
    have hi := Law.order.hi j
    rw [freq, norm_div] at hi
    trop [hi, Law.order.gamma_lo j]

/-- [β_j, cut]. -/
def comm (e : Ship) (j : Index) (f : Pt → AsymptoticVector3) :=
  act (beta e j) (cut.run f) - cut.run (act (beta e j) f)

lemma vector_comm [Law] (hh : vert ≤ h) (hf : g.Vector b h f) (j) :
    g.Vector b vert (comm e j f) :=
  ((betaGuard rg j).vector lt_vert.le (SieveOps.vector rg lt_vert.le hf)).sub
    (SieveOps.vector rg lt_vert.le ((betaGuard rg j).vector (lt_vert.le.trans hh) hf))

private lemma cut_sub {f k : Pt → AsymptoticVector3} (rf : RegularOn f (g.labels b))
    (rk : RegularOn k (g.labels b)) {p} (hp : p ∈ g.here) :
    cut.run (f - k) p = cut.run f p - cut.run k p := by
  have a := (valid_sieve vert).has rg rf (g.here_labels b hp)
  have c := (valid_sieve vert).has rg rk (g.here_labels b hp)
  exact (intervalIntegral_congr (fun _ _ => smul_sub ..)).trans (a.sub c).eq

/-- The commutator kills the lower cut by reproduction; thus charge
the high tail only. -/
lemma debt_comm [Law] (hh : vert ≤ h) (hf : g.Vector b h f)
    {d} (hd : 0 ≤ d) (pay : Sieve.Tail g d f) (j) :
    g.Debt (comm e j f) (ShearAmplifier.cap 857 * d) := by
  let k := base.run f
  have vk : g.Vector b lo k := SieveOps.vector rg le_rfl hf
  have rt : RegularOn (f - k) (g.labels b) := hf.reg.sub vk.reg
  have bill : g.Debt (f - k) (ShearAmplifier.cap 856 * d) :=
    (Hear.high_tail rg hf.toSymbol pay hd le_rfl).1
  let s := betaGuard rg j
  have bf := s.vector (lt_vert.le.trans hh) hf
  have bk := s.vector le_rfl vk
  have eq : act (beta e j) (f - k) = act (beta e j) f - act (beta e j) k :=
    funext fun _ => smul_sub ..
  have cost : g.Debt (comm e j (f - k)) (ShearAmplifier.cap 857 * d) := by
    have bt : RegularOn (act (beta e j) (f - k)) (g.labels b) := eq.symm ▸ bf.reg.sub bk.reg
    exact ((s.debt (cut_debt rg rt (by trop [hd]) bill)).mono (by trop [hd])).sub
      ((cut_debt rg bt (by trop [hd]) (s.debt bill)).mono (by trop [hd]))
  refine cost.congr fun p hp => ?_
  simp only [comm, Pi.sub_apply, eq]
  rw [cut_sub rg bf.reg bk.reg hp, cut_low rg bk.toSymbol hp]
  simp [act, cut_sub rg hf.reg vk.reg hp, cut_low rg vk.toSymbol hp, smul_sub]

omit rg [Separated param] [Params] in
lemma total {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → Pt → AsymptoticVector3}
    {P : (Pt → AsymptoticVector3) → Prop} (add : ∀ a b, P a → P b → P (fun p => a p + b p))
    (hf : ∀ i, P (f i)) : P (fun p => ∑ i, f i p) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction_nonempty _ _ add Finset.univ_nonempty (fun i _ => hf i)

/-- Reconstructed [D₂, cut]. -/
def err (e : Ship) (f : Pt → AsymptoticVector3) (p : Pt) :=
  ∑ j, dirDerivWithin univ (ang j) (comm e j f) p

variable [Law]

lemma vector_err (hh : vert ≤ h) (hf : g.Vector b h f) :
    g.Vector b vert (err e f) :=
  total (fun _ _ => Deck.Vector.add) (fun j => vector_dirDerivWithin rg (vector_comm rg hh hf j) _)

lemma debt_err (hh : vert ≤ h) (hf : g.Vector b h f)
    {d} (hd : 0 ≤ d) (pay : Sieve.Tail g d f) :
    g.Debt (err e f) (ShearAmplifier.cap 858 * d) :=
  total (P := fun k => g.Debt k _) (fun _ _ => Deck.Debt.add)
    (fun j => (debt_ang rg (vector_comm rg hh hf j).toSymbol
      (debt_comm rg hh hf hd pay j) j).mono (by trop [hd]))

omit rg [Law] [Params] [Separated param] in
private lemma still {f : Pt → AsymptoticVector3} {t x θ} (r : RegularAt f (t, x, θ))
    (h : ∀ η, f (t, x, η) = f (t, x, θ)) (v) :
    dirDerivWithin univ (0, 0, v) f (t, x, θ) = 0 := by
  have c := ((HasRegularDerivAlongAt.const t).prod
    ((HasRegularDerivAlongAt.const x).prod HasRegularDerivAlongAt.id)).after _ r (v := v)
  rw [← c.eqn, funext h, dirDerivWithin_const]

lemma inside_err (hh : vert ≤ h) (hf : g.Vector b h f) : Inside g b (err e f) := by
  rintro ⟨t, x, θ⟩ hp hx
  refine Finset.sum_eq_zero fun j _ => ?_
  have c := (vector_comm rg hh hf j).toSymbol
  exact still (at_label rg c hp) (fun η => c.quiet t hp.1 x ⟨hp.2.1, hx⟩ η θ) _

/-- Right inverse on the error: M commutes with angle derivatives,
and has no angle dependence, so annihilates the error. -/
lemma primitive_err (hh : vert ≤ h) (hf : g.Vector b h f) {p} (hp : p ∈ g.labels b) :
    dirDerivWithin univ ((T e).dir (p.2.1 2)) ((T e).run (err e f)) p = err e f p := by
  rw [undo rg (vector_err rg hh hf).reg hp]
  suffices (M e).run (err e f) p = 0 by rw [this, add_zero]
  have item j := (validM rg).dirDerivWithin_has rg
    (vector_comm rg hh hf j).reg hp (ang j) (dirDerivWithin_zero_dir ..)
  rw [((validM rg).has rg (vector_err rg hh hf).reg hp).equal
    (HasCI.total item) (fun _ _ => Finset.smul_sum)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have c := (vector_comm rg hh hf j).toSymbol
  have op := g.isOpen_labels rg.toYard.openW b
  have reg := (validM rg).reg rg c.reg
  exact still (reg.regAt (op.mem_nhds hp)) (fun η => erases rg c hp.1 hp.2.1 _ _) _

/-! ## Cutting through derivatives -/

/-- Joint direction corresponding to Ship.D; Deck.line with explicit phase slopes. -/
def oar (e : Ship) (i : Fin 3) (p : Pt) : Pt := (0, asymptoticUnitVec i, e.sail i p.2.1)

omit rg [Separated param] [Law] in
lemma flatD {p : Pt} (r : RegularAt f p) (e : Ship) (i) :
    HasRegularDerivAlongAt p (oar e i p) f (e.D i f p) :=
  ⟨r, (e.D_joint r i).symm⟩

omit rg [Law] [Separated param] [Params] in
private lemma dirDerivWithin_act (r : Regular a) {p} (rf : RegularAt f p) (j) :
    dirDerivWithin univ (ang j) (act a f) p = a p.2.1 • dirDerivWithin univ (ang j) f p := by
  refine ((HasRegularDerivAlongAt.id.snd.fst.after _ (r.regAt univ_mem)).smul
    (rf.cdat (ang j))).eqn.trans ?_
  simp [ang, dirDerivWithin_zero_dir]

private lemma comm_has (hh : vert ≤ h) (hf : g.Vector b h f)
    {p} (hp : p ∈ g.labels b) (j) :
    HasCI cut.l radius (fun z =>
      let q := cut.shift p z
      cut.weight z • dirDerivWithin univ ((beta e j p.2.1 - beta e j q.2.1) • ang j) f q)
      (dirDerivWithin univ (ang j) (comm e j f) p) := by
  have low := SieveOps.vector rg lt_vert.le hf
  have s := betaGuard rg j
  have low1 := s.vector lt_vert.le low
  have old := s.vector (lt_vert.le.trans hh) hf
  have low2 := SieveOps.vector rg lt_vert.le old
  have split := (at_label rg low1.toSymbol hp).cdr.dirDerivWithin_sub
    (at_label rg low2.toSymbol hp).cdr (ang j)
  change dirDerivWithin _ _ (comm e j f) _ = _ at split
  rw [split, dirDerivWithin_act s.reg (at_label rg low.toSymbol hp)]
  refine (((cut_dirDerivWithin rg hf.reg hp _).smul _).sub
    (cut_dirDerivWithin rg old.reg hp _)).congr fun z hz => ?_
  have rf := at_label rg hf.toSymbol ((valid_sieve vert).labels rg hp hz)
  simp only [dirDerivWithin_act s.reg rf, dirDerivWithin_smul_dir]
  rw [sub_smul, smul_sub]
  rw [smul_comm (beta _ _ _) (cut.weight _)]

omit rg [Law] [Separated param] in
private lemma vertical (e : Ship) (p q : Pt) :
    ∑ j, (beta e j p.2.1 - beta e j q.2.1) • ang j =
      oar e 2 p - oar e 2 q := by
  ext <;>
    simp [ang, oar, Prod.fst_sum, Prod.snd_sum,
      asymptoticUnitVec, Pi.single_apply, beta, Finset.sum_apply]

/-- Actual vertical commutator identity (localized on labels). -/
lemma cut_vert (hh : vert ≤ h) (hf : g.Vector b h f) {p} (hp : p ∈ g.labels b) :
    HasCI cut.l radius (fun z => cut.weight z • e.D 2 f (cut.shift p z))
      (e.D 2 (cut.run f) p - err e f p) := by
  have low := SieveOps.vector rg lt_vert.le hf
  rw [← (flatD (at_label rg low.toSymbol hp) e _).eqn]
  refine ((cut_dirDerivWithin rg hf.reg hp _).sub
    (HasCI.total (comm_has rg hh hf hp))).congr fun z hz => ?_
  have rf := at_label rg hf.toSymbol ((valid_sieve vert).labels rg hp hz)
  dsimp only
  rw [← Finset.smul_sum, ← smul_sub, ← (flatD rf e 2).eqn]
  unfold dirDerivWithin
  rw [← map_sum, vertical, map_sub, sub_sub_cancel]

omit rg [Law] [Separated param] in
lemma sail_h (e : Ship) {i} (hi : i ≠ 2) (x) :
    e.sail i x = wind e (x 2) i • freq := by
  funext j
  fin_cases i
  case «2» => exact (hi rfl).elim
  all_goals simp [Ship.sail, Reed.grad, Reed.normal, wind, freq]; ring

omit [Law] in
/-- Sweeps commute with horizontal section derivatives. On lanes
the horizontal phase gradients themselves do not change across
the sweep; off lanes, angles are silent. -/
lemma Sweep.Valid.horiz {s : Sweep} (v : s.Valid) (hf : g.Vector b h f)
    {i} (hi : i ≠ 2) {p} (hp : p ∈ g.labels b) :
    HasCI s.l radius (fun z => s.weight z • e.D i f (s.shift p z))
      (e.D i (s.run f) p) := by
  have n := (g.isOpen_labels rg.toYard.openW b).mem_nhds hp
  rw [← (flatD ((v.reg rg hf.reg).regAt n) e _).eqn]
  refine (v.dirDerivWithin_has rg hf.reg hp _
    (by simp [oar, asymptoticUnitVec, Ne.symm hi, dirDerivWithin_zero_dir])).congr fun z hz => ?_
  let q := s.shift p z
  have hq : q ∈ g.labels b := v.labels rg hp hz
  refine congrArg (s.weight z • ·) ?_
  have rf := at_label rg hf.toSymbol hq
  rw [← (flatD rf e i).eqn]
  by_cases lane : p.2.1 ∈ g.lanes
  · have near : ‖q.2.1 2 - p.2.1 2‖ ≤ R :=
      (v.near p hz).trans (Real.exp_le_exp.mpr (by separate))
    rw [oar, oar, sail_h e hi, sail_h e hi q.2.1, wind, wind, rg.sector _ lane _ near]
  · have off := v.maps rg.lanes.compl lane (v.reach hz)
    have quiet := hf.quiet _ hq.1 _ ⟨hq.2.1, off⟩
    rw [← sub_eq_zero]
    change dirDerivWithin univ _ f q - _ = _
    unfold dirDerivWithin
    rw [← map_sub]
    simp only [oar, Prod.mk_sub_mk, sub_self]
    exact still rf (fun η => quiet η _) _

/-- The actual primitive we need. -/
def mend (e : Ship) (f : Pt → AsymptoticVector3) := (T e).run (err e f)

variable (hh : vert ≤ h) (hf : g.Vector b h f)
include hh hf

lemma vector_mend : g.Vector b vert (mend e f) :=
  vectorT rg (vector_err rg hh hf) (inside_err rg hh hf)

lemma inside_mend : Inside g b (mend e f) :=
  insideT rg (inside_err rg hh hf)

lemma debt_mend {d} (hd : 0 ≤ d) (pay : Sieve.Tail g d f) :
    g.Debt (mend e f) (ShearAmplifier.cap 858 * d) :=
  debtT rg (vector_err rg hh hf).reg (by trop [hd]) (debt_err rg hh hf hd pay)

lemma undo_mend {p} (hp : p ∈ g.labels b) (i) :
    wind e (p.2.1 2) 0 * e.D 0 (mend e f) p i + wind e (p.2.1 2) 1 * e.D 1 (mend e f) p i =
      err e f p i := by
  let v := wind e (p.2.1 2)
  have vz : v 2 = 0 := rfl
  have combo : v 0 • oar e 0 p + v 1 • oar e 1 p = (T e).dir (p.2.1 2) := by
    rw [oar, oar, sail_h e (by decide), sail_h e (by decide)]
    have u : v 0 * v 0 + v 1 * v 1 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, vz] using
        (show v ⬝ᵥ v = 1 from wind_unit rg (p.2.1 2))
    change _ = (0, v, freq)
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add]
    have cart : v 0 • asymptoticUnitVec 0 + v 1 • asymptoticUnitVec 1 = v := by
      simpa [Fin.sum_univ_three, vz] using sum_smul_asymptoticUnitVec v
    rw [cart, ← mul_smul, ← mul_smul, ← add_smul, u, one_smul]
  have r := at_label rg (vector_mend rg hh hf).toSymbol hp
  change (v 0 • e.D 0 _ p + v 1 • e.D 1 _ p) i = _
  rw [← (flatD r e 0).eqn, ← (flatD r e 1).eqn,
    ← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir,
      combo, mend, primitive_err rg hh hf hp]

end PressureFeedback.Vertical.Shannon.Restore

end

end OAI.MathematicalPhysics.NavierStokes
