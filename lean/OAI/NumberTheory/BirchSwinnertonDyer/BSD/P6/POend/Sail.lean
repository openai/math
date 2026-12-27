module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.LocalLift.LocalLift

/-!
# Two sails to a cusp

At a phase climbing within our window, we get metric control. Across
phases we get bounded distortion in the metrics.

We use two ways of seeing flags at that phase.
* In a shallow window with digit shift deep enough to absorb lift
  coefficients even exponential in height, we can see any flag
  incidence holding there. We have to work a bit: arbitrary lifts with
  no control are not sufficient. Untwisting lets us solve the lifting
  problem by ordinary meromorphic linear algebra with at most poles.
* High up (after choosing a large enough constant in the height), we
  can see limiting flags via exponential approximation after untwisting.
  Then we only need a superpolynomial scale shift.

The second method of course needs incidences at the limit, not in a
punctured neighborhood.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter Topology VHS Asymptotics
open scoped Matrix.Norms.Operator Real
open Function.Periodic

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}

namespace Schedule

variable {s : Schedule} {v : Window} {z : ℕ → ℂ}

public lemma Climbs.high (hz : s.Climbs v z) : Tendsto z s.u VHS.high :=
  tendsto_comap_iff.mpr hz.im_top

public lemma Climbs.sector_one (hz : s.Climbs v z) : Tendsto z s.u (VHS.sector 1) :=
  tendsto_inf.2 ⟨hz.high,tendsto_principal.2 (by simpa using hz.sector)⟩

public lemma Climbs.growth {E : Type*} [SeminormedAddCommGroup E]
    (hz : s.Climbs v z) {N : ℕ} {x : ℕ → E}
    (hx : ∀ᶠ n in s.u, ‖x n‖ ≤ (z n).im ^ N) :
    s.Grade (N * v.β) x := by
  refine Grade.of_le ((2*v.c)^N) ?_
  filter_upwards [hz,hx] with n hn hx
  rw [p, mul_comm (N : ℝ), Real.rpow_mul_natCast (s.k_pos _).le,
    ← mul_pow, mul_assoc]
  exact hx.trans (pow_le_pow_left₀ ((s.height_pos ..).le.trans hn.1) hn.2.1 N)

variable {g : ℂ → Matrix ι ι ℂ}

/-- Metric control. -/
public theorem metric_cusp (b : Rotor ι) (hc : Cusp w B M F)
    (hg : ∀ᶠ z in high, Ortho w B (F z) (g z)) :
    ∃ N : ℕ, ∀ {s : Schedule} {v z}, s.Climbs v z →
      s.Bifit (fun n => b.read ℂ * g (z n)) (N * v.β) := by
  obtain ⟨N,hN⟩ := hc.ortho_growth 1
  refine ⟨N,fun {s v z} hz => ?_⟩
  have h := ((hz.sector_one.eventually hN).and (hz.high.eventually hg)).mono
    fun n h => h.1 _ h.2
  have hg' : s.Bifit (fun n => g (z n)) (N*v.β) :=
    ⟨hz.growth (h.mono fun _ h => (le_add_of_nonneg_right (norm_nonneg _)).trans h),
     hz.growth (h.mono fun _ h => (le_add_of_nonneg_left (norm_nonneg _)).trans h)⟩
  simpa using (Bifit.const _).mul hg'

public theorem distortion_cusp (b : Rotor ι) (hc : Cusp w B M F)
    (hg : ∀ᶠ z in high, Ortho w B (F z) (g z))
    {z'} (hz : s.Climbs v z) (hz' : s.Climbs v z') :
    s.Bifit (fun n => (b.read ℂ * g (z n))⁻¹ * (b.read ℂ * g (z' n))) 0 := by
  obtain ⟨C,hC⟩ := hc.distortion 8
  have H {x y : ℕ → ℂ} (hx : s.Climbs v x) (hy : s.Climbs v y) :
      s.Grade 0 (fun n => (g (x n))⁻¹ * g (y n)) := by
    refine Grade.of_le C ?_
    filter_upwards [hx.high.eventually hC, hx.pair hy,
      hx.high.eventually hg, hy.high.eventually hg] with n hc hxy gx gy
    rw [p_zero,mul_one]
    exact hc _ hxy.1 hxy.2 _ gx _ gy
  simp only [Matrix.mul_inv_rev, mul_assoc, b.inv_read,
    ← mul_assoc (b.write ℂ), b.write_read, one_mul]
  refine ⟨H hz hz',(H hz' hz).congr ?_⟩
  filter_upwards [hz.high.eventually hg] with n hg
  rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.isUnit)]

end Schedule

public lemma Side.reader_unit (σ : Side) {g : Matrix ι ι ℂ} (hg : IsUnit g) :
    IsUnit (σ.reader g) := by
  cases σ
  · exact mat_inv_unit hg
  · exact (isUnit_transpose _).mpr hg

public lemma Side.reader_analytic (σ : Side) {g : ℂ → Matrix ι ι ℂ} {t}
    (ha : AnalyticAt ℂ g t) (hg : IsUnit (g t)) :
    AnalyticAt ℂ (fun z => σ.reader (g z)) t := by
  cases σ
  · exact analytic_mat_inv ha hg
  · exact analytic_linear (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ha

omit [Fintype ι] in
/-- Interpolate stillness on unipotent turns. -/
public lemma Split.Still.interp {t : Split ι} {f : ℂ → Matrix ι ι ℂ}
    (hp : IsPoly f) {e : ℕ} (he : 0 < e)
    (h : ∀ n : ℕ, t.Still (f (e*n))) (z : ℂ) :
    t.Still (f z) := by
  have E (i j : ι) : IsPoly (fun z => f z i j) :=
    hp.linear (entryLinearMap ℂ ℂ i j)
  refine ⟨⟨fun i j hi hj => ?_,fun i j hi hj => ?_⟩,?_⟩
  · exact (E i j).unique_steps (.const _) he (fun n => (h n).K hi hj) z
  · exact (E i j).unique_steps (.const _) he (fun n => (h n).L hi hj) z
  · ext i j
    exact (E i j).unique_steps (.const _) he
      (fun n => congrArg (fun m => m i j) (h n).mid) z

open Schedule

noncomputable section

structure Chart (t : Split ι) (b : Rotor ι) (w : ι → ℤ) (M : Matrix ι ι ℂ)
    (F : ℂ → Fil ι) (e : ℕ) where
  J : ℂ → Matrix ι ι ℂ
  arc : ArcFrames w M F e J
  turn : UnipTurn M e
  loop : t.Still (b.spin ℂ M)

namespace Chart

variable {t : Split ι} {b : Rotor ι} {e : ℕ} (c : Chart t b w M F e)

def S (_c : Chart t b w M F e) (z : ℂ) : Matrix ι ι ℂ :=
  b.spin ℂ (twist M z)

lemma poly : IsPoly c.S :=
  ((IsPoly.const (b.read ℂ)).mul c.turn.quasi.poly).mul (.const _)

lemma still (z) : t.Still (c.S z) := by
  refine .interp c.poly c.turn.pos (fun n => ?_) z
  rw [S, c.turn.step, map_pow]
  exact c.loop.pow _

lemma Sunit (z) : IsUnit (c.S z) :=
  (c.turn.quasi.twist_unit z).map _

lemma Sneg (z) : c.S (-z) * c.S z = 1 := by
  rw [S,S,← map_mul,← c.turn.quasi.twist_add,neg_add_cancel,
    c.turn.quasi.twist_zero,map_one]

def R (σ : Side) (z : ℂ) := σ.reader (c.S z)

lemma Rpoly (σ : Side) : IsPoly (c.R σ) := by
  cases σ
  · exact (c.poly.comp IsPoly.id.neg).congr (fun z => (inv_eq_left_inv (c.Sneg z)).symm)
  · exact c.poly.transpose

lemma Rgrade {s : Schedule} {v z} (hz : s.Climbs v z) (σ : Side) :
    ∃ p, s.Grade p (fun n => c.R σ (-z n)) := by
  obtain ⟨N,hN⟩ := ((c.Rpoly σ).comp IsPoly.id.neg).sector_growth 1
  exact ⟨_,hz.growth (hz.sector_one.eventually hN)⟩

def T (σ : Side) (q : ℂ) : Matrix ι ι ℂ :=
  σ.reader (b.read ℂ * c.J q)

lemma Tunit (σ : Side) : IsUnit (c.T σ 0) :=
  σ.reader_unit ((b.isUnit_read ℂ).mul c.arc.limit.isUnit)

lemma analytic (σ : Side) : AnalyticAt ℂ (c.T σ) 0 :=
  σ.reader_analytic (analyticAt_const.mul c.arc.analytic)
    ((b.isUnit_read ℂ).mul c.arc.limit.isUnit)

variable {σ : Side} {r : ℤ} {A : Finset ι}

lemma aligned {z} (hf : Frames w (F z) (twist M z * c.J (qParam e z)))
    {y : ι → ℂ} :
    σ.Aligned b (F z) r y ↔ σ.Clean w r (c.T σ (qParam e z) *ᵥ c.R σ z *ᵥ y) := by
  rw [Side.aligned_iff hf, T,R,S,mulVec_mulVec, ← Side.reader_mul,
    Rotor.spin_apply, mul_assoc, ← mul_assoc (b.write ℂ), b.write_read,one_mul,
    mul_assoc]

variable {s : Schedule} {h : s.Shift} {v : Window} {z : ℕ → ℂ}
  {x : ℕ → t.V → ℤ} {C : ℝ}

lemma flew (hz : s.Climbs v z) (ha : t.Slots σ A)
    {y y' : ℕ → ι → ℂ}
    (hf : ∀ᶠ n in s.u, Faces A (t.target (x n)) (y n))
    (ht : ∀ᶠ n in s.u, σ.Clean w r (c.T σ (qParam e (z n)) *ᵥ y' n))
    (hm : s.Mist h.width y)
    (hd : s.Mist (h.tiny C) (fun n => y n - y' n)) :
    h.Flew C σ b (F ∘ z) A (t.target ∘ x) r := by
  obtain ⟨p,hp⟩ := c.Rgrade hz σ
  refine ⟨_,fun n => c.R σ (-z n) *ᵥ y' n,
    hf.mono fun _ h => ha.read (c.still _) (c.Sunit _) h, ?_,
    hm.mulVec hp, (hd.mulVec hp).congr (Eventually.of_forall fun _ => mulVec_sub ..)⟩
  filter_upwards [ht,hz.high.eventually c.arc.event] with n ht h
  apply (c.aligned h).mpr
  rw [R,R,mulVec_mulVec (v := y' n),← Side.reader_mul,c.Sneg,Side.reader_one,one_mulVec]
  exact ht

include c in
lemma deep (hz : s.Climbs v z) (ha : t.Slots σ A) (hh : h.Deep v.β)
    {p} (hx : s.Grade p (t.target ∘ x))
    (hp : ∀ᶠ n in s.u, σ.Pass b (F (z n)) A (t.target (x n)) r) :
    h.Flew C σ b (F ∘ z) A (t.target ∘ x) r := by
  obtain ⟨N,hN⟩ := LocalLift.analytic_mask_lift (c.analytic σ) A (fun i => σ.Bad r (w i))
  have hq : Tendsto (fun n => qParam e (z n)) s.u (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(high_qParam c.turn.pos).comp hz.high,
      Eventually.of_forall fun _ => qParam_ne_zero _⟩
  let D : ℝ := N * (2*π/e)
  have hy : ∀ᶠ n in s.u, ∃ y,
      Faces A (t.target (x n)) y ∧
      σ.Clean w r (c.T σ (qParam e (z n)) *ᵥ y) ∧
      ‖y‖ ≤ Real.exp (D * (z n).im) * ‖t.target (x n)‖ := by
    filter_upwards [hq.eventually hN,hp,hz.high.eventually c.arc.event] with n h hp hf
    rw [show Real.exp (D * (z n).im) = (‖qParam e (z n)‖^N)⁻¹ by
      rw [norm_qParam,← Real.exp_nat_mul,← Real.exp_neg]
      congr 1; unfold D; ring]
    obtain ⟨y,hy,hg⟩ := hp
    exact h _ ⟨_,ha.read (c.still _) (c.Sunit _) hy,(c.aligned hf).mp hg⟩
  obtain ⟨y,hy⟩ := hy.choice
  refine c.flew hz ha (hy.mono fun _ h => h.1) (hy.mono fun _ h => h.2.1) ?_ ?_
  · refine (hh.height hz D).pair_le hx ?_
    filter_upwards [hy] with n h
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h.2.2
  · simp only [sub_self]
    exact Mist.zero

lemma at_limit {p} (hx : s.Grade p (t.target ∘ x))
    (hp : ∀ᶠ n in s.u, σ.Pass b (limitFil w M F) A (t.target (x n)) r) :
    ∃ y : ℕ → ι → ℂ,
      (∀ᶠ n in s.u, Faces A (t.target (x n)) (y n)) ∧
      (∀ᶠ n in s.u, σ.Clean w r (c.T σ 0 *ᵥ y n)) ∧
      s.Grade p y := by
  obtain ⟨N,hN⟩ := LocalLift.analytic_mask_lift (A := fun _ => c.T σ 0)
    analyticAt_const A (fun i => σ.Bad r (w i))
  obtain ⟨q,hq⟩ := hN.exists
  obtain ⟨y,hy⟩ := (hp.mono fun _ hp => hq _ (by
    obtain ⟨y,hy,hg⟩ := hp
    exact ⟨y,hy,(Side.aligned_iff c.arc.limit).mp hg⟩)).choice
  exact ⟨y,hy.mono (fun _ h => h.1),hy.mono (fun _ h => h.2.1),
    hx.pull (IsBigO.of_bound _ (hy.mono fun _ h => h.2.2))⟩

include c in
lemma tall (hz : s.Climbs v z) (ha : t.Slots σ A) (hh : h.Foggy)
    (hv : v.β = 1) (hC : C ≤ (π/e)*v.c)
    {p} (hx : s.Grade p (t.target ∘ x))
    (hp : ∀ᶠ n in s.u, σ.Pass b (limitFil w M F) A (t.target (x n)) r) :
    h.Flew C σ b (F ∘ z) A (t.target ∘ x) r := by
  obtain ⟨y,hf,ht,hm⟩ := c.at_limit hx hp
  let f (q : ℂ) := (c.T σ q)⁻¹ * c.T σ 0
  have han : AnalyticAt ℂ f 0 :=
    (analytic_mat_inv (c.analytic σ) (c.Tunit σ)).mul analyticAt_const
  have h0 : f 0 = 1 := mat_inv_mul (c.Tunit σ)
  have hd : s.Mist (h.tiny C) (fun n => 1 - f (qParam e (z n))) := by
    refine (hh.error hz hv (by positivity) hC).pull (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [hz.high.eventually (high_decay han c.turn.pos)] with n hn
    rw [← h0,norm_sub_rev]
    exact hn.trans (half_le_self (Real.exp_pos _).le)
  refine c.flew hz ha hf (y' := fun n => f (qParam e (z n)) *ᵥ y n) ?_ (hh.grade hm) ?_
  · filter_upwards [ht,hz.high.eventually c.arc.event] with n ht hg
    have hu : IsUnit (c.T σ (qParam e (z n))) :=
      σ.reader_unit ((b.isUnit_read ℂ).mul hg.unpush.isUnit)
    simpa only [f,mulVec_mulVec, ← mul_assoc, mat_mul_inv hu, one_mul] using ht
  · simpa only [sub_mulVec,one_mulVec] using hd.apply hm

end Chart
end

namespace Schedule.Shift

variable {s : Schedule} {h : s.Shift} {v : Window} {z : ℕ → ℂ}
variable {t : Split ι} {b : Rotor ι} {σ : Side} {A : Finset ι} {r : ℤ}
  {x : ℕ → t.V → ℤ} {C : ℝ}

/-- Sail with deep shift: see incidences at the phase. -/
public theorem flew_deep (hc : Cusp w B M F) (hM : t.Still (b.spin ℂ M))
    (hz : s.Climbs v z) (ha : t.Slots σ A) (hh : h.Deep v.β)
    {p} (hx : s.Grade p (t.target ∘ x))
    (hp : ∀ᶠ n in s.u, σ.Pass b (F (z n)) A (t.target (x n)) r) :
    h.Flew C σ b (F ∘ z) A (t.target ∘ x) r := by
  obtain ⟨e,he⟩ := hc.quasi
  obtain ⟨J,hJ⟩ := hc.arcFrames he
  exact Chart.deep ⟨J,hJ,he,hM⟩ hz ha hh hx hp

/-- Tall sail with merely foggy shift: see limiting incidences. -/
public theorem flew_tall (hc : Cusp w B M F) (hM : t.Still (b.spin ℂ M))
    (hz : s.Climbs v z) (ha : t.Slots σ A) (hh : h.Foggy)
    {e} (he : UnipTurn M e) (hv : v.β = 1) (hC : C ≤ (π/e)*v.c)
    {p} (hx : s.Grade p (t.target ∘ x))
    (hp : ∀ᶠ n in s.u, σ.Pass b (limitFil w M F) A (t.target (x n)) r) :
    h.Flew C σ b (F ∘ z) A (t.target ∘ x) r := by
  obtain ⟨J,hJ⟩ := hc.arcFrames he
  exact Chart.tall ⟨J,hJ,he,hM⟩ hz ha hh hv hC hx hp

end Schedule.Shift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
