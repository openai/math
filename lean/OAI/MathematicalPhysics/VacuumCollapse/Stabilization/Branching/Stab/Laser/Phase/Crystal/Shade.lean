module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal.Bearing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal

open scoped Names

open_stabilization_methods

/-!
# Age cutoff on lanes

Preparing the mask and the meter on a lane. The cutoff coefficient is
large but standard; the weight-rate window here may be very small.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Glazier
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {s : Scale} {n : ℕ}

/-- The age cutoff is arranged to give a particularly simple bound
for the age contribution to the Phase weight. -/
def pace (n : ℕ) := (200000 * Long n)⁻¹

lemma many (h : W ≤ n) : 0 < n := lt_of_lt_of_le (by decide) h

lemma pace_pos (h : W ≤ n) : 0 < pace n := by
  unfold pace; have := long_pos (many h); positivity

lemma tiny_short (h : W ≤ n) : Next.Tiny n * (2 * Long n) ≤ 1 / 1000000 := by
  have a : (10:ℝ)^9 ≤ n := by exact_mod_cast h
  have b : (1:ℝ) ≤ n := (by norm_num : (1:ℝ) ≤ 10^9).trans a
  have c : (2:ℝ) * 10^12 ≤ (n:ℝ)^31 :=
    calc
      _ ≤ (10^9)^2 := by norm_num
      _ ≤ (n:ℝ)^2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have d : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one b
  unfold Next.Tiny Long
  rw [inv_mul_le_iff₀ (pow_pos d 32)]
  calc
    _ = 2 * 10^12 * (n:ℝ) * (1 / 1000000) := by ring
    _ ≤ _ := by rw [pow_succ (n:ℝ) 31]; gcongr

def span (n : ℕ) (s : Scale) : Hy ℝ := Long n * Real.log s.K

lemma wide (s : Scale) (h : W ≤ n) : Ev (0 < span n s) ∧ 1 ≺ span n s := by
  have l := s.huge.log
  unfold span
  ugrow [long_pos (many h),l.pos,l.one_strict]

lemma span_eq (s : Scale) (h : W ≤ n) :
    Ev (pace n * (2 * span n s) = Real.log (H s)) := by
  have w := long_pos (many h)
  filter_upwards [s.K_pos] with i k
  rw [pace,span,H,Real.log_rpow k]
  field_simp
  ring

lemma mild {t : Hy ℝ} (h : W ≤ n) (a : Ev (t ≤ 2 * span n s)) :
    Real.exp (Next.Tiny n * t) ≲ rate s := by
  have w : Ev (Real.exp (Next.Tiny n * t) ≤ rate s) := by
    filter_upwards [a,s.K_pos,s.huge.log.pos] with i b k l
    rw [rate,Real.rpow_def_of_pos k,Real.exp_le_exp,mul_comm (Real.log _)]
    calc
      _ ≤ Next.Tiny n * (2 * span n s) :=
        mul_le_mul_of_nonneg_left b (tiny_pos (many h)).le
      _ ≤ _ := by
        rw [span,← mul_assoc _ (Long n),← mul_assoc]
        exact mul_le_mul_of_nonneg_right (tiny_short h) l.le
  ugrow [w, show Ev (0 < Real.exp (Next.Tiny n * t)) from .of_forall (Real.exp_pos _)]

variable {d : Deck} {x : Hy Sp}

def raw (d : Deck) (R : ℝ) (x : Sp) :=
  x ∈ closure d.active ∧ d.beam.ρ x ≤ 3 ∧ d.beam.age x ≤ 3/2 * R

def switch (z : ℝ × ℝ) :=
  6 * (1 - Real.smoothTransition (2 - z.1) * Real.smoothTransition (3 - 2*z.2))

lemma switch_cd : ContDiff ℝ 6 switch :=
  contDiff_const.mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := 6) |>.comp (contDiff_const.sub contDiff_fst)).mul
     (Real.smoothTransition.contDiff (n := 6) |>.comp
       (contDiff_const.sub (contDiff_const.mul contDiff_snd)))))

def shade (d : Deck) (R : ℝ) (x : Sp) :=
  switch (d.beam.ρ x,R⁻¹ * d.beam.age x)

lemma shade_zero {R : ℝ} (l : 0 < R) {x : Sp} (a : d.beam.ρ x ≤ 1)
    (b : d.beam.age x ≤ R) : shade d R x = 0 := by
  have c : R⁻¹ * d.beam.age x ≤ 1 := by rwa [inv_mul_le_iff₀ l,mul_one]
  dsimp [shade,switch]
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - d.beam.ρ x),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 2 * (R⁻¹ * d.beam.age x))]
  norm_num

lemma shade_out {R : ℝ} (l : 0 < R) {x : Sp} (m : x ∈ d.active)
    (o : ¬ raw d R x) : shade d R x = 6 := by
  dsimp [shade,switch]
  by_cases b : d.beam.ρ x ≤ 3
  · have a : 3/2 * R < d.beam.age x := lt_of_not_ge fun e => o ⟨subset_closure m,b,e⟩
    have c : 3/2 < R⁻¹ * d.beam.age x := by rwa [lt_inv_mul_iff₀ l,mul_comm]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 2 * (R⁻¹ * d.beam.age x) ≤ 0)]
    ring
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - d.beam.ρ x ≤ 0)]
  ring

abbrev Track (d : Deck) (n : ℕ) :=
  d.beam.Road d.active d.plusCollar d.baseA d.P n (Next.Tiny n)

def data (d : Deck) (n : ℕ) (z : (Sp → V 3) × ℝ) :=
  ∀ x ∈ closure d.active, d.beam.ρ x < 10 →
    d.beam.Paved d.baseA z.1 n (Next.Tiny n) z.2 x

def label (d : Deck) (n : ℕ) := (Classical.epsilon (data d n)).1
def C (d : Deck) (n : ℕ) := (Classical.epsilon (data d n)).2
def J (d : Deck) (n : ℕ) := jacmat (Next.Beam.frame (label d n))
def nominal (d : Deck) := bearing d.u.uncurry (grad d.beam.φ)

lemma paved (h : Track d n) (x : Sp) (b : x ∈ closure d.active) (r : d.beam.ρ x < 10) :
    d.beam.Paved d.baseA (label d n) n (Next.Tiny n) (C d n) x := by
  obtain ⟨L,c,_,_,e⟩ := h.data
  exact Classical.epsilon_spec (p := data d n) ⟨(L,c),e⟩ x b r

structure Window (d : Deck) (n : ℕ) (s : Scale) (x : Hy Sp) : Prop where
  track : Track d n
  large : W ≤ n
  op : IsOpen d.active
  mem : Ev (x ∈ d.active)

abbrev mask (d : Deck) (n : ℕ) (s : Scale) : Hy (Sp → ℝ) :=
  shade d (span n s)

structure Lane (d : Deck) (n : ℕ) (s : Scale) (x : Hy Sp) : Prop
    extends Window d n s x where
  region : Ev (raw d (span n s) x)

lemma Window.lane (w : Window d n s x) (b : Ev (mask d n s x < 5)) : Lane d n s x := by
  refine ⟨w,?_⟩
  filter_upwards [w.mem,b,(wide s w.large).1] with i m h l
  by_contra c
  change shade d (span n s) x < 5 at h
  rw [shade_out l m c] at h
  norm_num at h

namespace Lane

variable (h : Lane d n s x)
include h

lemma access : Ev (x ∈ d.active ∧ d.beam.ρ x < 5 ∧
    d.beam.age x < 2 * Long n * Real.log s.K) := by
  filter_upwards [h.mem,h.region,(wide s h.large).1] with i m e l
  refine ⟨m,e.2.1.trans_lt (by norm_num),?_⟩
  rw [mul_assoc]
  exact e.2.2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) l)

lemma low : Ev (d.beam.ρ x < 10) :=
  h.region.mono fun e => e.2.1.trans_lt (by norm_num)

lemma paving : Ev (d.beam.Paved d.baseA (label d n) n (Next.Tiny n) (C d n) x) :=
  filter_all _ => paved h.track x (subset_closure (¡h.mem)) (¡h.low)

lemma age_limit : Ev (|d.beam.age x| ≤ 2 * span n s) := by
  have e : Ev (C d n ≤ span n s) := by ugrow [wide s h.large]
  filter_upwards [h.region,h.paving,e,(wide s h.large).1] with i a b c l
  exact abs_le.mpr ⟨by linarith [b.age],by linarith [a.2.2]⟩

lemma cheap {b : Hy ℝ} (a : Ev (0 ≤ b))
    (l : Ev (b ≤ C d n * Real.exp (Next.Tiny n * d.beam.age x))) :
    b ≲ rate s := by
  ugrow [a,l,mild h.large (h.age_limit.mono fun e => (le_abs_self _).trans e)]

lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sp → E}
    (d1 : Ev (ContDiffAt ℝ n f x))
    (l : Ev (jnorm n f x ≤ C d n * Real.exp (Next.Tiny n * d.beam.age x))) :
    JetAt .base 7 (rate s) f x :=
  have j : JetAt .base n (rate s) f x :=
    ⟨d1,Budget.bound_base.mpr (h.cheap (.of_forall (jnorm_nonneg ..)) l)⟩
  j.of_le (.of_forall (le_trans (by decide) h.large))

lemma phase : JetAt .base 7 (rate s) d.beam.φ x :=
  h.jet (h.paving.mono (·.cd_φ)) (h.paving.mono (·.j_φ))

lemma age : JetAt .base 7 (rate s) d.beam.age x :=
  h.jet (h.paving.mono (·.cd_age)) (h.paving.mono (·.j_age))

lemma rho : JetAt .base 7 (rate s) d.beam.ρ x :=
  h.jet (h.paving.mono (·.cd_ρ)) (h.paving.mono (·.j_ρ))

lemma chart : JetAt .base 7 (rate s) (label d n) x :=
  h.jet (h.paving.mono (·.cd_L)) (h.paving.mono (·.j_L))

lemma shade_jet : JetAt .base 6 (H s) (mask d n s) x := by
  have j : JetAt .base 6 (rate s) (fun y => (d.beam.ρ y,(span n s)⁻¹ * d.beam.age y)) x :=
    (h.rho.prodMk
      ((h.age.const_smul (c := (span n s)⁻¹) (B := 1) (by ugrow [wide s h.large])).mono
        (by ugrow []))).of_le (filter_all _ => by decide)
  have o : d.beam.ρ x ≲ 1 := by
    have l : Ev (d.beam.ρ x ≤ 3) := h.region.mono (·.2.1)
    ugrow [l,h.paving.mono (·.nonneg)]
  have b : ‖(d.beam.ρ x,(span n s)⁻¹ * d.beam.age x)‖ ≲ 1 := by
    vgrow [o,h.age_limit,wide s h.large]
  obtain ⟨y,e⟩ := has_limit b
  exact (compose_cost (rates s).1 j (.of_near switch_cd.contDiffAt e)).mono
    (by ugrow [budget s,rates s])

end Lane

lemma Window.mask_jet (w : Window d n s x) : JetAt .base 6 (H s) (mask d n s) x := by
  by_cases r : Ev (raw d (span n s) x)
  · exact Lane.shade_jet ⟨w,r⟩
  have j : JetAt .base 6 (H s) (fun _ : Sp => (6:ℝ)) x :=
    .const (by ugrow [budget s])
  refine j.congr ?_
  filter_upwards [ev_not.mpr r,w.mem,(wide s w.large).1] with i e m l
  have c : IsClosed {y | raw d (span n s) y} := w.track.closed 3 (by norm_num) _
  exact ((w.op.eventually_mem m).and (c.isOpen_compl.eventually_mem e)).mono
    fun _ a => shade_out l a.1 a.2

/-! ## Label identities -/

def put : (ℝ × V 3) →L[ℝ] Sp :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => tx z.1 z.2
      map_add' := fun _ _ => tx_add ..
      map_smul' := fun _ _ => tx_smul .. }

def time : Sp →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma frame_cd {L : Sp → V 3} {x : Sp} (c : ContDiffAt ℝ 2 L x) :
    ContDiffAt ℝ 2 (Next.Beam.frame L) x :=
  put.contDiff.contDiffAt.comp x (time.contDiff.contDiffAt.prodMk c)

lemma frame_eq {L : Sp → V 3} {x : Sp} (c : DifferentiableAt ℝ L x) :
    fderiv ℝ (Next.Beam.frame L) x = put.comp (time.prod (fderiv ℝ L x)) :=
  (put.hasFDerivAt.comp x (time.hasFDerivAt.prodMk c.hasFDerivAt)).fderiv

namespace Lane

variable (h : Lane d n s x)
include h

lemma jac : JetAt .base 2 (H s) (J d n) x := by
  let f : Hy (Sp → Sp) := fun y => put (y 0 - x 0,label d n y)
  have t : JetAt .base 3 1 (fun y => y-x) x := by
    have j : JetAt .base 3 1 (fun y => -x+y) x :=
      JetAt.comp_add_left _ (JetAt.id (by simp; exact .zero))
    exact j.congr (.of_forall (.of_forall fun _ => (sub_eq_neg_add ..)))
  have j : JetAt .base 3 (H s) f x :=
    (((t.apply 0).mono (by ugrow [budget s])).prodMk
      ((h.chart.of_le (filter_all _ => by decide)).mono (by ugrow [rates s]))).map put
  refine ((j.fderiv (k := 2)).map (matCL 4 4).symm).congr ?_
  filter_upwards with i
  apply Eventually.of_forall
  intro y
  have e : f = fun z => Next.Beam.frame (label d n) z - put (x 0,0) := by
    funext z
    change put _ = put (z 0,label d n z) - _
    rw [← map_sub,Prod.mk_sub_mk,sub_zero]
  change jacmat _ y = (matCL 4 4).symm (fderiv ℝ f y)
  rw [jac_eq,e,fderiv_sub_const]

lemma compass : Compass s (pace n) d.beam.age (J d n) x := by
  have c : |(J d n x).det|⁻¹ ≲ rate s :=
    h.cheap (.of_forall (by intro; positivity)) (h.paving.mono (·.det))
  refine ⟨pace_pos h.large, (h.age.of_le (filter_all _ => by decide)).mono
    (by ugrow [rates s]),?_,h.jac,h.paving.mono (·.det_ne),by ugrow [c,rates s]⟩
  filter_upwards [span_eq s h.large,h.age_limit] with i e a
  rw [abs_mul,abs_of_pos (pace_pos h.large),← e]
  exact mul_le_mul_of_nonneg_left a (pace_pos h.large).le

local notation "vel" => d.beam.vec d.baseA

lemma guide (w : Warm (d.u.uncurry x)) (j : JetAt .base 1 1 d.u.uncurry x) :
    Guide s d.u.uncurry (grad d.beam.φ) x := by
  have c : |vel x 0|⁻¹ ≲ rate s :=
    h.cheap (.of_forall (by intro; positivity)) (h.paving.mono (·.time))
  have nz : Ev (vel x 0 ≠ 0) := h.paving.mono fun a => left_ne_zero_of_mul a.flight.ne'
  refine ⟨j,w,h.paving.mono (fun a => (symb_eq ..).symm.trans a.null),?_,
    (jet_grad (h.phase.of_le (filter_all _ => by decide))).mono (by ugrow [rates s])⟩
  change 1 ≲ H s * vel x 0
  ugrow [c,nz,rates s]

lemma exact_ray (safe : ∀ z ∈ d.active, Reduced.Good (d.u.uncurry z)) :
    Ev (fderiv ℝ d.beam.age x (nominal d x) = 1 ∧
      (DifferentiableAt ℝ (nominal d) x → slip (J d n) (nominal d) x = 0)) := by
  filter_upwards [h.mem,h.low,h.chart.cd] with i m b c
  have a : x ∈ d.beam.lane d.active := ⟨m,b⟩
  have z : ∀ᶠ y in 𝓝 x, fderiv ℝ d.beam.age y (nominal d y) = 1 ∧
      fderiv ℝ (Next.Beam.frame (label d n)) y (nominal d y) = put (1,0) := by
    filter_upwards [(h.track.open_lane h.op).eventually_mem a] with y m
    have p := paved h.track y (subset_closure m.1) m.2
    have nz : vel y 0 ≠ 0 := left_ne_zero_of_mul p.flight.ne'
    have e : nominal d y = (vel y 0)⁻¹ • vel y := by
      dsimp only [nominal,bearing,pilot]
      rw [tuned (safe y m.1) ((symb_eq ..).symm.trans p.null)]
      rfl
    rw [e,map_smul,p.lifetime,smul_eq_mul,inv_mul_cancel₀ nz]
    have high : (1 : ℕ∞ω) ≤ n := by exact_mod_cast many h.large
    rw [frame_eq ((p.cd_L.of_le high).differentiableAt (by decide))]
    refine ⟨rfl,?_⟩
    change put ((vel y 0)⁻¹ * vel y 0,fderiv ℝ (label d n) y _) = _
    rw [map_smul,p.station,smul_zero,inv_mul_cancel₀ nz]
  exact ⟨z.self_of_nhds.1, fun d => no_slip (frame_cd (c.of_le (by decide))) d (z.mono fun _ e => e.2)⟩

end Lane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal
