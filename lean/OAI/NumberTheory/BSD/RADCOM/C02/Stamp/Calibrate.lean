module
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Readout
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pulse
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Single
import OAI.NumberTheory.BSD.RADCOM.C02.Tone
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Warmth
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error

/-!
# Calibration for ray comparisons

We deliver the readout needed for marking transfer.

At horizon t and inverse temperature J, write H=tJ. We first lift the
right deck a common amount b so it lies above origin (the corresponding
point does too). Shift terms on Busemann pairings and on prices are common,
absorbed simply into calibration.

Now apply pulse estimates to the desk with shifted right input. The
bounds use moment approximation asymptotically for short horizons and
finite H exponential moments for long horizons.
-/

noncomputable section
open OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.T
open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open Moment Print Print.Printer C02

-- Session-local shorthand
variable [Nonempty I]

structure Scene (s : Spec S) (D : Decor τ) where
  ride : Ride D K I
  rb : Ribbon s D
  F : Printer S D
  z : ℝ → ride.Space F
  b : ℝ
  nonneg : 0 ≤ b
  valid : ride.Valid S b
  along : ride.Along F z
  [ink : F.Ink]
  [core : F.Core]
  [warm : F.Warm]
  tested : F.Tested rb

namespace Scene

attribute [instance] ink core warm

variable (p : Scene s D)

abbrev X := p.F.Y p.ride.R p.ride.L
abbrev desk := (p.F.desk p.ride.R p.ride.L).rev
abbrev pt := p.F.pt p.ride.R p.ride.L

abbrev target := p.ride.target p.F
abbrev base : p.X := p.F.deck _ p.ride.y
def x : p.X := p.X.lift p.base p.b
abbrev Y := p.F.X p.ride.R
abbrev y (t : ℝ) : p.Y := p.F.deck _ (p.ride.x t)

lemma match_d : p.desk.Match p.pt := Core.moments ..
lemma zero : p.pt p.X.o = 0 := Core.pt_o ..
lemma base_gen : p.desk.Gen p.base := Warm.hot p.valid.close
lemma hot : p.desk.Gen p.x := p.base_gen.lift _
lemma len_x : len (p.pt p.x) = p.desk.v p.x := Core.len_pt p.hot

lemma collar : Collar p.X p.base p.b := p.F.center_collar p.valid.close

lemma low : p.X.o ≤ p.x := by
  simpa only [x,Plate.lift_lift,neg_add_cancel,Plate.lift_zero] using
    (p.X.mono_lift p.b p.collar.lower)

lemma high : p.x ≤ p.X.lift p.X.o (2*p.b) := by
  rw [two_mul,← Plate.lift_lift]
  exact p.X.mono_lift _ p.collar.upper

lemma nn : 0 ≤ p.pt p.x := by
  rw [← p.zero]
  exact Core.pt_mono p.desk.gen_o p.hot p.low

lemma shift : p.pt p.x = AR.shift p.target p.b := Core.pt_shift p.base_gen _

lemma v : p.desk.v p.x = len p.target + p.b :=
  (p.base_gen.toGood.v_lift p.b).trans
    (congrArg (· + p.b) (Core.len_pt p.base_gen).symm)

def ray : Tits (p.ride.Space p.F) where
  path t := p.z (max t 0)
  isRay := by
    intro s t hs ht
    simpa only [max_eq_left hs,max_eq_left ht,max_self,max_eq_left zero_le_one]
      using p.along.ray hs ht
  nonpos := by
    intro t ht
    rw [max_eq_right ht, p.along.zero]

lemma ray_eq {t : ℝ} (ht : 0 ≤ t) : p.ray t = p.z t :=
  congrArg p.z (max_eq_left ht)

def payoff := rayPair p.z p.target

lemma pair : rayPair p.ray (p.pt p.x) = p.payoff + p.b * len (p.z 1) := by
  rw [p.shift, rayPair_shift,p.ray_eq zero_le_one]
  congr 1
  unfold payoff rayPair limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [p.ray_eq ht]

def cap (L : Layout τ) (b : ℝ) := speed L b + Real.exp (2*b) * (2*b)^2

lemma err {H} (hH : 1 ≤ H) :
    p.desk.err p.x p.Y.o H ≤ cap p.ride.L p.b := by
  have cx : Collar p.X p.x (2*p.b) :=
    ⟨by
      apply le_trans _ p.low
      nth_rw 2 [← p.X.lift_zero p.X.o]
      exact p.X.lift_mono _ (by linarith [p.nonneg]), p.high⟩
  apply cx.err p.desk hH

  have hp := zero_lt_one.trans_le hH
  rw [x,p.base_gen.toGood.v_lift,p.base_gen.toGood.q_lift p.desk.rev.good_o hp,
    add_right_comm,add_le_add_iff_right]
  exact p.tested.center_speed (A := p.ride.R) (L := p.ride.L) p.valid.close hp

lemma sq_le : AR.size (p.pt p.x) ^ 2/2 ≤ cap p.ride.L p.b := by
  by_contra! h
  rw [← dist_origin_left, ← p.zero] at h
  obtain ⟨H,lo,hH⟩ := ((p.match_d.lower p.desk.align_o p.hot h).and
    (eventually_ge_atTop 1)).exists
  exact lo.not_ge (p.err hH)

lemma bound : |p.payoff| ≤ AR.size (p.z 1) * (2 * cap p.ride.L p.b + 1)
    + |p.b * len (p.z 1)| := by
  have h := abs_rayPair p.ray (p.pt p.x)
  rw [p.pair,p.ray_eq zero_le_one] at h
  nth_rw 1 [← add_sub_cancel_right p.payoff (p.b * len (p.z 1))]
  refine (abs_sub _ _).trans (add_le_add (h.trans
    (mul_le_mul_of_nonneg_left ?_ (size_nonneg _))) le_rfl)
  linarith [p.sq_le,sq_nonneg (AR.size (p.pt p.x) - 1/2)]

variable {t J : ℝ}

lemma aligned (ht : 0 < t) :
    ∃ z, p.desk.Align z (p.y t) ∧ p.pt z = p.ray t := by
  obtain ⟨z,h,e⟩ := (p.along.spike t ht).align
  exact ⟨z,h.rev,e.trans (p.ray_eq ht.le).symm⟩

lemma good (ht : 0 < t) : p.desk.rev.Good (p.y t) :=
  (p.aligned ht).choose_spec.1.rev.good

def theta (μ : Measure ℝ) (J : ℝ) := ∫ a, Real.exp (a / J) ∂μ
def μ := displ (p.z 1) 0

variable [DisplAPI.{1}]

lemma theta_eq (ht : 0 < t) {H} (hH : 0 < H) :
    p.desk.R p.X.o (p.y t) H = theta p.μ (H / t) := by
  refine ((p.along.spike t ht).mgf H hH).symm.trans ?_
  rw [ray_displ_right p.along.ray p.along.zero ht.le,
    integral_map (by fun_prop) (by fun_prop)]
  unfold theta μ
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp; congr 1; field_simp

lemma theta_tends : Tendsto (theta p.μ) atTop (𝓝 1) := by
  refine (p.desk.good_o.R_lim (p.good one_pos)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  simpa using p.theta_eq one_pos hJ

def bias (μ : Measure ℝ) (b l m J : ℝ) :=
  l + b - theta μ J * b - b*m / J

variable [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] [WidthAPI] [GetsAPI]

def adj (J t : ℝ) := (p.ride.ticket J t).adjusted (p.rb.hand (t*J))

omit [DisplAPI] in
lemma qdiff (ht : 0 < t) (hJ : 0 < J) :
    p.desk.q p.x (p.y t) (t*J) - p.desk.q p.X.o (p.y t) (t*J) = p.adj J t + p.b := by
  have hH := mul_pos ht hJ
  rw [x,p.base_gen.toGood.q_lift (p.good ht) hH, add_sub_right_comm,add_left_inj,
    sub_eq_iff_eq_add', ← Money.cast_inj (U := s.u), map_add,
    ←WithBot.coe_eq_coe, WithBot.coe_add]
  have cash : ∀ (g : Slip K (D.rows p.ride.R p.ride.L)) (u : p.X),
      Near S.u g → p.F.deck _ g = u → p.desk.Good u →
      (p.rb.hand (t*J)).q (t*J) (p.ride.x t) g =
        ↑(Money.cast s.u (p.desk.q u (p.y t) (t*J))) := by
    rintro g _ n rfl gu
    exact p.tested.cash (A := p.ride.R) (L := p.ride.L)
      (p.along.near _ ht) n (p.good ht) gu hH
  rw [← cash p.ride.y p.base p.valid.close.near_left rfl p.base_gen.toGood,
    ← cash (origin K _) p.X.o .wire (Ink.deck_wire _) p.desk.good_o]
  exact (p.valid.ticket hJ ht).q_eq _

def cal : Calibration where
  factor := theta p.μ
  tends := p.theta_tends
  correction := bias p.μ p.b (len p.target) (len (p.z 1))

lemma response (ht : 0 < t) (hJ : 0 < J) :
    t * p.rb.response p.ride p.cal J t =
      p.desk.pulse p.x (p.y t) (t*J) + t * (p.b * len (p.z 1)) := by
  change t * (J * (theta p.μ J * p.adj J t - bias p.μ p.b (len p.target) (len (p.z 1)) J)) = _
  rw [Desk.pulse,p.theta_eq ht (mul_pos ht hJ),mul_div_cancel_left₀ _ ht.ne',
    p.qdiff ht hJ,p.v,bias]
  field_simp; ring

lemma response_pair (ht : 0 < t) (hJ : 0 < J) :
    t * (p.rb.response p.ride p.cal J t + p.payoff) =
      p.desk.pulse p.x (p.y t) (t*J) + t * rayPair p.ray (p.pt p.x) := by
  rw [mul_add,p.response ht hJ,p.pair]; ring

lemma short (ht : 0 < t) :
    ∀ᶠ J in atTop, p.rb.response p.ride p.cal J t + p.payoff ≤
      (2 * cap p.ride.L p.b + 1) / t := by
  obtain ⟨z,a,q⟩ := p.aligned ht
  have h := p.match_d.pulse_short p.ray p.zero a ht q p.hot
  have lim : Tendsto (fun J => t*J) atTop atTop := tendsto_id.const_mul_atTop ht
  filter_upwards [eventually_gt_atTop 0, lim.eventually h,
    lim.eventually (eventually_ge_atTop 1)] with J hJ hh h1

  rw [le_div_iff₀' ht,p.response_pair ht hJ]
  linarith [p.err h1,p.sq_le]

def loss (b : ℝ) := Real.exp (2*b) * (2*b)^2

def upper (L : Layout τ) (b m : ℝ) (μ : Measure ℝ) (t : ℝ) :=
  (cap L b + (2*b + loss b) * theta μ (1/t)) / t + b * m

lemma uniform (ht : 0 < t) (hJ : 0 < J) (hH : 1 ≤ t*J) :
    p.rb.response p.ride p.cal J t ≤
      upper p.ride.L p.b (len (p.z 1)) p.μ t := by
  rw [upper,← mul_le_mul_iff_right₀ ht, p.response ht hJ,mul_add,
    add_le_add_iff_right,mul_div_cancel₀ _ ht.ne', ← p.theta_eq ht one_pos]
  exact (Desk.pulse_upper p.hot.toGood (p.good ht) (by linarith [p.nonneg])
    p.low p.high hH).trans (add_le_add (p.err hH) le_rfl)

variable [StrikeAPI]

lemma long (ht : 0 < t) (hJ : 0 < J) (hH : 1 ≤ t*J) :
    -(theta p.μ J * loss p.b) / t ≤ p.rb.response p.ride p.cal J t + p.payoff := by
  obtain ⟨z,a,q⟩ := p.aligned ht
  have h := p.match_d.err_long p.ray AllTight.tight p.zero a ht q p.hot p.len_x p.nn
    (mul_pos ht hJ) (by
      rw [p.ray_eq ht.le]
      exact (p.along.spike t ht).mgf _ (mul_pos ht hJ))
  have hd : |p.adj J t| ≤ p.b := (p.valid.ticket hJ ht).abs_adjusted _

  have lo := h.trans (Desk.le_pulse p.hot.toGood (p.good ht) hH (b := 2*p.b) (by
    rw [p.qdiff ht hJ,abs_le]; rw [abs_le] at hd; constructor <;> linarith))
  rw [p.theta_eq ht (mul_pos ht hJ),mul_div_cancel_left₀ _ ht.ne'] at lo
  rw [div_le_iff₀' ht,p.response_pair ht hJ,loss]
  linarith only [lo]

lemma reading (c : Clock) :
    p.rb.Reading p.ride p.cal p.payoff (2*cap p.ride.L p.b + 1) c := by
  constructor
  · intro t ε he
    exact (c.tendsto_j.eventually (p.short (c.t_pos t))).mono fun _ h =>
      h.trans (le_add_of_nonneg_right he.le)
  · intro t ε he
    have lim : Tendsto (fun j => -(theta p.μ (c.J j) * loss p.b) / c.L t j) atTop (𝓝 0) :=
      ((p.theta_tends.comp c.tendsto_j).mul_const _).neg.div_atTop (c.tendsto_l t)
    filter_upwards [lim.eventually (le_mem_nhds (neg_neg_of_pos he)),
      (c.tendsto_l t).eventually (eventually_ge_atTop 1),
      c.tendsto_j.eventually (eventually_ge_atTop 1)] with j h hL hJ
    exact h.trans (p.long (c.l_pos t j) (c.j_pos j) (one_le_mul_of_one_le_of_one_le hL hJ))

end Scene

section

open Scene

lemma cal_eq {c c' : Calibration} (h : c.factor = c'.factor)
    (k : c.correction = c'.correction) : c = c' := by
  cases c; cases c'; cases h; cases k; rfl

lemma len_expr {Z : Type 1} [WBT Z] [LawTheory Z] (x : Z) :
    AR.len x = -(∫ t, t ∂(displ x 0)) := by simp [displ_mean]

public theorem readout [StrikeAPI] [DisplAPI.{1}]
    [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] [WidthAPI] [GetsAPI] : Readout := by
  intro P _ _ ν R I _ τ D V tower F _ _ _ tested A E T h e z along μ len
  obtain ⟨b,hb,v⟩ := h.valid e
  let g (p : R.outer.Beat) : Scene (V.outer p.i p.v p.j) D :=
    { ride := T.ride p.i p.v e
      rb := tower p.i p.v p.j
      F := F p
      z := z p
      b := b
      nonneg := hb
      valid := v _ _
      along := along p
      tested := tested p }
  let a := Classical.arbitrary P
  let q : R.outer.Beat := ⟨0,a,(R.outer.mean 0 a).nonempty.some⟩
  let m := AR.len (z q 1)
  have m_eq p : AR.len ((g p).z 1) = m := by
    change AR.len (z p 1) = AR.len (z q 1)
    rw [len_expr,len_expr (z q 1),μ p q]

  let L := (g q).ride.L
  have μ_eq p : (g p).μ = (g q).μ := μ p q
  have L_eq p : (g p).ride.L = L := h.same_layout ..
  have b_eq p : (g p).b = b := rfl
  have cal p : (g p).cal = (g q).cal := by
    have target : AR.len (g p).target = AR.len (g q).target := len p q
    apply cal_eq
    · exact congrArg theta (μ_eq p)
    · simp only [Scene.cal, m_eq, target, b_eq]
      rw [μ_eq p]

  refine ⟨?_, (g q).cal, 2*cap L b + 1, ?_, ?_⟩
  · use AR.size (z q 1) * (2*cap L b + 1) + |b*m|
    intro p
    have sz : AR.size ((g p).z 1) = AR.size (z q 1) :=
      size_common (fun j => z j 1) (fun i j => rev_common (μ i j))
        (fun _ => AllTight.tight _) p q
    have bd := (g p).bound
    rw [sz,m_eq,L_eq p,b_eq] at bd
    exact bd
  · intro i v j
    have rd := (g ⟨i,v,j⟩).reading T.clock
    rw [cal,L_eq,b_eq] at rd
    exact rd
  · intro t
    use upper L b m (g q).μ (T.clock.T t)
    have ht := T.clock.t_pos t
    filter_upwards [(T.clock.tendsto_j.const_mul_atTop ht).eventually
      (eventually_ge_atTop 1)] with n hn
    intro i v j
    have bd := (g ⟨i,v,j⟩).uniform ht (T.clock.j_pos n) hn
    rw [cal,m_eq,L_eq,b_eq,μ_eq] at bd
    exact bd

end
end OAI.NumberTheory.BSD.RADCOM.Stamp
