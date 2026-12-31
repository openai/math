module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ModelAPI
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A collision arrangement: open conditions

ADS, "Distinguishing the collisions in one circuit."

We begin the construction of separating interactions for the fabric,
in the real model. The construction lives in namespace `Micro`.
This part sets up the open conditions on shapes.

* A static configuration: the oscillator bands strictly nest and
  the radial momenta are separated throughout. We test by the
  *width gap*, so can build the configuration even from a zero-width
  innermost band.
* `Clean`: a collision without turns, nondegenerate in the two
  spacetime variables, plus easy rank and no-subsum tests. These
  will help show the principal-leg mixed action Hessian separates
  the collisions.
* `Run`: generation conditions. These include ellipticity even with
  arbitrary velocities in the bands, and are stable even before the
  last (soft) leg has nonzero charge, or (in a five-leg seed)
  before all pitches are distinct.
* `Aim`: our final criterion (good arrangement with balance and
  nonzero symbol at a distinguished collision).

We prove openness results using the compactness of possible
collisions.

The second part proves our core results about these arrangements:
separation, collision Jacobian and persistence; it ends with an
application to how a thin band opens.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section
section

open Filter
open scoped Matrix Topology

structure ModelOK (m : Model) : Prop extends m.JCond, m.Calculus

lemma modelOK [ModelTheory] {m : Model} (hm : m.JCond) : ModelOK m :=
  ⟨hm, hm.toValid.calculus⟩

variable {N : ℕ}

abbrev q (w : Shape ℝ N) (i : Quire N) := (w i).q
abbrev y (w : Shape ℝ N) (i : Quire N) := (w i).y
abbrev σ (w : Shape ℝ N) (i : Quire N) := (w i).spin
abbrev action (w : Shape ℝ N) (i : Quire N) := (w i).I
def width (a : Leg ℝ) := Real.sqrt (2*a.I)
abbrev W (w : Shape ℝ N) (i : Quire N) := width (w i)

/-- Four principals used in the rank tests. -/
def strip (i : Fin 4) : Quire N := .inl (![0, 1, 3, 4] i)

/-- Columns 1, r, y, ty. -/
def grid (r y t : Quire N → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    let k := strip i
    ![1, r k, y k, t k * y k] j

variable (m : Model)

def M := ⨆ s, |m.d s| + |m.D s|

abbrev L (w : Shape ℝ N) (e : Event ℝ N) := (Seed.jet m e.s).L w e

/-- Radial momentum per charge. -/
def u (w : Shape ℝ N) (e : Event ℝ N) (i : Quire N) :=
  e.V i + m.D e.s * y w i

structure Static (w : Shape ℝ N) : Prop where
  gap {i j : Quire N} (h : i.pos < j.pos) : W w i + M m * |y w i - y w j| < W w j
  grow : StrictMono fun i => |q w (.inl i)|

structure Clean (w : Shape ℝ N) (e : Event ℝ N) : Prop where
  off (i) : e.V i ≠ 0
  det : (L m w e).det ≠ 0
  rank : (grid (u m w e) (y w) (u m w e)).det ≠ 0
  extra (I : Finset (Quire N)) : Quire.count I = 0 → 2 ≤ I.card →
    ∑ i ∈ I, q w i * e.V i ≠ 0

def xbound (w : Shape ℝ N) := M m * |y w (.inl 0)| + W w (.inl 0)

def Band (w : Shape ℝ N) (e : Event ℝ N) : Prop :=
  |e.X| ≤ xbound m w ∧ ∀ i, |e.V i| ≤ W w i

structure Run (w : Shape ℝ N) : Prop extends Static m w where
  pos (i) : 0 < action w i
  rank : (grid (action w) (y w) (y w)).det ≠ 0
  second : ∑ i, q w i * (y w i)^2 ≠ 0
  sum (I : Finset (Quire N)) : Quire.count I ≤ 2 → 2 ≤ I.card → ∑ i ∈ I, q w i ≠ 0
  hard (I : Finset (Quire N)) : Quire.count I ≤ 2 → 3 ≤ I.card →
    ∀ e, Band m w e → m.dome.mass w e I ≠ 0
  clean {e} : m.dome.Hit w e → Clean m w e

structure Ready (w : Shape ℝ N) : Prop extends Run m w where
  charge (i) : q w i ≠ 0
  pitch : Function.Injective (y w)

structure Aim (w : Shape ℝ N) (e : Event ℝ N) : Prop extends Ready m w where
  balanced : w.Balanced
  hit : m.dome.Hit w e
  minor : (m.dome.minor w e).det ≠ 0
  regular : Gen.Regular Finset.univ (Seed.vel m w e) (q w)
  loud : Seed.symbol m w e ≠ 0

/-! ## Angles -/

def arc := Set.Icc 0 (2 * Real.pi)

variable {m}

lemma arc_rep (s : ℝ) : ∃ t ∈ arc, Model.SameAngle t s := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
  simp only [zero_add, zsmul_eq_mul] at hk
  exact ⟨_, Set.Ico_subset_Icc_self hk, k, rfl⟩

lemma period_eq {f : ℝ → ℝ} (h : Function.Periodic f (2 * Real.pi)) {s t : ℝ}
    (hs : Model.SameAngle s t) : f s = f t := by
  obtain ⟨k, rfl⟩ := hs
  simpa only [zsmul_eq_mul] using h.zsmul k t

private lemma period_deriv {f : ℝ → ℝ} (h : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro s
  rw [← deriv_comp_add_const, show (fun x => f (x+_)) = f from funext h]

namespace ModelOK

variable (hm : ModelOK m)
include hm

lemma jet_period {s t} (h : Model.SameAngle s t) : Seed.jet m s = Seed.jet m t := by
  unfold Seed.jet
  rw [period_eq hm.d.periodic h, period_eq hm.D_periodic h, period_eq hm.ρ_reg.periodic h,
    period_eq (period_deriv hm.D_periodic) h, period_eq (period_deriv hm.E.periodic) h]

lemma deriv_E_neg (s : ℝ) : deriv m.E (-s) = -deriv m.E s := by
  rw [← neg_neg (deriv _ (-s)), ← deriv_comp_neg,
      show (fun x => m.E (-x)) = m.E from funext hm.E.even]

lemma deriv_D_neg (s : ℝ) : deriv m.D (-s) = deriv m.D s := by
  rw [hm.D_deriv, hm.ρ_reg.even, hm.f.even, hm.d.even, hm.D_deriv]

lemma bound (s : ℝ) : |m.d s| + |m.D s| ≤ M m := by
  have h : Function.Periodic (fun x => |m.d x| + |m.D x|) (2*Real.pi) := by
    intro x
    dsimp
    rw [hm.d.periodic, hm.D_periodic]
  exact le_ciSup (h.compact_of_continuous Real.two_pi_pos.ne'
    (hm.d.smooth.continuous.abs.add hm.D_smooth.continuous.abs)).bddAbove s

lemma bound_d (s : ℝ) : |m.d s| ≤ M m :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (hm.bound s)

lemma M_nonneg : 0 ≤ M m := (abs_nonneg _).trans (hm.bound_d 0)

lemma E_pos (s : ℝ) : 0 < m.E s :=
  pow_pos (div_pos (hm.ρ_pos s) (hm.A_pos s)) _

lemma d_pos (s : ℝ) : 0 < m.d s :=
  div_pos (hm.ξ_pos s) (hm.ρ_pos s)

end ModelOK

variable {w : Shape ℝ N} {e : Event ℝ N}

def atAngle (e : Event ℝ N) (s : ℝ) : Event ℝ N := ((e.X, s), e.V)

/-- A useful change of angle (even to a critical copy). -/
lemma angle_hit (he : m.dome.Hit w e) {s} (hd : m.d s = m.d e.s)
    (hD : m.D s = m.D e.s) (hE : m.E s = m.E e.s) :
    m.dome.Hit w (atAngle e s) := by
  refine ⟨fun i => ?_, he.radial, ?_⟩
  · simpa only [Dome.rad, Model.dome, atAngle, Event.s, hd] using he.oval i
  · simpa only [Dome.cost, Model.dome, atAngle, Event.s, hd, hD, hE] using he.cost

lemma ModelOK.period_hit (hm : ModelOK m) (he : m.dome.Hit w e)
    {s} (hs : Model.SameAngle s e.s) : m.dome.Hit w (atAngle e s) :=
  angle_hit he (period_eq hm.d.periodic hs) (period_eq hm.D_periodic hs)
    (period_eq hm.E.periodic hs)

lemma ModelOK.clean_arc (hm : ModelOK m)
    (h : ∀ e : Event ℝ N, e.s ∈ arc → m.dome.Hit w e → Clean m w e)
    (he : m.dome.Hit w e) : Clean m w e := by
  obtain ⟨s, hsa, hs⟩ := arc_rep e.s
  have c := h _ hsa (hm.period_hit he hs)
  refine ⟨c.off, ?_, ?_, c.extra⟩
  · rw [L, ← hm.jet_period hs]
    exact c.det
  · have : u m w e = u m w (atAngle e s) := by
      funext i
      rw [u, ← period_eq hm.D_periodic hs]
      rfl
    rw [this]
    exact c.rank

/-! ## Width geometry -/

lemma oval_bound {a : Leg ℝ} {X s v : ℝ} (h : v^2 = m.dome.rad a X s) :
    |v| ≤ width a ∧ |X - m.d s * a.y| ≤ width a := by
  change _ = 2*a.I - (X - m.d s * a.y)^2 at h
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
    linarith only [h, sq_nonneg v, sq_nonneg (X - m.d s * a.y)]

lemma ModelOK.xbound_nn (hm : ModelOK m) : 0 ≤ xbound m w :=
  add_nonneg (mul_nonneg hm.M_nonneg (abs_nonneg _)) (Real.sqrt_nonneg _)

lemma ModelOK.band (hm : ModelOK m) (he : m.dome.Hit w e) : Band m w e := by
  refine ⟨?_, fun i => (oval_bound (he.oval i)).1⟩
  let P := y w (.inl 0)
  calc
    _ ≤ |m.d e.s * P| + |e.X - m.d e.s * P| := by
      simpa using abs_add_le (m.d e.s * P) (e.X - m.d e.s * P)
    _ ≤ xbound m w := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hm.bound_d _) (abs_nonneg _))
        (oval_bound (he.oval _)).2

private lemma width_aux {x v W T P R : ℝ}
    (h : x^2 + v^2 ≤ W^2) (hx : |x| ≤ W) (hv : |v| ≤ W) (hg : W+(P+R)<T)
    (hp : 0 ≤ P) (hr : 0 ≤ R) :
    (|x|+P)^2 + (|v|+R)^2 < T^2 := by
  have : 0 ≤ W := (abs_nonneg _).trans hx
  refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hg (by positivity) (by decide))
  linarith only [h, sq_abs x, sq_abs v, mul_le_mul_of_nonneg_right hx hp,
    mul_le_mul_of_nonneg_right hv hr, mul_nonneg hp hr]

lemma Static.width_sep (hw : Static m w) (hm : ModelOK m) {i j : Quire N}
    (h : i.pos < j.pos) {X s v : ℝ} (hv : v^2 = m.dome.rad (w i) X s) :
    (|v| + |m.D s * (y w i - y w j)|)^2 < m.dome.rad (w j) X s := by
  let Δ := y w i - y w j
  let x := X - m.d s * y w i
  let P := |m.d s * Δ|
  let R := |m.D s * Δ|
  obtain ⟨hv', hx⟩ := oval_bound hv
  change _ = 2*(w i).I - x^2 at hv
  have gap : W w i + (P + R) < W w j := by
    apply lt_of_le_of_lt _ (hw.gap h)
    unfold P R
    rw [abs_mul, abs_mul, ← add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm.bound s) (abs_nonneg _))
  have hW := Real.sqrt_nonneg (2*(w i).I)
  change 0 ≤ W w i at hW
  have hj : 0 < 2*(w j).I := Real.sqrt_pos.mp (lt_of_le_of_lt (by positivity) gap)
  have hw2 : x^2 + v^2 ≤ W w i ^2 := by
    rw [hv, add_sub_cancel, W, width, Real.sq_sqrt']
    exact le_max_left _ _
  unfold Dome.rad
  rw [← Real.sq_sqrt hj.le]
  rw [lt_sub_iff_add_lt']
  refine lt_of_le_of_lt (add_le_add ?_ le_rfl)
    (width_aux hw2 hx hv' gap (abs_nonneg _) (abs_nonneg _))
  have hxj : X - m.dome.d s * (w j).y = x + m.d s * Δ := by
    change X - m.d s * y w j = _
    unfold x Δ
    ring
  rw [hxj, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _

lemma Static.rad_sep (hw : Static m w) (hm : ModelOK m) {i j : Quire N}
    (h : i.pos < j.pos) {X s : ℝ} (hr : 0 ≤ m.dome.rad (w i) X s) :
    m.dome.rad (w i) X s < m.dome.rad (w j) X s := by
  refine lt_of_le_of_lt ?_ (hw.width_sep hm h (Real.sq_sqrt hr))
  exact (Real.sq_sqrt hr).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) _)

lemma Static.u_sep (hw : Static m w) (hm : ModelOK m) (he : m.dome.Hit w e)
    {i j : Quire N} (h : i.pos < j.pos) : u m w e i ≠ u m w e j := by
  intro hu
  unfold u at hu
  apply (hw.width_sep hm h (he.oval i)).not_ge
  rw [← he.oval j,
    show e.V j = e.V i + m.D e.s * (y w i - y w j) by linear_combination -hu, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _

lemma Static.u_ne (hw : Static m w) (hm : ModelOK m) (he : m.dome.Hit w e)
    {i j : Fin 5} (h : i ≠ j) : u m w e (.inl i) ≠ u m w e (.inl j) :=
  (lt_or_gt_of_ne h).elim (fun e => hw.u_sep hm he e) (fun e => Ne.symm (hw.u_sep hm he e))

lemma Static.q_grow (hw : Static m w) {i j : Quire N}
    (h : i.pos < j.pos) (hj : j.pos < 5) : |q w i| < |q w j| := by
  cases i <;> cases j
  · exact hw.grow h
  all_goals simp only [Quire.pos] at h hj; omega

/-! ## Strengthening with distinct pitches and nonzero charges -/

lemma sum_singleton_upgrade {ι : Type} {I : Finset ι} {f : ι → ℝ} (hI : I.Nonempty)
    (h₁ : ∀ i, f i ≠ 0) (h₂ : 2 ≤ I.card → ∑ i ∈ I, f i ≠ 0) :
    ∑ i ∈ I, f i ≠ 0 := by
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hI) with h|h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h.symm
    rw [Finset.sum_singleton]
    exact h₁ i
  exact h₂ h

namespace Ready

lemma charge_ne (hw : Ready m w) {I} (hc : Quire.count I ≤ 2) (hI : I.Nonempty) :
    ∑ i ∈ I, q w i ≠ 0 :=
  sum_singleton_upgrade hI hw.charge (hw.sum I hc)

lemma radial_ne (hw : Ready m w) (he : m.dome.Hit w e) {I}
    (hc : Quire.count I = 0) (hI : I.Nonempty) : ∑ i ∈ I, q w i * e.V i ≠ 0 :=
  sum_singleton_upgrade hI (fun i => mul_ne_zero (hw.charge i) ((hw.clean he).off i))
    ((hw.clean he).extra I hc)

lemma mass_ne (hw : Ready m w) (hm : ModelOK m) {I} (hc : Quire.count I ≤ 2)
    (hI : 2 ≤ I.card) (he : Band m w e) : m.dome.mass w e I ≠ 0 := by
  rcases eq_or_lt_of_le hI with h|h
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h.symm
    let v k := m.dome.vel e.s (y w k) (e.V k)
    have hmj : m.dome.mass w e {i, j} =
        -(w i).q * (w j).q * ((v i - v j)^2 + m.dome.E e.s * ((w i).y - (w j).y)^2) := by
      simp only [Dome.mass, Finset.sum_pair hij, Dome.ham, v, y]
      ring
    rw [hmj]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hw.charge _)) (hw.charge _))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (hm.E_pos _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (hw.pitch.ne hij))))).ne'
  exact hw.hard I hc h e he

lemma arranged (hw : Ready m w) (hm : ModelOK m) (hb : w.Balanced) :
    Arranged m w where
  balanced := hb
  charge := hw.charge
  action := hw.pos
  pitch := hw.pitch
  nest h _ _ hr := hr.trans_lt (hw.rad_sep hm h hr)
  nest_momentum {i j} h hj _ _ hr := by
    have hg : (w i).q^2 ≤ (w j).q^2 := sq_le_sq.mpr (hw.q_grow h hj).le
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hg (hw.rad_sep hm h hr) hr
      (sq_pos_of_ne_zero (hw.charge j))
  charge_ne _ h hc := hw.charge_ne hc h
  elliptic I hI hc e he := by
    let f : Event ℝ N := ((0, e.s), fun i => if i ∈ I then e.V i else 0)
    have hf : Band m w f := by
      refine ⟨by simpa [f, Event.X] using hm.xbound_nn (w := w), fun i => ?_⟩
      simp only [f, Event.V]
      split
      · exact (oval_bound (he _ ‹_›)).1
      · rw [abs_zero]
        exact Real.sqrt_nonneg _
    have vf (i) (hi : i ∈ I) : f.V i = e.V i := ite_eq_left hi
    simpa +contextual only [Dome.mass, vf] using hw.mass_ne hm hc hI hf
  regular he := (hw.clean he).off
  vel he _ _ h := by_contra fun hn => hw.u_ne hm he hn h

end Ready

/-! ## Continuity -/

/-- Signed collision residual, including half the oval residual. -/
def residual (m : Model) (z : Shape ℝ N × Event ℝ N) : Event ℝ N :=
  ((∑ i, q z.1 i * z.2.V i,
    ∑ i, q z.1 i * m.dome.cost (z.1 i) z.2.s (z.2.V i)),
    fun i => ((z.2.V i)^2 - m.dome.rad (z.1 i) z.2.X z.2.s) / 2)

lemma residual_zero : residual m (w, e) = 0 ↔ m.dome.Hit w e := by
  simp only [residual, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false, sub_eq_zero]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨⟨b, c⟩, a⟩⟩

lemma ModelOK.smooth (hm : ModelOK m) : ContDiff ℝ 1 (residual (N := N) m) := by
  have hd : ContDiff ℝ 1 m.d := hm.d.smooth.of_le (by norm_num)
  have hD : ContDiff ℝ 1 m.D := hm.D_smooth.of_le (by norm_num)
  have hE : ContDiff ℝ 1 m.E := hm.E.smooth.of_le (by norm_num)
  unfold residual Dome.cost Dome.rad q Event.V Event.X Event.s Leg.q Leg.I Leg.y
  simp only [Model.dome]
  fun_prop

lemma ModelOK.closed_hit (hm : ModelOK m) :
    IsClosed {z : Shape ℝ N × Event ℝ N | m.dome.Hit z.1 z.2} := by
  simp only [← residual_zero]
  exact isClosed_eq hm.smooth.continuous continuous_const

section Limits
variable {α : Type} {l : Filter α}

lemma tendsto_mat {ι κ : Type} {A : α → Matrix ι κ ℝ} {B : Matrix ι κ ℝ}
    (h : ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (B i j))) : Tendsto A l (𝓝 B) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

lemma tendsto_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : α → Matrix ι ι ℝ} {B}
    (h : Tendsto A l (𝓝 B)) : Tendsto (fun x => (A x).det) l (𝓝 B.det) :=
  (continuous_id.matrix_det.tendsto B).comp h

lemma tendsto_grid {R Y T : α → Quire N → ℝ} {r p t : Quire N → ℝ}
    (hr : ∀ i, Tendsto (fun x => R x i) l (𝓝 (r i)))
    (hp : ∀ i, Tendsto (fun x => Y x i) l (𝓝 (p i)))
    (ht : ∀ i, Tendsto (fun x => T x i) l (𝓝 (t i))) :
    Tendsto (fun x => grid (R x) (Y x) (T x)) l (𝓝 (grid r p t)) := by
  refine tendsto_mat fun i j => ?_
  fin_cases j
  · exact tendsto_const_nhds
  · exact hr _
  · exact hp _
  · exact (ht _).mul (hp _)

variable {a : α → Shape ℝ N} {b : α → Event ℝ N}

lemma lim_X (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => (b x).X) l (𝓝 (e.X)) :=
  hb.fst_nhds.fst_nhds

lemma lim_s (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => (b x).s) l (𝓝 (e.s)) :=
  hb.fst_nhds.snd_nhds

lemma lim_V (hb : Tendsto b l (𝓝 e)) (i) :
    Tendsto (fun x => (b x).V i) l (𝓝 (e.V i)) :=
  tendsto_pi_nhds.mp hb.snd_nhds i

lemma lim_q (ha : Tendsto a l (𝓝 w)) (i) :
    Tendsto (fun x => q (a x) i) l (𝓝 (q w i)) :=
  (tendsto_pi_nhds.mp ha i).fst_nhds.fst_nhds

lemma lim_y (ha : Tendsto a l (𝓝 w)) (i) :
    Tendsto (fun x => y (a x) i) l (𝓝 (y w i)) :=
  (tendsto_pi_nhds.mp ha i).fst_nhds.snd_nhds.fst_nhds

lemma lim_σ (ha : Tendsto a l (𝓝 w)) (i) :
    Tendsto (fun x => σ (a x) i) l (𝓝 (σ w i)) :=
  (tendsto_pi_nhds.mp ha i).fst_nhds.snd_nhds.snd_nhds

lemma lim_action (ha : Tendsto a l (𝓝 w)) (i) :
    Tendsto (fun x => action (a x) i) l (𝓝 (action w i)) :=
  (tendsto_pi_nhds.mp ha i).snd_nhds

lemma lim_W (ha : Tendsto a l (𝓝 w)) (i) :
    Tendsto (fun x => W (a x) i) l (𝓝 (W w i)) :=
  ((lim_action ha i).const_mul 2).sqrt

lemma lim_xbound (m : Model) (ha : Tendsto a l (𝓝 w)) :
    Tendsto (fun x => xbound m (a x)) l (𝓝 (xbound m w)) :=
  (((lim_y ha _).abs.const_mul _).add (lim_W ha _))

namespace ModelOK
variable (hm : ModelOK m)
include hm

lemma lim_d (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => m.d (b x).s) l (𝓝 (m.d e.s)) :=
  (hm.d.smooth.continuous.tendsto _).comp (lim_s hb)

lemma lim_D (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => m.D (b x).s) l (𝓝 (m.D e.s)) :=
  (hm.D_smooth.continuous.tendsto _).comp (lim_s hb)

lemma lim_E (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => m.E (b x).s) l (𝓝 (m.E e.s)) :=
  (hm.E.smooth.continuous.tendsto _).comp (lim_s hb)

lemma lim_u (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) (i) :
    Tendsto (fun x => u m (a x) (b x) i) l (𝓝 (u m w e i)) :=
  (lim_V hb i).add ((hm.lim_D hb).mul (lim_y ha i))

lemma lim_ham (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) (i) :
    Tendsto (fun x => m.dome.ham (b x).s (y (a x) i) ((b x).V i)) l
      (𝓝 (m.dome.ham e.s (y w i) (e.V i))) :=
  (((hm.lim_u ha hb i).pow 2).add ((hm.lim_E hb).mul ((lim_y ha i).pow 2))).div_const _

lemma lim_minor (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => m.dome.minor (a x) (b x)) l (𝓝 (m.dome.minor w e)) := by
  refine tendsto_mat fun i j => ?_
  fin_cases i
  · exact tendsto_const_nhds
  · exact lim_y ha _
  · exact lim_V hb _
  · exact hm.lim_ham ha hb _

lemma lim_mass (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) (I) :
    Tendsto (fun x => m.dome.mass (a x) (b x) I) l (𝓝 (m.dome.mass w e I)) := by
  unfold Dome.mass
  refine ((Tendsto.pow ?_ 2).add ((hm.lim_E hb).mul (Tendsto.pow ?_ 2))).sub
    ((tendsto_const_nhds.mul ?_).mul ?_)
  all_goals refine tendsto_finsetSum _ fun i _ => ?_
  · exact (lim_q ha i).mul (hm.lim_u ha hb i)
  · exact (lim_q ha i).mul (lim_y ha i)
  · exact lim_q ha i
  · exact (lim_q ha i).mul (hm.lim_ham ha hb i)

lemma lim_vel (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => Seed.vel m (a x) (b x)) l (𝓝 (Seed.vel m w e)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact hm.lim_u ha hb i
  · have hs := hm.ρ_reg.smooth.continuous.div hm.A_reg.smooth.continuous
      (fun s => (hm.A_pos s).ne')
    exact ((hs.tendsto _).comp (lim_s hb)).mul (lim_y ha i)

lemma lim_block (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) (i)
    (hi : e.V i ≠ 0) :
    Tendsto (fun x =>
      (Seed.jet m (b x).s).block (b x).X (y (a x) i) ((b x).V i)) l
      (𝓝 ((Seed.jet m e.s).block e.X (y w i) (e.V i))) := by
  have hv := lim_V hb i
  have hy := lim_y ha i
  have hD := hm.lim_D hb
  have hd := hm.lim_d hb
  have hz := (lim_X hb).sub (hd.mul hy)
  have hvz := hz.div hv hi
  have hg := (hvz.mul hD).mul hy
  refine tendsto_mat fun j k => ?_
  fin_cases j <;> fin_cases k
  · exact hz.neg.div hv hi
  · exact hg
  · exact hg
  · have hs := lim_s hb
    have hr := ((hm.ρ_reg.smooth.continuous.tendsto _).comp hs).pow 2
    have hDD := hr.mul (((hm.D_smooth.continuous_deriv (by norm_num)).tendsto _).comp hs)
    have hED := hr.mul (((hm.E.smooth.continuous_deriv (by norm_num)).tendsto _).comp hs)
    have h1 := (hDD.mul hy).mul hv
    have h2 := ((hD.pow 2).mul (hy.pow 2)).mul hvz
    have h3 := ((hD.mul hDD).add (hED.div_const 2)).sub (hd.mul hD)
    exact ((h1.add h2).add (h3.mul (hy.pow 2))).neg

lemma lim_L (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e))
    (he : ∀ i, e.V i ≠ 0) :
    Tendsto (fun x => L m (a x) (b x)) l (𝓝 (L m w e)) := by
  unfold L FlowJet.L
  exact tendsto_finsetSum _ fun i _ => (lim_q ha i).smul (hm.lim_block ha hb i (he i))

end ModelOK
end Limits

lemma closed_band (m : Model) :
    IsClosed {z : Shape ℝ N × Event ℝ N | Band m z.1 z.2} := by
  unfold Band
  rw [Set.ofPred_and]
  refine IsClosed.inter (isClosed_le ?_ ?_) ?_
  · exact continuous_snd.fst.fst.abs
  · exact continuous_iff_continuousAt.mpr fun _ => lim_xbound _ continuousAt_fst
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_iff_continuousAt.mpr fun _ => (lim_V continuousAt_snd i).abs)
      (continuous_iff_continuousAt.mpr fun _ => lim_W continuousAt_fst i)

/-! ## Compactness of the bands and hits -/

private lemma compact_box (m : Model) (w : Shape ℝ N) {S : Set ℝ} (hS : IsCompact S) :
    ∃ K : Set (Event ℝ N), IsCompact K ∧ (∀ e ∈ K, e.s ∈ S) ∧
      ∀ᶠ z in 𝓝 w, ∀ e : Event ℝ N, e.s ∈ S → Band m z e → e ∈ K := by
  let bx := xbound m w + 1
  let bv i := W w i + 1
  let K := (Set.Icc (-bx) bx ×ˢ S) ×ˢ Set.Icc (-bv) bv
  refine ⟨K, (isCompact_Icc.prod hS).prod isCompact_Icc, fun _ h => h.1.2, ?_⟩
  have hx : ∀ᶠ z in 𝓝 w, xbound m z < bx := (lim_xbound m tendsto_id).eventually_lt
    tendsto_const_nhds (lt_add_one _)
  have hv : ∀ᶠ z in 𝓝 w, ∀ i, W z i < bv i :=
    eventually_all.mpr fun i => (lim_W tendsto_id i).eventually_lt
      tendsto_const_nhds (lt_add_one _)
  filter_upwards [hx, hv] with z hz hi e hs hb
  have hv' i := abs_le.mp ((hb.2 i).trans (hi i).le)
  exact ⟨⟨abs_le.mp (hb.1.trans hz.le), hs⟩, fun i => (hv' i).1, fun i => (hv' i).2⟩

variable {S : Set ℝ}

lemma ModelOK.compact_hit (hm : ModelOK m) (hS : IsCompact S) :
    IsCompact {e | m.dome.Hit w e ∧ e.s ∈ S} := by
  obtain ⟨K, hK, -, he⟩ := compact_box m w hS
  have c : IsClosed {e | m.dome.Hit w e} :=
    hm.closed_hit.preimage (continuous_const.prodMk continuous_id)
  exact hK.of_isClosed_subset (c.inter (hS.isClosed.preimage continuous_fst.snd))
    (fun e h => he.self_of_nhds e h.2 (hm.band h.1))

section Local
variable {α : Type} [TopologicalSpace α] {x : α} {a : α → Shape ℝ N}
    {P : α → Event ℝ N → Prop}

private lemma local_box {Q : Shape ℝ N → Event ℝ N → Prop}
    (hc : IsClosed {z : Shape ℝ N × Event ℝ N | Q z.1 z.2})
    (hb : ∀ z e, Q z e → Band m z e) (hS : IsCompact S)
    (ha : Tendsto a (𝓝 x) (𝓝 w))
    (hp : ∀ e : Event ℝ N, e.s ∈ S → Q w e →
      ∀ᶠ z in 𝓝 (x, e), Q (a z.1) z.2 → P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ e : Event ℝ N, e.s ∈ S → Q (a y) e → P y e := by
  obtain ⟨K, hK, hS, h⟩ := compact_box m w hS
  have u : ∀ᶠ y in 𝓝 x, ∀ e ∈ K, Q (a y) e → P y e := by
    refine hK.eventually_forall_of_forall_eventually fun e he => ?_
    by_cases hq : Q w e
    · exact hp e (hS _ he) hq
    · have ht : Tendsto (fun z => (a z.1, z.2)) (𝓝 (x, e)) (𝓝 (w, e)) :=
        (ha.comp (continuous_fst.tendsto (x, e))).prodMk_nhds continuousAt_snd
      filter_upwards [ht.eventually (hc.isOpen_compl.eventually_mem hq)] with z hz hq'
      exact (hz hq').elim
  filter_upwards [ha.eventually h, u] with y hy hu e hs he
  exact hu _ (hy _ hs (hb _ _ he)) he

/-- To show all collisions in a fixed compact interval have a
property (possibly for nearby parameters), argue locally near
each limit collision. -/
lemma ModelOK.local_hit (hm : ModelOK m) (hS : IsCompact S)
    (ha : Tendsto a (𝓝 x) (𝓝 w))
    (hp : ∀ e : Event ℝ N, e.s ∈ S → m.dome.Hit w e →
      ∀ᶠ z in 𝓝 (x, e), m.dome.Hit (a z.1) z.2 → P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ e : Event ℝ N, e.s ∈ S → m.dome.Hit (a y) e → P y e :=
  local_box hm.closed_hit (fun _ _ => hm.band) hS ha hp

end Local

lemma ModelOK.cut_persist (hm : ModelOK m) {c} (hc : Cut m w c) :
    ∀ᶠ z in 𝓝 (w, c), Cut m z.1 z.2 := by
  let S := Metric.closedBall c 1
  have h : ∀ᶠ z in 𝓝 (w, c), ∀ e : Event ℝ N, e.s ∈ S → m.dome.Hit z.1 e → e.s ≠ z.2 := by
    refine hm.local_hit (isCompact_closedBall ..) continuousAt_fst
      (P := fun z e => e.s ≠ z.2) fun e _ he => ?_
    have t : Tendsto (fun p => p.2.s - p.1.2) (𝓝 ((w, c), e)) (𝓝 (e.s - c)) :=
      (lim_s continuousAt_snd).sub tendsto_id.fst_nhds.snd_nhds
    filter_upwards [t.eventually_ne (sub_ne_zero.mpr (hc _ he))] with z hz _
    exact sub_ne_zero.mp hz
  have hs : ∀ᶠ z in 𝓝 (w, c), z.2 ∈ S := continuousAt_snd (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [h, hs] with z hz hzs e he heq
  exact hz e (heq ▸ hzs) he heq

/-! ## Openness -/

lemma Static.persist (hw : Static m w) : ∀ᶠ z in 𝓝 w, Static m z := by
  have h : ∀ᶠ z in 𝓝 w, ∀ i j : Quire N, i.pos < j.pos →
      W z i + M m * |y z i - y z j| < W z j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => ?_
    exact ((lim_W tendsto_id i).add
      (((lim_y tendsto_id i).sub (lim_y tendsto_id j)).abs.const_mul _)).eventually_lt
        (lim_W tendsto_id j) (hw.gap hij)
  have h' : ∀ᶠ z in 𝓝 w, StrictMono fun i => |q z (.inl i)| := by
    unfold StrictMono
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij =>
        (lim_q tendsto_id _).abs.eventually_lt (lim_q tendsto_id _).abs (hw.grow hij)
  filter_upwards [h, h'] with z h h'
  exact ⟨fun {_ _} => h _ _, h'⟩

lemma Clean.persist (hc : Clean m w e) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 (w, e), Clean m z.1 z.2 := by
  have ha := continuous_fst.tendsto (w, e)
  have hb := continuous_snd.tendsto (w, e)
  have hr := tendsto_det (tendsto_grid (hm.lim_u ha hb) (lim_y ha) (hm.lim_u ha hb))
  have hd := tendsto_det (hm.lim_L ha hb hc.off)
  have hv : ∀ᶠ z in 𝓝 (w, e), ∀ i, z.2.V i ≠ 0 :=
    eventually_all.mpr fun i => (lim_V hb i).eventually_ne (hc.off i)
  have he : ∀ᶠ z in 𝓝 (w, e), ∀ I, Quire.count I = 0 → 2 ≤ I.card →
      ∑ i ∈ I, q z.1 i * z.2.V i ≠ 0 :=
    eventually_all.mpr fun I => eventually_all.mpr fun hi => eventually_all.mpr fun hi' =>
      (tendsto_finsetSum I fun i _ => (lim_q ha i).mul (lim_V hb i)).eventually_ne
        (hc.extra I hi hi')
  filter_upwards [hv, hd.eventually_ne hc.det, hr.eventually_ne hc.rank, he]
    with z hv hd hr he
  exact ⟨hv, hd, hr, he⟩

private lemma mass_period (hm : ModelOK m) {s} (hs : Model.SameAngle s e.s) (I) :
    m.dome.mass w (atAngle e s) I = m.dome.mass w e I := by
  simp only [Dome.mass, Dome.ham, Dome.vel, Model.dome, atAngle, Event.s,
    period_eq hm.E.periodic hs, period_eq hm.D_periodic hs]

lemma Run.persist (hw : Run m w) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 w, Run m z := by
  have ha : Tendsto (fun z => z) (𝓝 w) (𝓝 w) := tendsto_id
  have hp : ∀ᶠ z in 𝓝 w, ∀ i, 0 < action z i :=
    eventually_all.mpr fun i => tendsto_const_nhds.eventually_lt (lim_action ha i) (hw.pos i)
  have hr := (tendsto_det (tendsto_grid (lim_action ha) (lim_y ha) (lim_y ha))).eventually_ne
    hw.rank
  have hs := (tendsto_finsetSum Finset.univ fun i _ =>
    (lim_q ha i).mul ((lim_y ha i).pow 2)).eventually_ne hw.second
  have hq : ∀ᶠ z in 𝓝 w, ∀ I, Quire.count I ≤ 2 → 2 ≤ I.card → ∑ i ∈ I, q z i ≠ 0 :=
    eventually_all.mpr fun I => eventually_all.mpr fun hi => eventually_all.mpr fun hi' =>
      (tendsto_finsetSum I fun i _ => lim_q ha i).eventually_ne (hw.sum I hi hi')
  have hh : ∀ᶠ z in 𝓝 w, ∀ I, Quire.count I ≤ 2 → 3 ≤ I.card →
      ∀ e : Event ℝ N, e.s ∈ arc → Band m z e → m.dome.mass z e I ≠ 0 := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun hi => eventually_all.mpr fun hi' =>
      local_box (closed_band m) (fun _ _ => id) isCompact_Icc ha
        (P := fun z e => m.dome.mass z e I ≠ 0) fun e _ he => ?_
    exact ((hm.lim_mass (continuous_fst.tendsto (w, e)) continuousAt_snd I).eventually_ne
      (hw.hard I hi hi' e he)).mono fun _ h _ => h
  have hc := hm.local_hit (S := arc) isCompact_Icc ha (P := Clean m) fun _ _ he =>
    ((hw.clean he).persist hm).mono fun _ h _ => h
  filter_upwards [hw.toStatic.persist, hp, hr, hs, hq, hh, hc] with z hw hp hr hs hq hh hc
  refine ⟨hw, hp, hr, hs, hq, fun I hi hi' e he => ?_, hm.clean_arc hc⟩
  obtain ⟨s, hsa, hs⟩ := arc_rep e.s
  rw [← mass_period hm hs]
  exact hh I hi hi' _ hsa he

lemma pitch_persist (h : Function.Injective (y w)) :
    ∀ᶠ z in 𝓝 w, Function.Injective (y z) := by
  have he : ∀ᶠ z in 𝓝 w, ∀ i j, i ≠ j → y z i - y z j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      ((lim_y tendsto_id i).sub (lim_y tendsto_id j)).eventually_ne (sub_ne_zero.mpr (h.ne hij))
  exact he.mono fun z hz i j hij => by_contra fun hn => sub_ne_zero.mp (hz i j hn) hij

lemma Ready.persist (hw : Ready m w) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 w, Ready m z := by
  have h : ∀ᶠ z in 𝓝 w, ∀ i, q z i ≠ 0 :=
    eventually_all.mpr fun i => (lim_q tendsto_id i).eventually_ne (hw.charge i)
  filter_upwards [hw.toRun.persist hm, pitch_persist hw.pitch, h] with z hr hp hc
  exact ⟨hr, hc, hp⟩

lemma ahead_charge (h : Ahead w) (i) : q w i ≠ 0 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  cases i with
  | inl i =>
    fin_cases i
    · exact h₀.ne'
    · exact h₁.ne
    · exact h₂.ne'
    · exact h₃.ne'
    · exact h₄.ne
  | inr i => exact (h₅ i).ne'

lemma ahead_persist (h : Ahead w) : ∀ᶠ z in 𝓝 w, Ahead z := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hpos (i) (hi : 0 < q w i) : ∀ᶠ z in 𝓝 w, 0 < q z i :=
    tendsto_const_nhds.eventually_lt (lim_q tendsto_id i) hi
  have hneg (i) (hi : q w i < 0) : ∀ᶠ z in 𝓝 w, q z i < 0 :=
    (lim_q tendsto_id i).eventually_lt tendsto_const_nhds hi
  exact (hpos _ h₀).and ((hneg _ h₁).and ((hpos _ h₂).and ((hpos _ h₃).and
    ((hneg _ h₄).and (eventually_all.mpr fun i => hpos _ (h₅ i))))))

lemma spacious_open (R : ℝ) : IsOpen {z | Spacious R z} :=
  isOpen_lt (by fun_prop) (by fun_prop)

lemma dir_lim (i : Quire N) :
    Tendsto (fun z => (z i).dir) (𝓝 w) (𝓝 (w i).dir) :=
  (lim_y tendsto_id i).prodMk_nhds (lim_action tendsto_id i)

/-! ## Scaling

A combined rule for dilating all the bands (only needed at a seed),
rescaling charges, and changing spins.
-/

structure Scales (k c : ℝ) (w z : Shape ℝ N) : Prop where
  pos : 0 < k
  ne : c ≠ 0
  charges (i) : q z i = c * q w i
  pitches (i) : y z i = k * y w i
  actions (i) : action z i = k^2 * action w i

structure Stretch (k : ℝ) (e f : Event ℝ N) : Prop where
  time : f.s = e.s
  loc : f.X = k * e.X
  vel (i) : f.V i = k * e.V i

def dilate (k : ℝ) (e : Event ℝ N) : Event ℝ N :=
  ((k * e.X, e.s), fun i => k * e.V i)

lemma stretch (k : ℝ) (e : Event ℝ N) : Stretch k e (dilate k e) :=
  ⟨rfl, rfl, fun _ => rfl⟩

lemma stretch_one (e : Event ℝ N) : Stretch 1 e e :=
  ⟨rfl, (one_mul _).symm, fun _ => (one_mul _).symm⟩

variable {k c : ℝ} {z : Shape ℝ N} {f : Event ℝ N}

lemma Stretch.symm (h : Stretch k e f) (hk : k ≠ 0) : Stretch k⁻¹ f e :=
  ⟨h.time.symm, by rw [h.loc, inv_mul_cancel_left₀ hk],
    fun _ => by rw [h.vel, inv_mul_cancel_left₀ hk]⟩

namespace Scales

variable (h : Scales k c w z)
include h

lemma symm : Scales k⁻¹ c⁻¹ z w :=
  ⟨inv_pos.mpr h.pos, inv_ne_zero h.ne,
    fun _ => by rw [h.charges, inv_mul_cancel_left₀ h.ne],
    fun _ => by rw [h.pitches, inv_mul_cancel_left₀ h.pos.ne'],
    fun _ => by rw [h.actions, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ h.pos.ne')]⟩

lemma q_eq (i) : (z i).q = c * (w i).q := h.charges i
lemma y_eq (i) : (z i).y = k * (w i).y := h.pitches i
lemma I_eq (i) : (z i).I = k^2 * (w i).I := h.actions i

lemma sum_eq (I : Finset (Quire N)) :
    ∑ i ∈ I, (z i).q = c * ∑ i ∈ I, (w i).q := by
  simp only [h.q_eq, Finset.mul_sum]

lemma moment_eq (I : Finset (Quire N)) (r : ℝ) {a b : Quire N → ℝ}
    (g : ∀ i, b i = r * a i) :
    ∑ i ∈ I, (z i).q * b i = (c*r) * ∑ i ∈ I, (w i).q * a i := by
  simp only [h.q_eq, g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pitch_eq (I : Finset (Quire N)) :
    ∑ i ∈ I, (z i).q * (z i).y = (c*k) * ∑ i ∈ I, (w i).q * (w i).y :=
  h.moment_eq I k h.y_eq

lemma balanced (hb : w.Balanced) (hs : ∀ i, σ z i = 1 ∨ σ z i = -1) :
    z.Balanced :=
  ⟨hs, by rw [h.sum_eq, hb.charge, mul_zero], by rw [h.pitch_eq, hb.pitch, mul_zero]⟩

lemma hit (hf : Stretch k e f) (he : m.dome.Hit w e) : m.dome.Hit z f := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hf.vel, mul_pow, he.oval]
    unfold Dome.rad
    rw [hf.time, hf.loc, h.I_eq, h.y_eq]
    ring
  · rw [h.moment_eq _ k hf.vel, he.radial, mul_zero]
  · rw [h.moment_eq _ (k^2) (a := fun i => m.dome.cost (w i) e.s (e.V i)) ?_, he.cost, mul_zero]
    intro i
    rw [hf.time, hf.vel]
    unfold Dome.cost
    rw [h.I_eq, h.y_eq]
    ring

lemma W_eq (i) : W z i = k * W w i := by
  unfold W width
  rw [h.I_eq, mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.pos.le]

lemma static (hw : Static m w) : Static m z := by
  constructor
  · intro i j hij
    rw [h.W_eq, h.W_eq, h.pitches, h.pitches, ← mul_sub, abs_mul, abs_of_pos h.pos,
      mul_left_comm (M m), ← mul_add]
    exact mul_lt_mul_of_pos_left (hw.gap hij) h.pos
  · intro i j hij
    dsimp only
    rw [h.charges, h.charges, abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left (hw.grow hij) (abs_pos.mpr h.ne)

lemma band (hf : Stretch k e f) (he : Band m w e) : Band m z f := by
  constructor
  · rw [hf.loc, abs_mul, xbound, h.pitches, abs_mul, abs_of_pos h.pos, h.W_eq,
      mul_left_comm (M m), ← mul_add]
    exact mul_le_mul_of_nonneg_left he.1 h.pos.le
  · intro i
    rw [hf.vel, abs_mul, abs_of_pos h.pos, h.W_eq]
    exact mul_le_mul_of_nonneg_left (he.2 _) h.pos.le

lemma vel_eq (m : Model) (hf : Stretch k e f) (i) :
    m.dome.vel f.s (z i).y (f.V i) = k * m.dome.vel e.s (w i).y (e.V i) := by
  unfold Dome.vel
  rw [hf.time, hf.vel, h.y_eq]
  ring

lemma ham_eq (m : Model) (hf : Stretch k e f) (i) :
    m.dome.ham f.s (z i).y (f.V i) = k^2 * m.dome.ham e.s (w i).y (e.V i) := by
  unfold Dome.ham
  rw [h.vel_eq m hf, hf.time, h.y_eq]
  ring

lemma mass_eq (m : Model) (hf : Stretch k e f) (I) :
    m.dome.mass z f I = (c*k)^2 * m.dome.mass w e I := by
  unfold Dome.mass
  rw [h.moment_eq I k (h.vel_eq m hf), h.moment_eq I (k^2) (h.ham_eq m hf),
    h.pitch_eq, h.sum_eq, hf.time]
  ring

omit h in
lemma diag_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (r t : ι → ℝ) (hr : ∀ i, r i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hb : ∀ i j, B i j = (r i * t j) * A i j) (ha : A.det ≠ 0) :
    B.det ≠ 0 := by
  have : B = Matrix.diagonal r * A * Matrix.diagonal t := by
    ext
    rw [hb, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr i) ha)
    (Finset.prod_ne_zero_iff.mpr fun i _ => ht i)

lemma grid_ne {r r' t t' : Quire N → ℝ} {d : ℝ} (hd : d ≠ 0)
    (hr : ∀ i, r' i = d * r i) (ht : ∀ i, t' i = k * t i)
    (hg : (grid r (y w) t).det ≠ 0) : (grid r' (y z) t').det ≠ 0 := by
  have hk := h.pos.ne'
  refine diag_det (fun _ => 1) ![1, d, k, k^2] (fun _ => one_ne_zero) ?_ ?_ hg
  · intro i
    fin_cases i <;> simp [hd, hk]
  · intro i j
    simp only [grid, Matrix.of_apply, hr, ht, h.pitches, one_mul]
    fin_cases j <;> simp
    ring

lemma minor_ne (hf : Stretch k e f) (hg : (m.dome.minor w e).det ≠ 0) :
    (m.dome.minor z f).det ≠ 0 := by
  refine diag_det ![1, k, k, k^2] (fun _ => 1) ?_ (fun _ => one_ne_zero) ?_ hg
  · intro i
    fin_cases i <;> simp [h.pos.ne']
  · intro i j
    simp only [Dome.minor, Matrix.of_apply, Dome.column]
    rw [h.ham_eq m hf, hf.vel, h.y_eq]
    fin_cases i <;> simp

omit h in
lemma block_scale (hk : k ≠ 0) (p : FlowJet ℝ) (X y v : ℝ) (i j : Fin 2) :
    p.block (k*X) (k*y) (k*v) i j = (![1, k] i * ![1, k] j) * p.block X y v i j := by
  have r : (k*X - p.d*(k*y))/(k*v) = (X-p.d*y)/v := by
    rw [mul_left_comm p.d, ← mul_sub, mul_div_mul_left _ _ hk]
  fin_cases i <;> fin_cases j <;>
    simp [FlowJet.block, FlowJet.xx, FlowJet.tt, FlowJet.mixed, neg_div, -neg_sub, r] <;> ring

lemma L_ne (hf : Stretch k e f) (hg : (L m w e).det ≠ 0) :
    (L m z f).det ≠ 0 := by
  let r := ![1, k]
  have hr : ∀ i, r i ≠ 0 := by
    intro i
    fin_cases i <;> simp [r, h.pos.ne']
  refine diag_det (fun i => c*r i) r (fun i => mul_ne_zero h.ne (hr i)) hr ?_ hg
  intro i j
  simp only [L, FlowJet.L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf.time, hf.loc, hf.vel, h.q_eq, h.y_eq, block_scale h.pos.ne']
  unfold r
  ring

lemma clean (hf : Stretch k e f) (he : Clean m w e) : Clean m z f where
  off i := by rw [hf.vel]; exact mul_ne_zero h.pos.ne' (he.off i)
  det := h.L_ne hf he.det
  rank := h.grid_ne h.pos.ne' (h.vel_eq m hf) (h.vel_eq m hf) he.rank
  extra I hi hi' := by
    unfold q
    rw [h.moment_eq I k hf.vel]
    exact mul_ne_zero (mul_ne_zero h.ne h.pos.ne') (he.extra I hi hi')

omit h in
lemma stretch_exists (hk : k ≠ 0) (f : Event ℝ N) : ∃ e, Stretch k e f := by
  have := (stretch k⁻¹ f).symm (inv_ne_zero hk)
  rw [inv_inv] at this
  exact ⟨_, this⟩

lemma run (hw : Run m w) : Run m z where
  toStatic := h.static hw.toStatic
  pos i := by rw [h.actions]; exact mul_pos (pow_pos h.pos _) (hw.pos i)
  rank := h.grid_ne (pow_ne_zero _ h.pos.ne') h.actions h.pitches hw.rank
  second := by
    have hd i : (y z i)^2 = k^2 * (y w i)^2 := by rw [h.pitches, mul_pow]
    unfold q
    rw [h.moment_eq _ (k^2) hd]
    exact mul_ne_zero (mul_ne_zero h.ne (pow_ne_zero _ h.pos.ne')) hw.second
  sum I hi hi' := by
    unfold q
    rw [h.sum_eq]
    exact mul_ne_zero h.ne (hw.sum I hi hi')
  hard I hi hi' f hf := by
    obtain ⟨e, g⟩ := stretch_exists h.pos.ne' f
    rw [h.mass_eq _ g]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero h.ne h.pos.ne'))
      (hw.hard I hi hi' _ (h.symm.band (g.symm h.pos.ne') hf))
  clean {f} hf := by
    obtain ⟨e, g⟩ := stretch_exists h.pos.ne' f
    exact h.clean g (hw.clean (h.symm.hit (g.symm h.pos.ne') hf))

lemma ready (hw : Ready m w) : Ready m z where
  toRun := h.run hw.toRun
  charge i := by rw [h.charges]; exact mul_ne_zero h.ne (hw.charge i)
  pitch _ _ hij := by
    rw [h.pitches, h.pitches] at hij
    exact hw.pitch (mul_left_cancel₀ h.pos.ne' hij)

end Scales

end

/-!
# Separating collisions

ADS, "Distinguishing the collisions in one circuit."

* Reconstruction from the off-diagonal action Hessian. First recover
  the leg columns and the spacetime Hessian up to a two-by-two change of
  coordinates. Then use the special form of these columns and the oval
  constraints to recover the collision itself, with the last ambiguity
  (reflected angles at a double point) ruled out by the time-time Hessian.
* Collision Jacobian: after eliminating the velocities, it reduces to
  the spacetime Hessian up to normalization. This gives finiteness
  and persistence of the collisions in our arrangements. We'll also use
  a partial elimination (without dividing by a turning velocity).
-/

open Filter
open scoped Matrix Topology

/-! ## Off-diagonal block reconstruction -/

section Gram
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Frame := Fin 5 → Fin 2 → ℝ
abbrev Pair := Fin 2 → Fin 5

def two (U : Frame) (p : Pair) : Mat := Matrix.of fun i j => U (p j) i

def Spans (U : Frame) : Prop :=
  ∀ p : Pair, p 0 ≠ p 1 → (two U p).det ≠ 0

lemma mat_unit {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.det ≠ 0) : IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)

private lemma mat_unit_inv {A : Mat} (h : A.det ≠ 0) : IsUnit A⁻¹ := by
  apply mat_unit
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

private def base : Pair := ![0, 1]

private lemma complement (i : Fin 5) :
    ∃ q : Pair, q 0 ≠ q 1 ∧ (∀ j k, q j ≠ base k) ∧ (∀ j, q j ≠ i) := by
  fin_cases i
  · exact ⟨![2, 3], by decide⟩
  · exact ⟨![2, 3], by decide⟩
  · exact ⟨![3, 4], by decide⟩
  · exact ⟨![2, 4], by decide⟩
  · exact ⟨![2, 3], by decide⟩

lemma reconstruct {U V : Frame} {A B : Mat} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hU : Spans U) (hV : Spans V)
    (h : ∀ i j, i ≠ j → U i ⬝ᵥ (A⁻¹ *ᵥ U j) = V i ⬝ᵥ (B⁻¹ *ᵥ V j)) :
    ∃ P : Mat, (∀ i, U i = P *ᵥ V i) ∧ A = P * B * Pᵀ := by
  let P := two U base * (two V base)⁻¹
  have d := hV base (by decide)
  have dp : IsUnit P := (mat_unit (hU base (by decide))).mul (mat_unit_inv d)
  have bp : P * two V base = two U base := by
    unfold P
    rw [mul_assoc, Matrix.nonsing_inv_mul _ d.isUnit, mul_one]
  have block (q : Pair) (hq : ∀ j k, q j ≠ base k) :
      (two U q)ᵀ * A⁻¹ * P = (two V q)ᵀ * B⁻¹ := by
    apply (mat_unit d).mul_right_cancel
    rw [mul_assoc, bp, mul_assoc, mul_assoc]
    ext i j
    exact h _ _ (hq i j)
  have col i : U i = P *ᵥ V i := by
    obtain ⟨q, hq, g, f⟩ := complement i
    have dQ : IsUnit (two U q)ᵀ := (Matrix.isUnit_transpose _).mpr (mat_unit (hU q hq))
    apply Matrix.mulVec_injective_of_isUnit (dQ.mul (mat_unit_inv hA))
    rw [Matrix.mulVec_mulVec, block _ g, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    funext j
    exact h _ _ (f j)
  refine ⟨P, col, ?_⟩
  have e : Pᵀ * A⁻¹ * P = B⁻¹ := by
    obtain ⟨q, hq, g, -⟩ := complement 0
    apply ((Matrix.isUnit_transpose _).mpr (mat_unit (hV q hq))).mul_left_cancel
    have uq : two U q = P * two V q := by
      ext i j
      exact congrFun (col (q j)) i
    rw [← block q g, uq, Matrix.transpose_mul P]
    simp only [mul_assoc]
  apply (((Matrix.isUnit_transpose _).mpr dp).mul (mat_unit_inv hA)).mul_left_cancel
  rw [mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, ← mul_assoc _ _ Pᵀ,
      ← mul_assoc _ _ B, e, Matrix.nonsing_inv_mul _ hB.isUnit, one_mul, mul_one]

end Gram

variable {N : ℕ}

/-- Eliminate coefficients on principals. -/
lemma grid_coeff {r y t : Quire N → ℝ} (h : (grid r y t).det ≠ 0) (a b c d : ℝ)
    (g : ∀ i : Fin 5,
      a + r (.inl i)*b + y (.inl i)*c + t (.inl i)*y (.inl i)*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hv : ![a, b, c, d] = 0 := by
    apply Matrix.mulVec_injective_of_isUnit (mat_unit h)
    rw [Matrix.mulVec_zero]
    funext i
    simpa [Matrix.mulVec, dotProduct, grid, strip, Fin.sum_univ_four] using g (![0, 1, 3, 4] i)
  exact ⟨congrFun hv 0, congrFun hv 1, congrFun hv 2, congrFun hv 3⟩

/-! ## The change of coordinates -/

def columns (m : Model) (w : Shape ℝ N) (e : Event ℝ N) : Frame :=
  fun i => (Seed.jet m e.s).col (y w (.inl i)) (e.V (.inl i))

variable {m : Model} {w : Shape ℝ N} {e f : Event ℝ N}

lemma Clean.columns_eq (he : Clean m w e) (i : Fin 5) :
    columns m w e i = ![1/e.V (.inl i), -(u m w e (.inl i))/e.V (.inl i)] := by
  funext j
  fin_cases j
  · rfl
  · simp [columns, Seed.jet, FlowJet.col, u, neg_div, add_div, he.off]

lemma Run.spans (hw : Run m w) (hm : ModelOK m) (he : m.dome.Hit w e) :
    Spans (columns m w e) := by
  intro p hp h
  rw [Matrix.det_fin_two] at h
  simp [two, (hw.clean he).columns_eq] at h
  field_simp [(hw.clean he).off] at h
  exact hw.u_ne hm he hp (by linarith only [h])

variable {P : Mat}

structure Matches (m : Model) (w : Shape ℝ N) (e f : Event ℝ N) (P : Mat) : Prop where
  ready : Ready m w
  left : m.dome.Hit w e
  right : m.dome.Hit w f
  col (i) : columns m w e i = P *ᵥ columns m w f i
  form : L m w e = P * L m w f * Pᵀ

namespace Matches
variable (h : Matches m w e f P)
include h

lemma column_relation (i : Fin 5) : let j : Quire N := .inl i
    f.V j = e.V j * (P 0 0 - P 0 1 * u m w f j) ∧
    u m w e j * (P 0 0 - P 0 1 * u m w f j) = -P 1 0 + P 1 1 * u m w f j := by
  have g := h.col i
  have he := h.ready.clean h.left
  have hf := h.ready.clean h.right
  rw [he.columns_eq, hf.columns_eq] at g
  have a := congrFun g 0
  have b := congrFun g 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
  field_simp [he.off, hf.off] at a b
  dsimp only
  refine ⟨by linear_combination a, ?_⟩
  apply mul_left_cancel₀ (he.off (.inl i))
  linear_combination -b - u m w e (.inl i)*a

lemma coefficients :
    P 1 0 = 0 ∧ 1 - P 1 1 = 0 ∧ P 0 0 * m.D e.s - m.D f.s = 0 ∧
      (-P 0 1) * m.D e.s = 0 := by
  apply grid_coeff (h.ready.clean h.right).rank
  intro i
  obtain ⟨a, b⟩ := h.column_relation i
  unfold u at *
  linear_combination a + b

omit h in
lemma L01_zero (g : m.D e.s = 0) : L m w e 0 1 = 0 := by
  simp [L, FlowJet.L, Matrix.sum_apply, Seed.jet, FlowJet.block, FlowJet.mixed, g]

lemma diagonal : P 1 0 = 0 ∧ P 1 1 = 1 ∧ P 0 1 = 0 := by
  obtain ⟨a, b, c, d⟩ := h.coefficients
  have b' := (sub_eq_zero.mp b).symm
  refine ⟨a, b', ?_⟩
  rcases mul_eq_zero.mp d with g|g
  · exact neg_eq_zero.mp g
  rw [g, mul_zero, sub_eq_zero] at c
  have ze := L01_zero (w := w) g
  have zf := L01_zero (w := w) c.symm
  have hf := (h.ready.clean h.right).det
  rw [Matrix.det_fin_two, zf, zero_mul, sub_zero] at hf
  rw [h.form] at ze
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, zf, a, b',
    mul_zero, zero_add, mul_one] at ze
  exact (mul_eq_zero.mp ze).resolve_right (right_ne_zero_of_mul hf)

lemma principal (i : Fin 5) : f.V (.inl i) = P 0 0 * e.V (.inl i) := by
  rw [(h.column_relation i).1, h.diagonal.2.2, zero_mul, sub_zero, mul_comm]

lemma oval_agreement (hm : ModelOK m) :
    P 0 0 ^ 2 = 1 ∧ m.d e.s = m.d f.s ∧ e.X = f.X := by
  let t := P 0 0 ^ 2
  have g := grid_coeff h.ready.rank (t*e.X^2-f.X^2) (2-2*t)
    (2*(f.X*m.d f.s - t*e.X*m.d e.s)) (t*m.d e.s^2 - m.d f.s^2) (by
      intro i
      have o := h.right.oval (.inl i)
      rw [h.principal, mul_pow, h.left.oval] at o
      unfold Dome.rad at o
      simp only [Model.dome] at o
      unfold t action y
      linear_combination -o)
  obtain ⟨-, a, b, c⟩ := g
  have ht : t = 1 := by linarith only [a]
  rw [ht, one_mul] at b c
  have hd := (sq_eq_sq₀ (hm.d_pos _).le (hm.d_pos _).le).mp (sub_eq_zero.mp c)
  rw [hd] at b
  exact ⟨ht, hd, mul_right_cancel₀ (hm.d_pos f.s).ne' (by linarith only [b])⟩

/-- Resolve sign ambiguity on extra legs by radial subsums. -/
lemma all_vel (hm : ModelOK m) (i) : f.V i = P 0 0 * e.V i := by
  obtain ⟨ht, hd, hX⟩ := h.oval_agreement hm
  classical
  let S j := f.V j ≠ P 0 0 * e.V j
  by_contra hi
  let I := Finset.univ.filter S
  have hc : Quire.count I = 0 := by simp [Quire.count, I, S, h.principal]
  have nz := h.ready.radial_ne h.right hc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  apply mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) nz
  calc
    _ = ∑ j, ((w j).q * f.V j - P 0 0 * ((w j).q * e.V j)) := by
      unfold I q
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      next hj =>
        have ov : f.V j ^ 2 = (P 0 0 * e.V j)^2 := by
          rw [mul_pow, ht, one_mul, h.left.oval, h.right.oval]
          simp only [Dome.rad, Model.dome, hX, hd]
        rw [(sq_eq_sq_iff_eq_or_eq_neg.mp ov).resolve_left hj]
        ring
      next hj =>
        rw [show f.V j = _ from not_not.mp hj]
        ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.left.radial, h.right.radial]
      ring

/-- The minus sign cannot preserve the Hessian. -/
lemma positive (hm : ModelOK m) : P 0 0 = 1 := by
  obtain ⟨ht, hd, hX⟩ := h.oval_agreement hm
  refine (sq_eq_one_iff.mp ht).resolve_right fun hg => ?_
  have hv i : f.V i = -(e.V i) := by rw [h.all_vel hm i, hg, neg_one_mul]
  have hD : m.D f.s = -m.D e.s := by
    have := h.coefficients.2.2.1
    rw [hg] at this
    linarith only [this]
  have r : L m w f 0 0 = -(L m w e 0 0) := by
    simp [L, FlowJet.L, Matrix.sum_apply, FlowJet.block, FlowJet.xx, Seed.jet, hv, hX, hd,
      div_neg, -Fintype.sum_sum_type]
  have s : L m w f 0 1 = L m w e 0 1 := by
    simp [L, FlowJet.L, Matrix.sum_apply, FlowJet.block, FlowJet.mixed, Seed.jet, hv, hX, hd, hD,
      div_neg, -Fintype.sum_sum_type]
  have a := congrArg (fun A : Mat => A 0 0) h.form
  have b := congrArg (fun A : Mat => A 0 1) h.form
  obtain ⟨p, q, t⟩ := h.diagonal
  simp [Matrix.mul_apply, Fin.sum_univ_two, p, q, t, hg, r, s] at a b
  apply (h.ready.clean h.left).det
  rw [Matrix.det_fin_two,
    show L m w e 0 0 = 0 by linarith only [a],
    show L m w e 0 1 = 0 by linarith only [b]]
  ring

lemma matrix_eq (hm : ModelOK m) : L m w e = L m w f := by
  obtain ⟨a, b, c⟩ := h.diagonal
  have : P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    exact h.positive hm
    exact c
    exact a
    exact b
  rw [h.form, this, one_mul, Matrix.transpose_one, mul_one]

lemma same (hm : ModelOK m) (hs : |e.s - f.s| < 2 * Real.pi) : e = f := by
  obtain ⟨-, hd, hX⟩ := h.oval_agreement hm
  have hv i : e.V i = f.V i := by rw [h.all_vel hm i, h.positive hm, one_mul]
  have hD := h.coefficients.2.2.1
  rw [h.positive hm, one_mul, sub_eq_zero] at hD
  -- Cost identifies E.
  have hE : m.E e.s = m.E f.s := by
    have key : ((m.E e.s - m.E f.s)/2) * ∑ i, q w i * (y w i)^2 = 0 := by
      have g := sub_eq_zero.mpr (h.left.cost.trans h.right.cost.symm)
      rw [Finset.mul_sum, ← g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Dome.cost, Model.dome, hv, hd, hD, y, q]
      ring
    linarith only [(mul_eq_zero.mp key).resolve_right h.ready.second]
  -- Rule out reflected angles via the last Hessian entry.
  have ha : Model.SameAngle e.s f.s := by
    by_contra hn
    obtain ⟨hr, -, hder⟩ := hm.triple _ _ hn hd hD hE
    have hj := hm.jet_period hr
    have hdd : (Seed.jet m e.s).DDot = (Seed.jet m f.s).DDot := by
      rw [hj]
      simp only [Seed.jet, hm.ρ_reg.even f.s, hm.deriv_D_neg]
    have hed : (Seed.jet m f.s).EDot = -(Seed.jet m e.s).EDot := by
      rw [hj]
      simp only [Seed.jet, hm.ρ_reg.even f.s, hm.deriv_E_neg, mul_neg, neg_neg]
    have key : (Seed.jet m e.s).EDot * ∑ i, q w i * (y w i)^2 = L m w f 1 1 - L m w e 1 1 := by
      simp only [Finset.mul_sum, L, FlowJet.L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = _ * (Seed.jet m f.s).tt _ _ _ - _ * (Seed.jet m e.s).tt _ _ _
      unfold FlowJet.tt y q
      rw [hdd, hed, hv, hX, show (Seed.jet m e.s).d = (Seed.jet m f.s).d from hd,
        show (Seed.jet m e.s).D = (Seed.jet m f.s).D from hD]
      ring
    rw [h.matrix_eq hm, sub_self] at key
    exact mul_ne_zero (show (Seed.jet m e.s).EDot ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (hm.ρ_pos _).ne') hder) h.ready.second key
  refine Prod.ext (Prod.ext hX ?_) (funext hv)
  change e.s = f.s
  obtain ⟨k, hk⟩ := ha
  rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hs
  have hkr : |(k:ℝ)| < 1 := by
    rw [← mul_lt_mul_iff_left₀ Real.two_pi_pos, one_mul]
    exact hs
  have hki : |k| < 1 := by exact_mod_cast hkr
  rw [abs_lt] at hki
  rw [hk, show k = 0 by omega]
  simp

end Matches

theorem Ready.distinguish (hw : Ready m w) (hm : ModelOK m)
    (he : m.dome.Hit w e) (hf : m.dome.Hit w f)
    (hne : e ≠ f) (hs : |e.s - f.s| < 2 * Real.pi) :
    ∃ i j : Fin 5, i ≠ j ∧ (Seed.jet m e.s).schur w e (.inl i) (.inl j) ≠
      (Seed.jet m f.s).schur w f (.inl i) (.inl j) := by
  by_contra! g
  obtain ⟨P, c, d⟩ := reconstruct (hw.clean he).det (hw.clean hf).det (hw.spans hm he)
    (hw.spans hm hf) g
  exact hne ((show Matches m w e f P from ⟨hw, he, hf, c, d⟩).same hm hs)

/-! ## Collision Jacobian -/

/-- Contribution to the differential of cost, not including the action term.
Here `θ` is the variation of Floquet time, so the angle variation
is ρ² times θ. -/
def labor (p : FlowJet ℝ) (y v θ n : ℝ) :=
  p.D*y*n + (p.DDot*y*v + (p.D*p.DDot + p.EDot/2 - p.d*p.D)*y^2)*θ

/-- A direction (action variation J, scaled spacetime variations x, θ,
velocity variations ν) annihilating the collision residual to first order. -/
structure Null (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (J : Quire N → ℝ)
    (x θ : ℝ) (ν : Quire N → ℝ) : Prop where
  radial : ∑ i, q w i * ν i = 0
  cost : ∑ i, q w i *
    (J i + labor (Seed.jet m e.s) (y w i) (e.V i) θ (ν i)) = 0
  oval (i) : e.V i * ν i - J i +
      (e.X - m.d e.s * y w i) * (x - m.D e.s * y w i * θ) = 0

variable {x θ : ℝ} {J ν : Quire N → ℝ}

lemma null_curve (hm : ModelOK m) (a : ℝ → Shape ℝ N) (b : ℝ → Event ℝ N)
    (hb : b 0 = e)
    (hq : ∀ t i, q (a t) i = q w i) (hy : ∀ t i, (a t i).y = y w i)
    (hJ : ∀ i, HasDerivAt (fun t => (a t i).I) (J i) 0)
    (hx : HasDerivAt (fun t => (b t).X) x 0)
    (hs : HasDerivAt (fun t => (b t).s) (m.ρ e.s ^ 2 * θ) 0)
    (hv : ∀ i, HasDerivAt (fun t => (b t).V i) (ν i) 0)
    (h : HasDerivAt (fun t => residual m (a t, b t)) 0 0) :
    Null m w e J x θ ν := by
  subst e
  let s := (b 0).s
  let p := Seed.jet m s
  have hd : HasDerivAt (fun t => m.d (b t).s) (m.D s * θ) 0 := by
    refine (((hm.d.smooth.differentiable (by norm_num) _).hasDerivAt).comp 0 hs).congr_deriv ?_
    rw [hm.d_deriv, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hm.ρ_pos _).ne')]
  have hD : HasDerivAt (fun t => m.D (b t).s) (p.DDot * θ) 0 :=
    ((hm.D_smooth.differentiable (by norm_num) _).hasDerivAt.comp 0 hs).congr_deriv
      (by simp only [p, s, Seed.jet]; ring)
  have hE : HasDerivAt (fun t => m.E (b t).s) (p.EDot * θ) 0 :=
    ((hm.E.smooth.differentiable (by norm_num) _).hasDerivAt.comp 0 hs).congr_deriv
      (by simp only [p, s, Seed.jet]; ring)
  let C i := J i + labor p (y w i) ((b 0).V i) θ (ν i)
  let F i := (b 0).V i * ν i - J i +
    ((b 0).X - m.d s * y w i) * (x - m.D s * y w i * θ)
  have g : HasDerivAt (fun t => residual m (a t, b t))
      ((∑ i, q w i * ν i, ∑ i, q w i * C i), F) 0 := by
    simp only [residual, Dome.cost, Dome.rad, Model.dome, hq, hy]
    refine HasDerivAt.prodMk (HasDerivAt.prodMk ?_ ?_) (hasDerivAt_pi.mpr ?_)
    · exact HasDerivAt.fun_sum fun i _ => (hv i).const_mul _
    · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      refine (((hJ i).add ((hD.mul_const (y w i)).mul (hv i))).add
        ((((hD.pow 2).add hE).sub (hd.pow 2)).const_mul _)).congr_deriv ?_
      simp [C, labor, p, s, Seed.jet]
      ring
    · intro i
      refine (((hv i).pow 2).sub
        (((hJ i).const_mul 2).sub ((hx.sub (hd.mul_const (y w i))).pow 2))
        |>.div_const 2).congr_deriv ?_
      simp [F, s]
      ring
  have ge := g.unique h
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at ge
  exact ⟨ge.1.1, ge.1.2, fun i => congrFun ge.2 i⟩

private lemma line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).congr_deriv (one_smul ..)

private lemma const_line_deriv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × F → F} (hg : ContDiff ℝ 1 g) {x : E} {y v : F}
    (hv : fderiv ℝ g (x, y) (0, v) = 0) :
    HasDerivAt (fun t : ℝ => g (x, y + t • v)) 0 0 :=
  ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (line_deriv y v))).congr_deriv (by simpa using hv)

lemma kernel_null (hm : ModelOK m) (v : Event ℝ N)
    (hv : fderiv ℝ (residual m) (w, e) (0, v) = 0) :
    ∃ θ, v.s = m.ρ e.s ^ 2 * θ ∧ Null m w e 0 v.X θ v.V := by
  let θ := v.s / m.ρ e.s ^ 2
  have hθ : m.ρ e.s ^ 2 * θ = v.s := mul_div_cancel₀ _ (pow_ne_zero _ (hm.ρ_pos _).ne')
  refine ⟨θ, hθ.symm, null_curve hm (fun _ => w) (fun t => e + t • v)
    (by simp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => hasDerivAt_const ..)
    (line_deriv e.X v.X) ((line_deriv e.s v.s).congr_deriv hθ.symm)
    (fun i => line_deriv (e.V i) (v.V i)) (const_line_deriv hm.smooth hv)⟩

def reduced (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (I : Finset (Quire N)) : Mat :=
  ∑ i ∈ I, q w i • (Seed.jet m e.s).block e.X (y w i) (e.V i)

lemma reduced_symm (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (I) :
    reduced m w e I 1 0 = reduced m w e I 0 1 := by
  simp only [reduced, Matrix.sum_apply, Matrix.smul_apply]
  rfl

private lemma leg_elim (p : FlowJet ℝ) (X y v n : ℝ) (hv : v ≠ 0)
    (ho : v*n - 0 + (X - p.d*y)*(x - p.D*y*θ) = 0) :
    p.block X y v 0 0 * x + p.block X y v 0 1 * θ = n ∧
    p.block X y v 1 0 * x + p.block X y v 1 1 * θ = -(0 + labor p y v θ n) := by
  constructor
  · change p.xx X y v * _ + p.mixed X y v * _ = _
    unfold FlowJet.xx FlowJet.mixed
    field_simp
    linear_combination - ho
  · change p.mixed X y v * _ + p.tt X y v * _ = _
    unfold FlowJet.mixed FlowJet.tt labor
    field_simp
    linear_combination 2*p.D*y*ho

/-- Eliminate the velocities in a fixed-shape kernel vector. We allow
holding out some legs of pitch zero where division could fail; then
solve two scalar equations involving the partial Hessian instead. -/
lemma Null.reduce (h : Null m w e 0 x θ ν)
    (I : Finset (Quire N)) (hi : ∀ i ∈ I, e.V i ≠ 0)
    (hc : ∀ i ∈ Iᶜ, y w i = 0) :
    reduced m w e I 0 0 * x + reduced m w e I 0 1 * θ +
      ∑ i ∈ Iᶜ, q w i * ν i = 0 ∧
    reduced m w e I 1 0 * x + reduced m w e I 1 1 * θ = 0 := by
  have he (i) (hi' : i ∈ I) := leg_elim (Seed.jet m e.s) e.X (y w i) (e.V i) (ν i)
    (hi i hi') (x := x) (θ := θ) (h.oval i)
  simp only [reduced, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, mul_assoc, ← mul_add]
  constructor
  · rw [← h.radial, ← Finset.sum_add_sum_compl I (fun i => q w i * ν i)]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [(he i hi).1]
  · have hz := h.cost
    rw [← Finset.sum_add_sum_compl I, Finset.sum_eq_zero (s := Iᶜ) (fun i hi => by
      simp [hc i hi, labor]), add_zero] at hz
    simp only [Pi.zero_apply] at hz
    rw [← neg_eq_zero.mpr hz, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(he i hi).2, mul_neg]

lemma Null.zero (h : Null m w e 0 x θ ν)
    (ho : ∀ i, e.V i ≠ 0) (hd : (L m w e).det ≠ 0) :
    x = 0 ∧ θ = 0 ∧ ν = 0 := by
  have g := h.reduce Finset.univ (fun i _ => ho i) (by simp)
  rw [Finset.compl_univ, Finset.sum_empty, add_zero] at g
  have hz : ![x, θ] = 0 := by
    apply Matrix.mulVec_injective_of_isUnit (mat_unit hd)
    rw [Matrix.mulVec_zero]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · exact g.1
    · exact g.2
  have hx : x = 0 := congrFun hz 0
  have ht : θ = 0 := congrFun hz 1
  refine ⟨hx, ht, funext fun i => ?_⟩
  simpa [hx, ht, ho] using h.oval i

lemma clean_kernel (hm : ModelOK m) (he : Clean m w e) (v : Event ℝ N)
    (hv : fderiv ℝ (residual m) (w, e) (0, v) = 0) : v = 0 := by
  obtain ⟨θ, g, h⟩ := kernel_null hm v hv
  obtain ⟨hx, ht, hn⟩ := h.zero he.off he.det
  rw [ht, mul_zero] at g
  exact Prod.ext (Prod.ext hx g) hn

/-! ## Persistence and finiteness -/

private lemma implicit {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → F} (hg : ContDiff ℝ 1 g) {x : E} {y : F} (h : g (x, y) = 0)
    (hn : ∀ v, fderiv ℝ g (x, y) (0, v) = 0 → v = 0) :
    (∃ φ : E → F, Tendsto φ (𝓝 x) (𝓝 y) ∧ ∀ᶠ z in 𝓝 x, g (z, φ z) = 0) ∧
    ∀ᶠ u in 𝓝 y, g (x, u) = 0 → u = y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A := fderiv ℝ g (x, y) ∘L ContinuousLinearMap.inr ℝ E F
  have hi : A.IsInvertible := by
    have ha : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero _).mpr hn
    exact ⟨.ofBijective A (LinearMap.ker_eq_bot.mpr ha)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp ha)), rfl⟩
  have hg' : ContDiffAt ℝ 1 g (x, y) := hg.contDiffAt
  let φ := hg'.implicitFunction one_ne_zero hi
  have he : φ x = y := hg'.implicitFunction_apply_self _ hi
  have ht : ContinuousAt φ x := (hg'.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  constructor
  · rw [ContinuousAt, he] at ht
    refine ⟨φ, ht, ?_⟩
    rw [← h]
    exact hg'.eventually_apply_implicitFunction _ hi
  · have tu : Tendsto (fun u => (x, u)) (𝓝 y) (𝓝 (x, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [tu.eventually (hg'.eventually_apply_eq_iff_implicitFunction one_ne_zero hi)]
      with u hu hu'
    exact (hu.mp (hu'.trans h.symm)).symm.trans he

lemma Run.persist_hit (hw : Run m w) (hm : ModelOK m) (he : m.dome.Hit w e) :
    ∃ φ : Shape ℝ N → Event ℝ N, Tendsto φ (𝓝 w) (𝓝 e) ∧
      ∀ᶠ z in 𝓝 w, m.dome.Hit z (φ z) := by
  simp only [← residual_zero]
  exact (implicit hm.smooth (residual_zero.mpr he) (clean_kernel hm (hw.clean he))).1

lemma finite_isolated {α : Type} [TopologicalSpace α] {S : Set α}
    (hc : IsCompact S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → y = x) : S.Finite := by
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U, hs, ho, hx'⟩ := mem_nhds_iff.mp (h x hx)
  exact ⟨U, ho, Set.Subset.antisymm (fun _ g => hs g.1 g.2)
    (Set.singleton_subset_iff.mpr ⟨hx', hx⟩)⟩

lemma Run.finite (hw : Run m w) (hm : ModelOK m) {S} (hS : IsCompact S) :
    {e | m.dome.Hit w e ∧ e.s ∈ S}.Finite := by
  apply finite_isolated (hm.compact_hit hS)
  rintro e ⟨he, -⟩
  have g := (implicit hm.smooth (residual_zero.mpr he) (clean_kernel hm (hw.clean he))).2
  exact g.mono fun _ hg h => hg (residual_zero.mpr h.1)

lemma Run.cut_dense (hw : Run m w) (hm : ModelOK m) : Dense {c | Cut m w c} := by
  intro x
  have hS := hw.finite hm (isCompact_closedBall x 1)
  have h : ∀ᶠ y in 𝓝[≠] x, Cut m w y := by
    have g : ∀ᶠ y in 𝓝[≠] x,
        ∀ e ∈ {e | m.dome.Hit w e ∧ e.s ∈ Metric.closedBall x 1}, y ≠ e.s := by
      rw [eventually_all_finite hS]
      intro e _
      by_cases hx : x = e.s
      · rw [← hx]
        exact self_mem_nhdsWithin
      · exact (tendsto_id.eventually_ne hx).filter_mono nhdsWithin_le_nhds
    filter_upwards [g, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x zero_lt_one)]
      with y g hy e he heq
    exact g e ⟨he, heq ▸ hy⟩ heq.symm
  exact mem_closure_iff_frequently.mpr (h.frequently.filter_mono nhdsWithin_le_nhds)

/-! ## Restoring a collision at a given angle

Instead of spacetime coordinates, solve in the first two actions.
-/

def boost (X Y : ℝ) (i : Quire N) :=
  if i = .inl 0 then X else if i = .inl 1 then Y else 0

def addPair (w : Shape ℝ N) (X Y : ℝ) : Shape ℝ N :=
  fun i => ((w i).1, action w i + boost X Y i)

lemma addPair_zero (w : Shape ℝ N) : addPair w 0 0 = w := by
  funext i
  simp [addPair, boost, action, Leg.I]

lemma addPair_balanced (hb : w.Balanced) (X Y) : (addPair w X Y).Balanced :=
  ⟨hb.spin, hb.charge, hb.pitch⟩

lemma addPair_set (w : Shape ℝ N) (X Y) : ∃ I, w.setI I = addPair w X Y := by
  refine ⟨fun i => action w (.inl i) + boost (N := N) X Y (.inl i), ?_⟩
  funext i
  cases i with
  | inl => rfl
  | inr => simp [Shape.setI, addPair, boost, action, Leg.I]

private lemma Null.pair {X Y : ℝ} (h : Null m w e (boost X Y) 0 0 ν)
    (ho : ∀ i, e.V i ≠ 0) (hq : ∀ i, q w i ≠ 0)
    (hu : u m w e (.inl 0) ≠ u m w e (.inl 1)) :
    X = 0 ∧ Y = 0 ∧ ν = 0 := by
  have ov i : boost X Y i = e.V i * ν i := by
    have := h.oval i
    linear_combination -this
  have hz (i) (h₀ : i ≠ .inl 0) (h₁ : i ≠ .inl 1) : ν i = 0 := by
    simpa [boost, h₀, h₁, ho] using (ov i).symm
  have cost : ∑ i, q w i * u m w e i * ν i = 0 := by
    rw [← h.cost]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ov]
    simp only [u, labor, Seed.jet]
    ring
  have h0 : ν (.inl 0) = 0 := by
    have g : ∑ i, q w i * (u m w e i - u m w e (.inl 1)) * ν i = 0 := by
      calc
        _ = (∑ i, q w i * u m w e i * ν i) -
            u m w e (.inl 1) * (∑ i, q w i * ν i) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [cost, h.radial, mul_zero, sub_self]
    rw [Fintype.sum_eq_single (.inl 0)] at g
    · exact (mul_eq_zero.mp g).resolve_left (mul_ne_zero (hq _) (sub_ne_zero.mpr hu))
    · intro i hi
      by_cases hi' : i = .inl 1
      · simp [hi']
      rw [hz i hi hi', mul_zero]
  have hz' (i) (hi : i ≠ .inl 1) : ν i = 0 := by
    by_cases hi' : i = .inl 0
    · exact hi' ▸ h0
    exact hz i hi' hi
  have h1 : ν (.inl 1) = 0 := by
    have g := h.radial
    rw [Fintype.sum_eq_single (.inl 1) (by intro i hi; rw [hz' i hi, mul_zero])] at g
    exact (mul_eq_zero.mp g).resolve_left (hq _)
  refine ⟨?_, ?_, funext fun i => ?_⟩
  · simpa [boost, h0] using ov (.inl 0)
  · simpa [boost, h1] using ov (.inl 1)
  · by_cases hi : i = .inl 1
    · exact hi ▸ h1
    exact hz' i hi

private def request (X : ℝ) (z : (Shape ℝ N × ℝ) × Event ℝ N) :
    Shape ℝ N × Event ℝ N :=
  (addPair z.1.1 z.2.X z.2.s, ((X, z.1.2), z.2.V))

private lemma request_smooth (X : ℝ) :
    ContDiff ℝ 1 (request (N := N) X) := by
  unfold request addPair boost action Leg.I Event.X Event.s Event.V
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (by fun_prop)
  split_ifs <;> fun_prop

lemma Ready.restore_hit (hw : Ready m w) (hm : ModelOK m) (he : m.dome.Hit w e)
    {P : Shape ℝ N → Event ℝ N → Prop}
    (hp : ∀ᶠ z in 𝓝 (w, e), z.1.Balanced → m.dome.Hit z.1 z.2 → P z.1 z.2) :
    ∀ᶠ z in 𝓝 (w, e.s), z.1.Balanced → ∃ I f, P (z.1.setI I) f ∧ f.s = z.2 := by
  let g := residual m ∘ request (N := N) e.X
  have hg : ContDiff ℝ 1 g := hm.smooth.comp (request_smooth _)
  let d : Event ℝ N := ((0, 0), e.V)
  have hb : request e.X ((w, e.s), d) = (w, e) := Prod.ext (addPair_zero w) rfl
  have hg0 : g ((w, e.s), d) = 0 := by
    unfold g
    rw [Function.comp_apply, hb]
    exact residual_zero.mpr he
  have hn (v) (hv : fderiv ℝ g ((w, e.s), d) (0, v) = 0) : v = 0 := by
    let p (t : ℝ) := d + t • v
    let a t := addPair w (p t).X (p t).s
    have h : Null m w e (boost v.X v.s) 0 0 v.V := by
      refine null_curve hm a (fun t => ((e.X, e.s), (p t).V))
        ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_ (hasDerivAt_const ..) ?_
        (fun i => line_deriv (e.V i) _) (const_line_deriv hg hv)
      · simp [p, d]
      · intro i
        apply HasDerivAt.const_add (action w i)
        unfold boost
        split_ifs
        · exact line_deriv d.X _
        · exact line_deriv d.s _
        · exact hasDerivAt_const ..
      · rw [mul_zero]
        exact hasDerivAt_const ..
    obtain ⟨hx, hy, hv⟩ := h.pair (hw.clean he).off hw.charge (hw.u_ne hm he (by decide))
    exact Prod.ext (Prod.ext hx hy) hv
  obtain ⟨φ, hφ, hgφ⟩ := (implicit hg hg0 hn).1
  have ht : Tendsto (fun z => request e.X (z, φ z)) (𝓝 (w, e.s)) (𝓝 (w, e)) := by
    rw [← hb]
    exact ((request_smooth _).continuous.tendsto _).comp (tendsto_id.prodMk_nhds hφ)
  filter_upwards [ht.eventually hp, hgφ] with z hz hg' hb'
  obtain ⟨I, hi⟩ := addPair_set z.1 (φ z).X (φ z).s
  refine ⟨I, (request e.X (z, φ z)).2, ?_, rfl⟩
  rw [hi]
  exact hz (addPair_balanced hb' ..) (residual_zero.mp hg')

/-! ## Opening a thin leg

To construct seeds we start from a collapsed leg (width zero) and
then slightly open it, aiming for X and the first velocity both of
magnitude δ. For **any** possible collision nearby we want both
magnitudes to remain comparable with δ. The partial Hessian will
give a shallow secant cone.
-/

/-- A strict derivative rules out local fiber secants in any closed
cone missing the kernel in the sphere. -/
private lemma secant {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E} (hg : HasStrictFDerivAt g A x)
    {S : Set E} (hc : IsClosed S) (hs : ∀ v ∈ S, ∀ r : ℝ, r • v ∈ S)
    (ha : ∀ v ∈ S, A v = 0 → v = 0) :
    ∀ᶠ p in 𝓝 (x, x), p.1 - p.2 ∈ S → g p.1 = g p.2 → p.1 = p.2 := by
  have h : ∀ v ∈ Metric.sphere 0 1 ∩ S, 0 < ‖A v‖ := by
    rintro v ⟨hv, hS⟩
    refine norm_pos_iff.mpr fun hn => ?_
    rw [ha v hS hn] at hv
    simp at hv
  obtain ⟨b, hb, hl⟩ := ((isCompact_sphere ..).inter_right hc).exists_forall_le'
    A.continuous.norm.continuousOn h
  filter_upwards [(hasStrictFDerivAt_iff_isLittleO.mp hg).bound (half_pos hb)]
    with p hp hS heq
  rw [heq, sub_self, zero_sub, norm_neg] at hp
  by_contra hn
  let v := p.1 - p.2
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hm : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have h := hl _ ⟨hm, hs _ hS _⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
    ← div_eq_inv_mul, le_div_iff₀ hv] at h
  exact (mul_lt_mul_of_pos_right (half_lt_self hb) hv).not_ge (h.trans hp)

def others (i : Quire N) : Finset (Quire N) := {i}ᶜ

abbrev part (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (i : Quire N) :=
  reduced m w e (others i)

structure Shallow (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (i : Quire N) : Prop where
  off : ∀ j ∈ others i, e.V j ≠ 0
  small : 10 * |(part m w e i).det| < |part m w e i 1 1 * q w i|

variable {i : Quire N}

namespace Shallow

lemma persist (h : Shallow m w e i) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 (w, e), Shallow m z.1 z.2 i := by
  have ha := continuous_fst.tendsto (w, e)
  have hb := continuous_snd.tendsto (w, e)
  have hp : Tendsto (fun z => part m z.1 z.2 i) (𝓝 (w, e)) (𝓝 (part m w e i)) :=
    tendsto_finsetSum _ fun j hj => (lim_q ha j).smul (hm.lim_block ha hb j (h.off j hj))
  have hc : Continuous (fun A : Mat => A 1 1) := by fun_prop
  have he : ∀ᶠ z in 𝓝 (w, e), ∀ j ∈ others i, z.2.V j ≠ 0 :=
    eventually_all.mpr fun j => eventually_all.mpr fun hj =>
      (lim_V hb j).eventually_ne (h.off j hj)
  filter_upwards [he, ((tendsto_det hp).abs.const_mul _).eventually_lt
    (((hc.tendsto _).comp hp).mul (lim_q ha i)).abs h.small] with z ho hs
  exact ⟨ho, hs⟩

private lemma slope_zero {a b x u : ℝ} (h : 10 * |a| < |b|)
    (g : a * x = b * u) (hx : |x| ≤ 10 * |u|) : x = 0 ∧ u = 0 := by
  by_cases hu : u = 0
  · subst u
    simpa using hx
  exfalso
  apply lt_irrefl (|a * x|)
  calc
    _ ≤ |a| * (10 * |u|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = 10 * |a| * |u| := by ring
    _ < |b| * |u| := mul_lt_mul_of_pos_right h (abs_pos.mpr hu)
    _ = |a*x| := by rw [g, abs_mul]

private lemma cone_null (h : Shallow m w e i) (hy : y w i = 0)
    (hn : Null m w e 0 x θ ν) (hc : |x| ≤ 10 * |ν i|) :
    x = 0 ∧ θ = 0 ∧ ν = 0 := by
  obtain ⟨p, r⟩ := hn.reduce _ h.off (by simp [others, hy])
  rw [show (others i)ᶜ = {i} from compl_compl _, Finset.sum_singleton] at p
  let A := part m w e i
  have g : A.det * x = A 1 1 * q w i * (-(ν i)) := by
    change A 0 0 * _ + A 0 1 * _ + _ = _ at p
    change A 1 0 * _ + A 1 1 * _ = _ at r
    rw [Matrix.det_fin_two]
    linear_combination A 1 1 * p - A 0 1 * r
  obtain ⟨hx, hv⟩ := slope_zero h.small g (by rwa [abs_neg])
  rw [hx, mul_zero, zero_add] at r
  have ht := (mul_eq_zero.mp r).resolve_left (left_ne_zero_of_mul
    (abs_pos.mp (lt_of_le_of_lt (by positivity) h.small)))
  refine ⟨hx, ht, funext fun j => ?_⟩
  by_cases hj : j = i
  · exact hj ▸ neg_eq_zero.mp hv
  simpa [hx, ht, h.off j (by simpa [others])] using hn.oval j

lemma fibers (h : Shallow m w e i) (hm : ModelOK m) (hy : y w i = 0) :
    ∀ᶠ z in 𝓝 (w, e, e),
      m.dome.Hit z.1 z.2.1 → m.dome.Hit z.1 z.2.2 →
      10 * |z.2.1.V i - z.2.2.V i| ≤ |z.2.1.X - z.2.2.X| := by
  let S := {z : Shape ℝ N × Event ℝ N | z.1 = 0} ∩
    {z | |z.2.X| ≤ 10 * |z.2.V i|}
  have hc : IsClosed S := by
    unfold S Event.X Event.V
    exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hs : ∀ v ∈ S, ∀ r : ℝ, r • v ∈ S := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ r
    change a = 0 at ha
    subst a
    refine ⟨smul_zero _, ?_⟩
    change |r*b.X| ≤ 10 * |r*b.V i|
    rw [abs_mul, abs_mul, mul_left_comm 10]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have g := secant (hm.smooth.contDiffAt (x := (w, e)) |>.hasStrictFDerivAt one_ne_zero)
    hc hs (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩ hv
      change a = 0 at ha
      subst a
      obtain ⟨θ, ht, hn⟩ := kernel_null hm b hv
      obtain ⟨hx, ht', hn⟩ := h.cone_null hy hn hb
      rw [ht', mul_zero] at ht
      exact Prod.ext rfl (Prod.ext (Prod.ext hx ht) hn))
  have t : Tendsto (fun z => ((z.1, z.2.1), (z.1, z.2.2))) (𝓝 (w, e, e)) (𝓝 ((w, e), (w, e))) :=
    (show Continuous (fun z : Shape ℝ N × Event ℝ N × Event ℝ N =>
      ((z.1, z.2.1), (z.1, z.2.2))) by fun_prop).tendsto _
  filter_upwards [t.eventually g] with z hz he hf
  by_contra! hn
  have eq : z.2.1 = z.2.2 := congrArg Prod.snd (hz ⟨sub_self _, hn.le⟩
    ((residual_zero.mpr he).trans (residual_zero.mpr hf).symm))
  rw [eq] at hn
  simp at hn

private lemma det_eq (hy : y w i = 0) :
    (L m w e).det = (part m w e i).det +
      part m w e i 1 1 * q w i * (-e.X / e.V i) := by
  have p : L m w e = part m w e i +
      q w i • (Seed.jet m e.s).block e.X 0 (e.V i) := by
    have g := Finset.sum_add_sum_compl ({i} : Finset (Quire N))
      (fun j => q w j • (Seed.jet m e.s).block e.X (y w j) (e.V j))
    rw [Finset.sum_singleton, hy, add_comm] at g
    exact g.symm
  rw [p, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [FlowJet.block, FlowJet.xx, FlowJet.mixed, FlowJet.tt]
  ring

lemma nonsing (h : Shallow m w e i) (hy : y w i = 0)
    (hv : e.V i ≠ 0) (hx : |e.V i| ≤ 10 * |e.X|) :
    (L m w e).det ≠ 0 := by
  intro g
  rw [det_eq hy, ← mul_div_assoc, add_div', div_eq_zero_iff] at g
  have hz := g.resolve_right hv
  exact hv (slope_zero h.small (by linear_combination hz) hx).1
  exact hv

private lemma circle {x y v r : ℝ}
    (ho : x^2 + v^2 = y^2 + r^2)
    (hc : 10 * |v-r| ≤ |x-y|)
    (hy : |y| = |r|) (hr : r ≠ 0) :
    v ≠ 0 ∧ |v| ≤ 10 * |x| := by
  have ha := abs_pos.mpr hr
  rw [← sq_abs y, hy, ← sq_abs x, ← sq_abs v, ← sq_abs r] at ho
  have hx : |x| ≤ 2 * |r| := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ho, sq_nonneg |r|, sq_nonneg |v|]
  have hd := hc.trans (abs_sub _ _)
  rw [hy] at hd
  constructor
  · intro hv
    rw [hv, zero_sub, abs_neg] at hd
    linarith only [ha, hx, hd]
  · have hb : 10 * |v| ≤ 13 * |r| := by
      have q := abs_add_le (v-r) r
      rw [sub_add_cancel] at q
      linarith only [hx, hd, q]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [pow_le_pow_left₀ (by positivity) hb 2, ho, sq_nonneg |r|]

/-- All nearby collisions avoid turns and are nondegenerate, provided
there is a reference collision on the same slightly opened shape,
hitting the opened band at a diagonal. -/
theorem opening (h : Shallow m w e i) (hm : ModelOK m) (hy : y w i = 0) :
    ∀ᶠ z in 𝓝 (w, e, e), y z.1 i = 0 →
      m.dome.Hit z.1 z.2.1 → m.dome.Hit z.1 z.2.2 →
      |z.2.2.X| = |z.2.2.V i| → z.2.2.V i ≠ 0 →
      (∀ j, z.2.1.V j ≠ 0) ∧ (L m z.1 z.2.1).det ≠ 0 := by
  have t : Tendsto (fun z => (z.1, z.2.1)) (𝓝 (w, e, e)) (𝓝 (w, e)) :=
    tendsto_id.fst_nhds.prodMk_nhds tendsto_id.snd_nhds.fst_nhds
  filter_upwards [h.fibers hm hy, t.eventually (h.persist hm)]
    with z hc hs hy he hf hd hr
  obtain ⟨hv, hx⟩ := circle (by
      rw [he.oval, hf.oval]
      unfold Dome.rad
      unfold y at hy
      rw [hy]
      ring) (hc he hf) hd hr
  refine ⟨fun j => ?_, hs.nonsing hy hv hx⟩
  by_cases hj : j = i
  · exact hj ▸ hv
  exact hs.off j (by simpa [others])

end Shallow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Micro
