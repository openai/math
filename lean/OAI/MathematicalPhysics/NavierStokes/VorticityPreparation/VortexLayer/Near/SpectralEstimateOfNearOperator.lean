module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Soft
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Near.NearAccuracy
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.AsymptoticField.Symbol.Comp
public import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.VortexLayer.Near

open Spec Analysis.AsymptoticField

/-! ## Estimates with slack -/

abbrev Dom := Bool × Bool × R3

/-- Inputs to the near gauge bound, with `N` denoting the final polynomial cost. -/
structure Input (q : ℕ) where
  p : Window
  I : Set ℝ
  G : ℝ
  M : ℝ
  E : ℝ
  ρ : ℝ
  /-- Control parameter -/
  Z : ℝ
  N : ℝ
  t : ℝ
  d : ℝ
  w : Weight
  a : ℝ
  b : ℝ
  /-- Cost of input state -/
  U : ℝ
  g : Dom → GS
  hp : WinBounds p I G M
  hs : Small G E ρ
  ht : t ∈ I
  hG : G ≤ Z
  hE : E ≤ Z
  hρ : ρ⁻¹ ≤ Z
  hd : 0 < d
  hd' : d ≤ p.span t
  cap : w.cap ≤ Z
  allows : Allows w N
  cont (j k) : Continuous (fun x => g (j, k, x))
  small : p.fast = false → N * U ≤ p.c t
  bound : (((Vert w d q).pair a).pair b).Bounds g U

namespace Input

variable {q : ℕ} (i : Input q)

lemma sc : FrameScales i.p.toFrame i.t i.M := i.hp.scales _ i.ht

abbrev gauge : Gauge Dom := ((Vert i.w i.d q).pair i.a).pair i.b

/-- Unit cost zoom (bakes in worst-case frame aspect ratio) -/
def amp : ℝ := i.p.m i.t * i.p.unit i.t / i.p.b i.t

lemma amp_pos : 0 < i.amp := div_pos (mul_pos i.sc.m_pos i.sc.unit_pos) i.sc.b_pos

def fn (x : Dom) (z : R3) : GS := i.g (x.1, x.2.1, z)

def out (x : Dom) : Output := i.p.near i.ρ i.E i.t (i.fn x) x.2.2

/-- Target conclusion for slack N -/
def Good : Prop := i.gauge.Bounds i.out (i.N * i.amp * i.U)

/-- Weight in the offset integral: maximum of offset length and
inner regularization radius, both in patch units. -/
def size (h : R3) : ℝ := max ‖h‖ (delta i.E i.ρ)

def mass (h : R3) : ℝ := (i.size h ^ 3)⁻¹

abbrev ball : Set R3 := closedBall 0 (Real.sqrt i.ρ)

lemma norm_le {h} (hh : h ∈ i.ball) : ‖h‖ ≤ Real.sqrt i.ρ := by
  rw [← dist_zero_right]; exact hh

lemma sq_le : Real.sqrt i.ρ ≤ 1 :=
  (i.hs.sqrt_small i.hp.one).trans (by norm_num)

lemma ρ_sq : i.ρ ≤ Real.sqrt i.ρ := by
  simpa only [Real.mul_self_sqrt i.hs.pos.le] using
    (mul_le_of_le_one_left (Real.sqrt_nonneg i.ρ) i.sq_le)

lemma δ_pos : 0 < delta i.E i.ρ := delta_pos i.hs.pos

lemma δ_le : delta i.E i.ρ ≤ Real.sqrt i.ρ :=
  (delta_le i.hs.pos).trans i.ρ_sq

lemma size_pos (h) : 0 < i.size h := i.δ_pos.trans_le (le_max_right ..)

lemma mass_pos (h) : 0 < i.mass h := inv_pos.mpr (pow_pos (i.size_pos h) _)

lemma mass_int : IntegrableOn i.mass i.ball := by
  have hc : Continuous i.size := continuous_norm.max continuous_const
  have hm := (hc.pow 3).inv₀ fun h => pow_ne_zero _ (i.size_pos h).ne'
  exact hm.continuousOn.integrableOn_compact (isCompact_closedBall ..)

lemma total_mass [RieszTheory] :
    ∫ h in i.ball, i.mass h = shellC 3 *
      ((3 : ℝ)⁻¹ + (10 * i.E ^ 2 + (1 / 2) * Real.log i.ρ⁻¹)) := by
  have e := RieszTheory.integral_max_dist i.δ_pos i.δ_le (0 : R3)
  simp only [dist_zero_left, Nat.cast_ofNat] at e
  refine e.trans ?_
  rw [Real.log_div (Real.sqrt_pos.mpr i.hs.pos).ne' i.δ_pos.ne', delta,
    Real.log_sqrt i.hs.pos.le, Real.log_mul i.hs.pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_inv]
  ring

abbrev fac := i.p.factor i.t

lemma fac_nn : 0 ≤ i.fac := by
  unfold fac Window.factor
  split
  · exact le_rfl
  · exact inv_nonneg.mpr i.sc.c_pos.le

lemma fac_small : i.fac * i.U * i.N ≤ 1 := by
  unfold fac Window.factor
  split
  · simp
  · rename_i h
    rw [mul_assoc, mul_comm i.U, inv_mul_le_iff₀ i.sc.c_pos, mul_one]
    exact i.small (by simpa using h)

end Input

/-- Asymptotic setting for the gauge bound. (N) is large, the
ordinary control scale (Z) inexpensive. -/
structure Scene [Scale] (q : ℕ) where
  data : RepresentativeSequence (Input q)
  cheap : (fun i => (data i).Z) ≼ 1
  large : (1 : RepresentativeSequence ℝ) ≺ (fun i => (data i).N)
  two (i) : 2 ≤ (data i).N

namespace Scene

variable [Scale] {q : ℕ}

instance : CoeFun (Scene q) (fun _ => RepresentativeSequence (Input q)) := ⟨Scene.data⟩

variable (c : Scene q)

lemma cheap_of {x : RepresentativeSequence ℝ} (h₀ : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ (c i).Z) :
    x ≼ 1 := by
  apply c.cheap.mono
  refine holds_of_all fun i => ?_
  rw [Real.norm_of_nonneg (h₀ i)]
  exact (h i).trans (le_abs_self _)

abbrev geom : RepresentativeSequence ℝ := fun i => (c i).G

lemma geom_cheap : c.geom ≼ 1 :=
  c.cheap_of (fun i => zero_le_one.trans (c i).hp.one) fun i => (c i).hG

lemma mass_cheap [RieszTheory] :
    (fun i => ∫ h in (c i).ball, (c i).mass h) ≼ 1 := by
  have hE : (fun i => (c i).E) ≼ 1 :=
    c.cheap_of (fun i => (c i).hs.E_pos.le) fun i => (c i).hE
  have hl : (fun i => Real.log (c i).ρ⁻¹) ≼ 1 := by
    apply c.cheap_of
    · intro i
      exact Real.log_nonneg (one_le_inv₀ (c i).hs.pos |>.mpr
        ((c i).ρ_sq.trans (c i).sq_le))
    · intro i
      exact (Real.log_le_self (inv_pos.mpr (c i).hs.pos).le).trans (c i).hρ
  simp_rw [Input.total_mass]
  growth [hE, hl]

lemma N_pos (i) : 0 < (c i).N := zero_lt_two.trans_le (c.two i)

lemma sep : SoftSep (fun i => (c i).w) where
  cap := c.cheap_of (fun i => (c i).w.cap_nonneg) fun i => (c i).cap
  allows R hR := by
    have h : Ev i, R i ≤ (c i).N := by growth [hR, c.large, holds_of_all c.N_pos]
    exact h.mono fun i hi => (c i).allows.mono hi

/-! ## Soft parameters -/

abbrev fac : RepresentativeSequence ℝ := fun i => (c i).fac
abbrev U : RepresentativeSequence ℝ := fun i => (c i).U
abbrev tiny : RepresentativeSequence ℝ := c.fac * c.U

lemma tiny_nn (i) : 0 ≤ c.tiny i := mul_nonneg (c i).fac_nn (c i).bound.nonneg

lemma tiny_small : c.tiny ≺ 1 := by
  have h : Ev i, c.tiny i * (c i).N ≤ 1 := holds_of_all fun i => (c i).fac_small
  growth [h, c.large, holds_of_all c.tiny_nn, holds_of_all c.N_pos]

lemma tiny_norm {X : Type*} [NormedAddCommGroup X] {x : RepresentativeSequence X} (hx : x ≺ 1) {r : ℝ}
    (hr : 0 < r) : Ev i, ‖x i‖ < r := by
  growth [hx, holds_of_all fun _ => hr]

abbrev gauge : RepresentativeSequence (Gauge Dom) := fun i => (c i).gauge

lemma state : Soft c.gauge (fun i => (c i).g) c.U :=
  Soft.of_bounds (holds_of_all fun i => (c i).bound)

lemma height_soft :
    Soft c.gauge (fun i x => height (c i).p (c i).t ((c i).g x)) c.tiny := by
  have h := (c.state.map GS.s).csmul (Growth.refl c.fac).neg
  apply h.congr
  rw [holds_all]
  intro x
  have he := tiny_norm ((h.norm_le x).trans_smaller c.tiny_small)
    (by norm_num : (0 : ℝ) < 1 / 4)
  internal i
  exact (height_small he.le).symm

lemma row_soft : Soft c.gauge (fun i x => row (c i).p (c i).t ((c i).g x)) c.tiny := by
  have h := (c.state.map GS.j).csmul (Growth.refl c.fac)
  have hv := ((h.map (EuclideanSpace.proj 2)).invOne c.tiny_small).neg.smul h
  rw [one_mul] at hv
  apply hv.congr
  rw [holds_all]
  intro x
  have he := tiny_norm ((h.norm_le x).trans_smaller c.tiny_small)
    (by norm_num : (0 : ℝ) < 1 / 4)
  internal i
  rw [row, rowMap_small he.le]
  rfl

abbrev fetch (i : ℕ) (x : Dom) (h : R3) : GS :=
  (c i).fn x (point (c i).p (c i).t x.2.2 h)

lemma fetch_soft (h : RepresentativeSequence R3) :
    Soft c.gauge (fun i x => c.fetch i x (h i)) c.U :=
  c.state.pp_vert_shift (fun i => vertScale _ (h i))

abbrev rowAt (i : ℕ) (x : Dom) (h : R3) :=
  row (c i).p (c i).t (c.fetch i x h)

lemma rowAt_soft (h : RepresentativeSequence R3) :
    Soft c.gauge (fun i x => c.rowAt i x (h i)) c.tiny :=
  c.row_soft.pp_vert_shift (fun i => vertScale _ (h i))

lemma row_int (i) (x : Dom) (h : R3) :
    IntegrableOn (fun θ : ℝ => c.rowAt i x (θ • h)) (Icc (0 : ℝ) 1) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply continuous_row (c i).hp continuousOn_const (fun _ _ => (c i).ht)
  apply ((c i).cont _ _).comp_continuousOn
  exact continuousOn_const.add ((vertScale _).continuous.comp_continuousOn
    (continuousOn_id.smul continuousOn_const))

lemma avg_soft (h : RepresentativeSequence R3) :
    Soft c.gauge (fun i x => avg (c i).p (c i).t ((c i).fn x) x.2.2 (h i)) c.tiny := by
  have eq : (fun i => ∫ _θ in Icc (0 : ℝ) 1, c.tiny i) = c.tiny := by
    ext i; simp [measureReal_def]
  rw [← eq]
  exact Soft.integral (a := fun i _ => c.tiny i)
    (f := fun i θ x => c.rowAt i x (θ • h i))
    (holds_of_all fun _ => ae_restrict_mem measurableSet_Icc)
    (fun θ _ => c.rowAt_soft (fun i => θ i • h i))
    (holds_of_all fun i x => c.row_int i x _)
    (holds_of_all fun _ => integrable_const _)
    (holds_of_all fun i => Eventually.of_forall fun _ => c.tiny_nn i)

abbrev d : RepresentativeSequence ℝ := fun i => (c i).d
abbrev mass (h : RepresentativeSequence R3) : RepresentativeSequence ℝ := fun i => (c i).mass (h i)
abbrev amp : RepresentativeSequence ℝ := fun i => (c i).amp

/-- State contribution to geometry: clipped shift and averaged row -/
def param (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) : ℝ × R3 :=
  (height (c i).p (c i).t ((c i).g x),
    avg (c i).p (c i).t ((c i).fn x) x.2.2 (h i))

end Scene


section jets

variable [Scale] {q : ℕ}

namespace Scene

variable (c : Scene q)

abbrev ax (i) := (c i).p.ax (c i).t
abbrev F (i) := (c i).p.F (c i).t
abbrev L (i) := (c i).p.L (c i).t
abbrev A (i) := (c i).p.col (c i).t

abbrev R : RepresentativeSequence ℝ := fun i => (c i).p.R (c i).t
abbrev k : RepresentativeSequence ℝ := fun i => (c i).p.k (c i).t
abbrev μ : RepresentativeSequence ℝ := fun i => (c i).p.m (c i).t
abbrev unit : RepresentativeSequence ℝ := fun i => (c i).p.unit (c i).t
abbrev b : RepresentativeSequence ℝ := fun i => (c i).p.b (c i).t

lemma R_one : Ev i, 1 ≤ c.R i := holds_of_all fun i => (c i).sc.R_one
lemma geom_one : Ev i, 1 ≤ c.geom i := holds_of_all fun i => (c i).hp.one

/-- Bound at unit physical scale, using chart axes. -/
def Axis {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : RepresentativeSequence (R3 → X)) (B : RepresentativeSequence ℝ) : Prop :=
  ∀ x y : RepresentativeSequence R3, (Ev i, x i + c.ax i (y i) ∈ (c i).p.dom) →
    GJetAt .all 2 1 (fun i z => f i (x i + c.ax i z)) y B

lemma of_geom {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : RepresentativeSequence (R3 → X)} (a b : ℝ) (n : ℕ) (ha : 0 < a)
    (h : ∀ i x, x ∈ (c i).p.dom → ∀ k,
      JetBoundAt k 2 ((a * c.geom i)⁻¹) (fun z => f i (x + c.ax i z)) 0
        (b * c.geom i ^ n)) :
    c.Axis f 1 := by
  have hr : (1 : RepresentativeSequence ℝ) ≼ (fun i => (a * c.geom i)⁻¹) := by
    growth [c.geom_cheap, c.geom_one, holds_of_all fun _ => ha]
  have hb := (Growth.const b).mul (c.geom_cheap.pow n)
  rw [one_pow, one_mul] at hb
  intro x y hx
  refine GJetAt.of_jetNorm fun k _ => ⟨_, _, hr, hb, ?_⟩
  internal i
  rw [abs_of_pos (inv_pos.mpr (mul_pos ha (zero_lt_one.trans_le (c i).hp.one)))]
  exact jet_axis (p := (c i).p) rfl (h i _ hx (k i))

lemma F_axis : c.Axis c.F 1 := by
  apply c.of_geom 1 1 1 one_pos
  simp only [one_mul, pow_one]
  exact fun i => (c i).hp.gev _ (c i).ht

section

lemma L_axis : c.Axis c.L 1 := c.of_geom 4 4 2 (by norm_num)
  fun i _ hx => (c i).hp.jet_L (c i).ht hx

lemma Linv_axis : c.Axis (fun i x => (c.L i x).inverse) 1 :=
  c.of_geom 4 160 4 (by norm_num) fun i _ hx =>
    (c i).hp.jet_inverse_L (c i).ht hx

abbrev down (i) := (c i).p.down (c i).t
abbrev up (i) := (c i).p.up (c i).t

lemma A_of {B : RepresentativeSequence ℝ} (h : c.down ≼ B) : c.Axis c.A B := by
  intro x y hx
  have hj := (c.L_axis _ _ hx).clm_comp (GJetAt.const h)
  rw [one_mul] at hj
  exact hj.congr (holds_of_all fun i => Eventually.of_forall fun _ =>
    Frame.col_eq _ (c i).sc.R_pos.ne' _)

lemma A_axis : c.Axis c.A 1 :=
  c.A_of (Growth.of_le (holds_of_all fun i =>
    (c i).sc.norm_down_one.trans (le_abs_self _)))

lemma A_sharp : c.Axis c.A (c.R * c.unit * c.k) :=
  c.A_of (Growth.of_le (holds_of_all fun i =>
    (c i).sc.norm_down.trans (le_abs_self _)))

lemma Ainv_axis : c.Axis (fun i x => (c.A i x).inverse) c.unit := by
  intro x y hx
  have hup : c.up ≼ c.unit := Growth.of_le (holds_of_all fun i =>
    (c i).sc.norm_up.trans (le_abs_self _))
  have hj := (GJetAt.const hup).clm_comp (c.Linv_axis _ _ hx)
  rw [mul_one] at hj
  exact hj.congr (holds_of_all fun i => Eventually.of_forall fun _ =>
    Frame.inverse_col _ (c i).sc.R_pos.ne' (c i).sc.k_pos.ne' _)

end

end Scene

/-- Center of joint jet test; tiny nominal parameters, arbitrary location. -/
structure View (c : Scene q) (h : RepresentativeSequence R3) where
  x : RepresentativeSequence R3
  s : RepresentativeSequence (ℝ × R3)
  offset : Ev i, h i ∈ (c i).ball
  tiny : s ≺ 1

namespace View

/-- Increment variable: scaled graph position, shift and row. -/
abbrev Var := R3 × ℝ × R3

variable {c : Scene q} {h : RepresentativeSequence R3} (v : View c h)

def Q (i : ℕ) (z : Var) := v.x i + vertScale (c.d i) z.1
def S (i : ℕ) (z : Var) := v.s i + z.2
def startPt (i : ℕ) (z : Var) := (c i).p.path (c i).t 1 (v.Q i z) (v.S i z).1
def endPt (i : ℕ) (z : Var) :=
  finish (c i).p (c i).t (v.startPt i z) (h i) (v.S i z).2

def motion (i : ℕ) := (c i).p.motion (c i).t (c.d i) 1 (v.x i)

/-- Position increment of flat observer in unit physical axes -/
def axis (i : ℕ) (z : Var) : R3 :=
  (c.R i)⁻¹ • v.motion i (z.1, z.2.1)

/-- From flat observer to flat source in the same axes -/
def inc (i : ℕ) (z : Var) : R3 :=
  (c.R i)⁻¹ • (h i + dot (v.S i z).2 (h i) • ez)

def base (i) := (c i).p.path (c i).t 1 (v.x i) (v.s i).1

lemma start_eq (i z) : v.startPt i z = v.base i + c.ax i (v.axis i z) := by
  dsimp only [axis, Scene.ax, Scene.R]
  rw [← point_eq (c i).sc.R_pos.ne']
  exact (c i).p.path_add ((c i).hp.span_pos (c i).ht)
    (c.d i) 1 (v.x i) (v.s i).1 (z.1, z.2.1)

lemma end_eq (i z) : v.endPt i z = v.base i + c.ax i (v.axis i z + v.inc i z) := by
  rw [map_add, ← add_assoc, ← v.start_eq]
  exact point_eq (c i).sc.R_pos.ne' _ _

lemma id_jet : GJetAt .all 2 1 (fun _ (z : Var) => z) 0 1 :=
  GJetAt.id Growth.zero (.refl _)

lemma S_jet : GJetAt .all 2 1 v.S 0 1 :=
  (GJetAt.const v.tiny.growth).add id_jet.snd

lemma Rinv (c : Scene q) : c.R⁻¹ ≼ 1 := by growth [c.R_one]

lemma axis_jet : GJetAt .all 2 1 v.axis 0 1 := by
  have hm : GJetAt .all 2 1 v.motion 0 1 := by
    have hr : (1 : RepresentativeSequence ℝ) ≼ (fun _ => (16384 : ℝ)⁻¹) := by growth
    refine GJetAt.of_jetNorm fun k _ => ⟨_, _, hr, Growth.const (10000 : ℝ), holds_of_all fun i => ?_⟩
    rw [abs_of_pos (by norm_num : (0 : ℝ) < (16384 : ℝ)⁻¹)]
    exact Window.motion_jet (c i).hd
      ((c i).hd'.trans ((c i).hp.B_large _ (c i).ht)) (c i).hd'
      (right_mem_Icc.mpr zero_le_one) _ _
  have hc := hm.comp (x := 0) (id_jet.fst.prodMk id_jet.snd.fst).toHAt
  have hh := (GJetAt.const (Rinv c)).smul hc
  rw [one_mul] at hh
  exact hh

abbrev gain (_v : View c h) : RepresentativeSequence ℝ := c.R⁻¹ * mag h

include v in
lemma mag_cheap : mag h ≼ 1 := by
  have h : h ≼ 1 := Growth.of_le (v.offset.mono fun i hi =>
    (((c i).norm_le hi).trans (c i).sq_le).trans (le_abs_self _))
  exact h.mag

lemma gain_le_Rinv : v.gain ≼ c.R⁻¹ := by
  have h := (Growth.refl c.R⁻¹).mul v.mag_cheap
  rw [mul_one] at h
  exact h

lemma gain_cheap : v.gain ≼ 1 := v.gain_le_Rinv.trans (Rinv c)

lemma inc_jet : GJetAt .all 2 1 v.inc 0 v.gain := by
  have hj : GJetAt .all 2 1 (fun i (_ : Var) => h i) 0 (mag h) :=
    GJetAt.const (Growth.self_mag h)
  have h := (v.S_jet.snd.bilin_const hj (dotCLM ℝ)).smul (GJetAt.const (Growth.const ez))
  rw [mul_one, one_mul] at h
  exact (GJetAt.const (Growth.refl c.R⁻¹)).smul (hj.add h)

lemma S_tiny : Ev i, ‖v.S i 0‖ ≤ 1 / 2 := by
  have h := Scene.tiny_norm v.tiny (by norm_num : (0 : ℝ) < 1 / 2)
  internal i
  simpa [S] using h.le

lemma start_box' : Ev i, v.startPt i 0 ∈ box (c i).p.w (c i).p.B 7.5 := by
  have hs := v.S_tiny
  internal i
  exact observe_box (c i).hp (c i).ht _ ((norm_fst_le _).trans hs)

lemma segment_mem (t : RepresentativeSequence ℝ) (ht : Ev i, t i ∈ uIcc (0 : ℝ) 1) :
    Ev i, v.base i + c.ax i (v.axis i 0 + t i • v.inc i 0) ∈ (c i).p.dom := by
  have hx := v.start_box'
  have hs := v.S_tiny
  have hh := v.offset
  internal i
  rw [map_add, ← add_assoc, ← v.start_eq, inc, ← warp_apply, smul_comm (t i)]
  have he := point_eq (p := (c i).p) (c i).sc.R_pos.ne' (v.startPt i 0)
  dsimp only [Scene.ax, Scene.R]
  rw [← he]
  apply point_mem (c i).hp (c i).ht hx
  rw [uIcc_of_le zero_le_one] at ht
  apply (norm_segment ht _).trans
  apply (warp_upper ((norm_snd_le _).trans hs) _).trans
  have hl := ((c i).norm_le hh).trans ((c i).hs.sqrt_small (c i).hp.one)
  linarith only [hl]

lemma end_base : Ev i, v.base i + c.ax i (v.axis i 0 + v.inc i 0) ∈ (c i).p.dom := by
  simpa only [Pi.one_apply, one_smul] using
    v.segment_mem 1 (holds_of_all fun _ => right_mem_uIcc)

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : RepresentativeSequence (R3 → X)} {B : RepresentativeSequence ℝ}

lemma at_end (hf : c.Axis f B) :
    GJetAt .all 2 1 (fun i z => f i (v.endPt i z)) 0 B := by
  simp only [v.end_eq]
  exact (hf _ _ v.end_base).comp (f := fun i z => v.axis i z + v.inc i z)
    (v.axis_jet.add (v.inc_jet.weaken v.gain_cheap)).toHAt

/-- A geometric increment over the offset is small (~gain) as a joint jet. -/
lemma difference [CompleteSpace X] (hf : c.Axis f 1) :
    GJetAt .all 2 1 (fun i z => f i (v.startPt i z) - f i (v.endPt i z)) 0 v.gain := by
  have hd := v.axis_jet.toHAt.comp_diff
    (f := fun i y => f i (v.base i + c.ax i y))
    v.inc_jet v.gain_cheap
    (holds_of_all fun _ => one_ne_zero)
    (fun _ _ => Depth.mem_all _)
    (fun t ht => (hf _ _ (v.segment_mem t ht)).toHAt)
  simp only [v.start_eq, v.end_eq]
  simpa only [div_one, one_mul, neg_sub] using hd.neg

end

/-! ### Kernel jet -/

/-- Physical observer minus source -/
def sep (i : ℕ) (z : Var) : R3 :=
  c.F i (v.startPt i z) - c.F i (v.endPt i z)

lemma sep_jet : GJetAt .all 2 1 v.sep 0 v.gain := v.difference c.F_axis

lemma sep_lower : v.gain ≼ (fun i => ‖v.sep i 0‖) := by
  have h : Ev i, ‖h i‖ ≤ c.R i * (40 * c.geom i ^ 4) * ‖v.sep i 0‖ := by
    have hs := v.S_tiny
    have hl := v.start_box'
    have hh := v.offset
    internal i
    exact separation (c i).hp (c i).hs (c i).ht hl
      ((norm_snd_le _).trans hs) ((c i).norm_le hh)
  growth [h, c.geom_cheap]

abbrev r (c : Scene q) (i : ℕ) := (c i).ρ / c.R i

def K (i : ℕ) (z : Var) := kernel (c i).E (r c i) (v.sep i z)

/-- Tail kernel length scale at the center. -/
def length : RepresentativeSequence ℝ := fun i => max ‖v.sep i 0‖ (delta (c i).E (r c i) / 4)

lemma length_eq (i) :
    v.length i = max ‖v.sep i 0‖ (delta (c i).E (c i).ρ / c.R i / 4) := by
  unfold length delta r
  rw [div_mul_eq_mul_div]

lemma length_pos (i) : 0 < v.length i := by
  rw [v.length_eq]
  exact lt_of_lt_of_le
    (div_pos (div_pos (c i).δ_pos (c i).sc.R_pos) (by norm_num)) (le_max_right ..)

lemma gain_length : v.gain ≼ v.length :=
  v.sep_lower.trans (Growth.of_le (holds_of_all fun i => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (le_max_left ..).trans (le_abs_self _)))

lemma length_mass :
    (v.length ^ 3)⁻¹ ≼ c.R ^ 3 * c.mass h := by
  have hl : Ev i, delta (c i).E (c i).ρ / c.R i / 4 ≤ v.length i :=
    holds_of_all fun i => by rw [v.length_eq]; exact le_max_right ..
  unfold Scene.mass Input.mass Input.size
  growth [hl, v.gain_length, c.R_one, holds_of_all fun i => (c i).δ_pos]

lemma kernel_jet [KernelTheory] :
    GJetAt .all 2 v.gain (fun i => kernel (c i).E (r c i))
      (fun i => v.sep i 0) (c.R ^ 3 * c.mass h) := by
  have hr : v.gain ≼ (fun i => v.length i / newtonC) := by
    growth [v.gain_length, holds_of_all fun _ => newtonC_pos]
  have ha := (Growth.const (2 * newtonC)).mul v.length_mass
  rw [one_mul] at ha
  refine GJetAt.of_jetNorm fun k _ => ⟨_, _, hr, ha, holds_of_all fun i => ?_⟩
  have hr' : delta (c i).E (r c i) ≤ r c i :=
    delta_le (div_pos (c i).hs.pos (c i).sc.R_pos)
  have h := (lerayKernel_bound (𝕜 := ℝ)).tail_jetNorm (.inr hr') (v.sep i 0) (k i)
  rw [zero_sub, Real.rpow_neg (le_max_of_le_left (norm_nonneg _)), Real.rpow_natCast] at h
  rw [abs_of_pos (div_pos (v.length_pos i) newtonC_pos)]
  exact h.congr (Eventually.of_forall fun _ => kernel_eq ..)

lemma K_jet [KernelTheory] :
    GJetAt .all 2 1 v.K 0 (c.R ^ 3 * c.mass h) :=
  v.kernel_jet.comp (x := 0) v.sep_jet.toHAt

end View

end jets

/-! ## Evaluation, frame cancellation and integration -/

namespace Scene

variable [Scale] {q : ℕ} (c : Scene q)

/-- Flat observer in the estimate. -/
def obs (i : ℕ) (x : Dom) : R3 :=
  (c i).p.path (c i).t 1 x.2.2 (height (c i).p (c i).t ((c i).g x))

/-- Flat source, at offset h. -/
def src (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) : R3 :=
  finish (c i).p (c i).t (c.obs i x) (h i) (c.param h i x).2

variable {h : RepresentativeSequence R3} (hh : Ev i, h i ∈ (c i).ball)
include hh

/-- Use joint Gevrey jets to evaluate an observer-source expression in the gauge. -/
lemma eval_pair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : RepresentativeSequence (R3 → R3 → X)) {B : RepresentativeSequence ℝ}
    (hf : ∀ v : View c h, GJetAt .all 2 1 (fun i z => f i (v.startPt i z) (v.endPt i z)) 0 B) :
    Soft c.gauge (fun i x => f i (c.obs i x) (c.src h i x)) B := by
  let eval i x (s : ℝ × R3) :=
    let y := (c i).p.path (c i).t 1 x s.1
    f i y (finish (c i).p (c i).t y (h i) s.2)
  have he : SoftEvalData 2 c.d eval B := by
    refine ⟨fun s _ => holds_of_all fun i => ?_, fun x s hs => hf ⟨x, s, hh, hs⟩⟩
    exact ((c i).p.path_per (c i).t 1 (s i).1).post
      (fun y => f i y (finish (c i).p (c i).t y (h i) (s i).2))
  have hd := holds_of_all fun i => (c i).hd
  have hp : Soft c.gauge (c.param h) c.tiny := c.height_soft.prod (c.avg_soft h)
  have H := he.pp c.sep hd q (fun i => (c i).a) (fun i => (c i).b) c.tiny_small hp
  unfold src obs
  simpa only [eval, param] using H

lemma src_mem : Ev i, ∀ x, c.src h i x ∈ (c i).p.dom := hh.mono fun i hi x =>
  (op_mem (c i).hp (c i).hs (c i).ht
    (observe_box (c i).hp (c i).ht x.2.2 ((abs_height ..).trans (by norm_num)))
    ((c i).norm_le hi) ((norm_avg ..).trans (by norm_num))).2

abbrev A₀ (i : ℕ) (x : Dom) := c.A i (c.obs i x)
abbrev A₁ (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) := c.A i (c.src h i x)
abbrev T (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) := transp (c.A₁ h i x).inverse

lemma soft_T : Soft c.gauge (c.T h) c.unit :=
  (c.eval_pair hh (fun i _ y => (c.A i y).inverse) (fun v => v.at_end c.Ainv_axis)).map
    (transpCLM ℝ)

lemma soft_diff : Soft c.gauge (fun i x => c.A₀ i x - c.A₁ h i x) c.R⁻¹ :=
  c.eval_pair hh (fun i x y => c.A i x - c.A i y)
    (fun v => (v.difference c.A_axis).weaken v.gain_le_Rinv)

def m (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) :=
  impulse (c i).p (c i).t (c.src h i x) (c.fetch i x (h i))

def w (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) :=
  vort (c i).p (c i).t (c.src h i x) (c.fetch i x (h i))

lemma impulse_soft : Soft c.gauge (c.m h) (c.μ * (c.unit * c.U)) :=
  ((c.soft_T hh).clm_apply ((c.fetch_soft h).map GS.m)).csmul (Growth.refl c.μ)

lemma vort_soft : Soft c.gauge (c.w h) (c.R * (c.μ * (c.unit * c.U))) := by
  have hA := c.eval_pair hh (fun i _ y => c.A i y) (fun v => v.at_end c.A_sharp)
  exact ((hA.clm_apply ((c.fetch_soft h).map GS.w)).csmul
    (Growth.refl (c.μ / c.k))).mono (by growth)

omit [Scale] hh in
private lemma cross_split (A₀ A₁ : Mat 3 3) (u : R3) (m k : ℝ) (hd : A₁.det = k) :
    (crossCLM ℝ ((m / k) • A₁ u)).comp A₀ =
      (crossCLM ℝ ((m / k) • A₁ u)).comp (A₀ - A₁) +
      m • (transp A₁.inverse).comp (crossCLM ℝ u) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, crossCLM_apply, add_apply, sub_apply, smul_apply]
  rw [inverse_eq_adjug, hd, transp_smul, smul_apply, cross_sub_right, cross_smul_left,
    cross_smul_left, ← cof_cross A₁, cof, div_eq_mul_inv, smul_smul, sub_add_cancel]

local notation "compose" => ContinuousLinearMap.compL ℝ R3 R3 R3

/-- Sharply price the cross product against the observer frame. -/
lemma crossed_soft :
    Soft c.gauge (fun i x => (crossCLM ℝ (c.w h i x)).comp (c.A₀ i x))
      (c.μ * (c.unit * c.U)) := by
  -- Error: observer frame minus source frame
  have he := ((c.vort_soft hh).map (crossCLM ℝ)).bilin (c.soft_diff hh) compose
  -- Main term: cross in the source frame
  have hw := ((c.fetch_soft h).map GS.w).map (crossCLM ℝ)
  have hm := ((c.soft_T hh).bilin hw compose).csmul (Growth.refl c.μ)
  refine ((he.mono ?_).add hm).congr ?_
  · growth
  · refine (c.src_mem hh).mono fun i hi x => Eq.symm ?_
    exact cross_split (c.A₀ i x) (c.A₁ h i x) _ _ _
      ((c i).p.det_col (c i).hp.toIsChart (c i).ht (hi x))

variable [KernelTheory]

def K (h : RepresentativeSequence R3) (i : ℕ) (x : Dom) :=
  kernel (c i).E ((c i).ρ / c.R i) (c.F i (c.obs i x) - c.F i (c.src h i x))

lemma action_soft :
    Soft c.gauge (fun i x => action (c.K h i x) (c.A₀ i x) (c.m h i x) (c.w h i x))
      (c.R ^ 3 * c.mass h * (c.μ * (c.unit * c.U))) := by
  have hk := c.eval_pair hh (fun i x y => kernel (c i).E ((c i).ρ / c.R i)
    (c.F i x - c.F i y)) (fun v => v.K_jet)
  exact (hk.clm_apply (c.impulse_soft hh)).prod (hk.bilin (c.crossed_soft hh) compose)

def density (i : ℕ) (h : R3) (x : Dom) :=
  integrand (c i).p (c i).ρ (c i).E (c i).t ((c i).fn x) x.2.2 h

lemma density_soft :
    Soft c.gauge (fun i => c.density i (h i)) (c.mass h * (c.amp * c.U)) := by
  have ho := ((c.rowAt_soft h).map (EuclideanSpace.proj 2)).mono c.tiny_small.growth
  have hj := ((Soft.const c.gauge (Growth.const (1 : ℝ))).add ho).csmul (Growth.refl (c.R ^ 3)⁻¹)
  have hr := (hj.smul (c.action_soft hh)).csmul (Growth.refl c.b⁻¹)
  refine (hr.mono ?_).congr ?_
  · change _ ≼ c.mass h * ((c.μ * c.unit / c.b) * c.U)
    growth
  · refine holds_of_all fun i x => ?_
    -- Definitional; unfold explicitly for performance.
    simp only [density, integrand, K, m, w, A₀, A, F, src, param, obs, rowAt, fetch, Input.fn,
      R, b, Pi.inv_apply, Pi.pow_apply, Window.span, smul_eq_mul, Prod.mk.eta,
      show ∀ v : R3, EuclideanSpace.proj 2 v = v 2 from fun _ => rfl]

omit hh

lemma soft :
    Soft c.gauge (fun i => (c i).out) (c.amp * c.U) := by
  have hm : (fun i => ∫ h in (c i).ball, (c i).mass h * (c.amp * c.U) i) ≼ c.amp * c.U := by
    simp only [integral_mul_const]
    simpa only [one_mul] using! c.mass_cheap.mul (Growth.refl (c.amp * c.U))
  refine Soft.mono ?_ hm
  exact Soft.integral (a := fun i h => (c i).mass h * (c.amp * c.U) i)
    (f := c.density)
    (holds_of_all fun _ => ae_restrict_mem measurableSet_closedBall)
    (fun _ hh => c.density_soft hh)
    (holds_of_all fun i x => integrable_integrand (c i).hp (c i).hs (c i).ht
      ((c i).cont x.1 x.2.1) x.2.2)
    (holds_of_all fun i => (c i).mass_int.integrable.mul_const _)
    (holds_of_all fun i => Eventually.of_forall fun h =>
      mul_nonneg ((c i).mass_pos h).le (mul_nonneg (c i).amp_pos.le (c i).bound.nonneg))

lemma good : Ev i, (c i).Good := by
  obtain ⟨B, hB, h⟩ := c.soft
  have he : Ev i, B i ≤ (c i).N * c.amp i * c.U i := by
    growth [hB, c.large, holds_of_all c.N_pos, holds_of_all fun i => (c i).amp_pos,
      holds_of_all fun i => (c i).bound.nonneg]
  internal i
  exact h.mono he

end Scene

/-! ## Extraction and assembly -/

theorem gauge_bound [KernelTheory] (q : ℕ) :
    ∃ C : ℕ, ∀ i : Input q, i.Z ^ C ≤ i.N → i.Good := by
  have two : ∀ i : Input q, True → 2 ≤ i.Z := fun i _ => i.hs.two.trans i.hE
  have e := polynomial Input.Z Input.N (Q := Input.Good) two
  obtain ⟨C, hC⟩ := e (by
    intro _ data _ cheap hceil
    have h0 : (1 : RepresentativeSequence ℝ) ≺ scalePower 1 := by
      rw [← scalePower_zero]
      exact smaller_scalePower zero_lt_one
    let c : Scene q :=
      ⟨data, cheap, h0.trans_growth (ceil_growth hceil).2, fun i => (hceil i).1⟩
    exact c.good)
  exact ⟨C, fun i hi => hC i hi trivial⟩

end VorticityPreparation.VortexLayer.Near

end

end OAI.MathematicalPhysics.NavierStokes
