module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# The steering meters on a spherical stage

Defines the charts and normalizations used in the two readouts.
Verifies their relation to spherical panels and proves their calculus properties.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open _root_.Set _root_.Filter
open _root_.Matrix hiding mul_inv_rev mul_assoc mul_one one_mul
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl

/-- I horizon at y=c. -/
def meterI (S : Stage) : Meter :=
  ⟨1, S.c, 0.1, 1, S.bI, S.shot.κ⟩

/-- E horizon at x=0. -/
def meterE (S : Stage) : Meter :=
  ⟨-1, 0, 0.17, -35 * S.b, S.bE, 0⟩

namespace Meter

variable (m : Meter) (g : V 4 → Mat 4 4)

/-! ## Normalized frame algebra -/

/-- Vector with product spacetime components s, y and angular component u. -/
def vector (θ : V 3) (x s y : ℝ) (u : V 3) : V 4 :=
  tx (m.orient * (s + 0.01 * y))
     (m.toR x • u + (m.gain⁻¹ * y) • θ)

/-- Expression T in the panel frame. -/
structure Express (x : ℝ) (T : SO → Mat 4 4) : Prop where
  sign : m.orient * m.orient = 1
  eqn (f : SO) (s y : ℝ) (u : V 2) (s' y' : ℝ) (u' : V 2) :
    bil (m.G g (SO.ang f) x)
      (m.vector (SO.ang f) x s y (SO.up f *ᵥ u))
      (m.vector (SO.ang f) x s' y' (SO.up f *ᵥ u')) =
    bil (T f) (pack4 s y u) (pack4 s' y' u')

theorem bil_time (A : Mat 4 4) (t s : ℝ) (u : V 3) :
    bil A (tx t 0) (tx s u) = t * (A 0 0 * s + sp (A 0) ⬝ᵥ u) := by
  simp [bil, dotProduct, Fin.sum_univ_succ, mulVec, sp]

theorem dot_drift {θ : V 3} (h : rad θ = 1) (x : ℝ) : θ ⬝ᵥ m.drift g θ x = 0 := by
  rw [drift, dotProduct_smul, dot_project h, smul_zero]

theorem timeRow (hm : m.orient * m.orient = 1) {θ u : V 3} (hu : θ ⬝ᵥ u = 0)
    (x s y : ℝ) :
    bil (m.G g θ x) (tx m.orient 0) (m.vector θ x s y u) =
      2 * m.value g θ x * s + (m.radial g θ x + 0.02 * m.value g θ x) * y +
      m.drift g θ x ⬝ᵥ u := by
  rw [vector, bil_time, dotProduct_add, dotProduct_smul, dotProduct_smul,
    radial, drift, project, smul_dotProduct, sub_dotProduct, smul_dotProduct, hu]
  simp only [value, smul_eq_mul, div_eq_mul_inv]
  linear_combination ((m.G g θ x) 0 0 * (s + 0.01 * y)) * hm

theorem tangential {θ u : V 3} (hu : θ ⬝ᵥ u = 0) (x : ℝ) :
    bil (m.G g θ x) (tx m.orient 0) (tx 0 (m.toR x • u)) =
      m.drift g θ x ⬝ᵥ u := by
  rw [bil_time, mul_zero, zero_add, dotProduct_smul,
    drift, project, smul_dotProduct, sub_dotProduct, smul_dotProduct, hu]
  simp only [smul_eq_mul]
  ring

namespace Express

variable {m g} {x : ℝ} {T : SO → Mat 4 4} (h : m.Express g x T)
include h

theorem row (f : SO) (s y : ℝ) (u : V 2) :
    2 * m.value g (SO.ang f) x * s +
    (m.radial g (SO.ang f) x + 0.02 * m.value g (SO.ang f) x) * y +
    m.drift g (SO.ang f) x ⬝ᵥ (SO.up f *ᵥ u) =
    bil (T f) (pack4 1 0 0) (pack4 s y u) := by
  rw [← h.eqn, ← timeRow _ _ h.sign (SO.ang_dot_up ..), mulVec_zero]
  simp [vector]

theorem value_eq (f : SO) : m.value g (SO.ang f) x = T f 0 0 / 2 := by
  have e := h.row f 1 0 0
  simp [bil, pack4, dotProduct, mulVec, Fin.sum_univ_succ] at e
  rarith [e]

theorem radial_eq (f : SO) : m.radial g (SO.ang f) x +
    0.02 * m.value g (SO.ang f) x = T f 0 1 := by
  simpa [bil, pack4, dotProduct, mulVec, Fin.sum_univ_succ] using h.row f 0 1 0

theorem drift_eq (f : SO) (i : Fin 2) :
    ((SO.up f)ᵀ *ᵥ m.drift g (SO.ang f) x) i = T f 0 i.succ.succ := by
  have e := h.row f 0 0 (Pi.single i 1)
  rw [mul_zero, mul_zero, add_zero, zero_add, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_single, mul_one] at e
  fin_cases i <;> simpa [bil, pack4, dotProduct, mulVec, Fin.sum_univ_succ] using e

end Express

/-- The exact normalized round expression. -/
def Round (x q : ℝ) := m.Express g x (fun _ => baseMat q)

namespace Round

variable {m g} {x q : ℝ} (h : m.Round g x q) {θ : V 3} (ht : rad θ = 1)
include h ht

theorem value : m.value g θ x = q := by
  obtain ⟨f, rfl⟩ := SO.exists_ang ht
  rw [Express.value_eq h]
  exact show 2 * q / 2 = q by ring

theorem radial : m.radial g θ x = -1 - 0.02 * q := by
  obtain ⟨f, rfl⟩ := SO.exists_ang ht
  rw [eq_sub_iff_add_eq, ← h.value ht]
  exact Express.radial_eq h f

theorem drift : m.drift g θ x = 0 := by
  obtain ⟨f, rfl⟩ := SO.exists_ang ht
  have e : (SO.up f)ᵀ *ᵥ m.drift g (SO.ang f) x = 0 := by
    funext i
    rw [Express.drift_eq h]
    fin_cases i <;> rfl
  rw [← SO.up_down _ (m.dot_drift g ht _), e, mulVec_zero]

theorem formula {u u' : V 3} (hu : θ ⬝ᵥ u = 0) (hu' : θ ⬝ᵥ u' = 0)
    (s y s' y' : ℝ) :
    bil (m.G g θ x) (m.vector θ x s y u) (m.vector θ x s' y' u') =
      2 * q * s * s' - s*y' - y*s' + u ⬝ᵥ u' := by
  obtain ⟨f, rfl⟩ := SO.exists_ang ht
  have e := Express.eqn h f s y ((SO.up f)ᵀ *ᵥ u) s' y' ((SO.up f)ᵀ *ᵥ u')
  rw [SO.up_down _ hu, SO.up_down _ hu', bil_baseMat, mulVec_transpose _ u,
    ← dotProduct_mulVec, SO.up_down _ hu'] at e
  exact e

end Round

/-! ## Passage to chamber -/

/-- Portal radius, tilt and radial normalizations fit the meter. -/
structure Fit (p : Portal) (x : ℝ) : Prop where
  good : p.GoodAt 1 x
  sign : p.σ = m.orient
  tilt : deriv p.lag x = 0.01
  radius : p.radius x = m.toR x
  slope : deriv p.radius x = m.gain⁻¹
  pos : 0 < m.N x

variable {m g}

theorem Fit.expr {p : Portal} {x : ℝ} (h : m.Fit p x)
    (hs : ∀ t v, g (tx t v) = g (tx 0 v)) :
    m.Express g x (fun f => (m.N x)⁻¹ • p.panel.read g (0, x) f) := by
  refine ⟨by rw [← h.sign]; exact h.good.sign, ?_⟩
  intro f s y u s' y' u'
  rw [Panel.read, G, smul_bil, smul_bil, bil_pull, h.good.frame_mulVec, h.good.frame_mulVec]
  change _ = _ * bil (g (tx _ (p.radius x • SO.ang f))) _ _
  conv_rhs => rw [hs]
  simp only [h.sign, h.tilt, h.radius, h.slope, vector]

theorem hasDerivAt_toR (m : Meter) (x) : HasDerivAt m.toR m.gain⁻¹ x := by
  unfold toR
  simpa only [one_div] using ((((hasDerivAt_id' x).sub_const m.x0).div_const m.gain).const_add m.r0)

theorem fit_near {p : Portal} {y : ℝ} (d : ℝ) (hs : p.σ = m.orient)
    (hr : p.radius =ᶠ[𝓝 y] m.toR)
    (hl : p.lag =ᶠ[𝓝 y] fun x => d + 0.01 * (x - m.x0)) :
    ∀ᶠ x in 𝓝 y, p.GoodAt 1 x → 0 < m.N x → m.Fit p x := by
  filter_upwards [hr.eventually_nhds, hl.eventually_nhds] with x hr hl G hx
  refine ⟨G, hs, ?_, hr.self_of_nhds, ?_, hx⟩
  · exact (((((hasDerivAt_id' x).sub_const _).const_mul _).const_add _).congr_of_eventuallyEq
      hl).deriv.trans (mul_one _)
  · exact ((m.hasDerivAt_toR x).congr_of_eventuallyEq hr).deriv

theorem Fit.round {p : Portal} {x q : ℝ} (h : m.Fit p x)
    (hs : ∀ t v, g (tx t v) = g (tx 0 v))
    (he : ∀ f, FrameEq (g (p.panel.atFrame (0, x) f)) (p.panel.frame (0, x) f) q (m.N x)) :
    m.Round g x q := by
  unfold Round
  convert h.expr hs using 1
  funext f
  rw [Panel.read, (he f).eqn, inv_smul_smul₀ h.pos.ne']

end Meter

def Homogeneous (h : Fabric) := ∀ ⦃a : ℝ⦄, 0 < a → ∀ x, h (a • x) = h x

theorem steady_back {h : Fabric} (hh : Homogeneous h) (c : Ch)
    (t : ℝ) (v : V 3) : back c h (tx t v) = back c h (tx 0 v) := by
  simpa only [← tx_add, zero_add, add_zero, hh (Real.exp_pos _)]
    using back_shift c h (tx 0 v) t

variable {n : ℕ} {S : Stage}

theorem edgeE (h : S.Dry) : 0 < S.Y - S.c := by rarith [h.length_large]

private theorem fitI (H : S.SetUp n) :
    ∀ᶠ x in 𝓝 S.c, x < S.Y - S.h ∧ (meterI S).Fit S.i x := by
  have hr : S.i.radius =ᶠ[𝓝 S.c] (meterI S).toR := by
    filter_upwards [H.radius_near_c] with x hx
    simp [Meter.toR, meterI, Stage.i_radius, hx]
  filter_upwards [Meter.fit_near (m := meterI S) _ rfl hr H.lagI_near_c,
    gt_mem_nhds H.double.c_lt] with x h hx
  exact ⟨hx, h (H.ok_i hx) (H.bI_pos hx)⟩

private theorem smallE (H : S.Dry) : |(0:ℝ)| < 0.8*S.b := by
  rw [abs_zero]; darith [H.b_pos]

private theorem fitE (H : S.SetUp n) {y : ℝ} (hy : |y| < 0.8*S.b) :
    ∀ᶠ x in 𝓝 y, x < S.Y - S.c ∧ (meterE S).Fit S.e x := by
  have hs : ∀ᶠ x in 𝓝 y, |x| < 0.8*S.b := continuousAt_id.abs.eventually (gt_mem_nhds hy)
  have hr : S.e.radius =ᶠ[𝓝 y] (meterE S).toR := by
    filter_upwards [hs] with x hx
    simp [Meter.toR, meterE, H.radius_neck hx, neg_mul, div_neg, sub_eq_add_neg]
  have hl : S.e.lag =ᶠ[𝓝 y] fun x => 0 + 0.01 * (x - 0) := by
    filter_upwards [hs] with x hx
    rw [Stage.e_lag, H.lagE_near hx, sub_zero, zero_add]
  filter_upwards [Meter.fit_near (m := meterE S) _ rfl hr hl, hs] with x h xs
  have hx : x < S.Y - S.c := by darith [H.length_large, H.b_lt, (abs_lt.mp xs).2]
  exact ⟨hx, h (H.ok_e hx) (H.bE_pos hx)⟩

theorem exprI (H : S.SetUp n) {h : Fabric} (hh : Homogeneous h) :
    ∀ᶠ x in 𝓝 S.c, (meterI S).Express (gi h) x
      (fun f => (S.aI (0, x))⁻¹ • S.I.read (met h) (0, x) f) := by
  filter_upwards [fitI H] with x hx
  convert hx.2.expr (steady_back hh .i) using 1
  funext f
  rw [H.readI hx.1, ← S.bI_eq, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  rfl

theorem exprE (H : S.SetUp n) {h : Fabric} (hh : Homogeneous h) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (meterE S).Express (ge h) x
      (fun f => (S.aE (0, x))⁻¹ • S.E.read (met h) (0, x) f) := by
  filter_upwards [fitE H (smallE H.toDry)] with x hx
  convert hx.2.expr (steady_back hh .e) using 1
  funext f
  rw [H.readE hx.1, ← S.bE_eq, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  rfl

theorem round_nearI (H : S.Valid n) :
    ∀ᶠ x in 𝓝 S.c, (meterI S).Round (gi S.g) x (S.qI x) := by
  filter_upwards [fitI H.toSetUp] with x hx
  exact hx.2.round (steady_back (fun {_} ha => H.css ha) .i) (H.eq_i hx.1)

theorem roundE (H : S.Valid n) {x : ℝ} (xs : |x| < 0.8*S.b) :
    (meterE S).Round (ge S.g) x (S.qE x) := by
  have hx := (fitE H.toSetUp xs).self_of_nhds
  have hr : S.e.radius x ≤ 0.3 := by
    refine (H.true_range ?_).le.trans (by norm_num)
    darith [H.b_pos, (abs_lt.mp xs).1]
  refine hx.2.round (steady_back (fun {_} ha => H.css ha) .e) fun f => ?_
  have e := H.eq_e (t := (0, x)) hx.1 f
  rw [H.no_frostE hr, mul_one] at e
  exact e

theorem round_nearE (H : S.Valid n) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (meterE S).Round (ge S.g) x (S.qE x) :=
  (continuousAt_id.abs.eventually (gt_mem_nhds (smallE H.toDry))).mono
    (fun _ hx => roundE H hx)

theorem readE (H : S.Valid n) {θ : V 3} (ht : rad θ = 1) :
    (meterE S).read (ge S.g) θ = (S.m, 0, 0) := by
  have h := (round_nearE H).self_of_nhds
  have e : (meterE S).value (ge S.g) θ =ᶠ[𝓝 0] S.qE :=
    (round_nearE H).mono fun _ h => h.value ht
  rw [Meter.read, Meter.slope, show (meterE S).x0 = 0 from rfl, h.value ht, H.qE_zero, e.deriv_eq,
    H.dqE_zero, show (meterE S).k = 0 from rfl, zero_mul, add_zero, h.drift ht]

/-! ## Smoothness and linearity -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : P}

def ChamberAt (n : ℕ) (g : P → V 4 → Mat 4 4) (p : P) :=
  ∀ x, ContDiffAt ℝ n (fun z => g z.1 z.2) (p, x)

variable {g : P → V 4 → Mat 4 4} {j : ℕ}

theorem ChamberAt.of_le (h : ChamberAt n g p) (le : j ≤ n) : ChamberAt j g p :=
  fun _ => (h _).of_le (Nat.cast_le.mpr le)

theorem ChamberAt.comp {a : Q → P} {b : Q}
    (h : ChamberAt n g (a b)) (ha : ContDiffAt ℝ n a b) :
    ChamberAt n (fun z => g (a z)) b :=
  fun _ => cdFamily ha (h _)

theorem chamberAt_back {f : P → Fabric}
    (h : ∀ x, x ≠ 0 → ContDiffAt ℝ n (fun z => f z.1 z.2) (p, x)) (c : Ch) :
    ChamberAt n (fun a => back c (f a)) p := by
  intro x
  have hg : ContDiffAt ℝ n (fun z => met (f z.1) (place c z.2)) (p, x) :=
    EAlg.mat.contDiff.comp_contDiffAt _ ((h _ (place_ne c x)).comp (p, x)
      (contDiffAt_fst.prodMk
        (((contDiff_place c).of_le (Stage.nat_le_top _)).comp_contDiffAt _ contDiffAt_snd)))
  have hf : ContDiffAt ℝ n (fun z => frame c z.2) (p, x) :=
    ((contDiff_frame c).of_le (Stage.nat_le_top _)).comp_contDiffAt _ contDiffAt_snd
  exact (hf.matrix_transpose.matrix_mul hg).matrix_mul hf

namespace Meter

structure ReadyAt (n : ℕ) (m : P → Meter) (p : P) (x : ℝ) : Prop where
  orient : ContDiffAt ℝ n (fun a => (m a).orient) p
  x0 : ContDiffAt ℝ n (fun a => (m a).x0) p
  r0 : ContDiffAt ℝ n (fun a => (m a).r0) p
  gain : ContDiffAt ℝ n (fun a => (m a).gain) p
  N : ContDiffAt ℝ n (fun z => (m z.1).N z.2) (p, x)
  k : ContDiffAt ℝ n (fun a => (m a).k) p
  gain_ne : (m p).gain ≠ 0
  pos : 0 < (m p).N x

abbrev Ready (n : ℕ) (m : P → Meter) (p : P) := ReadyAt n m p (m p).x0

namespace ReadyAt

variable {m : P → Meter} {x : ℝ}

theorem of_le (h : ReadyAt n m p x) (le : j ≤ n) : ReadyAt j m p x :=
  let e := Nat.cast_le (α := ℕ∞ω) |>.mpr le
  ⟨h.orient.of_le e, h.x0.of_le e, h.r0.of_le e, h.gain.of_le e,
    h.N.of_le e, h.k.of_le e, h.gain_ne, h.pos⟩

theorem comp {a : Q → P} {b : Q} (h : ReadyAt n m (a b) x)
    (ha : ContDiffAt ℝ n a b) : ReadyAt n (fun z => m (a z)) b x :=
  ⟨h.orient.comp b ha, h.x0.comp b ha, h.r0.comp b ha, h.gain.comp b ha,
    cdFamily ha h.N, h.k.comp b ha, h.gain_ne, h.pos⟩

theorem eventually (h : ReadyAt n m p x) :
    ∀ᶠ z in 𝓝 (p, x), ReadyAt n m z.1 z.2 := by
  have L : (n : ℕ∞ω) ≠ ∞ := by simp
  have hp := continuous_fst.tendsto (p, x)
  filter_upwards [hp.eventually (h.orient.eventually L),
    hp.eventually (h.x0.eventually L), hp.eventually (h.r0.eventually L),
    hp.eventually (h.gain.eventually L), h.N.eventually L,
    hp.eventually (h.k.eventually L),
    hp.eventually (h.gain.continuousAt.eventually_ne h.gain_ne),
    h.N.continuousAt.eventually (lt_mem_nhds h.pos)] with _ h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

section
variable {t : P → V 3} {r : P → ℝ}
    (h : ReadyAt n m p (r p)) (hg : ChamberAt n g p)
    (ht : ContDiffAt ℝ n t p) (hr : ContDiffAt ℝ n r p)
include h hr

theorem toR : ContDiffAt ℝ n (fun a => (m a).toR (r a)) p :=
  h.r0.add ((hr.sub h.x0).div h.gain h.gain_ne)

include hg ht

theorem G : ContDiffAt ℝ n (fun a => (m a).G (g a) (t a) (r a)) p := by
  have e : ContDiffAt ℝ n (fun a => (m a).N (r a)) p :=
    h.N.comp (f := fun z => (z, r z)) p (contDiffAt_id.prodMk hr)
  refine (e.inv h.pos.ne').smul ?_
  exact (hg _).comp p (contDiffAt_id.prodMk (contDiffAt_const.tx ((h.toR hr).smul ht)))

theorem value : ContDiffAt ℝ n (fun a => (m a).value (g a) (t a) (r a)) p :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp (h.G hg ht hr) 0) 0).div_const _

theorem radial : ContDiffAt ℝ n (fun a => (m a).radial (g a) (t a) (r a)) p :=
  (h.orient.mul ((contDiffAt_pi.mp (h.G hg ht hr) 0).sp.dotProduct ht)).div h.gain h.gain_ne

theorem drift : ContDiffAt ℝ n (fun a => (m a).drift (g a) (t a) (r a)) p :=
  let e := (contDiffAt_pi.mp (h.G hg ht hr) 0).sp
  (h.orient.mul (h.toR hr)).smul (e.sub ((ht.dotProduct e).smul ht))

theorem dx (le : j+1 ≤ n) :
    ContDiffAt ℝ j (fun a => deriv ((m a).value (g a) (t a)) (r a)) p := by
  have e : ContDiffAt ℝ n (fun z => (m z.1).value (g z.1) (t z.1) z.2) (p, r p) :=
    (h.comp (a := Prod.fst) contDiffAt_fst).value
      (hg.comp contDiffAt_fst) (ht.comp _ contDiffAt_fst) contDiffAt_snd
  exact (ContDiffAt.fderiv (f := fun a => (m a).value (g a) (t a)) e
    (m := j) (g := r) (hr.of_le (Nat.cast_le.mpr (by omega)))
     (by exact_mod_cast le)).clm_apply contDiffAt_const

theorem slope (le : j+1 ≤ n) :
    ContDiffAt ℝ j (fun a => (m a).slope (g a) (t a) (r a)) p := by
  have l : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr (by omega)
  exact (h.dx hg ht hr le).add
    ((h.k.mul ((h.radial hg ht hr).add (contDiffAt_const.mul (h.value hg ht hr)))).of_le l)
end

theorem read {t : P → V 3} (h : Ready n m p) (hg : ChamberAt n g p)
    (ht : ContDiffAt ℝ n t p) (le : j+1 ≤ n) :
    ContDiffAt ℝ j (fun a => (m a).read (g a) (t a)) p := by
  have l : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr (by omega)
  exact ((h.value hg ht h.x0).of_le l).prodMk
    ((h.slope hg ht h.x0 le).prodMk ((h.drift hg ht h.x0).of_le l))

end ReadyAt

section
variable (m : Meter) (a b : V 4 → Mat 4 4)

theorem value_add (θ : V 3) : m.value (a+b) θ = m.value a θ + m.value b θ := by
  funext x
  simp only [value, G, Pi.add_apply, smul_add, Matrix.add_apply, add_div]

theorem value_smul (r : ℝ) (θ : V 3) : m.value (r • a) θ = r • m.value a θ := by
  funext x
  simp only [value, G, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem radial_add (θ : V 3) (x : ℝ) :
    m.radial (a+b) θ x = m.radial a θ x + m.radial b θ x := by
  rw [radial, G, Pi.add_apply, smul_add]
  change m.orient * (sp (m.G a θ x 0 + m.G b θ x 0) ⬝ᵥ θ) / _ = _
  rw [sp_add, add_dotProduct, mul_add, add_div]
  rfl

theorem radial_smul (r : ℝ) (θ : V 3) (x : ℝ) :
    m.radial (r • a) θ x = r * m.radial a θ x := by
  rw [radial, G, Pi.smul_apply, smul_comm _ r]
  change m.orient * (sp (r • m.G a θ x 0) ⬝ᵥ θ) / _ = _
  rw [sp_smul, smul_dotProduct, smul_eq_mul, radial]
  ring

theorem drift_add (θ : V 3) (x : ℝ) :
    m.drift (a+b) θ x = m.drift a θ x + m.drift b θ x := by
  rw [drift, G, Pi.add_apply, smul_add]
  change _ • project θ (sp (m.G a θ x 0 + m.G b θ x 0)) = _
  rw [sp_add, drift, drift, ← smul_add]
  congr 1
  rw [project, dotProduct_add, add_smul, project, project]
  abel

theorem drift_smul (r : ℝ) (θ : V 3) (x : ℝ) :
    m.drift (r • a) θ x = r • m.drift a θ x := by
  rw [drift, G, Pi.smul_apply, smul_comm _ r]
  change _ • project θ (sp (r • m.G a θ x 0)) = _
  rw [sp_smul, drift, smul_comm r (_ * _), project, dotProduct_smul, smul_eq_mul,
    mul_smul r, ← smul_sub, project]

variable {m a b}

def Readable (m : Meter) (a : V 4 → Mat 4 4) :=
  ∀ θ, DifferentiableAt ℝ (m.value a θ) m.x0

theorem read_add (ha : m.Readable a) (hb : m.Readable b) (θ : V 3) :
    m.read (a+b) θ = m.read a θ + m.read b θ := by
  unfold read slope
  rw [value_add, Pi.add_apply, deriv_add (ha θ) (hb θ), radial_add, drift_add]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [Prod.snd_add, Prod.fst_add]
  ring

theorem read_smul (m : Meter) (a : V 4 → Mat 4 4) (r : ℝ) (θ : V 3) :
    m.read (r • a) θ = r • m.read a θ := by
  unfold read slope
  rw [value_smul, Pi.smul_apply, deriv_const_smul_field, radial_smul, drift_smul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  ring

theorem read_zero (m : Meter) (θ : V 3) : m.read 0 θ = 0 := by
  simpa only [zero_smul] using m.read_smul 0 (0 : ℝ) θ

theorem Readable.add (ha : m.Readable a) (hb : m.Readable b) : m.Readable (a+b) :=
  fun θ => by rw [value_add]; exact (ha θ).add (hb θ)

theorem Readable.smul (ha : m.Readable a) (r : ℝ) : m.Readable (r • a) :=
  fun θ => by rw [value_smul]; exact (ha θ).const_smul r

end

theorem ReadyAt.readable {m : P → Meter} (h : Ready n m p) (hg : ChamberAt n g p)
    (hn : 1 ≤ n) :
    (m p).Readable (g p) := by
  intro θ
  let e := h.comp (a := fun _ : ℝ => p) (b := (m p).x0) contDiffAt_const
  exact (e.value (hg.comp contDiffAt_const) contDiffAt_const contDiffAt_id).differentiableAt
    (by exact_mod_cast (show n ≠ 0 by omega))

end Meter

theorem readyI {F : P → Stage} (h : Stage.SoftAt n F p) (hd : (F p).Dry) :
    Meter.Ready n (fun a => meterI (F a)) p :=
  ⟨contDiffAt_const, h.c, contDiffAt_const, contDiffAt_const,
    h.bI hd hd.double.c_lt, h.κ hd, one_ne_zero, hd.bI_pos hd.double.c_lt⟩

theorem readyE {F : P → Stage} (h : Stage.SoftAt n F p) (hd : (F p).Dry) :
    Meter.Ready n (fun a => meterE (F a)) p :=
  ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const.mul h.b,
    h.bE hd (edgeE hd), contDiffAt_const, mul_ne_zero (by norm_num) hd.b_pos.ne',
    hd.bE_pos (edgeE hd)⟩

/-- Exact E value when fixing the normalization while varying shot. -/
theorem fixed_valueE {U : Stage} (h : S.Valid n) {θ : V 3} (ht : rad θ = 1) :
    (meterE U).value (ge S.g) θ 0 = S.m * (S.bE 0 / U.bE 0) := by
  have e := (round_nearE h).self_of_nhds.value ht
  rw [← h.qE_zero, ← e]
  simp only [meterE, Meter.value, Meter.G, Meter.toR, sub_zero, zero_div, add_zero,
    Matrix.smul_apply, smul_eq_mul]
  set Z := ge S.g _ 0 0
  have ep := inv_mul_cancel₀ (h.bE_pos (edgeE h.toDry)).ne'
  rw [div_eq_mul_inv (S.bE _)]
  linear_combination (-Z/2 * (U.bE 0)⁻¹) * ep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
