module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.State

/-!
# Band moments, reversal and uniqueness

Continue `State`:
* fields ρ, τ = e R² times the two packet squares, with integrals A, B.
* moment identities, `Ok.D`, `Ok.C`, `Ok.J`, ...
* constraint identities.
* low-rate regularity, with local bound on ‖b‖/|q|.
* chart reversal.
* uniqueness in the regular band problem and after a first horizon.

Compare the changes of variables and equations in V C5; here R follows
the CLK notation, ρ and τ include R².
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

open Radial

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/-! ## Band coefficients -/

def stretch (q e : ℝ) := disc q e / e
def cc (q e : ℝ) := (e * disc q e)⁻¹
def dd (q e : ℝ) := cc q e / plus q e ^ 2

variable {q e : ℝ}

lemma stretch_pos (hq : q ∈ zone) (he : e ∈ band.S) : 0 < stretch q e :=
  div_pos (disc_b hq he) (band_pos he)

lemma cc_pos (hq : q ∈ zone) (he : e ∈ band.S) : 0 < cc q e :=
  inv_pos.mpr (mul_pos (band_pos he) (disc_b hq he))

lemma dd_pos (hq : q ∈ zone) (he : e ∈ band.S) : 0 < dd q e :=
  div_pos (cc_pos hq he) (pow_pos (plus_b q he) _)

lemma stretch_sq (hq : q ∈ zone) (he : e ∈ band.S) :
    stretch q e ^ 2 = 1 + 2*q / e^2 := by
  rw [stretch, div_pow, disc_sq (gap hq he).le]
  field_simp [(band_pos he).ne']

lemma stretch_cc (hq : q ∈ zone) (he : e ∈ band.S) :
    stretch q e * cc q e = (e^2)⁻¹ := by
  unfold stretch cc
  field_simp [(band_pos he).ne', (disc_b hq he).ne']

lemma stretch_split (hq : q ∈ zone) (he : e ∈ band.S) :
    stretch q e - (stretch q e)⁻¹ = 2*q*cc q e := by
  unfold stretch cc
  field_simp [(band_pos he).ne', (disc_b hq he).ne']
  rarith [disc_sq (gap hq he).le]

lemma stretch_mult (hq : q ∈ zone) (he : e ∈ band.S) :
    (stretch q e)⁻¹ = 1 - 2*q*mult q e := by
  unfold stretch mult
  field_simp [(band_pos he).ne', (disc_b hq he).ne', (plus_b q he).ne']
  unfold plus
  rarith [disc_sq (gap hq he).le]

lemma minus_dd (hq : q ∈ zone) (he : e ∈ band.S) :
    cc q e * minus q e ^ 2 / 4 = q^2 * dd q e := by
  rw [minus_eq (band_pos he) (gap hq he).le]
  unfold dd
  field_simp [(plus_b q he).ne']
  rarith

lemma plus_dd (hq : q ∈ zone) (he : e ∈ band.S) :
    cc q e * plus q e ^ 2 / 4 = 1 + q^2 * dd q e := by
  rw [← minus_dd hq he]
  unfold plus minus cc
  field_simp [(band_pos he).ne', (disc_b hq he).ne']
  rarith

lemma cc_minus (hq : q ∈ zone) (he : e ∈ band.S) (hn : q ≠ 0) :
    cc q e / minus q e ^ 2 = dd q e + (q^2)⁻¹ := by
  rw [minus_eq (band_pos he) (gap hq he).le]
  field_simp [(plus_b q he).ne']
  rarith [plus_dd hq he]

lemma stretch_dd (hq : q ∈ zone) (he : e ∈ band.S) :
    stretch q e = 1 + q * cc q e + 2*(q^2 * dd q e) := by
  rw [← minus_dd hq he]
  unfold stretch cc minus
  field_simp [(band_pos he).ne', (disc_b hq he).ne']
  rarith [disc_sq (gap hq he).le]

/-- Smooth coefficient of two real variables, near zone × band. -/
def Coeff (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ {q e : ℝ}, q ∈ zone → e ∈ band.S → ContDiffAt ℝ ∞ (Function.uncurry f) (q,e)

lemma Coeff.eval {f : ℝ → ℝ → ℝ} (hf : Coeff f) (hq : q ∈ zone) (e : band.S) :
    band.pull (f q) e = f q e :=
  band.pull_eval (fun _ he => ((hf hq he).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) e

lemma Coeff.cd {f : ℝ → ℝ → ℝ} (hf : Coeff f) (hq : q ∈ zone) :
    ContDiffAt ℝ n (fun x => band.pull (f x)) q :=
  band.pull_cd (g := Function.uncurry f) (fun e => (hf hq e.property).of_le (WithTop.coe_le_coe.2 le_top))

lemma stretch_coeff : Coeff stretch :=
  fun hq he =>
    (contDiffAt_disc contDiffAt_fst contDiffAt_snd (gap hq he)).div contDiffAt_snd (band_pos he).ne'

lemma cc_coeff : Coeff cc :=
  fun hq he =>
    (contDiffAt_snd.mul (contDiffAt_disc contDiffAt_fst contDiffAt_snd (gap hq he))).inv
      (mul_pos (band_pos he) (disc_b hq he)).ne'

lemma dd_coeff : Coeff dd :=
  fun {q _} hq he =>
    (cc_coeff hq he).div ((contDiffAt_plus contDiffAt_fst contDiffAt_snd (gap hq he)).pow _)
      (pow_pos (plus_b q he) _).ne'

/-! ## Density packets and totals -/

def dens (r : ℝ) (a : Packet) : Packet :=
  Real.exp r ^ 2 • (band.arg * a ^ 2)

def mass (r : ℝ) (a : Packet) := band.int (dens r a)

variable (r : ℝ) (a : Packet)

lemma dens_eval (e : band.S) :
    dens r a e = e.1 * Real.exp r ^ 2 * a e ^ 2 := by
  simp only [dens,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul]
  change _ * (e.1 * _) = _
  rarith

lemma dens_nn (e : band.S) : 0 ≤ dens r a e := by
  rw [dens_eval]; have := band_pos e.property; positivity

lemma dens_pos (e : band.S) : 0 < dens r a e ↔ a e ≠ 0 := by
  rw [dens_eval, mul_pos_iff_of_pos_left, sq_pos_iff]
  exact mul_pos (band_pos e.property) (by positivity)

lemma mass_nn : 0 ≤ mass r a := band.int_nn (dens_nn r a)

@[simp] lemma dens_zero : dens r 0 = 0 := by simp [dens]

@[simp] lemma mass_zero : mass r 0 = 0 := by simp [mass]

lemma mass_pos : 0 < mass r a ↔ a ≠ 0 := by
  refine ⟨fun h hz => ?_,fun ha => ?_⟩
  · simp [hz] at h
  · obtain ⟨e,he⟩ : ∃ e, a e ≠ 0 := not_forall.mp fun h => ha (ContinuousMap.ext h)
    exact band.int_pos (dens_nn r a) ((dens_pos r a e).2 he)

lemma dens_smul (c : ℝ) : dens r (c • a) = c^2 • dens r a := by
  ext e
  simp only [ContinuousMap.smul_apply,smul_eq_mul,dens_eval]
  rarith

lemma mass_smul (c : ℝ) : mass r (c • a) = c^2 * mass r a := by
  unfold mass; rw [dens_smul,band.int_smul]

lemma mass_bound : mass r a ≤ ‖a‖^2 * mass r 1 := by
  rw [← mass_smul]
  refine band.int_mono fun e => ?_
  simp only [dens_eval,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((a.norm_coe_le_norm e).trans (le_abs_self _)))
    (mul_nonneg (band_pos e.property).le (sq_nonneg _))

lemma dens_cd {r : X → ℝ} {a : X → Packet} {x : X} {n : ℕ∞ω}
    (hr : ContDiffAt ℝ n r x) (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => dens (r y) (a y)) x :=
  (hr.exp.pow _).smul (contDiffAt_const.mul (ha.pow _))

lemma mass_cd {r : X → ℝ} {a : X → Packet} {x : X} {n : ℕ∞ω}
    (hr : ContDiffAt ℝ n r x) (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => mass (r y) (a y)) x :=
  band.int.contDiff.comp_contDiffAt x (dens_cd hr ha)

lemma mass_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {a : X → Packet} {x : X}
    (hr : ContinuousAt r x) (ha : ContinuousAt a x) :
    ContinuousAt (fun y => mass (r y) (a y)) x :=
  band.int.continuous.continuousAt.comp ((hr.rexp.pow _).smul (continuousAt_const.mul (ha.pow _)))

namespace State

variable (s : State)

def ρ := dens s.o.r s.a
def τ := dens s.o.r s.b

def A := band.int s.ρ
def B := band.int s.τ

def weight (f : ℝ → ℝ → ℝ) := band.pull (f s.o.q)
def total (f : ℝ → ℝ → ℝ) := band.int (s.weight f * (s.ρ + s.τ))

def C0 := s.total cc
def D0 := s.total dd

lemma ρ_nn : ∀ e, 0 ≤ s.ρ e := dens_nn _ _
lemma τ_nn : ∀ e, 0 ≤ s.τ e := dens_nn _ _
lemma ρ_pos (e : band.S) : 0 < s.ρ e ↔ s.a e ≠ 0 := dens_pos _ _ _
lemma τ_pos (e : band.S) : 0 < s.τ e ↔ s.b e ≠ 0 := dens_pos _ _ _
lemma ρ_eval (e : band.S) : s.ρ e = e.1 * s.o.R ^ 2 * s.a e ^ 2 := dens_eval _ _ _
lemma τ_eval (e : band.S) : s.τ e = e.1 * s.o.R ^ 2 * s.b e ^ 2 := dens_eval _ _ _

lemma A_nn : 0 ≤ s.A := mass_nn _ _
lemma B_nn : 0 ≤ s.B := mass_nn _ _
lemma A_pos : 0 < s.A ↔ s.a ≠ 0 := mass_pos _ _
lemma B_pos : 0 < s.B ↔ s.b ≠ 0 := mass_pos _ _

variable {s}

lemma ρ_zero (h : s.a = 0) : s.ρ = 0 := by simp [ρ,h]
lemma τ_zero (h : s.b = 0) : s.τ = 0 := by simp [τ,h]
lemma A_zero (h : s.a = 0) : s.A = 0 := by simp [A,ρ_zero h]
lemma B_zero (h : s.b = 0) : s.B = 0 := by simp [B,τ_zero h]

lemma ρ_cd {n : ℕ∞ω} : ContDiffAt ℝ n ρ s := dens_cd (cdR contDiffAt_id) (cdA contDiffAt_id)
lemma τ_cd {n : ℕ∞ω} : ContDiffAt ℝ n τ s := dens_cd (cdR contDiffAt_id) (cdB contDiffAt_id)

lemma A_cd {n : ℕ∞ω} : ContDiffAt ℝ n A s := band.int.contDiff.comp_contDiffAt s ρ_cd
lemma B_cd {n : ℕ∞ω} : ContDiffAt ℝ n B s := band.int.contDiff.comp_contDiffAt s τ_cd
lemma A_cont : ContinuousAt A s := (A_cd (n := 0)).continuousAt
lemma B_cont : ContinuousAt B s := (B_cd (n := 0)).continuousAt

variable {f : ℝ → ℝ → ℝ}

lemma weight_eval (hq : s.o.q ∈ zone) (hf : Coeff f) (e : band.S) :
    s.weight f e = f s.o.q e := hf.eval hq e

lemma weight_cd (hq : s.o.q ∈ zone) (hf : Coeff f) :
    ContDiffAt ℝ n (fun t : State => t.weight f) s :=
  (hf.cd hq).comp (f := fun t : State => t.o.q) (g := fun q => band.pull (f q)) s (cdQ contDiffAt_id)

lemma total_cd (hq : s.o.q ∈ zone) (hf : Coeff f) :
    ContDiffAt ℝ n (fun t : State => t.total f) s :=
  band.int.contDiff.comp_contDiffAt s ((weight_cd hq hf).mul (ρ_cd.add τ_cd))

lemma C0_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n C0 s := total_cd hq cc_coeff
lemma D0_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n D0 s := total_cd hq dd_coeff
lemma C0_cont (hq : s.o.q ∈ zone) : ContinuousAt C0 s := (C0_cd (n := 0) hq).continuousAt
lemma D0_cont (hq : s.o.q ∈ zone) : ContinuousAt D0 s := (D0_cd (n := 0) hq).continuousAt

/-! ## Radial moment formulas -/

namespace Ok

private lemma branch_algebra (s : State) (z v : ℝ) (e : band.S) :
    z / disc s.o.q e * (v * s.o.den z) =
      v / z^2 * cc s.o.q e * (e.1 * s.o.R^2 * s.o.f z ^ 2) := by
  unfold cc Point.den
  by_cases hz : z = 0
  · simp [hz]
  field_simp [(band_pos e.property).ne']

lemma band_moment (h : s.Ok) {w : ℝ → ℝ} (hw : Continuous w) {F : Packet}
    (he : ∀ e : band.S, F e =
      w (plus s.o.q e) / plus s.o.q e ^ 2 * cc s.o.q e * s.ρ e +
      w |minus s.o.q e| / minus s.o.q e ^ 2 * cc s.o.q e * s.τ e) :
    s.o.moment w = band.int F := by
  refine (integral_band (B := band.S) isCompact_Icc (fun _ => band_pos)
    (fun _ => gap h.zone) (h.good.integrable hw)
    (fun z _ hn => shelf_band (h.support (z := z) fun hz =>
      hn (by rw [s.o.den_zero hz, mul_zero])))).trans (band.int_eq' (fun e => ?_)).symm
  simp only [smul_eq_mul, branch_algebra, sq_abs, h.plus_val, h.minus_val]
  rw [he,s.ρ_eval,s.τ_eval]

theorem C (h : s.Ok) : s.o.C = s.C0 := by
  refine s.o.moment_C.symm.trans (h.band_moment (w := fun z => z^2) (continuous_id.pow _) fun e => ?_)
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, weight_eval h.zone cc_coeff,
    div_self (pow_ne_zero 2 (plus_b s.o.q e.property).ne'), sq_abs]
  by_cases hn : s.o.q = 0
  · simp [τ_zero (h.zero hn)]
  rw [div_self (pow_ne_zero 2 (minus_ne hn (band_pos e.property)))]
  rarith

theorem D (h : s.Ok) : s.o.D = s.D0 + s.B / s.o.q^2 := by
  unfold D0 total B
  rw [← band.int_div, ← map_add]
  refine s.o.moment_D.symm.trans (h.band_moment continuous_const fun e => ?_)
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, weight_eval h.zone dd_coeff, one_div_mul_eq_div]
  by_cases hn : s.o.q = 0
  · simp [τ_zero (h.zero hn),dd]
  rw [cc_minus h.zone e.property hn]
  unfold dd
  rarith

lemma qD (h : s.Ok) : s.o.q * s.o.D = s.o.q * s.D0 + s.B / s.o.q := by
  rw [h.D]
  by_cases hn : s.o.q = 0
  · simp [hn]
  field_simp

lemma q2D (h : s.Ok) : s.o.q^2 * s.o.D = s.o.q^2 * s.D0 + s.B := by
  rw [h.D,mul_add]
  by_cases hn : s.o.q = 0
  · simp [B_zero (h.zero hn)]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hn)]

theorem J (h : s.Ok) : s.o.J = s.o.q^2 * s.D0 + s.A := by
  unfold Point.J D0 total A
  rw [div_eq_iff (by rarith : (4:ℝ) ≠ 0), mul_comm _ 4,
    ← band.int_smul, ← map_add, ← band.int_smul]
  refine s.o.moment_U.symm.trans
    (h.band_moment (w := fun z => z^4) (continuous_id.pow _) fun e => ?_)
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, weight_eval h.zone dd_coeff]
  have cancel (z : ℝ) : z^4 / z^2 = z^2 := by
    by_cases hz : z = 0
    · simp [hz]
    field_simp
  rw [cancel, (by decide : Even 4).pow_abs, cancel]
  rarith [plus_dd h.zone e.property * s.ρ e, minus_dd h.zone e.property * s.τ e]

lemma N (h : s.Ok) : s.o.N = s.A - s.B := by
  rw [Point.N,h.J,h.q2D]
  rarith

lemma total_stretch (h : s.Ok) :
    s.total stretch = s.A + s.B + s.o.q*s.C0 + 2*(s.o.q^2*s.D0) := by
  unfold C0 D0 A B total
  rw [← map_add, ← band.int_smul, ← map_add, ← band.int_smul, ← band.int_smul, ← map_add]
  congr 1
  ext e
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, weight_eval h.zone cc_coeff, weight_eval h.zone dd_coeff,
    weight_eval h.zone stretch_coeff, stretch_dd h.zone e.property]
  rarith

lemma qW (h : s.Ok) : s.o.q * s.o.W = s.total stretch - (s.A - s.B) := by
  rw [Point.W,h.total_stretch,h.C]
  rarith [h.q2D]

theorem stride (h : s.Ok) (hl : s.o.Lock) : s.o.k = s.o.x + s.A - s.B := by
  rw [hl.stride,h.N]; rarith

theorem balance (h : s.Ok) (hl : s.o.Lock) :
    s.o.q = (1-s.o.x^2)/2 + s.total stretch + s.o.x * (s.A - s.B) := by
  have ht := hl.balance
  rw [h.N] at ht
  rarith [ht * s.o.q,s.o.G_eq,h.qW,s.o.x_eq * (s.A - s.B)]

theorem lock (h : s.Ok) (hq : s.o.q ≠ 0) (hk : s.o.k = s.o.x + s.A - s.B)
    (hb : s.o.q = (1-s.o.x^2)/2 + s.total stretch + s.o.x * (s.A - s.B)) :
    s.o.Lock := by
  rw [Point.lock_iff,h.N]
  refine ⟨by rarith [hk], mul_left_cancel₀ hq ?_⟩
  rarith [hb,s.o.G_eq,h.qW,s.o.x_eq * (s.A - s.B)]

end Ok

/-! ## Low regularity -/

section

variable {X : Type} [TopologicalSpace X] {g : X → State} {x : X}

lemma C_cont (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x) :
    ContinuousAt (fun y => (g y).o.C) x :=
  ((C0_cont ho.self_of_nhds.zone).comp cg).congr (ho.mono fun _ h => h.C.symm)

lemma N_cont (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x) :
    ContinuousAt (fun y => (g y).o.N) x :=
  ((A_cont.comp cg).sub (B_cont.comp cg)).congr (ho.mono fun _ h => h.N.symm)

lemma U_cont (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x) :
    ContinuousAt (fun y => (g y).o.U) x :=
  (((((cQ cg).pow 2).mul ((D0_cont ho.self_of_nhds.zone).comp cg)).add
    (A_cont.comp cg)).mul continuousAt_const).congr (ho.mono fun _ h =>
      ((div_eq_iff (by rarith : (4:ℝ) ≠ 0)).mp h.J).symm)

lemma qD_cont (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x)
    (cb : ContinuousAt (fun y => (g y).B / (g y).o.q) x) :
    ContinuousAt (fun y => (g y).o.q * (g y).o.D) x :=
  (((cQ cg).mul ((D0_cont ho.self_of_nhds.zone).comp cg)).add cb).congr
    (ho.mono fun _ h => h.qD.symm)

lemma W_cont (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x)
    (hd : ContinuousAt (fun y => (g y).o.q * (g y).o.D) x) :
    ContinuousAt (fun y => (g y).o.W) x :=
  (C_cont ho cg).add (continuousAt_const.mul hd)

lemma D_cont_post (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x)
    (hb : ∀ᶠ y in 𝓝 x, (g y).b = 0) :
    ContinuousAt (fun y => (g y).o.D) x :=
  ((D0_cont ho.self_of_nhds.zone).comp cg).congr ((ho.and hb).mono fun _ ⟨h,hb⟩ => by
    simp [h.D,B_zero hb])

/-- Local bound on the tail. -/
def Safe (g : X → State) (x : X) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ y in 𝓝 x, ‖(g y).b‖ ≤ H * |(g y).o.q|

namespace Safe

lemma comp {Y : Type} [TopologicalSpace Y] {f : Y → X} {y : Y}
    (h : Safe g (f y)) (cf : ContinuousAt f y) :
    Safe (fun z => g (f z)) y :=
  h.imp fun _ h => ⟨h.1,cf.eventually h.2⟩

lemma congr {j : X → State} (h : Safe g x) (he : j =ᶠ[𝓝 x] g) : Safe j x :=
  h.imp fun _ h => ⟨h.1,(he.and h.2).mono fun _ h => h.1.symm ▸ h.2⟩

lemma local_bd {f : X → ℝ} (cf : ContinuousAt f x) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ y in 𝓝 x, f y ≤ H :=
  ⟨|f x|+1, by positivity,
    (cf.eventually_lt continuousAt_const (by rarith [le_abs_self (f x)])).mono fun _ h => h.le⟩

lemma D_est {H : ℝ} (h : s.Ok) (hb : ‖s.b‖ ≤ H * |s.o.q|) :
    |s.o.D| ≤ s.D0 + H^2 * mass s.o.r 1 := by
  rw [abs_of_nonneg s.o.D_nn,h.D]
  gcongr
  by_cases hn : s.o.q = 0
  · rw [hn]; simp; exact mul_nonneg (sq_nonneg _) (mass_nn _ _)
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  have hl := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow,sq_abs] at hl
  exact (mass_bound _ _).trans ((mul_le_mul_of_nonneg_right hl (mass_nn _ _)).trans
    (by rarith))

lemma D_bound (hs : Safe g x) (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x) :
    ∃ H, ∀ᶠ y in 𝓝 x, |(g y).o.D| ≤ H := by
  obtain ⟨H,_,hs⟩ := hs
  obtain ⟨K,_,hh⟩ := local_bd (((D0_cont ho.self_of_nhds.zone).comp cg).add
    ((continuousAt_const (y := H^2)).mul (mass_cont (cR cg) (continuousAt_const (y := 1)))))
  refine ⟨K, ?_⟩
  filter_upwards [hs,ho,hh] with y hb h hl
  exact (D_est h hb).trans hl

lemma f_bound (hs : Safe g x) (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x) :
    ∃ H, ∀ᶠ y in 𝓝 x, ∀ z : ℝ, 0 < z → |(g y).o.f z| ≤ H*z := by
  obtain ⟨H,hH,hs⟩ := hs
  obtain ⟨K,hK,hh⟩ := local_bd ((cA cg).norm.max (cB cg).norm)
  refine ⟨K + 16000*H, ?_⟩
  filter_upwards [hs,ho,hh] with y hb h hl z hz
  by_cases hf : (g y).o.f z = 0
  · rw [hf, abs_zero]; positivity
  rcases lt_or_ge z 1 with hz' | hz'
  · have hq := z_lower h.zone hz (shelf_band (h.support hf))
    rarith [h.small_bound hz',hb,hH*hq,hK*hz]
  · rarith [(h.f_bound z).trans hl,hK*hz',hH*hz]

lemma qD_zero (hs : Safe g x) (ho : ∀ᶠ y in 𝓝 x, (g y).Ok) (cg : ContinuousAt g x)
    (hz : (g x).o.q = 0) : ContinuousAt (fun y => (g y).o.q * (g y).o.D) x := by
  obtain ⟨H,hH⟩ := hs.D_bound ho cg
  rw [ContinuousAt,hz,zero_mul]
  refine squeeze_zero_norm' (a := fun y => |(g y).o.q| * H) ?_ ?_
  · filter_upwards [hH] with y h
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · simpa [hz] using! ((cQ cg).abs.mul (continuousAt_const (y := H))).tendsto

end Safe

end

structure Low (n : ℕ) (g : X → State) (x : X) : Prop where
  ev : ∀ᶠ y in 𝓝 x, (g y).Ok
  cont : ContinuousAt g x
  safe : Safe g x
  high : (g x).o.q ≠ 0 → High n g x

section

variable {g : X → State} {x : X}

lemma Low.ok (h : Low n g x) : (g x).Ok := h.ev.self_of_nhds

lemma Low.point (h : Low n g x) : Point.Low n (fun y => (g y).o) x :=
  ⟨cQ h.cont,cK h.cont,cR h.cont,cL h.cont,gas_cont h.cont h.ev,h.safe.f_bound h.ev h.cont,
    C_cont h.ev h.cont,U_cont h.ev h.cont,h.safe.D_bound h.ev h.cont,fun hn => (h.high hn).point⟩

lemma Low.comp {f : Y → X} {y : Y} (h : Low n g (f y)) (cf : ContDiffAt ℝ n f y) :
    Low n (fun z => g (f z)) y :=
  ⟨cf.continuousAt.eventually h.ev,h.cont.comp cf.continuousAt,h.safe.comp cf.continuousAt,
    fun hn => (h.high hn).comp cf⟩

lemma Low.congr {j : X → State} (h : Low n g x) (he : j =ᶠ[𝓝 x] g) :
    Low n j x :=
  ⟨(he.and h.ev).mono (fun _ h => h.1.symm ▸ h.2),h.cont.congr he.symm,h.safe.congr he,
    fun hn => (h.high (he.eq_of_nhds ▸ hn)).congr he⟩

lemma High.safe (h : High n g x) : Safe g x := by
  have ct := (h.tail.cd (h.ev.mono fun _ h => h.supp_tail n)).continuousAt
  obtain ⟨H,hH,he⟩ := Safe.local_bd ((((cdQ h.cd).continuousAt.pow (3*n+3)).smul ct).norm)
  refine ⟨H,hH,?_⟩
  filter_upwards [h.ev,he] with y ho h
  rw [← ho.tail_eq n,depth,pow_succ',mul_smul,norm_smul,Real.norm_eq_abs,mul_comm H]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma High.low (h : High n g x) : Low n g x :=
  ⟨h.ev,h.cd.continuousAt,h.safe,fun _ => h⟩

end

lemma run_zero {g : ℝ → State} {y : ℝ}
    (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (cg : ContinuousAt g y)
    (hz : (g y).o.q = 0)
    (hn : ∀ᶠ t in 𝓝[≠] y, (g t).o.q ≠ 0)
    (h : ∀ᶠ t in 𝓝[≠] y, Run g t)
    (ea : ∀ e ∈ inside, DifferentiableAt ℝ (band.lift (g y).a) e)
    (hd : ContinuousAt (fun t => (g t).o.q * (g t).o.D) y) :
    Run g y :=
  run_punctured ho cg hz hn h ea (C_cont ho cg) (N_cont ho cg) (W_cont ho cg hd)

/-! ## Chart reversal -/

def rev (s : State) (w : ℝ) : State :=
  mk s.o.q (-s.o.k) (s.o.r + w) (s.o.p / s.o.q)
    (Real.exp (-w) • s.b) (Real.exp (-w) • s.a)

variable (s) (w : ℝ)

@[simp] lemma rev_q : (s.rev w).o.q = s.o.q := rfl
@[simp] lemma rev_k : (s.rev w).o.k = -s.o.k := rfl
@[simp] lemma rev_r : (s.rev w).o.r = s.o.r + w := rfl
@[simp] lemma rev_l : (s.rev w).o.l = s.o.p / s.o.q := rfl
@[simp] lemma rev_a : (s.rev w).a = Real.exp (-w) • s.b := rfl
@[simp] lemma rev_b : (s.rev w).b = Real.exp (-w) • s.a := rfl

lemma rev_R : (s.rev w).o.R = Real.exp w * s.o.R := by
  simp [Point.R,Real.exp_add,mul_comm]

theorem rev_f (hq : 0 < s.o.q) (h : s.Ok) {z : ℝ} (hz : 0 < z) :
    (s.rev w).o.f (2*s.o.q/z) = Real.exp (-w) * s.o.f z := by
  have hz' : 0 < 2*s.o.q/z := by positivity
  rw [f_eq _ hz', f_eq _ hz]
  simp only [rev_q,rev_a,rev_b, energy_lt hq.le hz, energy_lt hq.le hz', ↓reduceIte]
  rw [energy_rev hq.ne', neg_neg]
  rcases lt_trichotomy (energy s.o.q z) 0 with hn|hn|hn
  · rw [ite_eq_left hn, ite_eq_right (neg_pos.mpr hn).not_gt]
    rfl
  · rw [hn,neg_zero,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]
    have ho : (0:ℝ) ∉ shelf := fun h => by rarith [h.1]
    rw [(h.b.supp.smul _).lift ho,h.a.supp.lift ho,mul_zero]
  · rw [ite_eq_right hn.not_gt, ite_eq_left (neg_neg_of_pos hn)]
    rfl

private lemma dens_rev (r w : ℝ) (a : Packet) :
    dens (r+w) (Real.exp (-w) • a) = dens r a := by
  ext e
  rw [dens_eval,dens_eval,ContinuousMap.smul_apply,smul_eq_mul,Real.exp_add,Real.exp_neg]
  field_simp

@[simp] lemma rev_ρ : (s.rev w).ρ = s.τ := dens_rev ..
@[simp] lemma rev_τ : (s.rev w).τ = s.ρ := dens_rev ..
@[simp] lemma rev_A : (s.rev w).A = s.B := by rw [A,rev_ρ,B]
@[simp] lemma rev_B : (s.rev w).B = s.A := by rw [B,rev_τ,A]

@[simp] lemma rev_total (f : ℝ → ℝ → ℝ) : (s.rev w).total f = s.total f := by
  rw [total, rev_ρ, rev_τ, add_comm]
  rfl

@[simp] lemma rev_C0 : (s.rev w).C0 = s.C0 := s.rev_total ..
@[simp] lemma rev_D0 : (s.rev w).D0 = s.D0 := s.rev_total ..

variable {s}

lemma rev_p (hq : 0 < s.o.q) : (s.rev w).o.p = s.o.q * s.o.l := by
  rw [Point.p,rev_l,rev_q,mul_div_cancel₀ _ hq.ne',Point.p]
  rarith

lemma rev_x (hq : 0 < s.o.q) : (s.rev w).o.x = -s.o.x := by
  rw [Point.x,rev_p w hq,s.o.x_eq]
  rarith

lemma rev_G (hq : 0 < s.o.q) : (s.rev w).o.G = s.o.G := by
  rw [Point.G,rev_p w hq,rev_l,Point.G]
  field_simp

lemma rev_positive (hq : 0 < s.o.q) (h : s.o.Positive) : (s.rev w).o.Positive :=
  ⟨div_pos h.p hq,by rw [rev_p w hq]; exact mul_pos hq h.l⟩

lemma rev_rev (hq : 0 < s.o.q) : (s.rev w).rev (-w) = s := by
  apply ext <;> simp [rev_p w hq,mul_div_cancel_left₀ _ hq.ne',smul_smul,← Real.exp_add]

namespace Ok

lemma rev (h : s.Ok) (hq : 0 < s.o.q) : (s.rev w).Ok :=
  ⟨h.zone,h.b.smul (Real.exp_pos _).le,h.a.smul (Real.exp_pos _).le,
    fun hz => (hq.ne' hz).elim⟩

lemma rev_lock (h : s.Ok) (hq : 0 < s.o.q) (hl : s.o.Lock) : (s.rev w).o.Lock := by
  refine (h.rev w hq).lock hq.ne' ?_ ?_
  · rw [rev_k,rev_x w hq,rev_A,rev_B,h.stride hl]; rarith
  · rw [rev_q,rev_x w hq,rev_total,rev_A,rev_B]
    rarith [h.balance hl]

lemma rev_C (h : s.Ok) (hq : 0 < s.o.q) : (s.rev w).o.C = s.o.C := by
  rw [(h.rev w hq).C,rev_C0,h.C]

lemma rev_D (h : s.Ok) (hq : 0 < s.o.q) : (s.rev w).o.D = s.o.J / s.o.q^2 := by
  rw [(h.rev w hq).D,rev_D0,rev_B,rev_q,h.J]
  field_simp

end Ok

lemma High.rev {g : X → State} {x : X} {W : X → ℝ}
    (h : High n g x) (hq : 0 < (g x).o.q) (hw : ContDiffAt ℝ n W x) :
    High n (fun y => (g y).rev (W y)) x := by
  have cq := cdQ h.cd
  refine High.of_ne hq.ne' ?_ ?_ (h.b.smul hw.neg.exp) (h.a.smul hw.neg.exp)
  · filter_upwards [h.ev,cq.continuousAt.eventually (lt_mem_nhds hq)] with y ho hq
    exact ho.rev _ hq
  · exact cdMk cq (cdK h.cd).neg ((cdR h.cd).add hw)
      ((contDiffAt_const.sub (cq.mul (cdL h.cd))).div cq hq.ne')
      (hw.neg.exp.smul (cdB h.cd)) (hw.neg.exp.smul (cdA h.cd))

/-- Reverse a locked run. `W` differentiated here in the **new** variable. -/
theorem Run.rev {g : ℝ → State} {x : ℝ} {y W : ℝ → ℝ}
    (hn : 2 ≤ n) (h : Run g (y x))
    (hh : High n (fun t => (g (y t)).rev (W t)) x)
    (hq : 0 < (g (y x)).o.q) (hl : (g (y x)).o.Lock)
    (dy : HasDerivAt y (-1) x)
    (dw : HasDerivAt W (-(g (y x)).o.q⁻¹) x) :
    Run (fun t => (g (y t)).rev (W t)) x := by
  have dq := h.point.dq.comp x dy
  refine hh.run hn (dq.congr_deriv ?_) ((h.point.dk.comp x dy).neg.congr_deriv ?_)
    (((h.point.dr.comp x dy).add dw).congr_deriv ?_) ?_ ?_ (fun _ => ?_)
  · simp
  · simp [Point.dk,rev_G _ hq,h.ok.rev_C _ hq]
  · simp only [rev_l,Point.p]
    field_simp; rarith
  · refine ((h.point.dp.comp x dy).div dq hq.ne').congr_deriv ?_
    simp only [Function.comp_apply,Point.dl,rev_l,h.ok.rev_D _ hq]
    field_simp
    rarith [(g (y x)).o.residual,hl.k]
  · refine (dw.neg.exp.smul ((h.db hq.ne').scomp x dy)).congr_deriv ?_
    ext e
    simp only [State.db,State.da,rev_a,rev_q,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.mul_apply,smul_eq_mul,Function.comp_apply,Pi.neg_apply]
    rarith
  · refine (dw.neg.exp.smul (h.da.scomp x dy)).congr_deriv ?_
    ext e
    simp only [State.db,State.da,rev_b,rev_q,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,ContinuousMap.mul_apply,smul_eq_mul,Function.comp_apply,Pi.neg_apply]
    rarith

end State

/-! ## Short-segment uniqueness -/

open scoped NNReal

section
variable {a b x y : ℝ}

lemma inside_seg (h : uIcc x y ⊆ uIcc a b) : uIoo x y ⊆ uIoo a b := by
  simpa only [uIcc, interior_Icc] using! interior_mono h

lemma speed_lipschitz {f : ℝ → X} (cf : ContinuousOn f (uIcc a b))
    {K : ℝ≥0} (h : ∀ t ∈ uIoo a b, ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ K) :
    LipschitzOnWith K f (uIcc a b) := by
  by_cases he : a = b
  · subst b
    intro x hx y hy
    simp only [uIcc_self,mem_singleton_iff] at hx hy
    simp [hx,hy]
  rw [← closure_uIoo he] at cf ⊢
  refine LipschitzOnWith.closure cf ((convex_Ioo ..).lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_)
  · exact fun t ht => (h t ht).choose_spec.1.differentiableAt
  · intro t ht
    obtain ⟨v,hv,hk⟩ := h t ht
    rw [hv.deriv]
    exact hk

private lemma short_zero {f : ℝ → X} {K : ℝ≥0} (cf : ContinuousOn f (uIcc a b))
    (ha : f a = 0) (hK : ∀ t ∈ uIcc a b, (K:ℝ) * dist t a < 1)
    (h : ∀ t ∈ uIoo a b, ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ K * ‖f t‖) :
    f b = 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨a,left_mem_uIcc⟩ cf.norm
  have hl : LipschitzOnWith (K * ‖f x‖₊) f (uIcc a b) := by
    refine speed_lipschitz cf fun t ht => ?_
    obtain ⟨v,hv,hk⟩ := h t ht
    exact ⟨_,hv,hk.trans (mul_le_mul_of_nonneg_left (hm (uIoo_subset_uIcc_self ht)) K.coe_nonneg)⟩
  have he := hl.dist_le_mul x hx a left_mem_uIcc
  rw [ha,dist_zero_right, NNReal.coe_mul, coe_nnnorm] at he
  by_contra hb
  have hp := (norm_pos_iff.mpr hb).trans_le (hm right_mem_uIcc)
  rarith [hp*(hK x hx),he]

private lemma step_zero {f : ℝ → X} {K : ℝ≥0} (cf : ContinuousOn f (uIcc a b))
    (ha : f a = 0) (hab : a ≠ b)
    (h : ∀ᶠ t in 𝓝[uIoo a b] a, ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ K * ‖f t‖) :
    ∃ y ∈ uIoo a b, f y = 0 := by
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hl : ∀ᶠ t in 𝓝 a, (K:ℝ) * dist t a < 1 :=
    (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds a hr) hl)

  have hcl : a ∈ closure (uIoo a b) := by rw [closure_uIoo hab]; exact left_mem_uIcc
  obtain ⟨y,hb,hy⟩ := mem_closure_iff_nhds.mp hcl _ (Metric.ball_mem_nhds a hs)
  have hsub := uIcc_subset_uIcc_left (uIoo_subset_uIcc_self hy)
  have hb' := (convex_ball a s).ordConnected.uIcc_subset (Metric.mem_ball_self hs) hb
  exact ⟨_,hy,short_zero (cf.mono hsub) ha (fun _ ht => (hball (hb' ht)).2)
    (fun _ ht => hv ⟨(hball (hb' (uIoo_subset_uIcc_self ht))).1,inside_seg hsub ht⟩)⟩

theorem segment_unique {f g : ℝ → X}
    (cf : ContinuousOn f (uIcc a b)) (cg : ContinuousOn g (uIcc a b))
    (ha : f a = g a)
    (h : ∀ x ∈ uIcc a b, x ≠ b → f x = g x →
      ∃ F : X → X, ContDiffAt ℝ 1 F (f x) ∧
        ∀ᶠ t in 𝓝[uIoo x b] x, HasDerivAt f (F (f t)) t ∧ HasDerivAt g (F (g t)) t) :
    f b = g b := by
  have hc : IsCompact {x | x ∈ uIcc a b ∧ f x = g x} :=
    isCompact_uIcc.of_isClosed_subset (isClosed_Icc.isClosed_eq cf cg) (fun _ h => h.1)
  obtain ⟨x,⟨hx,he⟩,hm⟩ := hc.exists_isMinOn ⟨a,left_mem_uIcc,ha⟩
    (continuous_id.dist (continuous_const (y := b))).continuousOn
  by_cases hn : x = b
  · exact hn ▸ he
  obtain ⟨F,hF,hd⟩ := h x hx hn he
  obtain ⟨K,s,hs,hl⟩ := hF.exists_lipschitzOnWith
  have hsub := uIcc_subset_uIcc_right hx
  have hi : uIoo x b ⊆ uIcc a b := uIoo_subset_uIcc_self.trans hsub
  obtain ⟨y,hy,hy'⟩ := step_zero (K := K) ((cf.sub cg).mono hsub) (sub_eq_zero.mpr he) hn (by
    filter_upwards [hd, (cf x hx).mono hi hs, (cg x hx).mono hi (he ▸ hs)] with t ht hf hg
    refine ⟨_,ht.1.sub ht.2,?_⟩
    simpa only [dist_eq_norm] using! hl.dist_le_mul (f t) hf (g t) hg)
  have hb : dist x b ≤ dist y b := hm (show _ from ⟨hi hy, sub_eq_zero.mp hy'⟩)
  exfalso
  rcases lt_or_gt_of_ne hn with hxb | hxb
  · rw [uIoo_of_lt hxb] at hy
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hxb),Real.dist_eq,abs_of_neg (sub_neg.mpr hy.2)] at hb
    rarith [hb,hy.1]
  · rw [uIoo_comm,uIoo_of_lt hxb] at hy
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxb),Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)] at hb
    rarith [hb,hy.2]

end

namespace State

/-! ### The regular ODE -/

def dk0 (s : State) := -2 + 3*s.o.G + 3*s.C0
def dl0 (s : State) := s.o.l^2 - s.D0

variable {s : State}

lemma Ok.dk (h : s.Ok) : s.o.dk = s.dk0 := by rw [Point.dk,h.C,dk0]

lemma Ok.dl (h : s.Ok) : s.o.dl = s.dl0 - s.B / s.o.q^2 := by
  rw [Point.dl,h.D,dl0,sub_add_eq_sub_sub]

lemma p_cd {n : ℕ∞ω} : ContDiffAt ℝ n (fun t : State => t.o.p) s :=
  contDiffAt_const.sub ((cdQ contDiffAt_id).mul (cdL contDiffAt_id))

lemma x_cd {n : ℕ∞ω} : ContDiffAt ℝ n (fun t : State => t.o.x) s :=
  contDiffAt_const.sub (contDiffAt_const.mul p_cd)

lemma G_cd {n : ℕ∞ω} : ContDiffAt ℝ n (fun t : State => t.o.G) s :=
  (contDiffAt_const.mul (cdL contDiffAt_id)).mul p_cd

lemma p_cont : ContinuousAt (fun t : State => t.o.p) s := (p_cd (n := 0)).continuousAt
lemma x_cont : ContinuousAt (fun t : State => t.o.x) s := (x_cd (n := 0)).continuousAt
lemma G_cont : ContinuousAt (fun t : State => t.o.G) s := (G_cd (n := 0)).continuousAt

lemma dk0_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n dk0 s :=
  (contDiffAt_const.add (contDiffAt_const.mul G_cd)).add (contDiffAt_const.mul (C0_cd hq))

lemma dl0_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n dl0 s :=
  ((cdL contDiffAt_id).pow _).sub (D0_cd hq)

lemma dk0_cont (hq : s.o.q ∈ zone) : ContinuousAt dk0 s :=
  (dk0_cd (n := 0) hq).continuousAt

lemma dl0_cont (hq : s.o.q ∈ zone) : ContinuousAt dl0 s :=
  (dl0_cd (n := 0) hq).continuousAt

lemma da_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n da s :=
  ((μ_cd hq).comp s (cdQ contDiffAt_id)).mul (cdA contDiffAt_id)

lemma db_cd (hq : s.o.q ∈ zone) (hn : s.o.q ≠ 0) : ContDiffAt ℝ n db s :=
  (((cdQ contDiffAt_id).inv hn).smul (cdB contDiffAt_id)).sub
    (((μ_cd hq).comp s (cdQ contDiffAt_id)).mul (cdB contDiffAt_id))

def vf (s : State) :=
  mk (-s.o.k) s.dk0 (-s.o.l) (s.dl0 - s.B / s.o.q^2) s.da s.db

def post (s : State) :=
  mk (-s.o.k) s.dk0 (-s.o.l) s.dl0 s.da 0

lemma vf_cd (hq : s.o.q ∈ zone) (hn : s.o.q ≠ 0) : ContDiffAt ℝ n vf s :=
  cdMk (cdK contDiffAt_id).neg (dk0_cd hq) (cdL contDiffAt_id).neg
    ((dl0_cd hq).sub (B_cd.div ((cdQ contDiffAt_id).pow _) (pow_ne_zero _ hn)))
    (da_cd hq) (db_cd hq hn)

lemma post_cd (hq : s.o.q ∈ zone) : ContDiffAt ℝ n post s :=
  cdMk (cdK contDiffAt_id).neg (dk0_cd hq) (cdL contDiffAt_id).neg
    (dl0_cd hq) (da_cd hq) contDiffAt_const

variable {g j : ℝ → State} {y u v : ℝ}

lemma Run.vf (h : Run g y) (hn : (g y).o.q ≠ 0) : HasDerivAt g (g y).vf y :=
  ((h.point.dq.prodMk (h.point.dk.congr_deriv h.ok.dk)).prodMk
    (h.point.dr.prodMk ((h.point.dl_off hn).congr_deriv h.ok.dl))).prodMk
    (h.da.prodMk (h.db hn))

lemma Run.post (h : Run g y)
    (ho : ∀ᶠ t in 𝓝 y, (g t).Ok) (hb : ∀ᶠ t in 𝓝 y, (g t).b = 0) :
    HasDerivAt g (g y).post y := by
  have dl := h.point.focus_cont (D_cont_post ho h.cont hb)
  exact ((h.point.dq.prodMk (h.point.dk.congr_deriv h.ok.dk)).prodMk
    (h.point.dr.prodMk (dl.congr_deriv (by simp [h.ok.dl,B_zero hb.self_of_nhds])))).prodMk
    (h.da.prodMk ((hasDerivAt_const y (0:Packet)).congr_of_eventuallyEq hb))

lemma continuousOn {S : Set ℝ} (h : ∀ t ∈ S, Run g t) : ContinuousOn g S :=
  fun t ht => (h t ht).cont.continuousWithinAt

def Cut (g : ℝ → State) (u v : ℝ) : Prop :=
  ∀ x ∈ uIcc u v, (g x).o.q = 0 → ∀ t ∈ uIoo x v, (g t).b = 0

private lemma unique_aux
    (hg : ∀ t ∈ uIcc u v, Run g t)
    (hj : ∀ t ∈ uIcc u v, Run j t)
    (he : g u = j u)
    (hz : ∀ x ∈ uIcc u v, x ≠ v → g x = j x → (g x).o.q = 0 →
      ∀ t ∈ uIoo x v, (g t).b = 0 ∧ (j t).b = 0) :
    g v = j v := by
  refine segment_unique (continuousOn hg) (continuousOn hj) he (fun x hx hv he => ?_)
  have hi : uIoo x v ⊆ uIcc u v := uIoo_subset_uIcc_self.trans (uIcc_subset_uIcc_right hx)
  have hq := (hg x hx).ok.zone
  by_cases hn : (g x).o.q = 0
  · refine ⟨post,post_cd (n := 1) hq,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hu : ∀ᶠ s in 𝓝 t, s ∈ uIoo x v := isOpen_Ioo.mem_nhds ht
    exact ⟨(hg _ (hi ht)).post (hu.mono fun _ h => (hg _ (hi h)).ok)
        (hu.mono fun _ h => (hz x hx hv he hn _ h).1),
      (hj _ (hi ht)).post (hu.mono fun _ h => (hj _ (hi h)).ok)
        (hu.mono fun _ h => (hz x hx hv he hn _ h).2)⟩
  · refine ⟨vf,vf_cd (n := 1) hq hn,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      ((cQ (hg x hx).cont).eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      ((cQ (hj x hx).cont).eventually_ne (he ▸ hn)).filter_mono nhdsWithin_le_nhds]
      with t ht hg' hj'
    exact ⟨(hg _ (hi ht)).vf hg',(hj _ (hi ht)).vf hj'⟩

/-- Uniqueness from an initial point in the band, up to a horizon. -/
theorem unique
    (hg : ∀ t ∈ uIcc u v, Run g t)
    (hj : ∀ t ∈ uIcc u v, Run j t)
    (he : g u = j u)
    (hn : ∀ t ∈ uIcc u v, t ≠ v → (g t).o.q ≠ 0) :
    g v = j v :=
  unique_aux hg hj he (fun _ hx hv _ hz => (hn _ hx hv hz).elim)

/-- Uniqueness through and after horizons when tails are zero post first
horizon. -/
theorem unique_cut
    (hg : ∀ t ∈ uIcc u v, Run g t)
    (hj : ∀ t ∈ uIcc u v, Run j t)
    (he : g u = j u)
    (cg : Cut g u v)
    (cj : Cut j u v) :
    g v = j v :=
  unique_aux hg hj he (fun _ hx _ he hz _ ht =>
    ⟨cg _ hx hz _ ht,cj _ hx (he ▸ hz) _ ht⟩)

end State

/-! ## Occupied energies -/

def occ (a : Packet) : Set ℝ := {e | band.lift a e ≠ 0}

@[simp] lemma occ_zero : occ 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h rfl)

lemma occ_eval (a : Packet) (e : band.S) : (e:ℝ) ∈ occ a ↔ a e ≠ 0 := by
  simp [occ,band.lift_val]

lemma occ_nonempty (a : Packet) : (occ a).Nonempty ↔ a ≠ 0 := by
  refine ⟨by rintro h rfl; simp at h,fun ha => ?_⟩
  obtain ⟨e,he⟩ : ∃ e, a e ≠ 0 := not_forall.mp fun h => ha (ContinuousMap.ext h)
  exact ⟨_,(occ_eval _ _).2 he⟩

lemma occ_empty (a : Packet) : occ a = ∅ ↔ a = 0 := by
  rw [← not_nonempty_iff_eq_empty, occ_nonempty, not_ne_iff]

lemma occ_smul {c : ℝ} (hc : c ≠ 0) (a : Packet) : occ (c • a) = occ a :=
  Set.ext fun _ => by simp [occ,Box.lift,hc]

lemma occ_mul (a : Packet) {b : Packet} (hb : ∀ e, b e ≠ 0) :
    occ (a*b) = occ a :=
  Set.ext fun _ => by simp [occ,Box.lift,hb]

lemma Supported.occ {a : Packet} (ha : Supported a) : occ a ⊆ shelf :=
  fun _ h => by_contra fun he => h (ha.lift he)

lemma Nice.lift_pos {a : Packet} (ha : Nice a) (e : ℝ) :
    0 < band.lift a e ↔ e ∈ occ a :=
  (ha.lift e).lt_iff_ne'.trans Iff.rfl

lemma Nice.not_occ {a : Packet} (ha : Nice a) (he : e ≤ 0) : e ∉ occ a :=
  fun h => he.not_gt (band_pos (shelf_band (ha.supp.occ h)))

lemma occ_eq {a : Packet} (ha : Supported a) {S : Set ℝ} (hs : S ⊆ shelf)
    (h : ∀ e : band.S, a e ≠ 0 ↔ (e:ℝ) ∈ S) :
    occ a = S :=
  Set.Subset.antisymm
    (fun _ he => (h ⟨_,shelf_band (ha.occ he)⟩).mp ((occ_eval _ _).mp he))
    (fun e he => (occ_eval a ⟨e,shelf_band (hs he)⟩).mpr ((h _).mpr he))

namespace State

lemma rev_occ_a (s : State) (w : ℝ) : occ (s.rev w).a = occ s.b :=
  occ_smul (Real.exp_pos _).ne' _

lemma rev_occ_b (s : State) (w : ℝ) : occ (s.rev w).b = occ s.a :=
  occ_smul (Real.exp_pos _).ne' _

namespace Ok

variable {s : State} {z : ℝ}

lemma gas_positive (h : s.Ok) (hq : 0 ≤ s.o.q) (hz : 0 < z) :
    0 < s.o.f z ↔ energy s.o.q z ∈ occ s.a ∨ -energy s.o.q z ∈ occ s.b := by
  simp only [s.f_eq hz,ite_eq_left (energy_lt hq hz)]
  by_cases hn : energy s.o.q z < 0
  · rw [ite_eq_left hn,h.b.lift_pos,or_iff_right (h.a.not_occ hn.le)]
  · rw [ite_eq_right hn,h.a.lift_pos,or_iff_left (h.b.not_occ (neg_nonpos.mpr (not_lt.mp hn)))]

lemma gas_in (h : s.Ok) (hq : s.o.q ≤ 0) (hb : s.o.q < 0 → occ s.b = occ s.a) (hz : 0 < z) :
    0 < s.o.f z ↔ energy s.o.q z ∈ occ s.a := by
  simp only [s.f_eq hz,ite_eq_right (energy_pos hq hz).not_gt]
  split
  · exact h.a.lift_pos _
  next hn =>
    rw [h.b.lift_pos,hb (not_le.mp fun hq' => hn (energy_lt hq' hz))]

lemma gas_post (h : s.Ok) (hb : s.b = 0) (hz : 0 < z) :
    0 < s.o.f z ↔ energy s.o.q z ∈ occ s.a ∧ energy s.o.q z < z := by
  simp only [s.f_eq hz]
  split
  next hn => simp [h.a.not_occ hn.le,hb,Box.lift]
  split
  next hn => rw [h.a.lift_pos,and_iff_left hn]
  next hn => simp [hn,hb,Box.lift]

end Ok

end State

/-! ## Translation of radius -/

lemma shift_deriv {f : ℝ → X} {v : X} {x a : ℝ} (h : HasDerivAt f v (x-a)) :
    HasDerivAt (fun t => f (t-a)) v x :=
  (h.scomp x ((hasDerivAt_id' x).sub_const a)).congr_deriv (one_smul _ _)

namespace Point

variable {g : ℝ → Point} {x a : ℝ}

lemma Ray.shift (h : Ray g (x-a)) : Ray (fun t => g (t-a)) x := by
  let f (r : ℝ × ℝ) := (g r.1).f r.2
  let T (r : ℝ × ℝ) := (r.1 - a,r.2)
  have dT (r : ℝ × ℝ) : HasFDerivAt T (ContinuousLinearMap.id ℝ _) r :=
    by
      have h := hasFDerivAt_id (𝕜 := ℝ) r
      exact (h.fst.sub_const a).prodMk h.snd
  have d (z : ℝ) (hz : 0 < z) : HasFDerivAt (f ∘ T) (fderiv ℝ f (x-a,z)) (x,z) :=
    (h.diff z hz).hasFDerivAt.comp (x,z) (dT _)
  exact ⟨fun z hz => (d z hz).differentiableAt,fun z hz => by
    rw [show (fun r => (g (r.1-a)).f r.2) = f ∘ T from rfl, (d z hz).fderiv]
    exact h.trans z hz⟩

lemma Run.shift (h : Run g (x-a)) : Run (fun t => g (t-a)) x := by
  refine ⟨⟨shift_deriv h.dq,shift_deriv h.dk,shift_deriv h.dr,
      h.cl.comp (f := fun t => t-a) (continuousAt_id.sub continuousAt_const),
      fun hn => shift_deriv (h.dl_off hn)⟩,
    h.good,h.ray.shift,shift_deriv h.dZ,shift_deriv h.dK,fun hc => shift_deriv (h.focus_cont ?_)⟩
  have hc' := hc.comp_of_eq (f := fun t => t+a) (x := x-a)
    (continuousAt_id.add continuousAt_const) (sub_add_cancel _ _)
  simpa [Function.comp_def] using hc'

end Point

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
