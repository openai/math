module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Scales
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Offset


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Compact

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]
open TrigonometricField
attribute [-simp] norm_cpowN

abbrev QFld := TrigonometricField qSlab

variable {x : Coord} {f : QFld}

/-! ## Building fields from smooth functions -/

theorem ev_dom (hx : x ∈ qSlab.dom) : ∀ᶠ y in 𝓝 x, y ∈ qSlab.dom := qSlab.isOpen.mem_nhds hx

theorem pd_of_cdat (hx : x ∈ qSlab.dom) {u : Coord → 𝓒} {v d}
    (eq : f =ᶠ[𝓝 x] u) (hd : HasRegularDerivAlongAt x v u d) : pd v f x = d := by
  rw [pd_apply _ _ hx, ← cds_singleton, cds_congr_nhds eq, cds_singleton, hd.eqn]

/-! ## A convenient sufficient condition for zero-label coefficients -/

def test (x : Coord) := {v : Coord | ‖z v‖ ≤ max ‖B‖ ‖z x‖ ∧ ‖v.2‖ ≤ 1}

theorem test_z {s : 𝓡} (h : ‖s‖ ≤ max ‖B‖ ‖z x‖) : s • ez ∈ test x :=
  ⟨by simpa only [map_smul, z_ez, smul_eq_mul, mul_one], by simp⟩

theorem test_q {s : 𝓡} (h : ‖s‖ ≤ 1) : s • eQ ∈ test x :=
  ⟨by rw [map_smul, z_eQ]; simp, by simpa⟩

private theorem cap_test (x) : qSlab.cap ⊆ test x :=
  fun v hv => ⟨le_max_of_le_left ((Panel.z_cap hv).trans (by tfast)),
    (show ‖v.2‖ ≤ qBand.radius from hv.2).trans (by tfast)⟩

/-- Full jets with only modest axial narrowing, and no loss in the speed
direction. Strong enough for `Symbol` at label zero. -/
structure Tame (u : Coord → 𝓡) : Prop where
  reg : RegularOn u qSlab.dom
  jet : ∃ A, ∀ x ∈ qSlab.dom, JetBound (test x) u x A

def glaze (u : Coord → 𝓡) : QFld := build qSlab fun x => u x

namespace Tame

variable {u : Coord → 𝓡}

theorem eqn (h : Tame u) (hx : x ∈ qSlab.dom) : glaze u x = u x :=
  build_apply ⟨h.reg.ofReal, h.jet.imp fun _ hj y hy =>
    (hj y hy).ofReal.mono_set (cap_test y)⟩ hx

theorem rate (h : Tame u) {v : Coord → Coord} {r : Coord → ℝ} (hr : ∀ x, 0 < r x)
    (step : ∀ x ∈ qSlab.dom, ∀ s : 𝓡, ‖s‖ ≤ (r x)⁻¹ → s • v x ∈ test x) :
    ∃ A, ∀ x ∈ qSlab.dom, RateAt (v x) (r x) (glaze u) x A :=
  h.jet.imp fun _ hj x hx => rateAt_of_jet hx (hr x)
    ((hj x hx).ofReal.congr ((ev_dom hx).mono fun _ => h.eqn)) (step x hx)

theorem time (h : Tame u) (w) : Rate et (fun _ => Width.tRate w) (glaze u) := by
  apply h.rate (fun _ => w.tRate_pos)
  intro x _ s _
  simp [test]

theorem space (h : Tame u) (w) : Rate ez (envRate w) (glaze u) := by
  apply h.rate (env_pos w)
  intro x _ s hs
  apply test_z
  trop [hs, env_lower w x]

theorem axial (h : Tame u) (w) : Rate ez (χ w) (glaze u) := by
  apply h.rate (fun _ => x_pos w _ _)
  intro x _ s hs
  apply test_z
  trop [hs, phase_pay (z x), phase_le_x w (z x) x.2]

theorem rad (h : Tame u) (w) : Radial w (glaze u) := by
  apply h.rate (fun _ => rad_pos w _)
  intro x hx s hs
  have : ‖s‖ ≤ 1 := by trop [hs, rad_one w (z x)]
  exact ⟨by rw [map_smul, z_radial]; trop [this, arm_le x], by simpa [norm_mul, norm_q hx]⟩

theorem of_z (g : 𝓡 → 𝓡) (hg : Regular g) {A}
    (jet : ∀ a, JetBound {v | ‖v‖ ≤ max ‖B‖ ‖a‖} g a A) :
    Tame (fun x => g (z x)) :=
  ⟨hg.comp (RegularOn.id.clm z) (mapsTo_univ ..), A, fun _ _ =>
    (jet _).comp_linear z (fun _ hv => hv.1)⟩

private theorem cheapRate (h : Tame u) : Rate eQ (fun _ => ‖B‖) (glaze u) := by
  apply h.rate (fun _ => Zone.bp')
  intro x _ s hs
  exact test_q (hs.trans (by tfast))

end Tame

/-! ## Speed -/

def invFld : QFld := build qSlab fun x => (x.2⁻¹ : 𝓡)

theorem q_ne (hx : x ∈ qSlab.dom) : x.2 ≠ 0 := qBand.ne hx.2

theorem jet_q (hx : ‖x.2‖ ≤ 1) {S : Set Coord} (h : ∀ v ∈ S, ‖v.2‖ ≤ 1) :
    JetBound S Prod.snd x 1 :=
  (CJetOffset.of_clm (x := x) (.snd 𝓡 _ 𝓡) zero_le_one h).cjet hx

theorem tame_q : Tame Prod.snd :=
  ⟨RegularOn.id.snd, 1, fun _ hx => jet_q (norm_q hx).le (fun _ hv => hv.2)⟩

theorem tame_inv : Tame (fun x => x.2⁻¹) := by
  refine ⟨RegularOn.id.snd.inv (fun _ => q_ne), 1, fun _ hx => ?_⟩
  simpa using (jet_q (norm_q hx).le (S := test _) (fun _ hv => hv.2)).inv (q_ne hx) (norm_q hx).ge

theorem speedFld_apply (hx : x ∈ qSlab.dom) : speedFld x = x.2 :=
  tame_q.eqn hx

theorem inv_at (hx : x ∈ qSlab.dom) : invFld x = (x.2⁻¹ : 𝓡) :=
  tame_inv.eqn hx

theorem speed_inv : speedFld * invFld = 1 := by
  ext x hx
  rw [mul_apply, one_apply, speedFld_apply hx, inv_at hx, ← map_mul,
    mul_inv_cancel₀ (q_ne hx), map_one]

theorem pd_speed (v) : pd v speedFld = algebraMap 𝓡 QFld v.2 := by
  ext x hx
  exact pd_of_cdat hx ((ev_dom hx).mono
    (fun _ => speedFld_apply)) HasRegularDerivAlongAt.id.snd.ofReal

theorem pd_inv (v) : pd v invFld = -algebraMap 𝓡 QFld v.2 * invFld ^ 2 := by
  have h := congrArg (pd v) speed_inv
  rw [pd_mul, pd_speed, show pd v (1 : QFld) = 0 from pd_const v 1] at h
  linear_combination invFld * h - pd v invFld * speed_inv

theorem pd_speed_zero {v : Coord} (hv : v.2 = 0) : pd v speedFld = 0 := by simp [pd_speed, hv]
theorem pd_inv_zero {v : Coord} (hv : v.2 = 0) : pd v invFld = 0 := by simp [pd_inv, hv]

theorem speed_rate : Rate eQ (fun _ => ‖B‖) speedFld := tame_q.cheapRate

theorem inv_rate : Rate eQ (fun _ => ‖B‖) invFld := tame_inv.cheapRate

/-! ## Axial clipping -/

namespace Clip

private theorem pos : 0 < emissionTimescale ^ 2 := sq_pos_of_ne_zero (by tfast)

theorem exact_near {a : 𝓡} (ha : ‖a‖ ≤ ‖emissionTimescale‖) : zclip a = a := by
  rw [zclip, ccut_eq_one_of_lt pos (ha.trans_lt (by tfast)), mul_one]

private theorem reg : Regular zclip := RegularOn.id.mul (regular_ccut _)

private theorem jet (a) : JetBound
    {v | ‖v‖ ≤ max ‖emissionTimescale ^ 2‖ ‖a‖} zclip a ‖emissionTimescale ^ 2‖ := by
  rcases le_or_gt ‖a‖ ‖emissionTimescale ^ 2‖ with h | h
  · rw [max_comm]
    exact ((JetBound.id_box (le_max_left ..)).mul (cjet_ccut pos a)).mono
      (by rw [max_eq_right h, mul_one])
  · refine (JetBound.zero (norm_nonneg _)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with b hb
    rw [zclip, ccut_eq_zero_of_lt pos hb, mul_zero]

end Clip

def zFld : QFld := glaze (fun x => zclip (z x))

theorem tame_z : Tame (fun x => zclip (z x)) :=
  .of_z _ Clip.reg fun a => (Clip.jet a).mono_set fun _ hv =>
    le_trans hv (max_le_max (by tfast : ‖B‖ ≤ ‖emissionTimescale ^ 2‖) le_rfl)

theorem zFld_at (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) : zFld x = z x :=
  (tame_z.eqn hx).trans (by rw [Clip.exact_near hz])

theorem ev_near (hz : ‖z x‖ ≤ ‖emissionTimescale‖) : ∀ᶠ y in 𝓝 x, ‖z y‖ ≤ ‖emissionTimescale‖ :=
  (Same.eventually x).mono fun _ h => h.shell.near.mpr hz

theorem pd_zFld (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (v) : pd v zFld x = z v := by
  refine pd_of_cdat hx ?_ (HasRegularDerivAlongAt.id.clm z).ofReal
  filter_upwards [ev_dom hx, ev_near hz] with _ hy h using zFld_at hy h

/-! ## Chirp -/

def chirpArg (i : Label) (x : Coord) := -phase i (t x) (zclip (z x)) x.2

private theorem arg_reg (i) : RegularOn (chirpArg i) qSlab.dom :=
  ((RegularOn.const _).mul
    (((Clip.reg.comp (RegularOn.id.clm z) (mapsTo_univ ..)).div RegularOn.id.snd
    (fun _ => q_ne)).sub (RegularOn.id.clm t))).neg

private theorem arg_cap (i) (hx : x ∈ qSlab.dom) :
    CJetOffset qSlab.cap (chirpArg i) x 1 := by
  have tiny : qBand.radius ≤ ‖K * emissionTimescale ^ 2‖⁻¹ := by tfast
  have kr : 0 < ‖K‖⁻¹ := by tfast
  have jt : CJetOffset qSlab.cap t x ‖K‖⁻¹ := .of_clm t kr.le fun _ => Panel.t_cap
  have jz : CJetOffset qSlab.cap (fun y => zclip (z y)) x ‖K‖⁻¹ :=
    ((Clip.jet _).toOffset.narrow kr (by trop []) (by trop [])).comp_ball
      (.of_clm z kr.le fun _ => Panel.z_cap)
  have jq : CJetOffset qSlab.cap Prod.snd x qBand.radius :=
    .of_clm (x := x) (P := qSlab.cap) (.snd 𝓡 _ 𝓡) qBand.radius_pos.le fun _ h => h.2
  refine (((jz.div jq (q_ne hx) (by trop [tiny, norm_q hx])).sub jt).const_mul _).neg.mono ?_
  trop [tiny, norm_q hx, Label.norm_ω_le i, (Clip.jet (z x)).norm]

theorem chirp_raw (i) (hx : x ∈ qSlab.dom) : chirp i x = wave (chirpArg i x) :=
  build_apply ⟨(arg_reg i).wave, 1, fun _ hy => (arg_cap i hy).wave le_rfl⟩ hx

theorem chirp_apply (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    chirp i x = wave (-phase i (t x) (z x) x.2) := by
  rw [chirp_raw _ hx, chirpArg, Clip.exact_near hz]

theorem norm_chirp_apply (i x) : ‖chirp i x‖ = 1 := by
  rw [← show chirp i _ = chirp i x from (chirp i).clipped x, chirp_raw _ (qSlab.clip_mem x),
    norm_wave]

theorem star_chirp (i) : star (chirp i) = chirp (-i) := by
  ext x hx
  simp [chirp_raw _ hx, chirpArg, phase, star_wave]

theorem chirp_add (i j) : chirp (i + j) = chirp i * chirp j := by
  ext x hx
  rw [mul_apply, chirp_raw _ hx, chirp_raw _ hx, chirp_raw _ hx, ← wave_add]
  congr 1
  simp only [chirpArg, phase, map_add, add_mul, neg_add]

theorem chirp_one {i} (ho : Label.ω i = 0) : chirp i = 1 := by
  ext x hx
  simp [chirp_raw _ hx, chirpArg, phase, ho]

theorem chirp_zero : chirp 0 = 1 := chirp_one (map_zero _)

theorem chirp_cancel (i f) : chirp i * (star (chirp i) * f) = f := by
  rw [star_chirp, ← mul_assoc, ← chirp_add, add_neg_cancel, chirp_zero, one_mul]

abbrev fconst := algebraMap 𝓒 QFld
abbrev rconst := algebraMap 𝓡 QFld
abbrev iw (i : Label) : 𝓒 := cI * Label.ω i

/-- Differential of the exponent in the chirp, used only on relevant support. -/
def fee (i : Label) (v : Coord) : QFld :=
  fconst (iw i) *
    (rconst (t v) - rconst (z v) * invFld + rconst v.2 * zFld * invFld ^ 2)

private theorem fee_apply (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (v) :
    fee i v x = iw i * algebraMap 𝓡 𝓒
      (t v - (z v * x.2 - z x * v.2) / x.2 ^ 2) := by
  simp only [fee, fconst, rconst, mul_apply, TrigonometricField.sub_apply,
    TrigonometricField.add_apply, pow_apply, inv_at hx,
    zFld_at hx hz, algebraMap_apply, ← map_pow, ← map_mul, ← map_sub, ← map_add]
  refine congrArg (fun a => iw i * algebraMap 𝓡 𝓒 a) ?_
  rw [sub_div, sq x.2, mul_div_mul_right _ _ (q_ne hx)]
  ring

theorem pd_chirp (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (v) :
    pd v (chirp i) x = fee i v x * chirp i x := by
  have id := HasRegularDerivAlongAt.id (x := x) (v := v)
  have rel := ((id.clm z).div id.snd (q_ne hx)).sub (id.clm t)
  refine pd_of_cdat hx ?_ ((rel.const_mul (Label.ω i)).neg.wave.of_eq ?_)
  · filter_upwards [ev_dom hx, ev_near hz] with _ hy h using chirp_apply i hy h
  rw [chirp_apply _ hx hz, fee_apply _ hx hz, ← mul_neg, neg_sub, map_mul, ← mul_assoc]
  rfl

theorem fee_time (i) : fee i et = fconst (iw i) := by simp [fee]
theorem fee_space (i) : fee i ez = -(fconst (iw i) * invFld) := by simp [fee]
theorem fee_speed (i) : fee i eQ = fconst (iw i) * (zFld * invFld ^ 2) := by simp [fee]

theorem fee_zero {i} (ho : Label.ω i = 0) (v) : fee i v = 0 := by simp [fee, iw, ho]

theorem fee_radial (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    fee i (radial x) x = 0 := by
  rw [fee_apply _ hx hz, t_radial, z_radial, arm, ite_eq_left hz, snd_radial, sub_self, zero_div,
    sub_zero, map_zero, mul_zero]

variable {y v : Coord} {g : QFld} {w : Width} {r M : ℝ}

/-! ## Vector field -/

/-- Globalized Euler fields (choose j by `mode`). -/
def Y (j : 𝓡) (f : QFld) := rconst j * zFld * pd ez f + speedFld * pd eQ f

def mode (x : Coord) : 𝓡 := if ‖z x‖ ≤ ‖emissionTimescale‖ then 1 else 0

theorem mode_near (hz : ‖z x‖ ≤ ‖emissionTimescale‖) : mode x = 1 := ite_eq_left hz

theorem Shell.mode_eq (h : Shell (z x) (z y)) : mode y = mode x :=
  if_congr h.near rfl rfl

private def project (j : 𝓡) (v : Coord) : Coord := (j * z v) • ez + v.2 • eQ

private theorem project_radial (x) : project (mode x) (radial x) = radial x := by
  rw [project, z_radial, snd_radial, radial_eq]
  rw [mode, arm]; split <;> simp

theorem pd_fc (v) (a) : pd v (fconst a) = 0 := pd_const v a

theorem Y_at (hx : x ∈ qSlab.dom) (f) : Y (mode x) f x = pd (radial x) f x := by
  rw [Y, radial_eq, pd_add_dir, pd_smul_dir, pd_smul_dir, mode, arm]
  split
  · rename_i h; simp [zFld_at hx h, speedFld_apply hx, Algebra.smul_def]
  · simp [speedFld_apply hx, Algebra.smul_def]

private theorem project_cap (x) (hv : v ∈ qSlab.cap) : project (mode x) v ∈ qSlab.cap := by
  rw [project, mode]
  split
  · rw [one_mul]
    constructor
    · simpa [eQ, ez_prod] using (Panel.ez_cap (b := ySlab) (Panel.z_cap hv))
    · simpa using hv.2
  · rw [zero_mul, zero_smul, zero_add]
    simpa [eQ] using And.intro ySlab.zero_mem_cap hv.2

private theorem pd_Y (j f v) :
    pd v (Y j f) =
      Y j (pd v f) + (rconst j * pd v zFld * pd ez f + rconst v.2 * pd eQ f) := by
  rw [Y, map_add, pd_mul, pd_mul, show pd v (rconst j) = 0 from pd_fc .., zero_mul,
    zero_add, pd_mul, pd_speed, pd_comm v ez, pd_comm v eQ, Y]
  abel

private theorem Y_comm (hx : x ∈ qSlab.dom) (f v) :
    pd v (Y (mode x) f) =ᶠ[𝓝 x] ⇑(Y (mode x) (pd v f) + pd (project (mode x) v) f) := by
  filter_upwards [ev_dom hx, Same.eventually x] with y hy h
  rw [← h.shell.mode_eq, pd_Y, project, pd_add_dir, pd_smul_dir, pd_smul_dir, mode]
  split
  · rename_i hz
    simp [pd_zFld hy hz, rconst, Algebra.smul_def]
  · simp [rconst, Algebra.smul_def]

/-- Local radial identity, also at far points (mode zero). -/
private theorem Y_radial (hx : x ∈ qSlab.dom) (f) (n : ℕ) :
    pdn (radial x) n (Y (mode x) f) x =
      pdn (radial x) (n + 1) f x + n * pdn (radial x) n f x := by
  induction n generalizing f with
  | zero => simp [Y_at hx]
  | succ n ih =>
    rw [pdn_succ, TrigonometricField.pdn_congr_of_eventuallyEq hx hx (Y_comm hx ..), project_radial,
      map_add, TrigonometricField.add_apply, ih, ← pdn_succ, ← pdn_succ]
    simp [add_mul, add_assoc]

/-- Test of a single order of the radial bound. -/
def Level (x : Coord) (r M : ℝ) (n : ℕ) (f : QFld) : Prop :=
  ‖pdn (radial x) n f x‖ ≤ M * r ^ n

namespace Level

variable {n : ℕ}

theorem init (h : ‖f x‖ ≤ M) : Level x r M 0 f := by simpa [Level]

theorem add (h : Level x r M n f) (g' : Level x r M n g) : Level x r M n (f + g) := by
  rw [Level, map_add, TrigonometricField.add_apply]
  exact um_add h g'

theorem neg (h : Level x r M n f) : Level x r M n (-f) := by simpa [Level] using h

theorem congr (h : Level x r M n f) (hx : x ∈ qSlab.dom) (eq : g =ᶠ[𝓝 x] f) :
    Level x r M n g := by rw [Level, TrigonometricField.pdn_congr_of_eventuallyEq hx hx eq]; exact h

theorem pay (h : Level x r M n f) (hr : 1 ≤ r) : Level x r (M * r) n f := by
  rw [Level, mul_right_comm]
  exact le_trans h (le_mul_of_one_le_right ((norm_nonneg _).trans h) hr)

private theorem cast (h : Level x r M n f) :
    ‖(n : 𝓒) * pdn (radial x) n f x‖ ≤ M * r ^ n := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [])).trans h

theorem step (h : Level x r M n f) (hx : x ∈ qSlab.dom) (hr : 1 ≤ r)
    (hy : Level x r (M * r) n (Y (mode x) f)) : Level x r M (n + 1) f := by
  rw [Level, pow_succ', ← mul_assoc, eq_sub_of_add_eq (Y_radial hx f n).symm]
  exact um_sub hy (cast (h.pay hr))

end Level

private theorem rate_Y (hx : x ∈ qSlab.dom) (hr : 1 ≤ r) (h : RateAt (radial x) r f x M) :
    RateAt (radial x) r (Y (mode x) f) x (M * r) := by
  intro n
  rw [Y_radial hx]
  refine um_add ?_ (Level.cast (Level.pay (h n) hr))
  rw [mul_assoc, ← pow_succ']
  exact h (n + 1)

/-! ## Interpolation -/

/-- A bound throughout the same patch. -/
def LocalBd (x : Coord) (f : QFld) (M : ℝ) : Prop :=
  ∀ y ∈ qSlab.dom, Same x y → ‖f y‖ ≤ M

theorem LocalBd.norm (x f) : LocalBd x f ‖f‖ := fun _ _ _ => norm_apply_le ..

theorem LocalBd.shift (h : LocalBd x f M) (s : Same x y) : LocalBd y f M :=
  fun _ hu t => h _ hu (s.trans t)

theorem LocalBd.val (h : LocalBd x f M) (hx : x ∈ qSlab.dom) : ‖f x‖ ≤ M :=
  h _ hx (.refl _)

private theorem unit_le {s : 𝓡} (hs : ‖s‖ < 1) : s ≤ 1 :=
  le_of_not_gt fun h => hs.not_ge (by simpa using norm_mono zero_le_one h.le)

/-- Promotion at a coarser rate, from a smaller patch. -/
theorem sharpen {u : Coord → ℝ} (hf : Rate v u f)
    (ok : qSlab.RateOK v u) (hx : x ∈ qSlab.dom) (hr : u x ≤ r)
    (h : ∀ s : 𝓡, ‖s‖ < r⁻¹ → x + s • v ∈ qSlab.dom → ‖f (x + s • v)‖ ≤ M) :
    RateAt v r f x M := by
  obtain ⟨A, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := ok.step x hx
  have hp := ok.pos x hx
  let c := cpowN (Real.log (u x / r))
  have hc : ‖c‖ = u x / r :=
    (norm_cpowN _).trans (Real.exp_log (div_pos hp (hp.trans_le hr)))
  have hcs : ‖c * s‖ = r⁻¹ := by trop [hs, hc, hp, hr]
  apply promote_segment (B := A) (hp.trans_le hr) hcs
  intro a ha hn
  obtain ⟨hy, hy'⟩ := hg (a * c)
    ⟨mul_nonneg ha (cpowN_pos _).le, unit_le (by trop [hn, hc, hp, hr])⟩
  rw [mul_assoc] at hy hy'
  exact ⟨hy, (hf _ hy).mono (ok.pos _ hy).le (hy'.trans hr) le_rfl,
    h _ (by trop [hcs, hp, hr, hn]) hy⟩

namespace Radial

/-- Promotion for radial estimates, again also at coarser rate. -/
theorem promote (hf : Radial w f) (hx : x ∈ qSlab.dom) (hr : R w x ≤ r)
    (h : ∀ s : 𝓡, ‖s‖ < r⁻¹ → x + s • radial x ∈ qSlab.dom →
      ‖f (x + s • radial x)‖ ≤ M) :
    RateAt (radial x) r f x M := by
  obtain ⟨A, hf⟩ := hf
  have hl := (rad_one ..).trans_le hr
  obtain ⟨s, hs, hg⟩ := radial_step hx hl.le
  apply promote_segment (B := A) (zero_lt_one.trans hl) hs
  intro a ha hn
  have hy := hg a ⟨ha, unit_le hn⟩
  have ht : ‖a * s‖ < r⁻¹ := by trop [hs, hn, hl]
  have ht' := ht.trans (inv_lt_one_of_one_lt₀ hl)
  refine ⟨hy, ?_, h _ ht hy⟩
  have hb : ‖1 + a * s‖ = 1 := by trop [ht']
  have hne : 1 + a * s ≠ 0 := norm_pos_iff.mp (by rw [hb]; exact zero_lt_one)
  have prev := (hf _ hy).smul_dir (1 + a * s)⁻¹
  rw [radial_move hx ht', inv_smul_smul₀ hne, norm_inv, hb, inv_one, one_mul,
    (Same.radialStep hx ht').shell.rad] at prev
  exact prev.mono (rad_pos ..).le hr le_rfl

theorem of_local (hf : Radial w f) (hx : x ∈ qSlab.dom) (h : LocalBd x f M) :
    RateAt (radial x) (R w x) f x M :=
  hf.promote hx le_rfl fun _ hs hy =>
    h _ hy (.radialStep hx (hs.trans (inv_lt_one_of_one_lt₀ (rad_one ..))))

theorem at_norm (hf : Radial w f) (hx : x ∈ qSlab.dom) :
    RateAt (radial x) (R w x) f x ‖f‖ :=
  hf.of_local hx (.norm _ _)

theorem iff : Radial w f ↔ ∀ x ∈ qSlab.dom, RateAt (radial x) (R w x) f x ‖f‖ :=
  ⟨fun h _ => h.at_norm, fun h => ⟨_, h⟩⟩

theorem closed : IsClosed {f | Radial w f} := by
  simp_rw [iff, RateAt, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_le (((TrigonometricField.continuous_apply x).comp (pdn (radial x) n).continuous).norm)
      (continuous_norm.mul continuous_const)

theorem zero : Radial w 0 := ⟨0, fun _ _ => .zero⟩

theorem add (hf : Radial w f) (hg : Radial w g) : Radial w (f + g) :=
  ⟨_, fun _ hx => (hf.at_norm hx).add_max (hg.at_norm hx)⟩

theorem star (hf : Radial w f) : Radial w (star f) :=
  ⟨_, fun _ hx => (hf.at_norm hx).star⟩

theorem smul (hf : Radial w f) (c : 𝓒) : Radial w (c • f) :=
  ⟨_, fun _ hx => (hf.at_norm hx).smul c⟩

theorem mul (hf : Radial w f) (hg : Radial w g) : Radial w (f * g) :=
  ⟨_, fun _ hx => (hf.at_norm hx).mul (hg.at_norm hx)⟩

/-! ## Derivative stability -/

private theorem pd_aux (hx : x ∈ qSlab.dom) (hr : 1 ≤ r) (n)
    (hf : ∀ y ∈ qSlab.dom, Same x y → RateAt (radial y) r f y M)
    (hv : v ∈ qSlab.cap) : Level x r M n (pd v f) := by
  induction n generalizing f M v with
  | zero =>
    -- Ordinary cap interpolation
    have rate := (Rate.of_cap hv f).promote (.of_cap hv) hx fun _ ha hy =>
      (hf _ hy (.cap x hv (by simpa using ha.le))).val
    exact .init (by simpa using rate.pd.val)
  | succ n ih =>
    apply (ih hf hv).step hx hr
    have hY : ∀ y ∈ qSlab.dom, Same x y → RateAt (radial y) r (Y (mode x) f) y (M * r) := by
      intro y hy s
      rw [← s.shell.mode_eq]
      exact rate_Y hy hr (hf _ hy s)
    apply ((ih hY hv).add (((ih hf (project_cap x hv)).pay hr).neg)).congr hx
    filter_upwards [Y_comm hx f v] with _ he
    rw [TrigonometricField.add_apply, he, TrigonometricField.add_apply,
      TrigonometricField.neg_apply, add_neg_cancel_right]

theorem derivative (hf : Radial w f) (v) : Radial w (pd v f) := by
  obtain ⟨s, hs, hv⟩ := qSlab.exists_cap v
  have h : Radial w (pd (s • v) f) := by
    refine ⟨‖f‖, fun x hx n => pd_aux hx (rad_one ..).le n ?_ hv⟩
    intro y hy k
    rw [← k.shell.rad]
    exact hf.at_norm hy
  simpa only [algebraMap_smul, pd_smul_dir, inv_smul_smul₀ hs] using h.smul ((s⁻¹ : 𝓡) : 𝓒)

end Radial

/-! ## Changing directions

A sharp first-derivative estimate on each patch can be iterated,
by derivative stability, to give a rate.
-/

private theorem via_first (hx : x ∈ qSlab.dom) (P : QFld → Prop)
    (der : ∀ g, P g → P (pd v g))
    (bound : ∀ g, P g → ∀ A, LocalBd x g A → LocalBd x (pd v g) (A * r))
    (hf : P f) : RateAt v r f x ‖f‖ := by
  suffices ∀ n g, P g → ∀ A, LocalBd x g A → ‖pdn v n g x‖ ≤ A * r ^ n from
    fun n => this n f hf ‖f‖ (.norm _ _)
  intro n
  induction n with
  | zero => exact fun _ _ _ h => by simpa using h.val hx
  | succ n ih =>
    intro g hg A h
    rw [pdn_succ, pow_succ', ← mul_assoc]
    exact ih _ (der g hg) _ (bound g hg A h)

/-- Trade speed derivatives for axial and radial ones. -/
theorem speed_trade (hx : x ∈ qSlab.dom) (f : QFld) :
    ‖pd eQ f x‖ ≤ max ‖pd (radial x) f x‖ (‖arm x‖ * ‖pd ez f x‖) := by
  rw [radial_eq, pd_add_dir, pd_smul_dir, pd_smul_dir, TrigonometricField.add_apply,
    TrigonometricField.smul_apply, TrigonometricField.smul_apply]
  trop [norm_q hx]

theorem to_speed (hz : Rate ez (χ w) f) (hr : Radial w f) :
    Rate eQ (Rq w) f := by
  refine ⟨‖f‖, fun x hx => via_first hx (fun g => Rate ez (χ w) g ∧ Radial w g)
    (fun _ h => ⟨h.1.pd (ok_x w) _, h.2.derivative _⟩) ?_ ⟨hz, hr⟩⟩
  intro g hg A h y hy s
  have p : 0 ≤ A := (norm_nonneg _).trans (h.val hx)
  have br := (hg.2.of_local hy (h.shift s)).pd.val
  have bz := (hg.1.promote (ok_x w) hy fun _ ht hu =>
    h _ hu (s.trans (.zStep (phase_le_x ..) ht.le))).pd.val
  rw [← s.qEq w]
  trop [p, br, bz, speed_trade hy g, arm_x w y, radial_le_q w (z y) y.2,
    x_pos w (z y) y.2, rad_pos w (z y)]

theorem radial_of_rates (hz : Rate ez (fun x => normalRate w (z x)) f)
    (hq : Rate eQ (R w) f) : Radial w f := by
  refine ⟨‖f‖, fun x hx => via_first hx
    (fun g => Rate ez (fun x => normalRate w (z x)) g ∧ Rate eQ (R w) g)
    (fun _ h => ⟨h.1.pd (ok_normal w) _, h.2.pd (ok_radial w) _⟩) ?_ ⟨hz, hq⟩⟩
  intro g hg A h y hy s
  have p : 0 ≤ A := (norm_nonneg _).trans (h.val hx)
  have bz := (hg.1.promote (ok_normal w) hy fun _ ht hu =>
    h _ hu (s.trans (.zStep (le_max_left ..) ht.le))).pd.val
  have bq := (hg.2.promote (ok_radial w) hy fun _ ht hu =>
    h _ hu (s.trans (.qStep _ (ht.trans (inv_lt_one_of_one_lt₀ (rad_one ..)))))).pd.val
  rw [s.shell.normal w] at bz
  rw [s.rEq w] at bq
  rw [radial_eq, pd_add_dir, pd_smul_dir, pd_smul_dir, TrigonometricField.add_apply,
    TrigonometricField.smul_apply, TrigonometricField.smul_apply]
  trop [p, bz, bq, norm_q hx, arm_normal w x, normal_pos w (z x), rad_pos w (z x)]

/-! ## Support condition, and invariance under chirps -/

def ShortIf (k : 𝓡) (f : QFld) : Prop :=
  ∀ x ∈ qSlab.dom, ‖emissionTimescale‖ < ‖z x‖ → k ≠ 0 → f x = 0

abbrev Live (i : Label) (f : QFld) := ShortIf (Label.ω i) f

namespace ShortIf

variable {k : 𝓡}

theorem ev (h : ShortIf k f) (hx : x ∈ qSlab.dom) (hz : ‖emissionTimescale‖ < ‖z x‖) (hk : k ≠ 0) :
    f =ᶠ[𝓝 x] ⇑(0 : QFld) := by
  filter_upwards [ev_dom hx, Same.eventually x] with y hy s
  exact h _ hy (not_le.mp (s.shell.near.not.mpr hz.not_ge)) hk

theorem derivative (h : ShortIf k f) (v) : ShortIf k (pd v f) := by
  intro x hx hz hk
  simpa using TrigonometricField.pdn_congr_of_eventuallyEq hx hx (ev h hx hz hk) v 1

theorem add (h : ShortIf k f) (g' : ShortIf k g) : ShortIf k (f + g) := by
  intro x hx hz hk
  simp [h x hx hz hk, g' x hx hz hk]

theorem sub (h : ShortIf k f) (g' : ShortIf k g) : ShortIf k (f - g) := by
  intro x hx hz hk
  simp [h x hx hz hk, g' x hx hz hk]

theorem mul (h : ShortIf k f) (g) : ShortIf k (g * f) := by
  intro x hx hz hk
  simp [h x hx hz hk]

end ShortIf

private theorem chirp_level (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hr : 1 ≤ r) (i) :
    RateAt (radial x) r (chirp i) x 1 := by
  intro n
  change Level ..
  induction n with
  | zero => exact .init (norm_chirp_apply i x).le
  | succ n ih =>
    apply ih.step hx hr
    have h0 : Level x r (1 * r) n 0 := by
      have := zero_le_one.trans hr
      rw [Level, map_zero, TrigonometricField.zero_apply, norm_zero]
      positivity
    apply h0.congr hx
    filter_upwards [ev_dom hx, ev_near hz] with y hy h
    rw [mode_near hz, ← mode_near h, Y_at hy, pd_chirp _ hy h, fee_radial _ hy h,
      zero_mul, TrigonometricField.zero_apply]

variable {i : Label}

theorem Radial.chirp_mul (hf : Radial w f) (hs : Live i f) :
    Radial w (chirp i * f) := by
  by_cases hk : Label.ω i = 0
  · rwa [chirp_one hk, one_mul]
  refine ⟨‖f‖, fun x hx => ?_⟩
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · simpa only [one_mul] using!
      (chirp_level hx hz (rad_one ..).le i).mul (hf.at_norm hx)
  · exact RateAt.congr hx hx ((hs.mul _).ev hx hz hk)
      (RateAt.zero.mono_amp (rad_pos ..).le (norm_nonneg f))

theorem Radial.star_chirp_mul (hf : Radial w f) (hs : Live i f) :
    Radial w (Star.star (chirp i) * f) := by
  rw [star_chirp]
  exact hf.chirp_mul (fun _ hx hz hk => hs _ hx hz (by simpa using hk))

theorem chirp_diff (hs : Live i f) (v) :
    pd v (chirp i * f) = chirp i * (pd v f + fee i v * f) := by
  by_cases hk : Label.ω i = 0
  · simp [chirp_one hk, fee_zero hk]
  rw [pd_mul, mul_add, add_comm]
  congr 1
  ext x hx
  rw [TrigonometricField.mul_apply, TrigonometricField.mul_apply, TrigonometricField.mul_apply]
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · rw [pd_chirp i hx hz]; ring
  · simp [hs x hx hz hk]

end HarmonicTransfer.Compact

end

end OAI.MathematicalPhysics.NavierStokes
