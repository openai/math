module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Radial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.NormEstimates.Absorption

/-!
# Symbol calculus

* Operators. We usually work by iterating these on the coefficient
  itself. Via conjugation (by chirp or envelope modulation),
  ordinary derivative interpolation sharpens estimates.
* Absorption, overlap, traces.
* Symbol algebra, derivatives, embedding of macro packets,
  incoming beams. Every label, not just resonant ones, has costs in
  **both** gauges. This simplifies the algebra.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]
open Compact
attribute [-simp] norm_cpowN

variable {w : Width}

namespace Compact

open TrigonometricField

variable {i j : Label} {f g : QFld} {x : Coord} {M r : ℝ}

/-! ## Operators -/

/-- Rate test with a general operator. -/
def Test (L : QFld → QFld) (r : ℝ) (f : QFld) (x : Coord) (M : ℝ) : Prop :=
  ∀ n, ‖L^[n] f x‖ ≤ M * r ^ n

namespace Test

variable {L : QFld → QFld}

theorem val (h : Test L r f x M) : ‖f x‖ ≤ M := by simpa using h 0

theorem first (h : Test L r f x M) : ‖L f x‖ ≤ M * r := by simpa using h 1

theorem next (h : Test L r f x M) : Test L r (L f) x (M * r) := by
  intro n
  rw [mul_assoc, ← pow_succ']
  exact h (n + 1)

theorem mono (h : Test L r f x M) (hr : 0 ≤ r) {s} (hs : r ≤ s) : Test L s f x M :=
  fun n => (h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs n)
    ((norm_nonneg _).trans h.val))

/-- Exchange commuting operators with a zeroth-order difference at the point. -/
theorem transfer (h : Test L r f x M) {L' : QFld → QFld} (comm : Function.Commute L L')
    (diff : ∀ g, ‖L' g x - L g x‖ ≤ ‖g x‖ * r) (hr : 0 ≤ r) : Test L' r f x M := by
  intro n
  induction n generalizing f M with
  | zero => exact h 0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := L'^[n] f
    have d : ‖L' g x - L g x‖ ≤ M * r ^ (n + 1) := (diff g).trans
      ((mul_le_mul_of_nonneg_right (ih h) hr).trans_eq (by rw [mul_assoc, pow_succ]))
    have b : ‖L g x‖ ≤ M * r ^ (n + 1) := by
      rw [show L g = _ from comm.iterate_right n f, pow_succ', ← mul_assoc]
      exact ih h.next
    exact um_pass d b

end Test

abbrev ik (w : Width) (i : Label) : 𝓒 := cI * w.κ i

def E (w : Width) (i : Label) (f : QFld) := pd ez f - fconst (ik w i) * f
def X (i : Label) (f : QFld) := pd ez f - fconst (iw i) * invFld * f
def J (i : Label) (f : QFld) := pd et f + fconst (iw i) * f

theorem ShortIf.X {k} (h : ShortIf k f) (i) : ShortIf k (X i f) :=
  (h.derivative ez).sub (h.mul _)
theorem ShortIf.J {k} (h : ShortIf k f) (i) : ShortIf k (J i f) :=
  (h.derivative et).add (h.mul _)

private theorem conjugate {v : Coord} {U L : QFld → QFld} {P : QFld → Prop}
    (hf : P f) (step : ∀ g, P g → P (L g))
    (op : ∀ g, P g → pd v (U g) = U (L g))
    (unit : ∀ g, ‖U g x‖ = ‖g x‖) :
    RateAt v r (U f) x M ↔ Test L r f x M := by
  refine forall_congr' fun n => ?_
  have eq : pdn v n (U f) = U (L^[n] f) := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => rw [pdn_succ, op _ hf, ih (step _ hf), Function.iterate_succ_apply]
  rw [eq, unit]

theorem rate_E :
    RateAt ez r (zenv w i f) x M ↔ Test (E w i) r f x M := by
  apply conjugate (P := fun _ => True) trivial (fun _ _ => trivial) _ (fun _ => norm_zenv_apply ..)
  intro _ _; exact dz_zenv ..

theorem rate_J :
    RateAt et r (tenv i f) x M ↔ Test (J i) r f x M := by
  apply conjugate (P := fun _ => True) trivial (fun _ _ => trivial) _ (fun _ => norm_tenv_apply ..)
  intro _ _; exact dt_tenv ..

theorem norm_unchirp (i f x) : ‖(chirp i * f) x‖ = ‖f x‖ := by
  rw [TrigonometricField.mul_apply, norm_mul, norm_chirp_apply, one_mul]

theorem unchirp_X (hs : Live i f) : pd ez (chirp i * f) = chirp i * X i f := by
  rw [chirp_diff hs, fee_space, neg_mul, ← sub_eq_add_neg, X]

theorem rate_X (hs : Live i f) :
    RateAt ez r (chirp i * f) x M ↔ Test (X i) r f x M :=
  conjugate hs (fun _ h => h.X i) (fun _ => unchirp_X) (fun _ => norm_unchirp ..)

theorem t_chirp (hs : Live i f) :
    Rate et (fun _ => w.tRate) (chirp i * f) ↔ TSlow w i f := by
  refine exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [rate_J]
  apply conjugate hs (fun _ h => h.J i) _ (fun _ => norm_unchirp ..)
  intro _ h
  rw [chirp_diff h, fee_time, J]

/-! ## Detuning -/

def detune (w : Width) (i : Label) (q : 𝓡) := w.κ i * q - Label.ω i

theorem EX_comm (w i) : Function.Commute (E w i) (X i) := by
  intro f
  simp only [E, X, map_sub, pd_mul, pd_fc, pd_inv_zero snd_ez]
  ring

theorem q_inv (hx : x ∈ qSlab.dom) : x.2 * invFld x = 1 := by
  rw [← speedFld_apply hx, ← mul_apply, speed_inv, one_apply]

theorem q_mul_X (hx : x ∈ qSlab.dom) (i f) :
    x.2 * X i f x = x.2 * pd ez f x - iw i * f x := by
  change x.2 * (pd ez f x - iw i * invFld x * f x) = _
  rw [mul_sub, ← mul_assoc, mul_left_comm (_ : 𝓒) (iw i), q_inv hx, mul_one]

theorem E_apply (w i f x) :
    E w i f x = pd ez f x - cI * w.κ i * f x := rfl

theorem EX_norm (w i f) (hx : x ∈ qSlab.dom) :
    ‖X i f x - E w i f x‖ = ‖f x‖ * ‖detune w i x.2‖ := by
  have eq : (x.2 : 𝓒) * (X i f x - E w i f x) = cI * (f x * detune w i x.2) := by
    rw [mul_sub, q_mul_X hx, E_apply, iw, detune, map_sub, map_mul]
    ring
  simpa [norm_mul, norm_q hx] using congrArg norm eq

theorem test_shift (hx : x ∈ qSlab.dom) (hr : ‖detune w i x.2‖ ≤ r) :
    Test (E w i) r f x M ↔ Test (X i) r f x M := by
  have pos := (norm_nonneg _).trans hr
  have d (g) : ‖X i g x - E w i g x‖ ≤ ‖g x‖ * r := by
    rw [EX_norm w i g hx]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  exact ⟨fun h => h.transfer (EX_comm w i) d pos, fun h =>
    h.transfer (EX_comm w i).symm (fun g => um_symm (d g)) pos⟩

theorem detune_bound (w i) (hx : x ∈ qSlab.dom) :
    ‖detune w i x.2‖ ≤ ‖w.κ i‖ := by
  unfold detune
  exact um_sub (um_mul_right le_rfl (norm_q hx).le) (w.norm_ω_le_κ i)

theorem ω_zero (hk : w.κ i = 0) : Label.ω i = 0 := by
  simpa [hk] using w.norm_ω_le_κ i

theorem ShortIf.live (h : ShortIf (w.κ i) f) : Live i f :=
  fun _ hx hz hk => h _ hx hz (fun e => hk (ω_zero e))

theorem Symbol.short (h : Symbol w i f) : ShortIf (w.κ i) f := h.far
theorem Symbol.live (h : Symbol w i f) : Live i f := h.short.live

theorem resonance (hx : x ∈ qSlab.dom) (hk : ‖detune w i x.2‖ < ‖w.κ i‖) :
    Central x.2 := by
  rcases Label.cases i with h | h | h
  · exact .inl (h.norm_sub_one_lt (w.detuning_lt (by tfast) (norm_q hx).le
      (hk.trans_le (w.norm_κ_le i))))
  · exact .inr (h.norm_sub_two_lt (w.detuning_lt (by tfast) (norm_q hx).le
      (hk.trans_le ((w.norm_κ_le_k i).trans_eq h.norm_k))))
  · rw [detune, h.ω_eq, sub_zero, norm_mul, norm_q hx, mul_one] at hk
    exact (lt_irrefl _ hk).elim

theorem detune_norm (w i) (hx : x ∈ qSlab.dom) (hq : ¬ Central x.2) :
    ‖detune w i x.2‖ = ‖w.κ i‖ :=
  (detune_bound w i hx).antisymm (le_of_not_gt (fun h => hq (resonance hx h)))

/-! ## Estimates -/

abbrev EA (w : Width) (i : Label) (u : Coord → ℝ) (f : QFld) :=
  Rate ez u (zenv w i f)

abbrev EA0 (w : Width) (i : Label) (f : QFld) :=
  EA w i (fun _ => w.zMax) f

abbrev XA (w : Width) (i : Label) (f : QFld) := Rate ez (χ w) (chirp i * f)

variable {u : Coord → ℝ}

theorem sharp_E (hf : EA w i u f) (ok : qSlab.RateOK ez u)
    (hx : x ∈ qSlab.dom) (hr : u x ≤ r)
    (bound : ∀ s : 𝓡, ‖s‖ < r⁻¹ → ‖f (x + s • ez)‖ ≤ M) : Test (E w i) r f x M :=
  rate_E.mp (sharpen hf ok hx hr fun s hs _ =>
    (norm_zenv_apply ..).trans_le (bound s hs))

theorem sharp_X (hf : XA w i f) (live : Live i f)
    (hx : x ∈ qSlab.dom) (hr : χ w x ≤ r)
    (bound : ∀ s : 𝓡, ‖s‖ < r⁻¹ → ‖f (x + s • ez)‖ ≤ M) : Test (X i) r f x M :=
  (rate_X live).mp (sharpen hf (ok_x w) hx hr fun s hs _ =>
    (norm_unchirp ..).trans_le (bound s hs))

theorem sharp_J (hf : TSlow w i f) (hx : x ∈ qSlab.dom) (hr : w.tRate ≤ r)
    (bound : ∀ s : 𝓡, ‖s‖ < r⁻¹ → x + s • et ∈ qSlab.dom → ‖f (x + s • et)‖ ≤ M) :
    Test (J i) r f x M :=
  rate_J.mp (sharpen hf.rate (Panel.rate_tRate w) hx hr fun s hs hy =>
    (norm_tenv_apply ..).trans_le (bound s hs hy))

theorem Symbol.E_norm (hf : Symbol w i f) (hx : x ∈ qSlab.dom) :
    Test (E w i) (envRate w x) f x ‖f‖ :=
  sharp_E hf.z (ok_env w) hx le_rfl fun _ _ => norm_apply_le ..

theorem Symbol.X_norm (hf : Symbol w i f) (hx : x ∈ qSlab.dom) :
    Test (X i) (χ w x) f x ‖f‖ :=
  sharp_X hf.x hf.live hx le_rfl fun _ _ => norm_apply_le ..

theorem coarse_E (h : EA w i (envRate w) f) : EA0 w i f :=
  h.mono (fun _ _ => (env_pos ..).le) (fun _ _ => env_le ..)

theorem ok_coarse (w : Width) : qSlab.RateOK ez (fun _ => w.zMax) :=
  Panel.rate_z w.zMax_pos

/-! ## Absorption -/

/-- Absorb a term with a strict valuation saving, by taking the supremum
of pointwise norms on the patch. -/
theorem absorb (P : Coord → Prop) (hx : x ∈ qSlab.dom) (px : P x)
    {d : ℝ} (hr : 0 ≤ r) (gap : r < d) (hp : 0 ≤ M)
    (bound : ∀ A, 0 ≤ A → (∀ y ∈ qSlab.dom, P y → ‖f y‖ ≤ A) →
      ∀ y ∈ qSlab.dom, P y → ‖f y‖ * d ≤ max M (A * r)) :
    ‖f x‖ * d ≤ M := by
  have test : AbsorptionTest (fun A => ∀ y ∈ qSlab.dom, P y → ‖f y‖ ≤ A) :=
    .all fun _ => .all fun _ => .all fun _ => .bound _
  have pos := hr.trans_lt gap
  rw [← le_div_iff₀ pos]
  refine test.absorb ⟨‖f‖, fun _ _ _ => norm_apply_le ..⟩ ?_ x hx px
  intro A hA h
  exact ⟨max M (A * r) / d, by trop [hp, hr, gap, hA], fun y hy py =>
    (le_div_iff₀ pos).mpr (bound A ((div_nonneg hp pos.le).trans hA.le) h y hy py)⟩

/-- In a region with detuning strictly exceeding the axial envelope
rate, absorb the axial envelope derivative. Useful both to prove
overlap and for nonresonance gains; in the latter, estimate X using
the transport equation. -/
theorem absorb_detune (P : Coord → Prop) (hf : EA w i u f)
    (ok : qSlab.RateOK ez u) (hx : x ∈ qSlab.dom) (px : P x)
    (loc : ∀ y ∈ qSlab.dom, P y → u y ≤ r ∧ y.2 = x.2)
    (step : ∀ y ∈ qSlab.dom, P y → ∀ s : 𝓡, ‖s‖ < r⁻¹ → P (y + s • ez))
    (hr : r < ‖detune w i x.2‖) (hp : 0 ≤ M)
    (b : ∀ A, 0 ≤ A → (∀ y ∈ qSlab.dom, P y → ‖f y‖ ≤ A) →
      ∀ y ∈ qSlab.dom, P y → ‖X i f y‖ ≤ max M (A * r)) :
    ‖f x‖ * ‖detune w i x.2‖ ≤ M := by
  have pos := ((ok.pos _ hx).trans_le (loc x hx px).1).le
  apply absorb P hx px pos hr hp
  intro A ha h y hy py
  have e := (sharp_E hf ok hy (loc y hy py).1
    fun s hs => h _ (Panel.step_ez_mem hy s) (step y hy py s hs)).first
  rw [← (loc y hy py).2, ← EX_norm w i f hy]
  exact um_sub (b A ha h y hy py) (le_max_of_le_right e)

/-- In fact, detuning lies within max of the *local* rates. -/
theorem Symbol.aligned (hf : Symbol w i f) (hx : x ∈ qSlab.dom) (he : f x ≠ 0) :
    ‖detune w i x.2‖ ≤ max (envRate w x) (χ w x) := by
  let r := max (envRate w x) (χ w x)
  let P (y : Coord) := envRate w y ≤ r ∧ χ w y ≤ r ∧ y.2 = x.2
  have step (y) (hy : y ∈ qSlab.dom) (py : P y) (s : 𝓡) (hs : ‖s‖ < r⁻¹) :
      P (y + s • ez) := by
    have k := Same.zStep ((phase_le_x ..).trans py.2.1) hs.le
    have ht := (hs.trans_le (inv_anti₀ (env_pos ..) py.1)).trans (env_inv ..)
    exact ⟨(env_z w hy ht).trans_le py.1, (k.xEq w).trans_le py.2.1, by simpa using py.2.2⟩
  by_contra! hr
  apply (mul_pos (norm_pos_iff.mpr he)
    ((lt_max_of_lt_left (env_pos ..)).trans hr)).not_ge
  apply absorb_detune P hf.z (ok_env w) hx ⟨le_max_left .., le_max_right .., rfl⟩
    (fun _ _ p => ⟨p.1, p.2.2⟩) step hr le_rfl
  intro A ha h y hy py
  exact le_max_of_le_right (sharp_X hf.x hf.live hy py.2.1
    fun s hs => h _ (Panel.step_ez_mem hy s) (step y hy py s hs)).first

theorem Symbol.overlap (hf : Symbol w i f) (hx : x ∈ qSlab.dom) (he : f x ≠ 0) :
    ‖detune w i x.2‖ ≤ max w.zMax (phaseRate (Frame.z x)) :=
  (hf.aligned hx he).trans (max_le (le_max_of_le_left (env_le ..)) (x_le ..))

theorem Symbol.exterior_core (hf : Symbol w i f) (hx : x ∈ qSlab.dom)
    (hq : ¬ Central x.2) (he : f x ≠ 0) : ‖Frame.z x‖ * ‖w.κ i‖ ≤ ‖B‖ := by
  by_cases hk : w.κ i = 0
  · simp [hk]
  have h := (detune_norm w i hx hq).symm.trans_le (hf.overlap hx he)
  trop [h, Width.zMax_lt_norm_κ hk, w.zMax_pos, phase_pay (Frame.z x)]

theorem E_dead (hx : x ∈ qSlab.dom) (h : f =ᶠ[𝓝 x] ⇑(0 : QFld))
    (hr : 0 ≤ r) (hp : 0 ≤ M) : Test (E w i) r f x M := by
  apply rate_E.mp
  apply RateAt.congr hx hx _ (RateAt.zero.mono_amp hr hp)
  filter_upwards [h, ev_dom hx] with y hy hm
  rw [zenv_apply _ _ _ hm, hy, TrigonometricField.zero_apply, mul_zero]

/-- At exterior speed the macro axial rate is attained. -/
theorem Symbol.exterior_rate (hf : Symbol w i f) (hx : x ∈ qSlab.dom)
    (hq : ¬ Central x.2) : Test (E w i) (eRate w (Frame.t x) (Frame.z x)) f x ‖f‖ := by
  by_cases hk : w.κ i = 0
  · rcases min_le_iff.mp (trace_rate w hx hq) with h | h
    · exact (hf.E_norm hx).mono (env_pos ..).le h
    · exact (test_shift hx ((detune_bound w i hx).trans (by
        rw [hk, norm_zero]; exact (eRate_pos ..).le))).mpr ((hf.X_norm hx).mono (x_pos ..).le h)
  rcases le_or_gt ‖Frame.z x‖ ‖B‖ with hz | hz
  · apply (hf.E_norm hx).mono (env_pos ..).le
    rw [eRate_eq _ _ hz, env_era _ hx (hz.trans_lt (by tfast))]
  · apply E_dead hx _ (eRate_pos ..).le (norm_nonneg _)
    filter_upwards [ev_dom hx, Same.eventually x] with y hy s
    by_contra he
    have c := hf.exterior_core hy ((central_iff s.qlt).not.mpr hq) he
    rw [s.shell.norm (Zone.bp.trans hz).le] at c
    trop [c, Width.one_le_norm_κ hk, hz]

/-! ## Symbol algebra -/

theorem symbol_0_iff :
    Symbol w 0 f ↔ Rate et (fun _ => w.tRate) f ∧ Rate ez (envRate w) f ∧
      Rate ez (χ w) f ∧ Radial w f := by
  rw [← tSlow_zero]
  constructor
  · intro h
    exact ⟨h.t, by simpa using h.z, by simpa [chirp_zero] using h.x, h.rad⟩
  · rintro ⟨t, z, x, r⟩
    exact ⟨t, by simpa, by simp, by simpa [chirp_zero], r⟩

theorem Tame.symbol {u} (hu : Tame u) : Symbol w 0 (glaze u) :=
  symbol_0_iff.mpr ⟨hu.time w, hu.space w, hu.axial w, hu.rad w⟩

namespace Symbol

theorem speed : Symbol w 0 speedFld := tame_q.symbol
theorem inv : Symbol w 0 invFld := tame_inv.symbol
theorem clipped : Symbol w 0 zFld := tame_z.symbol

theorem zero : Symbol w i 0 :=
  ⟨.zero, by rw [map_zero]; exact .zero, by simp,
    by rw [mul_zero]; exact .zero, .zero⟩

theorem add (hf : Symbol w i f) (hg : Symbol w i g) : Symbol w i (f + g) :=
  ⟨hf.t.add hg.t, by rw [map_add]; exact hf.z.add hg.z, hf.short.add hg.short,
    by rw [mul_add]; exact hf.x.add hg.x, hf.rad.add hg.rad⟩

theorem smul (hf : Symbol w i f) (c : 𝓒) : Symbol w i (c • f) :=
  ⟨hf.t.smul _, by rw [map_smul]; exact hf.z.smul _,
    by intro _ hx hz hk; rw [TrigonometricField.smul_apply, hf.far _ hx hz hk, smul_zero],
    by rw [mul_smul_comm]; exact hf.x.smul _, hf.rad.smul _⟩

theorem neg (hf : Symbol w i f) : Symbol w i (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Symbol w i f) (hg : Symbol w i g) : Symbol w i (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem one : Symbol w 0 1 :=
  symbol_0_iff.mpr ⟨.one fun _ _ => w.tRate_pos.le,
    .one fun _ _ => (env_pos ..).le, .one fun _ _ => (x_pos ..).le,
    1, fun _ _ => .one (rad_pos ..).le⟩

theorem fc (c) : Symbol w 0 (fconst c) := by
  simpa only [fconst, Algebra.smul_def, mul_one] using (one (w := w)).smul c

theorem rc (a) : Symbol w 0 (rconst a) := fc _

theorem star (hf : Symbol w i f) : Symbol w (-i) (star f) where
  t := hf.t.star
  z := by rw [zenv_neg_star]; exact hf.z.star
  far _ hx hz hk := by
    rw [TrigonometricField.star_apply, hf.far _ hx hz (by simpa using hk), star_zero]
  x := by rw [← star_chirp, ← star_mul']; exact hf.x.star
  rad := hf.rad.star

theorem mul (hf : Symbol w i f) (hg : Symbol w j g) : Symbol w (i + j) (f * g) where
  t := hf.t.mul hg.t
  z := by rw [zenv_mul]; exact hf.z.mul hg.z
  far _ hx hz hk := by
    rw [TrigonometricField.mul_apply]
    by_cases hi : w.κ i = 0
    · rw [hg.far _ hx hz (by simpa [hi] using hk), mul_zero]
    · rw [hf.far _ hx hz hi, zero_mul]
  x := by
    rw [chirp_add, mul_mul_mul_comm]
    exact hf.x.mul hg.x
  rad := hf.rad.mul hg.rad

theorem mul_left (hf : Symbol w 0 f) (hg : Symbol w i g) : Symbol w i (f * g) := by
  simpa only [zero_add] using hf.mul hg

theorem fee_good (i v) : Symbol w 0 (fee i v) := by
  rw [fee, pow_two]
  exact (fc _).mul_left (((rc _).sub ((rc _).mul_left inv)).add
    (((rc _).mul_left clipped).mul_left (inv.mul_left inv)))

theorem derivative (hf : Symbol w i f) (v) : Symbol w i (pd v f) where
  t := hf.t.pd v
  z := hf.z.modulate_pd (.z w i) (ok_env w) v
  far := hf.short.derivative v
  x := by
    have h := hf.x.pd (ok_x w) v
    rw [chirp_diff hf.live, mul_add] at h
    simpa only [add_sub_cancel_right] using h.sub ((fee_good i v).mul_left hf).x
  rad := hf.rad.derivative v

theorem free (hf : Symbol w i f) : Symbol w i (X i f) :=
  (hf.derivative _).sub (((fc _).mul_left inv).mul_left hf)

theorem euler (hf : Symbol w i f) (j) : Symbol w i (Y j f) :=
  (((rc _).mul_left clipped).mul_left (hf.derivative _)).add
    (speed.mul_left (hf.derivative _))

theorem closed (w i) : IsClosed {f | Symbol w i f} := by
  have iff (f) : Symbol w i f ↔ TSlow w i f ∧ EA w i (envRate w) f ∧
      ShortIf (w.κ i) f ∧ XA w i f ∧ Radial w f :=
    ⟨fun h => ⟨h.t, h.z, h.far, h.x, h.rad⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  simp_rw [iff, ofPred_and]
  refine (isClosed_tSlow w i).inter
    (((isClosed_rate (ok_env w)).preimage (zenv w i).continuous).inter
      (IsClosed.inter ?_ (((isClosed_rate (ok_x w)).preimage
        (continuous_const.mul continuous_id)).inter Radial.closed)))
  simp_rw [ShortIf, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (TrigonometricField.continuous_apply x) continuous_const

theorem wide (hf : Symbol w i f) : Symbol .wide i f := by
  cases w with
  | wide => exact hf
  | narrow =>
    refine ⟨hf.t.widen, ?_, ?_, ?_, ?_⟩
    · obtain ⟨M, h⟩ := hf.z
      refine ⟨M, fun y hy => ?_⟩
      rw [env_wide]
      have h1 := (h y hy).mono (env_pos ..).le ((env_le ..).trans Width.narrow.zMax_le) le_rfl
      exact h1.shiftZ (Width.wide.norm_κ_sub_k i)
    · intro _ hx hz hk
      apply hf.far _ hx hz
      simpa using (show i ≠ 0 by rintro rfl; exact hk (map_zero _))
    · refine hf.x.mono (fun _ _ => (x_pos ..).le) (fun y _ => ?_)
      rw [x_narrow]
      exact (max_le_max le_rfl (zRate_le_wide ..)).trans (normal_le_x ..)
    · refine hf.rad.imp (fun _ h y hy => (h y hy).mono (rad_pos ..).le ?_ le_rfl)
      rw [radialRate, ite_eq_right (by simp)]
      exact rad_le ..

theorem unchirp_t (hf : Symbol w i f) : Rate et (fun _ => w.tRate) (chirp i * f) :=
  (t_chirp hf.live).mpr hf.t

theorem unchirp_q (hf : Symbol w i f) : Rate eQ (Rq w) (chirp i * f) :=
  to_speed hf.x (hf.rad.chirp_mul hf.live)

end Symbol

theorem Radial.free (hf : Radial w f) (i) : Radial w (X i f) := by
  rw [X, sub_eq_add_neg, ← neg_mul]
  exact (hf.derivative _).add ((((Symbol.fc _).mul_left Symbol.inv).neg.rad).mul hf)

theorem coarse_X (hf : EA0 w i f) : EA0 w i (X i f) := by
  rw [EA0, EA, X, map_sub]
  refine (hf.modulate_pd (.z w i) (ok_coarse w) ez).sub ?_
  let b := fconst (iw i) * invFld
  have hb : EA0 w 0 b := coarse_E ((Symbol.fc _).mul_left Symbol.inv).z
  rw [show zenv w i (b * f) = zenv w 0 b * zenv w i f by rw [← zenv_mul, zero_add]]
  exact hb.mul hf

theorem detune_eventually {x} (hx : x ∈ qSlab.dom)
    (h : envRate w x < ‖detune w i x.2‖) :
    ∀ᶠ y in 𝓝 x, envRate w y < ‖detune w i y.2‖ := by
  have c : Continuous (fun y : Coord => ‖detune w i y.2‖) :=
    ((continuous_const.mul continuous_snd).sub continuous_const).norm
  filter_upwards [env_local w hx, (c.tendsto x).eventually (lt_mem_nhds h)]
    with y he hd using he.trans_lt hd

/-- Inject the chirped input where detuning fits within envelope bandwidth. -/
theorem beam
    (ht : Rate et (fun _ => w.tRate) g)
    (hz : Rate ez (fun x => min (envRate w x) (χ w x)) g)
    (hq : Radial w g)
    (hs : ∀ x ∈ qSlab.dom, g x ≠ 0 →
      (w.κ i ≠ 0 → ‖z x‖ ≤ ‖emissionTimescale‖) ∧ ‖detune w i x.2‖ ≤ envRate w x) :
    Symbol w i (star (chirp i) * g) := by
  have pos (x) := (lt_min (env_pos w x) (x_pos w (z x) x.2)).le
  have sg : ShortIf (w.κ i) g := by
    intro _ hx ha k
    by_contra e
    exact ha.not_ge ((hs _ hx e).1 k)

  have sf := sg.mul (star (chirp i))
  refine ⟨?_, ?_, sf, ?_, hq.star_chirp_mul sg.live⟩
  · rwa [← t_chirp sf.live, chirp_cancel]
  · obtain ⟨A, h⟩ := hz
    refine ⟨A, fun x hx => rate_E.mpr ?_⟩
    rcases le_or_gt ‖detune w i x.2‖ (envRate w x) with d | d
    · rw [test_shift hx d, ← rate_X sf.live, chirp_cancel]
      exact (h x hx).mono (pos x) (min_le_left ..) le_rfl
    · apply E_dead hx _ (env_pos ..).le (h x hx).nonneg
      filter_upwards [ev_dom hx, detune_eventually hx d] with y hy hd
      rw [TrigonometricField.mul_apply, TrigonometricField.zero_apply]
      apply mul_eq_zero_of_right
      by_contra e
      exact hd.not_ge (hs y hy e).2
  · rw [chirp_cancel]
    exact hz.mono (fun x _ => pos x) (fun _ _ => min_le_right ..)

theorem Symbol.unchirp (hf : Symbol w i f) {x} (hx : x ∈ qSlab.dom) :
    (chirp i * f) x = wave (-phase i (Frame.t x) (Frame.z x) x.2) * f x := by
  rw [TrigonometricField.mul_apply]
  rcases le_or_gt ‖Frame.z x‖ ‖emissionTimescale‖ with hz | hz
  · rw [chirp_apply i hx hz]
  · by_cases h : Label.ω i = 0
    · simp [chirp_one h, phase, h]
    · simp [hf.live x hx hz h]

end Compact

open TrigonometricField in
/-- A macro packet with the necessary crude speed rate already satisfies
the compact symbol condition. Where its core could be nonzero, the
carrier shift fits in the axial budget; elsewhere exploit vanishing. -/
theorem Packet.Macro.compact {p : Qpkt} (hp : Packet.Macro w p)
    (hq : ∀ i, TrigonometricField.Rate eQ (fun _ => ‖B‖) (p i)) : CompactSym w p := by
  intro i
  have hs : ShortIf (w.κ i) (p i) := by
    intro x hx hz hk
    by_contra e
    trop [hz, hp.core i x hx e, Width.one_le_norm_κ hk]
  have hz := hp.z i
  have pair (x) (hx : x ∈ qSlab.dom) :
      RateAt ez (normalRate w (Frame.z x)) (p i) x ‖p i‖ ∧
      RateAt ez (χ w x) (chirp i * p i) x ‖p i‖ := by
    rcases le_or_gt ‖w.κ i‖ (phaseRate (Frame.z x)) with h | h
    · have e := hz.rateAt hx
      constructor
      · nth_rw 1 [← zenv_zero w (p i)]
        exact (e.mono (zRate_pos ..).le (le_max_right ..) le_rfl).shiftZ (by
          simpa using (le_max_of_le_left (c := zRate w (Frame.z x)) h))
      · apply (rate_X hs.live).mpr
        have d := (detune_bound w i hx).trans (h.trans (phase_le_x w _ x.2))
        exact (test_shift hx d).mp (rate_E.mp
          (e.mono (zRate_pos ..).le (z_le_x ..) le_rfl))
    · have dead : p i =ᶠ[𝓝 x] ⇑(0 : QFld) := by
        filter_upwards [ev_dom hx, Same.eventually x] with y hy s
        by_contra e
        trop [phase_pay (Frame.z x), s.shell.size, h, w.norm_κ_le i, hp.core i y hy e]
      constructor
      · exact RateAt.congr hx hx dead
          (RateAt.zero.mono_amp (normal_pos ..).le (norm_nonneg _))
      · apply RateAt.congr hx hx _
          (RateAt.zero.mono_amp (x_pos ..).le (norm_nonneg _))
        filter_upwards [dead] with _ he
        rw [TrigonometricField.mul_apply, he, TrigonometricField.zero_apply, mul_zero]
  exact {
    t := hp.t i
    z := hz.era.mono (fun _ _ => (eraRate_pos ..).le) (fun _ _ => era_env ..)
    far := hs
    x := ⟨_, fun x hx => (pair x hx).2⟩
    rad := radial_of_rates ⟨_, fun x hx => (pair x hx).1⟩
      ((hq i).mono (fun _ _ => Zone.bp'.le) (fun _ _ => rad_le ..))
  }

/-! ## Packet algebra -/

namespace CompactSym

variable {f g : Qpkt}

theorem closed : IsClosed {f | CompactSym w f} := by
  simp_rw [CompactSym, ofPred_forall]
  exact isClosed_iInter fun i => (Symbol.closed w i).preimage (Pack.continuous_apply i)

theorem single {i x} (hx : Symbol w i x) : CompactSym w (Pack.single i x) :=
  Pack.single_coeff (Symbol w) (fun _ => .zero) hx

theorem one : CompactSym w 1 := single .one

theorem star (hp : CompactSym w f) : CompactSym w (star f) := by
  intro i
  rw [Pack.star_apply]
  simpa only [neg_neg] using (hp (-i)).star

theorem mul (hp : CompactSym w f) (hq : CompactSym w g) : CompactSym w (f * g) := by
  intro i
  refine Pack.mul_apply_mem .zero (fun _ _ => Symbol.add) (Symbol.closed w i) ?_
  rintro j k rfl
  exact (hp j).mul (hq k)

theorem zero : CompactSym w 0 := fun _ => .zero

theorem add (hf : CompactSym w f) (hg : CompactSym w g) : CompactSym w (f + g) :=
  fun i => (hf i).add (hg i)

theorem smul (c : 𝓒) (hf : CompactSym w f) : CompactSym w (c • f) :=
  fun i => (hf i).smul c

theorem wide (hf : CompactSym w f) : CompactSym .wide f := fun i => (hf i).wide

theorem pd (v) (hf : CompactSym w f) : CompactSym w (Packet.pd v f) :=
  fun i => (hf i).derivative v

theorem neg (hf : CompactSym w f) : CompactSym w (-f) := by
  simpa using hf.smul (-1)

theorem sub (hf : CompactSym w f) (hg : CompactSym w g) : CompactSym w (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem rsmul (t : 𝓡) (hf : CompactSym w f) : CompactSym w (t • f) := by
  simpa only [algebraMap_smul] using hf.smul (algebraMap 𝓡 𝓒 t)

theorem cconst (t : 𝓒) : CompactSym w (algebraMap 𝓒 Qpkt t) := by
  simpa only [Algebra.smul_def, mul_one] using (one (w := w)).smul t

def algebra (w : Width) : Subalgebra 𝓒 Qpkt where
  carrier := {f | CompactSym w f}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' := cconst

theorem pow (n : ℕ) (hf : CompactSym w f) : CompactSym w (f ^ n) :=
  (algebra w).pow_mem hf n

theorem sum {ι : Type*} {s : Finset ι} {p : ι → Qpkt}
    (h : ∀ i ∈ s, CompactSym w (p i)) : CompactSym w (∑ i ∈ s, p i) :=
  (algebra w).sum_mem h

theorem dt (hf : CompactSym w f) : CompactSym w (Packet.dt f) := hf.pd _
theorem dz (hf : CompactSym w f) : CompactSym w (Packet.dz f) := hf.pd _
theorem dq (hf : CompactSym w f) : CompactSym w (dq f) := hf.pd _

theorem da (hf : CompactSym w f) : CompactSym w (Packet.da f) :=
  fun i => (hf i).smul _

theorem part (p : Label → Prop) (hf : CompactSym w f) : CompactSym w (f.part p) := by
  intro i
  by_cases h : p i
  · simpa [h] using hf i
  · simpa [h] using Symbol.zero (w := w) (i := i)

theorem mean (hf : CompactSym w f) : CompactSym w (Packet.mean f) :=
  hf.part (Label.m · = 0)

theorem pane (hf : CompactSym w f) : CompactSym w (Packet.pane f) :=
  hf.part (Label.m · ≠ 0)

theorem boost (hf : CompactSym w f) : CompactSym w (Packet.boost f) :=
  fun i => (hf i).smul (Label.cr i)

theorem gz (hf : CompactSym w f) : CompactSym w (Packet.gz f) := by
  rw [Packet.gz_eq]
  exact hf.mean.boost.add hf.pane.dz

theorem inverse (hf : CompactSym w f) (h : ‖f - 1‖ < 1) : CompactSym w (Ring.inverse f) :=
  inverse_induction h hf closed one (fun {_ _} => sub) (fun {_ _} => mul)

end CompactSym
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
