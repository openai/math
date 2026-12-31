module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweepsStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.Coeff
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxialSweep.DerivativeGainsForAxialSweep
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import Mathlib.Analysis.SpecificLimits.Normed
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField HarmonicTransfer.Frame Packet
open scoped FastPack

variable [Scale]

/-- Nominal lane hypotheses for wide solvability. Nominal packets and
material coordinates narrow. Outside the core, no angular velocity;
axial speed close to free (possibly an error larger than free, but then small
compared to |z|/T). -/
public structure SweepData (v δ : V) (p : TrigonometricField qSlab) : Prop where
  vel : VMacro .narrow v
  shift : VMacro .narrow δ
  material : Material v δ
  jac : ‖Jac δ - idMat‖ < 1
  transverse : ∀ r ∈ qSlab.cap, t r = 0 → z r = 0 →
    ‖(pd r δ.1, pd r δ.2)‖ ≤ 1
  start : ∀ x ∈ qSlab.dom, t x ≤ Time.start → ev x δ.2 = 0
  speed : InverseSweeps.Speed p
  core : ∃ r : ℝ, r < 1 ∧ ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖B‖ →
    ‖(ev x (v.1 - Pack.single 0 p), ev x v.2)‖ ≤ r * max 1 ‖p x‖
  exterior : ∀ x ∈ qSlab.dom, ‖B‖ < ‖z x‖ →
    ‖ev x (v.1 - Pack.single 0 p)‖ < max ‖p x‖ (min ‖Om‖ (‖z x‖ / ‖emissionTimescale‖))
  swirl : ∀ x ∈ qSlab.dom, ‖B‖ < ‖z x‖ → ev x v.2 = 0

variable {v δ : V} {p : TrigonometricField qSlab}

theorem SweepData.charted (h : SweepData v δ p) : Charted v :=
  h.material.charted h.vel h.shift h.jac

end HarmonicTransfer.HamiltonJacobi

namespace HarmonicTransfer.HamiltonJacobi.SweepData

/-! Extract the invariant surface and rotor from label zero. -/

open Analysis.AsymptoticField HarmonicTransfer.Frame Packet AxialSweep
open scoped FastPack

variable [Scale] {v δ : V} {p : TrigonometricField qSlab} {x : StripPoint} (h : SweepData v δ p)

theorem zero_norm (r : StripPoint) (f : Qpkt) :
    ‖TrigonometricField.pd r (f 0)‖ ≤ ‖pd r f‖ := Pack.norm_apply_le (pd r f) 0

def slide (f : Qpkt) (hf : RMacro .narrow f) (hj : ‖dz f‖ < 1)
    (ht : ∀ r ∈ qSlab.cap, t r = 0 → z r = 0 → ‖pd r f‖ ≤ 1) : Slide qSlab where
  a := f 0
  real := by conv_rhs => rw [← hf.real, Pack.star_apply, neg_zero]
  jac := (zero_norm ..).trans_lt hj
  transverse r hr h₁ h₂ := (zero_norm ..).trans (ht r hr h₁ h₂)
  time := TrigonometricField.tSlow_zero.mp (hf.macro.t _)
  space := (TrigonometricField.zSlow_zero.mp (hf.macro.z _)).mono
    (fun _ _ => (eRate_pos ..).le) (fun _ _ => eRate_le ..)

include h

theorem small : ‖dz δ.1‖ < 1 ∧ ‖dz δ.2‖ < 1 := by
  have j := h.jac
  rw [Jac, add_sub_cancel_left, Prod.norm_def, Prod.norm_def, Prod.norm_def] at j
  obtain ⟨a, b⟩ := max_lt_iff.mp j
  exact ⟨(max_lt_iff.mp a).1, (max_lt_iff.mp b).1⟩

theorem axis (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) (f : Qpkt) :
    TrigonometricField.dt (f 0) x + v.1 0 x * TrigonometricField.dz (f 0) x = ev x (along v f) 0 := by
  simp only [along_formula, RingHom.map_add, RingHom.map_mul, h.swirl _ hx hz, zero_mul, add_zero,
    h.vel.1.macro.core.ev_far hx hz, Pack.single_zero_mul]
  rfl

theorem axial (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    TrigonometricField.dt (δ.1 0) x + v.1 0 x * TrigonometricField.dz (δ.1 0) x = -(v.1 0 x) := by
  rw [h.axis hx hz, h.material.fst]; rfl

def sheet (h : SweepData v δ p) : Surface qSlab where
  toSlide := slide _ h.shift.1 h.small.1 fun r hr ht hz =>
    (max_le_iff.mp (h.transverse r hr ht hz)).1
  p := p
  speed := h.speed
  exterior x hx hz := by
    have k := (Pack.norm_apply_le _ 0).trans_lt (h.exterior x hx hz)
    rw [ev_apply, Pack.sub_apply, Pack.single_self, TrigonometricField.sub_apply] at k
    have c : ‖TrigonometricField.dz (δ.1 0) x‖ < 1 :=
      (TrigonometricField.norm_apply_le ..).trans_lt ((zero_norm ..).trans_lt h.small.1)
    change ‖TrigonometricField.dt (δ.1 0) x + p x‖ < _
    rw [eq_sub_of_add_eq (h.axial hx hz),
      show ∀ a b c : 𝓒, -a - a * b + c = -(a - c) - ((a - c) + c) * b by intros; ring]
    trop [k, c, hz]

theorem sheet_speed (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    h.sheet.w x = v.1 0 x := by
  have e := congrArg (fun f : TrigonometricField qSlab => f x) h.sheet.Jj.cancel
  rw [Surface.J, TrigonometricField.mul_apply,
    TrigonometricField.add_apply, TrigonometricField.one_apply] at e
  rw [Surface.w, TrigonometricField.neg_apply, TrigonometricField.mul_apply]
  have k : TrigonometricField.dt h.sheet.a x + v.1 0 x *
    TrigonometricField.dz h.sheet.a x = _ := h.axial hx hz
  linear_combination -h.sheet.j x * k + v.1 0 x * e

def turn (h : SweepData v δ p) : Turn h.sheet where
  toSlide := slide _ h.shift.2 h.small.2 fun r hr ht hz =>
    (max_le_iff.mp (h.transverse r hr ht hz)).2
  blank x hx he := by
    change ev x δ.2 0 = 0
    rw [h.start _ hx he]; rfl
  exterior x hx hz := by
    change InverseSweeps.adv h.sheet.w (δ.2 0) x = 0
    simp only [InverseSweeps.adv_eq, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, h.sheet_speed hx hz,
      h.axis hx hz, h.material.snd, RingHom.map_neg, h.swirl _ hx hz, neg_zero]
    rfl

/-- Piece away from label zero, small by the narrow carrier gate. -/
def tip (f : Qpkt) : Qpkt := f - Pack.single 0 (f 0)

omit h in
theorem tip_macro {f} (hf : RMacro .narrow f) : Macro .wide (tip f) :=
  (hf.macro.sub ⟨.single (hf.macro.t _), .single (hf.macro.z _), .single_zero⟩).widen

omit h in
theorem tip_bound {f} (hf : RMacro .narrow f) : ‖tip f‖ ≤ ‖dz f‖ := by
  refine Pack.norm_le fun i => ?_
  rw [tip, Pack.sub_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Pack.single_self, sub_self, norm_zero]; exact norm_nonneg _
  rw [Pack.single_of_ne hi, sub_zero]
  have k := (hf.macro.z i).norm_dz_sub
  rw [norm_sub_rev, Width.κ, Width.zMax] at k
  refine le_trans ?_ (Pack.norm_apply_le (dz f) i)
  change ‖_‖ ≤ ‖TrigonometricField.dz (f i)‖
  trop [k, Label.one_le_norm_k hi]

def size (δ : V) := max ‖tip δ.1‖ ‖tip δ.2‖

theorem lt : size δ < 1 :=
  max_lt ((tip_bound h.shift.1).trans_lt h.small.1) ((tip_bound h.shift.2).trans_lt h.small.2)

end HarmonicTransfer.HamiltonJacobi.SweepData

/-!
## Low-label parametrix

Access the full transport image by a formal Taylor pullback in
the **small** tip of the material displacement. The input being
pulled back is a single angular mode in the axisymmetric system,
already rotated by its material angular phase. The resulting
triangular recurrence displays the mode of its source as an
element of the transport image modulo smaller terms.
-/

namespace HarmonicTransfer.HamiltonJacobi.SweepData

open Analysis.AsymptoticField HarmonicTransfer.Frame Packet AxialSweep
open InverseSweeps (adv)
open scoped FastPack

variable [Scale] {v δ : V} {p : TrigonometricField qSlab}

def Test (f : Qpkt) : Prop := Macro .wide f ∧ Silent f

/-- Within (strict) tolerance of the transport image. -/
def Close (v : V) (A : ℝ) (f : Qpkt) : Prop :=
  ∃ g, Test g ∧ ‖f - along v g‖ < A

section
variable {f g : Qpkt} {A : ℝ}

theorem Test.zero : Test 0 := ⟨.zero, .zero⟩
theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩
theorem Test.mul (hf : Test f) (hg : Macro .wide g) : Test (g * f) :=
  ⟨hg.mul hf.1, hf.2.mul_left _⟩

theorem Close.exact (h : Test f) (ha : 0 < A) : Close v A (along v f) :=
  ⟨f, h, by simpa⟩
theorem Close.small (h : ‖f‖ < A) : Close v A f :=
  ⟨0, .zero, by simpa⟩
theorem Close.add (hf : Close v A f) (hg : Close v A g) : Close v A (f + g) := by
  obtain ⟨x, hx, hx'⟩ := hf
  obtain ⟨y, hy, hy'⟩ := hg
  refine ⟨_, hx.add hy, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact um_add_lt hx' hy'

theorem Close.cancel_nat (n : ℕ) (hf : Close v A (↑(n + 1 : ℕ) * f)) : Close v A f := by
  let k : 𝓒 := (n + 1 : ℕ)
  have hk : ‖k‖ = 1 := norm_natCast_col (Nat.succ_ne_zero _)
  rw [← map_natCast (algebraMap 𝓒 Qpkt), ← Algebra.smul_def] at hf
  obtain ⟨x, hx, hx'⟩ := hf
  refine ⟨k⁻¹ • x, ⟨hx.1.csmul _, hx.2.csmul _⟩, ?_⟩
  rw [map_smul, ← inv_smul_smul₀ (show k ≠ 0 by contrapose! hk; simp [hk]) f,
    ← smul_sub, norm_smul, norm_inv, hk, inv_one, one_mul]
  exact hx'
end

private abbrev e : TrigonometricField qSlab →+* Qpkt := Pack.embed

private theorem along_e (v : V) (f) :
    along v (e f) = e (TrigonometricField.dt f) + v.1 * e (TrigonometricField.dz f) := by
  simp [along_formula, e, Pack.embed_eq, dt, dz, pd_single,
    da_single, TrigonometricField.dt, TrigonometricField.dz]

variable (h : SweepData v δ p)

private abbrev Z (f) := h.sheet.j * TrigonometricField.dz f

private theorem pull_axial (f) :
    along v (e f) = e (adv h.sheet.w f) - along v (tip δ.1) * e (h.Z f) := by
  have k : v.1 + along v (tip δ.1) * e h.sheet.j = e h.sheet.w := by
    change _ + along v (δ.1 - e h.sheet.a) * _ = _
    have J := congrArg e h.sheet.Jj.cancel
    simp only [Surface.J, RingHom.map_mul, RingHom.map_add, RingHom.map_one] at J
    simp only [map_sub, h.material.fst, along_e, Surface.w, RingHom.map_neg, RingHom.map_mul]
    linear_combination -v.1 * J
  simp only [along_e, InverseSweeps.adv_eq, RingHom.map_add, Z, RingHom.map_mul, ← k,
    add_mul, mul_assoc, ← add_assoc, add_sub_cancel_right]

variable (i : Label)

private theorem hm : ‖(Label.m i : 𝓡)‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one ..

private def mode := Pack.single i (h.turn.rotor (Label.m i))
private def spin (δ : V) (i : Label) := Label.im i • tip δ.2

private theorem pull_spin :
    along v (h.mode i) = -along v (spin δ i) * h.mode i := by
  have k (r) : pd r (h.mode i) =
      (algebraMap 𝓒 Qpkt (Label.im i) * e (TrigonometricField.pd r h.turn.a)) * h.mode i := by
    rw [mode, pd_single, h.turn.pd_rotor (hm i), map_intCast]
    change _ = Pack.single 0 (TrigonometricField.const (Label.im i)) * Pack.single 0 _ * _
    simp only [Pack.single_mul_single, add_zero, zero_add]
    rfl
  have ha : da (h.mode i) = Label.im i • h.mode i := by
    rw [mode, da_single, Pack.single_smul]
  have tip_eq : tip δ.2 = δ.2 - e h.turn.a := rfl
  rw [along_formula, spin, map_smul]
  simp only [tip_eq, map_sub, h.material.snd, along_e, dt, dz, k, ha,
    Algebra.smul_def, TrigonometricField.dt, TrigonometricField.dz]
  ring

/-- Unscaled Taylor coefficients. -/
private def term : ℕ → TrigonometricField qSlab → Qpkt
| 0, f => h.mode i * e f
| n + 1, f => tip δ.1 * term n (h.Z f) + spin δ i * term n f

/-- Remainder in the transport identity. -/
private def err (n) (f) :=
  along v (tip δ.1) * h.term i n (h.Z f) +
  along v (spin δ i) * h.term i n f

private theorem err_succ (n) (f) :
    h.err i (n + 1) f = tip δ.1 * h.err i n (h.Z f) + spin δ i * h.err i n f := by
  simp only [err, term]; ring

private def gap (n) (f) :=
  along v (h.term i n f) + h.err i n f - h.term i n (adv h.sheet.w f)

private theorem gap_zero (f) : h.gap i 0 f = 0 := by
  simp only [gap, term, err, along_mul, h.pull_axial, h.pull_spin]
  ring

private theorem gap_succ (n) (f) :
    h.gap i (n + 1) f = h.err i n f +
      (tip δ.1 * h.gap i n (h.Z f) + spin δ i * h.gap i n f) := by
  have comm : adv h.sheet.w (h.Z f) = h.Z (adv h.sheet.w f) := h.sheet.rules.axial _
  simp only [gap, h.err_succ, term, map_add, along_mul, comm]
  unfold err; ring

private theorem triangle (n : ℕ) (f) :
    h.gap i (n + 1) f = (↑(n + 1 : ℕ) : Qpkt) * h.err i n f := by
  induction n generalizing f with
  | zero =>
    simp only [gap_succ, gap_zero, mul_zero, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
  | succ n ih =>
    rw [gap_succ]
    simp only [ih, h.err_succ, Nat.cast_succ]
    ring

variable {f : TrigonometricField qSlab}

private theorem pure_iff (hi : i.low) :
    TrigonometricField.TSlow .wide i f ∧ TrigonometricField.ZSlow .wide i f ↔ Symbol f := by
  rw [TrigonometricField.TSlow, TrigonometricField.zSlow_wide,
    TrigonometricField.tenv_zero_freq hi.ω_eq,
    TrigonometricField.zenv_zero_freq (Width.κ_wide_low hi)]
  exact ⟨fun k => ⟨k.1, k.2⟩, fun k => ⟨k.time, k.space⟩⟩

private theorem base_term (f) :
    h.term i 0 f = Pack.single i (h.turn.rotor (Label.m i) * f) := by
  simp only [term, mode, e, Pack.embed_eq, Pack.single_mul_single, add_zero]

private theorem test_term (hi : i.low) (n) (hf : Symbol f) (hp : TrigonometricField.Silent f) :
    Test (h.term i n f) := by
  induction n generalizing f with
  | zero =>
    rw [base_term]
    have k := (pure_iff i hi).mpr ((h.turn.ball (hm i)).toSymbol.mul hf)
    refine ⟨.single k.1 k.2 (fun _ _ _ => ?_), .single (hp.mul_left _)⟩
    rw [Width.κ_wide_low hi, norm_zero, mul_zero]
    exact norm_nonneg _
  | succ n ih =>
    rw [term]
    have hz : Symbol (h.Z f) := h.sheet.Jj.right.toSymbol.mul (hf.pd _)
    exact ((ih hz ((hp.pd _).mul_left _)).mul (tip_macro h.shift.1)).add
      ((ih hf hp).mul ((tip_macro h.shift.2).csmul _))

theorem size_nonneg (δ : V) : 0 ≤ size δ := by unfold size; positivity

private theorem small_term (n) (hf : Symbol f) :
    ‖h.term i n f‖ ≤ size δ ^ n * ‖f‖ := by
  induction n generalizing f with
  | zero =>
    rw [base_term, Pack.norm_single]
    trop [h.turn.norm_rotor (hm i)]
  | succ n ih =>
    have z : Ball ‖f‖ (h.Z f) :=
      (Ball.z ⟨hf, le_rfl⟩).mul h.sheet.Jj.right
    have ht : ‖tip δ.1‖ ≤ size δ := le_max_left ..
    have hs : ‖spin δ i‖ ≤ size δ := by
      unfold spin size
      trop [Label.norm_im_le i]
    rw [term, pow_succ]
    trop [ih z.toSymbol, z.norm_le, ih hf, ht, hs, pow_nonneg (size_nonneg δ) n]

open Filter Topology

private theorem tends (hf : Symbol f) :
    Tendsto (h.err i · f) atTop (𝓝 0) := by
  have t {g} (hg : Symbol g) : Tendsto (h.term i · g) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => h.small_term i n hg) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (size_nonneg δ) h.lt).mul_const ‖g‖
  have z : Symbol (h.Z f) := h.sheet.Jj.right.toSymbol.mul (hf.pd _)
  unfold err
  simpa using ((t z).const_mul (along v (tip δ.1))).add ((t hf).const_mul (along v (spin δ i)))

variable {A : ℝ}

private theorem absorb (hi : i.low) (hf : Symbol f) (hp : TrigonometricField.Silent f)
    (k : Symbol (adv h.sheet.w f))
    (ha : size δ * ‖adv h.sheet.w f‖ < A) :
    Close v A (h.term i 0 (adv h.sheet.w f)) := by
  have haz : 0 < A := (mul_nonneg (size_nonneg δ) (norm_nonneg _)).trans_lt ha
  -- Descend in n instead of summing the series.
  suffices Close v A (h.err i 0 f) by
    have c := (Close.exact (h.test_term i hi 0 hf hp) haz).add this
    rwa [sub_eq_zero.mp (h.gap_zero i f)] at c
  obtain ⟨n, hn⟩ := ((h.tends i hf).eventually (Metric.ball_mem_nhds _ haz)).exists
  replace hn : Close v A (h.err i n f) := .small (mem_ball_zero_iff.mp hn)
  induction n with
  | zero => exact hn
  | succ n ih =>
    have s : ‖h.term i (n + 1) (adv h.sheet.w f)‖ < A := by
      apply (h.small_term i (n + 1) k).trans_lt
      rw [pow_succ]
      trop [ha, pow_le_one₀ (size_nonneg δ) h.lt.le (n := n),
        size_nonneg δ, pow_nonneg (size_nonneg δ) n]
    apply ih
    apply Close.cancel_nat n
    rw [← h.triangle, gap, sub_eq_add_neg]
    exact ((Close.exact (h.test_term i hi (n + 1) hf hp) haz).add hn).add
      (Close.small ((norm_neg _).trans_lt s))

include h in
/-- Low-label piece of any test right hand side occurs in the
transport range up to a factor given by the size of the tip. -/
theorem low (hi : i.low) {g} (hg : Test g) (ha : size δ * ‖g‖ < A) :
    Close v A (Pack.single i (g i)) := by
  have sym := (pure_iff i hi).mp ⟨hg.1.t i, hg.1.z i⟩
  have hp : TrigonometricField.Silent (g i) := hg.2 i
  have b := h.turn.ball (show ‖-(Label.m i : 𝓡)‖ ≤ 1 from (norm_neg _).trans_le (hm i))
  have s := b.toSymbol.mul sym
  obtain ⟨f, hp', eqn, hf⟩ := h.sheet.solve s (hp.mul_left _)
  have c := h.absorb i hi hf hp' (A := A)
  rw [eqn, base_term, ← mul_assoc, h.turn.spin_back (hm i), one_mul] at c
  apply c s
  trop [ha, Pack.norm_apply_le g i, b.norm_le, size_nonneg δ]

end HarmonicTransfer.HamiltonJacobi.SweepData

/-!
## Wide sweep

For high labels a single detuned flat solve incurs only a small
relative error. Combined with the low-label Taylor argument, this
gives surjectivity.
-/

namespace HarmonicTransfer.HamiltonJacobi.SweepData

open Analysis.AsymptoticField HarmonicTransfer.Frame Packet
open scoped FastPack

variable [Scale] {v δ : V} {p : TrigonometricField qSlab}

theorem along_star (hv : Charted v) (f : Qpkt) :
    along v (star f) = star (along v f) := by
  have h₁ : star v.1 = v.1 := congrArg Prod.fst hv.1
  have h₂ : star v.2 = v.2 := congrArg Prod.snd hv.1
  simp only [along_formula, dt, dz, pd_star, da_star, star_add, star_mul', h₁, h₂]

open Set

def image (v : V) := along v '' {f | Test f}

theorem closed (hv : Charted v) : IsClosed (image v) := by
  rw [image, ← Set.range_domRestrict]
  have c : IsClosed {f | Test f} := isClosed_macro.inter isClosed_silent
  let := c.completeSpace_coe
  refine AntilipschitzWith.isClosed_range (K := Real.toNNReal ‖emissionTimescale‖) ?_
    ((along v).uniformContinuous.comp uniformContinuous_subtype_val)
  rw [antilipschitzWith_iff_le_mul_dist]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  change dist x y ≤ _ * dist (along v x) (along v y)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (norm_nonneg _)]
  exact hv.bound (hx.2.sub hy.2)

theorem Test.along {g} (hg : Test g) (hv : VMacro .narrow v) : Test (along v g) :=
  ⟨hg.1.dt.add ((hv.1.macro.widen.mul hg.1.dz).add (hv.2.macro.widen.mul hg.1.da)),
    hg.2.dt.add ((hg.2.dz.mul_left _).add (hg.2.da.mul_left _))⟩

theorem combine {g : Qpkt} {A : ℝ} (ha : 0 < A)
    (h : ∀ i, Close v A (Pack.single i (g i))) : Close v A g := by
  obtain ⟨s, hs⟩ := ((Pack.hasSum g).eventually (Metric.ball_mem_nhds g ha)).exists
  rw [← sub_add_cancel g (∑ i ∈ s, Pack.single i (g i))]
  refine Close.add (Close.small (by rw [norm_sub_rev, ← dist_eq_norm]; exact hs)) ?_
  exact Finset.sum_induction _ _ (fun _ _ => Close.add)
    (Close.small (by simpa)) (fun i _ => h i)

/-- If the distance to the range were positive, choose a representative
of nearly minimal norm and use the one-label parametrix to improve it. -/
theorem finish (hv : Charted v) (vm : VMacro .narrow v) {r : ℝ}
    (rp : 0 < r) (lt : r < 1)
    (h : ∀ f, Test f → ∀ A, r * ‖f‖ < A → ∀ i, Close v A (Pack.single i (f i))) :
    Onto .wide v := by
  intro g hg
  suffices g ∈ image v by
    obtain ⟨f, hf, rfl⟩ := this
    exact ⟨f, ⟨hf.1, hf.2, hv.uniqueness hf.2.star hf.2 ((along_star hv f).trans hg.real)⟩, rfl⟩
  by_contra n
  have ne : (image v).Nonempty := ⟨_, 0, Test.zero, rfl⟩
  let A := Metric.infDist g (image v)
  have ha : 0 < A := ((closed hv).notMem_iff_infDist_pos ne).mp n
  obtain ⟨_, ⟨f, hf, rfl⟩, he⟩ :=
    (Metric.infDist_lt_iff ne).mp (show A < A / r by trop [ha, rp, lt])
  rw [dist_eq_norm] at he
  obtain ⟨k, hk, e⟩ := combine ha (h _ (Test.sub ⟨hg.macro, hg.silent⟩
    (Test.along hf vm)) _ (by trop [ha, rp, he]))
  rw [sub_sub, ← map_add, ← dist_eq_norm] at e
  exact e.not_ge (Metric.infDist_le_dist_of_mem ⟨_, Test.add hf hk, rfl⟩)

/-! High labels: the flat sweep has gradients which can be paid for
by `max 1 ‖p x‖`, and support in the core, so the residual is small. -/

variable {i : Label} {r : ℝ}

open InverseSweeps

theorem residual {f : TrigonometricField qSlab} {b : Qpkt} {M : ℝ} (rp : 0 < r) (hi : ¬ i.low)
    (hf : InverseSweeps.Band .wide i f) (h : ‖f‖ ≤ M) (hp : ‖p * f‖ ≤ M)
    (hb : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖B‖ → ‖ev x b‖ ≤ r * max 1 ‖p x‖) :
    ‖b * Pack.single i f‖ ≤ r * M := by
  refine norm_le_ev fun x hx => ?_
  rw [RingHom.map_mul, ev_single]
  apply (norm_mul_le ..).trans
  rw [Pack.norm_single]
  rcases le_or_gt ‖z x‖ ‖B‖ with hz | hz
  · have k := (TrigonometricField.norm_apply_le _ x).trans hp
    rw [TrigonometricField.mul_apply] at k
    trop [hb x hx hz, h, k, rp, TrigonometricField.norm_apply_le f x]
  · rw [hf.core _ hx (hz.trans_le
      (le_mul_of_one_le_right (norm_nonneg _) (Width.wide.one_lt_norm_κ hi).le))]
    trop [rp, h]

theorem high (sp : Speed p) (rp : 0 < r)
    (hb : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖B‖ →
      ‖(ev x (v.1 - Pack.single 0 p), ev x v.2)‖ ≤ r * max 1 ‖p x‖)
    (hi : ¬ i.low) {f} (hf : Test f) {A} (ha : r * ‖f‖ < A) :
    Close v A (Pack.single i (f i)) := by
  have k := all_band.mpr hf i
  have nz := norm_pos_iff.mp (zero_lt_one.trans (Width.one_lt_norm_κ .wide hi))
  have s := sp.toFlat.law.solves
  have g := sp.static.fld_band nz k
  obtain ⟨x, y⟩ := sp.static.fld_high k hi
  obtain ⟨x', y'⟩ := sp.static.fld_carrier nz k
  refine ⟨Pack.single i (fld p (f i)), ⟨.single g.t g.z (fun x hx h => le_of_not_gt fun lt =>
    h (g.core x hx lt)), .single g.pre⟩, ?_⟩
  have e : Pack.single i (TrigonometricField.dt (fld p (f i))) +
      Pack.single 0 p * Pack.single i
        (TrigonometricField.dz (fld p (f i))) = Pack.single i (f i) := by
    rw [Pack.single_mul_single, zero_add, ← Pack.single_add, ← adv_eq, s.adv_apply k.pre.still]
  rw [norm_sub_rev, along_formula, pd_single, pd_single, da_single,
    ← e, add_sub_add_left_eq_sub, add_sub_right_comm, ← sub_mul, Pack.single_smul, mul_smul_comm]
  have axial := residual rp hi (g.pd _) y y'
    (fun _ hx hz => (max_le_iff.mp (hb _ hx hz)).1)
  have spin := residual rp hi g x x'
    (fun _ hx hz => (max_le_iff.mp (hb _ hx hz)).2)
  trop [axial, spin, rp, ha, Pack.norm_apply_le f i, Label.norm_im_le i]

/-- Surjectivity on wide symbols for a nominal lane. -/
public theorem onto (h : SweepData v δ p) : Onto .wide v := by
  obtain ⟨c, clt, hb⟩ := h.core
  obtain ⟨r, hr, lt⟩ := exists_between (max_lt clt h.lt)
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hr
  have rp := (size_nonneg δ).trans_lt hd
  refine finish h.charted h.vel rp lt (fun f hf A ha i => ?_)
  by_cases hi : i.low
  · exact h.low i hi hf (by trop [ha, hd, size_nonneg δ])
  · exact high h.speed rp (fun _ hx hz => (hb _ hx hz).trans
      (mul_le_mul_of_nonneg_right hc.le (by positivity))) hi hf ha

end HarmonicTransfer.HamiltonJacobi.SweepData

end

end OAI.MathematicalPhysics.NavierStokes
