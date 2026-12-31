module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AdditionalToolsForEstimates
public import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.SpatialIntegral.Zoom
import OAI.Analysis.AsymptoticField.SpatialIntegral.Mass


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix
open scoped MatRules VectorCost

namespace Packet

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-! ## Oscillatory probes -/

section

/-- Test phase p is a complex amplitude (typically of norm 1). -/
def tone (k : AsymptoticVector3) (p : 𝓒) (y : AsymptoticVector3) : 𝓡 := cre (wave (k ⬝ᵥ y) * p)

def side (p : 𝓒) := -cI * p

lemma side_norm (p : 𝓒) : ‖side p‖ = ‖p‖ := by simp [side]
lemma side_side (p : 𝓒) : side (side p) = -p := by simp [side, ← mul_assoc]

lemma tone_size (k p y) : ‖tone k p y‖ ≤ ‖p‖ :=
  (norm_cre_le _).trans_eq (by simp)

lemma tone_neg (k p y) : tone k (-p) y = -tone k p y := by simp [tone]

lemma tone_joint {k y : X → AsymptoticVector3} {p}
    (hk : Regular k) (hp : Regular p) (hy : Regular y) :
    Regular (fun x => tone (k x) (p x) (y x)) :=
  ((hk.dot hy).wave.mul hp).clm cre

lemma tone_regular (k p) : Regular (tone k p) := tone_joint (.const _) (.const _) .id

lemma tone_dirDerivWithin (k p v x) :
    dirDerivWithin univ v (tone k p) x = -(k ⬝ᵥ v) * tone k (side p) x := by
  have h : HasRegularDerivAlongAt x v (fun y => k ⬝ᵥ y)
    (k ⬝ᵥ v) := HasRegularDerivAlongAt.id.clm (Bi.dot.clm k)
  refine (h.wave.mul_const p |>.clm cre).eqn.trans ?_
  rw [tone, ← smul_eq_mul (-_), ← map_smul]
  refine congrArg (fun a => cre a) ?_
  rw [Algebra.smul_def, map_neg, side]
  ring

variable {r R A : ℝ}

def probe (k : AsymptoticVector3) (p : 𝓒) (f : AsymptoticVector3 → X) : X :=
  spaceIntegral fun y => tone k p y • f y

variable [ModelVectorSpace X X₀] {f : AsymptoticVector3 → X} {c k : AsymptoticVector3}

lemma probe_space (hf : Spaceable f) (k p) :
    Spaceable (fun y => tone k p y • f y) :=
  hf.smul_left (tone_regular k p).ni

lemma probe_phase (hf : Spaceable f) (k p) :
    probe k (-p) f = -probe k p f := by
  simp only [probe, tone_neg, neg_smul]
  exact spaceIntegral_neg (probe_space hf k p)

lemma probe_add (hf : Spaceable f) {g} (hg : Spaceable g) (k p) :
    probe k p (f + g) = probe k p f + probe k p g := by
  simp only [probe, Pi.add_apply, smul_add]
  exact spaceIntegral_add (probe_space hf k p) (probe_space hg k p)

lemma probe_dirDerivWithin (hf : Regular f) (hs : BoundedSupport f) (v k p) :
    probe k p (dirDerivWithin univ v f) = (k ⬝ᵥ v) • probe k (side p) f := by
  rw [probe, spaceIntegral_smul_dirDerivWithin (tone_regular _ _) hf (.inr hs)]
  simp only [tone_dirDerivWithin, mul_smul]
  rw [spaceIntegral_smul (probe_space ⟨hf.ni, hs⟩ k (side p)), neg_smul, neg_neg]
  rfl

lemma probe_size (hr : 0 < r) (hf : NearlyInternal f) (hs : Holds c r f)
    (ha : ∀ y, ‖y - c‖ ≤ r → ‖f y‖ ≤ A) (k p) :
    ‖probe k p f‖ ≤ ‖p‖ * A * r ^ 3 := by
  refine (hs.smul_left _).volume hr ((tone_regular k p).ni.smul hf) ?_
  intro y hy
  trop [tone_size k p y, ha y hy]

/-- Exact localization by repeated integration by parts. -/
lemma probe_zero (hr : 0 < r) (hR : 0 < R) (hs : Holds c r f)
    (ha : CSymbol R⁻¹ f A) (hk : R < ‖k‖) (p) :
    probe k p f = 0 := by
  let Pass := fun b => ∀ (g : AsymptoticVector3 → X) a, Holds c r g → CSymbol R⁻¹ g a →
    ∀ p, ‖probe k p g‖ ≤ ‖p‖ * a * b
  have gg : AbsorptionTest Pass :=
    .all fun _ => .all fun _ => .all fun _ => .all fun hx => .all fun _ =>
      (AbsorptionTest.bound _).scale (by trop [hx.nn])
  have hp : Pass (r ^ 3) := fun _ _ h i _ =>
    probe_size hr i.reg.ni h (fun _ _ => i.norm _) _ _
  suffices h : Pass 0 from norm_le_zero_iff.mp ((h _ _ hs ha p).trans_eq (mul_zero _))
  refine gg.absorb_zero (q := R / ‖k‖) (by trop [hk, hR]) ⟨_, hp⟩ fun b hb B => ?_
  intro g a s h q
  have z := B _ _ (s.derive k) (h.cd' (inv_pos.mpr hR) k) (side q)
  rw [side_norm, probe_dirDerivWithin h.reg s.compact, side_side,
    probe_phase ⟨h.reg.ni, s.compact⟩] at z
  trop [hk, hR, hb, z, h.nn]

end

/-! ## Low-frequency probes and their finite interaction range -/

section

variable {S : ℝ}

def kernel (S : ℝ) (x) := probe x 1 (shade 0 S)
def gain (S) := spaceIntegral (kernel S)

lemma kernel_low (h : 0 < S) : CSymbol S⁻¹ (kernel S) (S ^ 3) := by
  have a := shade_spec 0 h
  refine CSymbol.mono ?_ (one_mul _).le
  refine symbol_spaceIntegral ((tone_joint RegularOn.id.fst (.const 1) RegularOn.id.snd).smul
    (a.reg.after RegularOn.id.snd)) h
      (fun _ => (Asymptotic.BallTest.holds a.toBallTest).smul_left _) ?_
  intro y hy
  rw [sub_zero] at hy
  have test : CSymbol S⁻¹ (fun k => tone k 1 y) 1 := by
    refine ⟨tone_joint .id (.const _) (.const _), fun k => ?_⟩
    simp only [tone, mul_one]
    refine ((cjet_wave _).comp_linear (Bi.dot.swap.clm y) ?_).cre
    intro v hv
    change ‖v‖ ≤ S⁻¹ at hv
    change ‖v ⬝ᵥ y‖ ≤ 1
    trop [hy, hv, h]
  exact (test.smul ((CSymbol.const _).mono (a.cost y))).mono (one_mul _).le

lemma kernel_holds (h : 0 < S) : Holds 0 S⁻¹ (kernel S) := by
  have a := shade_spec 0 h
  intro x hx
  rw [sub_zero] at hx
  exact probe_zero h (inv_pos.mpr h) (Asymptotic.BallTest.holds a.toBallTest)
    (A := 1) (by simpa using Asymptotic.BallTest.symbol a.toBallTest) hx 1

lemma kernel_window (h : 0 < S) (x) : Holds x S⁻¹ (fun y => kernel S (y - x)) :=
  fun _ hy => kernel_holds h (by rwa [sub_zero])

lemma kernel_space (h : 0 < S) : Spaceable (kernel S) :=
  ⟨(kernel_low h).reg.ni, (kernel_holds h).compact⟩

lemma window_space (h : 0 < S) (x) : Spaceable (fun y => kernel S (y - x)) := by
  simpa only [add_comm (-x), ← sub_eq_add_neg] using (kernel_space h).translate (-x)

def phase (x k : AsymptoticVector3) := wave (-(k ⬝ᵥ x))

lemma phase_norm (x k) : ‖phase x k‖ = 1 := norm_wave _

lemma tone_phase (x y k) :
    tone k (phase x k) y = tone (y - x) 1 k := by
  rw [tone, tone, dotProduct_comm (y - x), dotProduct_sub, mul_one, phase, ← wave_add]
  rfl

def pass (S : ℝ) (f : AsymptoticVector3 → X) (x : AsymptoticVector3) : X :=
  spaceIntegral fun y => kernel S (y - x) • f y

variable {f g : AsymptoticVector3 → X} {x : AsymptoticVector3} {A : ℝ}

lemma pass_congr (h : 0 < S) (e : ∀ y, ‖y - x‖ ≤ S⁻¹ → f y = g y) :
    pass S f x = pass S g x := by
  refine congrArg spaceIntegral (funext fun y => ?_)
  rcases le_or_gt ‖y - x‖ S⁻¹ with z | z
  · rw [e y z]
  · rw [show kernel S (y - x) = 0 from kernel_window h x z, zero_smul, zero_smul]

variable [ModelVectorSpace X X₀]

lemma pass_space (h : 0 < S) (hf : NearlyInternal f) (x) :
    Spaceable (fun y => kernel S (y - x) • f y) :=
  (window_space h x).smul_right hf

lemma pass_offset (h : 0 < S) (hf : NearlyInternal f) (z : X) (x) :
    pass S (fun y => f y - z) x = pass S f x - gain S • z := by
  have m : spaceIntegral (fun y => kernel S (y - x)) = gain S := by
    simpa only [add_comm (-x), ← sub_eq_add_neg, gain] using
      spaceIntegral_translate (kernel_space h) (-x)
  simp only [pass, smul_sub]
  rw [spaceIntegral_sub (pass_space h hf x) (pass_space h (.const z) x), ← m]
  exact congrArg (_ - ·) (spaceIntegral_clm (window_space h x) (.toSpanSingleton _ z))

lemma pass_size (h : 0 < S) (hf : NearlyInternal f) (ha : ∀ y, ‖y - x‖ ≤ S⁻¹ → ‖f y‖ ≤ A) :
    ‖pass S f x‖ ≤ A := by
  have hn := (norm_nonneg _).trans (ha x (by rw [sub_self]; trop [h]))
  exact (((kernel_window h x).smul_right _).volume (A := S ^ 3 * A)
    (inv_pos.mpr h) (pass_space h hf x).ni
    (fun y hy => by trop [h, ha y hy, (kernel_low h).norm (y - x)])).trans (by trop [hn, h])

lemma pass_low (h : 0 < S) {r : ℝ} (hr : 0 < r) (hf : Regular f)
    (hs : Holds 0 r f) (ha : ∀ y, ‖f y‖ ≤ A) :
    CSymbol S⁻¹ (pass S f) A := by
  have l := kernel_low h
  apply CSymbol.improve (A := S ^ 3 * A * r ^ 3) _ (fun x => pass_size h hf.ni fun y _ => ha y)
  refine symbol_spaceIntegral ((l.reg.after (RegularOn.id.snd.sub RegularOn.id.fst)).smul
    (hf.after RegularOn.id.snd)) hr (fun _ => hs.smul_left _) ?_
  intro y _
  simp only [sub_eq_add_neg]
  exact (l.affine y Lin.ident.negative.clm (fun z => (norm_neg z).le)).smul
    ((CSymbol.const (f y)).mono (ha y))

/-- Frequency representation by a cutoff times the real wave test. -/
lemma pass_probe (h : 0 < S) (hf : Spaceable f) (x) :
    Spaceable (fun k => shade 0 S k • probe k (phase x k) f) ∧
    pass S f x = spaceIntegral fun k => shade 0 S k • probe k (phase x k) f := by
  have a := shade_spec 0 h
  let g := fun k y => (tone (y - x) 1 k * shade 0 S k) • f y
  have n : NearlyInternal (uncurry g) := ((tone_joint (RegularOn.id.snd.sub (.const _)) (.const _)
    RegularOn.id.fst).mul (a.reg.after RegularOn.id.fst)).ni.smul
      (hf.ni.after NearlyInternalOn.id.snd)
  have s : UniformSupportOn (uncurry g) univ := by
    obtain ⟨R, hh⟩ := hf.2
    exact ⟨R, fun k _ y hy => show g k y = _ by simp [g, hh y hy]⟩
  have t : UniformSupportOn (fun p => g p.2 p.1) univ :=
    ⟨max ‖(0 : AsymptoticVector3)‖ S, fun y _ k hk => show g k y =
      _ by simp [g, (Asymptotic.BallTest.holds a.toBallTest).radius hk]⟩
  have e (k) : shade 0 S k • probe k (phase x k) f = spaceIntegral (g k) := by
    rw [probe, ← spaceIntegral_smul (probe_space hf k _)]
    refine congrArg spaceIntegral (funext fun y => ?_)
    rw [tone_phase, ← mul_smul, mul_comm (shade 0 S k)]
  rw [funext e]
  refine ⟨spaceable_spaceIntegral n s t, ?_⟩
  rw [spaceIntegral_swap n s t]
  exact congrArg spaceIntegral (funext fun y =>
    (spaceIntegral_clm (probe_space (BallTest.spaceable a.toBallTest) (y - x) 1)
      (.toSpanSingleton _ (f y))).symm)

lemma pass_compare (h : 0 < S) {T} (t : S ≤ T) (hf : Spaceable f)
    (ha : 0 ≤ A) (shell : ∀ k, S ≤ ‖k‖ → ‖k‖ ≤ T → ‖probe k (phase x k) f‖ ≤ A) :
    ‖pass T f x - pass S f x‖ ≤ A * T ^ 3 := by
  have ht := h.trans_le t
  have a := shade_spec 0 h
  have b := shade_spec 0 ht
  obtain ⟨u, e⟩ := pass_probe h hf x
  obtain ⟨v, e'⟩ := pass_probe ht hf x
  rw [e, e', ← spaceIntegral_sub v u]
  refine (((Asymptotic.BallTest.holds b.toBallTest).smul_right _).sub
    (((Asymptotic.BallTest.holds a.toBallTest).mono t).smul_right _)).volume
    ht (v.sub u).ni ?_
  intro k hk
  rw [Pi.sub_apply]
  rcases lt_or_ge ‖k - 0‖ S with low | high
  · rw [b.near (low.trans_le t), a.near low, sub_self, norm_zero]
    exact ha
  · rw [sub_zero] at hk high
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    trop [shell k high hk, a.cost k, b.cost k]

end

/-!
## Unit gain for the lowpass

No exact Fourier inversion needed. Use positivity (twice), locality,
and cosine symmetry. Write C for kernel at unit scale.

* C(0) large by positivity, hence C large on open unit ball by regularity.
* pass at unit scale applied to C, at zero, is large: it's the integral of C².
* Thus the cosine transform of C is large somewhere.
* Twice the latter transform is the even sum of pass at rate S applied to
  the unit cutoff (S > 1). Indeed in the sum only cosine remains,
  giving a truncated transform of C; truncating's moot by unit support.
* But this last pass just multiplies by its kernel mass up to a
  small error by regularity. So mass is large.
-/

section

variable {S : ℝ}

private lemma reflect_phase {f : AsymptoticVector3 → 𝓡} (hf : Spaceable f) (k x) :
    probe k (phase x k) f + probe k (phase (-x) k) f =
      2 * (tone x 1 k * probe k 1 f) := by
  rw [← mul_assoc]
  simp only [probe]
  rw [← spaceIntegral_add (probe_space hf k _) (probe_space hf k _),
    ← smul_eq_mul (2 * _), ← spaceIntegral_smul (probe_space hf k _)]
  refine congrArg spaceIntegral (funext fun y => ?_)
  simp only [smul_eq_mul, tone, mul_one, dotProduct_comm x k, phase, dotProduct_neg,
    neg_neg, ← star_wave, cre_mul, cre_star, cim_star]
  ring

private lemma reflect_pass (h : 1 < S) (x) :
    pass S (shade 0 1) x + pass S (shade 0 1) (-x) =
      (2 : 𝓡) • probe x 1 (kernel 1) := by
  have s := zero_lt_one.trans h
  have a := BallTest.spaceable ((shade_spec 0 zero_lt_one)).toBallTest
  obtain ⟨u, e⟩ := pass_probe s a x
  obtain ⟨v, e'⟩ := pass_probe s a (-x)
  rw [probe, e, e', ← spaceIntegral_add u v,
    ← spaceIntegral_smul (probe_space (kernel_space zero_lt_one) _ _)]
  refine congrArg spaceIntegral (funext fun k => ?_)
  rw [← smul_add, reflect_phase a k x]
  change _ * (2 * (_ * kernel 1 k)) = 2 * (_ * kernel 1 k)
  by_cases hk : kernel 1 k = 0
  · simp [hk]
  · have hz := (kernel_holds zero_lt_one).ball hk
    rw [inv_one] at hz
    rw [(shade_spec 0 s).near (hz.trans_lt h), one_mul]

private lemma lower_unit {f : AsymptoticVector3 → 𝓡} (hf : Spaceable f) (hn : ∀ x, 0 ≤ f x)
    (ha : ∀ x, ‖x‖ < 1 → 1 ≤ ‖f x‖) :
    1 ≤ ‖spaceIntegral f‖ := by
  simpa using lower_spaceIntegral (x := 0) zero_lt_one hf hn
    (fun x hx => ha x (by simpa using hx))

private lemma kernel_pair : 1 ≤ ‖pass 1 (kernel 1) 0‖ := by
  simp only [pass, sub_zero]
  have c := kernel_space zero_lt_one
  refine lower_unit (c.smul_right c.ni) (fun _ => mul_self_nonneg _) ?_
  have a := shade_spec 0 zero_lt_one
  have z : 1 ≤ ‖kernel 1 0‖ := by
    simp [kernel, probe, tone]
    exact lower_unit (BallTest.spaceable a.toBallTest) a.nonneg
      (fun x hx => by rw [a.one hx, norm_one])
  intro x hx
  have e := (kernel_low zero_lt_one).lip (by simp) x 0
  rw [sub_zero] at e
  trop [hx, z, e]

lemma gain_lower (h : 1 < S) : 1 ≤ ‖gain S‖ := by
  have s := zero_lt_one.trans h
  have a := shade_spec 0 zero_lt_one
  have b (x) : ‖pass S (shade 0 1) x‖ ≤ max S⁻¹ ‖gain S‖ := by
    have e : ‖pass S (shade 0 1) x - gain S • shade 0 1 x‖ ≤ S⁻¹ := by
      rw [← pass_offset s a.reg.ni]
      exact pass_size s (a.reg.ni.sub (.const _)) fun y hy =>
        ((Asymptotic.BallTest.symbol a.toBallTest).lip zero_lt_one y x).trans (by trop [h, hy])
    trop [h, e, a.cost x]
  have k : 1 ≤ max S⁻¹ ‖gain S‖ * 1 ^ 3 := by
    apply kernel_pair.trans
    obtain ⟨u, e⟩ := pass_probe zero_lt_one (kernel_space zero_lt_one) 0
    rw [e]
    refine ((Asymptotic.BallTest.holds a.toBallTest).smul_right _).volume zero_lt_one u.ni
      (fun x _ => ?_)
    rw [show phase 0 x = 1 by simp [phase]]
    trop [congrArg norm (reflect_pass h x), b x, b (-x), a.cost x, h]
  trop [h, k]

end

/-! ## Localized packets -/

section

/-- Cutoff supported in a closed r-ball inside the open unit ball,
with symbol bounds at scale r. Stable shape under differentiation. -/
structure Mask where
  center : AsymptoticVector3
  tile : ‖center‖ < 1
  r : ℝ
  pos : 0 < r
  small : r < 1
  size : ℝ
  val : AsymptoticVector3 → 𝓡
  holds : Holds center r val
  symbol : CSymbol r val size

namespace Mask
variable (m : Mask)

/-- Mask price incorporating volume. -/
def fee := m.size * m.r ^ 3

def derive (v : AsymptoticVector3) : Mask :=
  { m with
    size := ‖v‖ * m.r⁻¹ * m.size
    val := dirDerivWithin univ v m.val
    holds := m.holds.derive v
    symbol := (m.symbol.cd' m.pos v).mono (le_of_eq (by ring)) }

lemma fee_nonneg : 0 ≤ m.fee := mul_nonneg m.symbol.nn (pow_nonneg m.pos.le _)

lemma derive_fee (v) : (m.derive v).fee = ‖v‖ * m.r⁻¹ * m.fee := mul_assoc ..

lemma spaceable : Spaceable m.val := ⟨m.symbol.reg.ni, m.holds.compact⟩

def window (k p x) := tone k p x * m.val x

lemma window_regular (k p) : Regular (m.window k p) := (tone_regular k p).mul m.symbol.reg

lemma window_space (k p) : Spaceable (m.window k p) := probe_space m.spaceable k p

def see (k : AsymptoticVector3) (p : 𝓒) (f : AsymptoticVector3 → X) :
    X := spaceIntegral fun x => m.window k p x • f x

lemma as_probe (k p) (f : AsymptoticVector3 → X) :
    m.see k p f = probe k p (fun x => m.val x • f x) := by
  simp only [see, probe, window, mul_smul]

variable [ModelVectorSpace X X₀] {f g : AsymptoticVector3 → X}

lemma see_space (k p) (hf : NearlyInternal f) :
    Spaceable (fun x => m.window k p x • f x) := (m.window_space k p).smul_right hf

lemma see_add (k p) (hf : NearlyInternal f) (hg : NearlyInternal g) :
    m.see k p (fun x => f x + g x) = m.see k p f + m.see k p g := by
  simp only [see, smul_add]
  exact spaceIntegral_add (m.see_space k p hf) (m.see_space k p hg)

lemma see_sub (k p) (hf : NearlyInternal f) (hg : NearlyInternal g) :
    m.see k p (f - g) = m.see k p f - m.see k p g := by
  simp only [see, Pi.sub_apply, smul_sub]
  exact spaceIntegral_sub (m.see_space k p hf) (m.see_space k p hg)

lemma see_phase (k p) (hf : NearlyInternal f) :
    m.see k (-p) f = -m.see k p f := by
  rw [as_probe, as_probe, probe_phase (m.spaceable.smul_right hf)]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma see_clm [FiniteDimensional 𝓡 X] (k p) (L : X →L[𝓡] Y) (hf : NearlyInternal f) :
    m.see k p (fun x => L (f x)) = L (m.see k p f) := by
  simpa only [see, map_smul] using! spaceIntegral_clm (m.see_space k p hf) L

lemma see_lin [FiniteDimensional 𝓡 X] (k p) {L : X → Y} (h : Lin L) (hf : NearlyInternal f) :
    m.see k p (fun x => L (f x)) = L (m.see k p f) :=
  m.see_clm k p h.clm hf

lemma see_smul [FiniteDimensional 𝓡 X] (k p) (c : 𝓡) (hf : NearlyInternal f) :
    m.see k p (fun x => c • f x) = c • m.see k p f :=
  m.see_clm k p (Bi.smul.clm c) hf

lemma see_sum (k p) {ι : Type} {s : Finset ι}
    {F : ι → AsymptoticVector3 → X} (h : ∀ i ∈ s, NearlyInternal (F i)) :
    m.see k p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, m.see k p (F i) := by
  simp only [see, Finset.smul_sum]
  exact spaceIntegral_sum fun i hi => m.see_space k p (h i hi)

lemma see_dirDerivWithin (k p) (hf : Regular f) (v) :
    m.see k p (dirDerivWithin univ v f) =
      (k ⬝ᵥ v) • m.see k (side p) f - (m.derive v).see k p f := by
  have tot := probe_dirDerivWithin (m.symbol.reg.smul hf) (m.holds.smul_right f).compact v k p
  rw [as_probe, as_probe, as_probe, ← tot, eq_sub_iff_add_eq, add_comm,
    ← probe_add ((m.derive v).spaceable.smul_right hf.ni)
      (m.spaceable.smul_right (hf.cd uniqueDiffOn_univ v).ni)]
  exact congrArg (probe k p) (funext fun x =>
    ((m.symbol.reg.regAt Filter.univ_mem).cdr.dirDerivWithin_smul
      (hf.regAt Filter.univ_mem).cdr v).symm)

lemma see_size {A} (hf : NearlyInternal f) (ha : ∀ x, ‖x‖ < 1 → ‖f x‖ ≤ A) (k p) :
    ‖m.see k p f‖ ≤ ‖p‖ * m.fee * A := by
  have nn : 0 ≤ A := (norm_nonneg _).trans (ha 0 (by simp))
  rw [as_probe, fee]
  refine (probe_size (A := m.size * A) m.pos (m.symbol.reg.ni.smul hf)
    (m.holds.smul_right _) ?_ k p).trans (by trop [nn, m.pos, m.symbol.nn])
  intro x hx
  trop [nn, m.symbol.norm x, ha x (by trop [hx, m.tile, m.pos, m.small])]

lemma see_zero {R A} (hr : 0 < R) (hf : CSymbol R⁻¹ f A)
    {k} (high : R < ‖k‖) (large : 1 < m.r * ‖k‖) (p) :
    m.see k p f = 0 := by
  have h := (m.symbol.shrink (show (max m.r⁻¹ R)⁻¹ ≤ _ by trop [hr, m.pos])).smul
    (hf.shrink (by trop [hr, m.pos]))
  rw [as_probe]
  exact probe_zero m.pos (lt_max_of_lt_right hr) (m.holds.smul_right _) h
    (by trop [high, large, hr, m.pos]) p

end Mask

lemma cost_r (m : Mask) : Trop.Trigger m.r (0 < m.r ∧ m.r < 1) := ⟨m.pos, m.small⟩

lemma cost_fee (m : Mask) : Trop.Trigger m.fee (0 ≤ m.fee) := m.fee_nonneg

attribute [scoped trop_rule] side_norm cost_r cost_fee Mask.derive_fee

/-- All probes at a given frequency and resolution parameter A. -/
def Checks (A : ℝ) (k : AsymptoticVector3) (f : AsymptoticVector3 → X) (B : ℝ) : Prop :=
  ∀ m : Mask, A ≤ m.r * ‖k‖ → ∀ p, ‖m.see k p f‖ ≤ ‖p‖ * m.fee * B

/-- Budget for packet tests in the high tail. -/
def Tail (N A : ℝ) (f : AsymptoticVector3 → X) (B : ℝ) : Prop :=
  ∀ k, N < ‖k‖ → Checks A k f B

variable {N A B D : ℝ} {f g : AsymptoticVector3 → X} {k : AsymptoticVector3}

lemma Checks.gauge : AbsorptionTest (Checks A k f) :=
  .all fun _ => .all fun _ => .all fun _ => (AbsorptionTest.bound _).scale (by trop)

lemma Tail.gauge : AbsorptionTest (Tail N A f) :=
  .all fun _ => .all fun _ => Checks.gauge

lemma Checks.mono (h : Checks A k f B) (he : B ≤ D) : Checks A k f D :=
  Checks.gauge.mono h he

lemma Tail.mono (h : Tail N A f B) (he : B ≤ D) : Tail N A f D :=
  Tail.gauge.mono h he

variable [ModelVectorSpace X X₀]

lemma Tail.direct (hf : NearlyInternal f) (ha : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B) : Tail N A f B :=
  fun _ _ m _ p => m.see_size hf (fun x hx => ha x hx.le) _ p

lemma Tail.add (h : Tail N A f B) (i : Tail N A g B) (hf : NearlyInternal f) (hg : NearlyInternal g) :
    Tail N A (f + g) B := by
  intro k hk m hm p
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  change ‖m.see k p (fun x => f x + g x)‖ ≤ _
  rw [m.see_add k p hf hg]
  exact um_add (h k hk m hm p) (i k hk m hm p)

end

/-! ## Reconstruction up to low frequencies, and product estimate for packet tails -/

section

def Mask.localize (x : AsymptoticVector3) (hx : ‖x‖ < 1)
    {r : ℝ} (hr : 0 < r) (r1 : r < 1) : Mask where
  center := x
  tile := hx
  r := r
  pos := hr
  small := r1
  size := 1
  val := shade x r
  holds := Asymptotic.BallTest.holds ((shade_spec x hr)).toBallTest
  symbol := Asymptotic.BallTest.symbol ((shade_spec x hr)).toBallTest

variable [ModelVectorSpace X X₀]

variable {N A B S : ℝ} {f : AsymptoticVector3 → X}

namespace Tail

/-- Localize with a mask of radius A/S (sharp volume (A/S)³),
then integrate the shell from S to SA (volume bound (SA)³). -/
lemma jump (h : Tail N A f B) (ha : 1 < A) (hn : A ≤ N)
    (hf : NearlyInternal f) (hb : 0 ≤ B) (hs : N < S)
    {x} (hx : ‖x‖ < 1) :
    ‖pass (S * A) f x - pass S f x‖ ≤ A ^ 6 * B := by
  have s : 0 < S := by trop [ha, hn, hs]
  have hr : 0 < A / S := by trop [s, ha]
  let m := Mask.localize x hx hr (by trop [s, ha, hn, hs])
  let g := fun y => m.val y • f y
  have same (T) (ht : S ≤ T) : pass T f x = pass T g x := by
    refine pass_congr (s.trans_le ht) fun y hy => ?_
    have e : m.val y = 1 := (shade_spec x hr).near (by trop [hy, s, ht, ha])
    simp [g, e]
  have st : S ≤ S * A := by trop [s, ha]
  rw [same _ st, same _ le_rfl]
  have fee : m.fee = (A / S) ^ 3 := one_mul _
  refine (pass_compare s st (m.spaceable.smul_right hf)
    (A := m.fee * B) (by trop [hb]) ?_).trans (by trop [s, ha, hb, fee])
  intro k hk _
  have test := h k (hs.trans_le hk) m (show A ≤ A / S * _ by trop [s, ha, hk]) (phase x k)
  rwa [m.as_probe, phase_norm, one_mul] at test

lemma filtered (h : Tail N A f B) (ha : 1 < A) (hn : A ≤ N)
    (hf : NearlyInternal f) (hb : 0 ≤ B) (hs : N < S)
    {x} (hx : ‖x‖ < 1) :
    ‖pass S f x - gain S • f x‖ ≤ A ^ 6 * B := by
  have s1 : 1 < S := by trop [ha, hn, hs]
  have st (i : ℕ) : S ≤ S * A ^ i := by trop [s1, one_le_pow₀ ha.le (n := i)]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  -- telescope for f with the value at x subtracted
  let g := f - fun _ => f x
  have ng : NearlyInternal g := hf.sub (.const _)
  have hg : Tail N A g B := by
    intro k hk m hm p
    rw [m.see_sub k p hf (.const _),
      m.see_zero (by trop [ha, hn]) (CSymbol.const _) hk (ha.trans_le hm), sub_zero]
    exact h k hk m hm p
  rw [← pass_offset (zero_lt_one.trans s1) hf]
  refine le_of_forall_gt_imp_ge_of_dense fun b bigger => ?_
  have cont := hf.continuousOn.continuousAt (x := x) Filter.univ_mem
  obtain ⟨d, hd, near⟩ := Metric.continuousAt_iff.mp cont b (by trop [ha, hb, bigger])
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt d⁻¹ ha
  suffices ∀ j ≤ i, ‖pass (S * A ^ j) g x‖ ≤
    b by simpa only [pow_zero, mul_one] using! this 0 i.zero_le
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    refine pass_size (by trop [st i, s1]) ng fun y hy => ?_
    exact (dist_eq_norm ..).symm.trans_le (near (by rw [dist_eq_norm]; trop [hd, hi, s1, hy])).le
  | of_succ j _ ih =>
    rw [pow_succ, ← mul_assoc] at ih
    exact um_transfer ih (um_symm (hg.jump ha hn ng hb (hs.trans_le (st j)) hx)) bigger.le

/-- Reconstruct up to low frequencies on the open unit ball. -/
lemma low (h : Tail N A f B) (ha : 1 < A) (hn : A ≤ N)
    (hf : Regular f) (hb : 0 ≤ B) (hs : N < S)
    {F : ℝ} (hF : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ F) :
    ∃ l, CSymbol S⁻¹ l F ∧ (∀ x, ‖x‖ < 1 → ‖f x - l x‖ ≤ A ^ 6 * B) := by
  have s1 : 1 < S := by trop [ha, hn, hs]
  have s := zero_lt_one.trans s1
  have a := shade_spec 0 zero_lt_one
  let g := fun y => shade 0 1 y • f y
  have sup : Holds 0 1 g := (Asymptotic.BallTest.holds a.toBallTest).smul_right _
  have low : CSymbol S⁻¹ (pass S g) F :=
    pass_low s zero_lt_one (a.reg.smul hf) sup (sup.bound zero_lt_one
      (fun y hy => um_smul_left (a.cost y) (hF y (by rwa [sub_zero] at hy))))
  have m := gain_lower s1
  have inv : ‖(gain S)⁻¹‖ ≤ 1 := by trop [m]
  refine ⟨_, ((CSymbol.const _).smul low).mono (mul_le_of_le_one_left low.nn inv), fun x hx => ?_⟩
  have same : pass S g x = pass S f x := by
    refine pass_congr s (fun y hy => ?_)
    unfold g
    rw [a.one (by trop [hy, hx, s1]), one_smul]
  rw [same]
  have ne := norm_pos_iff.mp (zero_lt_one.trans_le m)
  rw [← inv_smul_smul₀ ne (f x), ← smul_sub]
  exact um_smul_left inv (um_symm (h.filtered ha hn hf.ni hb hs hx))

lemma center (h : Tail N A f 0) (ha : 1 < A) (hn : A ≤ N)
    (hf : Regular f) (hs : N < S) {F : ℝ} (hF : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ F) :
    JetBound (dirs S) f 0 F := by
  obtain ⟨l, hl, err⟩ := h.low ha hn hf le_rfl hs hF
  refine (hl.jetNorm 0).congr (Filter.Eventually.mono (Metric.ball_mem_nhds _ zero_lt_one) ?_)
  intro x hx
  have e := err x (mem_ball_zero_iff.mp hx)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (e.trans_eq (mul_zero _)))

end Tail

variable [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

/-- For each high test, reconstruct at a rate S between threshold
and test frequency, so the low-low product is invisible. -/
lemma product {D : X → Y → Z} (d : Bi D)
    (ha : 1 < A) (hn : A ≤ N) {g : AsymptoticVector3 → Y} (hf : Regular f) (hg : Regular g)
    {F G} (hF : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ F) (hG : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ G)
    {C} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : Tail N A f B) (i : Tail N A g C) :
    Tail N A (fun x => D (f x) (g x)) (A ^ 6 * max (B * G) (F * C)) := by
  intro k hk m hm p
  obtain ⟨S, lo, high⟩ := exists_between hk
  obtain ⟨l, hl, le⟩ := h.low ha hn hf hb lo hF
  obtain ⟨r, hr, re⟩ := i.low ha hn hg hc lo hG
  have z := d.symbol hl hr
  have low := m.see_zero (by trop [ha, hn, lo]) z high (ha.trans_le hm) p
  rw [← sub_zero (m.see _ _ _), ← low, ← m.see_sub _ _ (d.reg hf hg).ni z.reg.ni]
  refine m.see_size ((d.reg hf hg).ni.sub z.reg.ni) ?_ k p
  intro x hx
  have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
  trop [d.lip (f x) (g x) (l x) (r x), hl.norm x, le x hx, hG x hx.le, re x hx, hb, hc, ha]

end

end Packet

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
