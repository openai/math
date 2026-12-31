module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.EgDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic

/-!
# Interface for the gravitational half-wave construction

In chart coordinates (V.D1). The annulus, principal phase cutoff, and
principal amplitude. Also records the type of the generator/synthesis
pair and of the high-frequency parametrix sought in this construction.

Symbols here use the actual frequency, not normalized by `p` (the large
frequency). Quantization in the spatial variables only; the time variable
is compressed time, as in `Chart`. Fields and operators on a torus are
complex. The synthesis outputs jets in derivative normalization
`p⁻¹ r` per physical derivative.

* `Data`, `API`: the generator and synthesis pair depends on insertion
  (a perturbation of the metric). We require sharp parity estimates for
  slowly varying insertions, and a robust description of the symbolic
  dependence, useful with faster variation.
* `CenterAPI`: the bridge from the sharp estimates for the generator
  to the hypotheses suitable for propagation in a box.
* `Stitches`: when applied to suitable states on the torus chart,
  the synthesis intertwines into an accurate solution on the physical
  cylinder.
* `Solves`: target properties of an algebraic linear parametrix with
  absolute and echo-periodization compatible estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Set Filter
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

/-! ## Cutoffs -/

section

variable (c : Chart) (p : ℝ)
variable {n : ℕ}

def ann (a : ℝ) : Set (V n) :=
  {ξ | rad ξ / p ∈ Icc (a * c.buffer)⁻¹ (a * c.buffer)}

/-- Radial cutoff on an annulus. -/
def band (a : ℝ) (ξ : V n) : ℝ :=
  let r := rad ξ / p
  let b := (a * c.buffer)⁻¹
  if r ≤ 0 then 0 else
  Real.smoothTransition (2 - 2 * (b / r)) * Real.smoothTransition (2 - 2 * (b * r))

/-- Hard box for generator and evolution. -/
def box : Set (Λ 3 × SymIx) :=
  {k | freq k.1 ∈ ann c p 100}

/-- Smooth synthesis cutoff on true chart spacetime and spatial frequency. -/
def stamp (y : T) (ξ : X) : ℝ :=
  c.cut (3/10) (4/10) y * band c p 1 ξ

/-- Slightly wider frequency cutoff. -/
def ribbon (ξ : X) : ℝ := band c p 4 ξ

/-- Pullback used for metric perturbations. -/
abbrev enter (j : ℤ) : Tensor →ₗ[ℝ] Tensor :=
  c.pull j (4/5) (9/10)

/-- Extended phase function with cutoffs. -/
def phase (g : Tensor) (j : ℤ) (t : ℝ) (z : PS 3) : ℝ :=
  ribbon c p z.2 * c.ham g j t z

/-! ## Synthesis -/

/-- Input mass symbol in true coordinates and with frequency normalized by p.
Output and input slots both `SymIx`. -/
abbrev MassSym := T → X → M

/-- Principal real polarization jets. -/
def polarJet (d : Core) (j : ℤ) (g : Tensor) (y : T) (ξ : X) :
    Matrix JetIx SymIx ℝ :=
  let x := c.phys j y
  let k := c.B⁻¹ • ξ
  let ζ := Bichar.wav (mat (g x)) k
  let a := amplitude (g x) (d.block x) k
  Matrix.of fun i l => Jets.plane (c.rho y • ζ) (fun b => a b l) i

variable {E : Type} [SMul ℝ E]

/-- Stamp and periodize, changing to actual frequency convention. -/
def tint (f : T → X → E) (t : ℝ) (z : PS 3) : E :=
  let y := Cyl.wrap (tx t z.1)
  stamp c p y z.2 • f y (p⁻¹ • z.2)

/-- Mass symbol. -/
def fee (m : MassSym) (t : ℝ) (z : PS 3) : Matrix SymIx SymIx ℂ :=
  (tint c p m t z).map Complex.ofReal

/-- Principal part of `J`, `i` per derivative omitted. -/
def plane (d : Core) (j : ℤ) (g : Tensor) (t : ℝ) (z : PS 3) :
    Matrix JetIx SymIx ℝ :=
  tint c p (polarJet c d j g) t z

def oscillate (A : Matrix JetIx SymIx ℝ) : Matrix JetIx SymIx ℂ :=
  Matrix.of fun i a => Complex.I ^ i.1.order * A i a

def strip (A : Matrix JetIx SymIx ℂ) : Matrix JetIx SymIx ℂ :=
  Matrix.of fun i a => (-Complex.I) ^ i.1.order * A i a

end

/-- The generator and synthesis symbols. Argument `w : Tensor` represents a
metric perturbation; here it is in chart coordinates. -/
structure Frame where
  /-- Evolution generator, actual left symbol (including large phase).
  Compressed time, size `D p`. -/
  F : Tensor → ℝ → MSym 3 SymIx SymIx
  /-- Synthesis jets (left quantized). -/
  J : Tensor → ℝ → MSym 3 SymIx JetIx

def Frame.H (f : Frame) (w : Tensor) (t : ℝ) (z : PS 3) : Matrix SymIx SymIx ℂ :=
  Matrix.of fun i a => f.J w t z (.val, i) a

class Data where
  make (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (m : MassSym) : Frame

export Data (make)

/-! ## Parametrix -/

section

variable [Freq]
local notation "N" => Freq.N

/-- A frequency range sufficient for the high frequency solver. -/
def Range (p : Hy ℝ) : Prop :=
  Ev (0 < p) ∧ N ^ (0.1 : ℝ) ≲ₛ p ∧ p ≲ₛ N ^ 2

/-- Estimates for a linear parametrix on a set of backgrounds.
For tight inputs, output and defect both gain a frequency power. -/
structure Solves (K : Hy (Set Core)) (R : Hy (Core → Tensor →ₗ[ℝ] Tensor)) : Prop where
  echo : Ev (∀ d k f, R (scroll k d) (scroll k f) = scroll k (R d f))
  cost {d : Hy Core} {p : Hy ℝ} {I : Hy Type} [Testable I]
      {t : Tariff subpow I} {f : Family (I → Tensor)} {A : Hy ℝ} :
    Ev (d ∈ K) → Range p → t.IsReal → t.RBill True p f A →
      t.RBill True p (fun i => R d (f i)) (A / p) ∧
      t.RBill True p (fun i => lhs d (R d (f i)) - f i) (A / p)
  nudge {d d' : Hy Core} {p : Hy ℝ} {f f' : Hy Tensor} :
    Ev (d ∈ K) → Ev (d' ∈ K) → Nudge d d' → Range p →
    CPacket p f → CPacket p f' → f ≋ f' → R d f ≋ R d' f'

end

end

public section
open scoped Ultra.Grow

/-! ## Cutoff properties -/

section

variable (c : Chart) (p : ℝ) {n : ℕ}

theorem ann_closed (a : ℝ) : IsClosed (ann c p a : Set (V n)) :=
  isClosed_Icc.preimage (continuous_rad.div_const p)

theorem buffer_pos : 0 < c.buffer := Real.exp_pos _

theorem band_range (a : ℝ) (ξ : V n) : band c p a ξ ∈ Icc (0:ℝ) 1 := by
  rw [band]
  split
  · exact left_mem_Icc.mpr zero_le_one
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩

theorem stamp_range (y : T) (ξ : X) : stamp c p y ξ ∈ Icc (0:ℝ) 1 := by
  have h := band_range c p 1 ξ
  exact ⟨mul_nonneg (c.cut_nonneg ..) h.1, (mul_le_of_le_one_left h.1 (c.cut_le_one ..)).trans h.2⟩

theorem stamp_width : Chart.Width (3/10) (4/10) := by constructor <;> norm_num

theorem enter_width : Chart.Width (4/5) (9/10) := by constructor <;> norm_num

variable {c p} {a b : ℝ} {y : T} {ξ : V n}

theorem ann_mono (ha : 0 < a) (hab : a ≤ b) :
    ann c p a ⊆ (ann c p b : Set (V n)) :=
  have h := mul_le_mul_of_nonneg_right hab (buffer_pos c).le
  fun _ hm => ⟨(inv_anti₀ (mul_pos ha (buffer_pos c)) h).trans hm.1, hm.2.trans h⟩

theorem ann_nhds (ha : 0 < a) (hab : a < b) (hm : ξ ∈ ann c p a) :
    ann c p b ∈ 𝓝 ξ := by
  have h := mul_lt_mul_of_pos_right hab (buffer_pos c)
  exact (continuous_rad.div_const p).continuousAt
    (Icc_mem_nhds ((inv_strictAnti₀ (mul_pos ha (buffer_pos c)) h).trans_le hm.1)
      (hm.2.trans_lt h))

private theorem tr {r : ℝ} (h : Real.smoothTransition (2 - 2*r) ≠ 0) : r ≤ 1 :=
  le_of_not_gt fun h' => h (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem band_mem (ha : 0 < a) (h : band c p a ξ ≠ 0) : ξ ∈ ann c p a := by
  simp only [band, ne_eq, ite_eq_left_iff, Classical.not_imp, mul_eq_zero, not_or, not_le] at h
  exact ⟨(div_le_one h.1).mp (tr h.2.1),
    (inv_mul_le_one₀ (mul_pos ha (buffer_pos c))).mp (tr h.2.2)⟩

theorem ann_ne (ha : 0 < a) (hm : ξ ∈ ann c p a) : ξ ≠ 0 := by
  rintro rfl
  exact (inv_pos.mpr (mul_pos ha (buffer_pos c))).not_ge
    (by simpa only [rad_zero, zero_div] using hm.1)

theorem band_one (ha : 0 < a) (hm : ξ ∈ ann c p (a / 2)) : band c p a ξ = 1 := by
  have hb := mul_pos ha (buffer_pos c)
  obtain ⟨hl, hu⟩ := hm
  rw [div_mul_eq_mul_div] at hl hu
  have hp := (inv_pos.mpr (half_pos hb)).trans_le hl
  rw [band, ite_eq_right hp.not_ge, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, mul_one]
  · have : 2 * ((a*c.buffer)⁻¹ * (rad ξ / p)) ≤ 1 := by
      rw [mul_left_comm, inv_mul_le_one₀ hb]
      linarith only [hu]
    linarith only [this]
  · have : 2 * ((a*c.buffer)⁻¹ / (rad ξ / p)) ≤ 1 := by
      rwa [← mul_div_assoc, div_le_one hp, ← div_eq_mul_inv, ← inv_div]
    linarith only [this]

theorem stamp_mem {ξ : X} (hc : c.Works) (h : stamp c p y ξ ≠ 0) :
    y ∈ c.zone (4/10) ∧ ξ ∈ ann c p 1 :=
  ⟨hc.cut_mem stamp_width (left_ne_zero_of_mul h), band_mem one_pos (right_ne_zero_of_mul h)⟩

theorem stamp_one {ξ : X} (hc : c.Works) (hy : y ∈ c.zone (3/10))
    (h : ξ ∈ ann c p (1/2)) : stamp c p y ξ = 1 := by
  rw [stamp, hc.cut_one stamp_width hy, band_one one_pos h, mul_one]

theorem phase_germ (g : Tensor) (j : ℤ) (t : ℝ) {z : PS 3} (h : z.2 ∈ ann c p 1) :
    Function.uncurry (phase c p g j) =ᶠ[𝓝 (t, z)] Function.uncurry (c.ham g j) := by
  have hm : ∀ᶠ w in 𝓝 (t, z), w.2.2 ∈ ann c p (4/2) :=
    continuous_snd.snd.continuousAt (ann_nhds one_pos (by norm_num) h)
  exact hm.mono fun w hw => by
    rw [Function.uncurry_apply_pair, phase, ribbon, band_one (by norm_num) hw, one_mul]
    rfl

variable {t : ℝ} {z : PS 3}

theorem tint_zone {E : Type} [SMul ℝ E] (hc : c.Works) (hy : tx t z.1 ∈ c.zone 1) (p : ℝ)
    (f : T → X → E) :
    tint c p f t z = stamp c p (tx t z.1) z.2 • f (tx t z.1) (p⁻¹ • z.2) := by
  rw [tint, hc.wrap_eq hy]

theorem fee_zone (hc : c.Works) (hy : tx t z.1 ∈ c.zone 1) (p : ℝ) (m : MassSym) :
    fee c p m t z =
      (stamp c p (tx t z.1) z.2 • m (tx t z.1) (p⁻¹ • z.2)).map Complex.ofReal := by
  rw [fee, tint_zone hc hy]

theorem plane_zone (hc : c.Works) (hy : tx t z.1 ∈ c.zone 1) (p : ℝ)
    (d : Core) (j : ℤ) (g : Tensor) :
    plane c p d j g t z =
      stamp c p (tx t z.1) z.2 • polarJet c d j g (tx t z.1) (p⁻¹ • z.2) :=
  tint_zone hc hy ..

theorem enter_per (c : Chart) (j : ℤ) (w : Tensor) : TPer (enter c j w) :=
  c.tPer_pull j _ _ w

theorem enter_zone (hc : c.Works) (j : ℤ) (w : Tensor) (hy : y ∈ c.zone (4/5)) :
    enter c j w y = w (c.phys j y) :=
  hc.pull_zone enter_width _ _ hy

theorem enter_scroll (c : Chart) (j k : ℤ) (w : Tensor) :
    enter c j (scroll k w) = enter c (j + k) w := by
  funext y
  simp only [enter, Chart.pull_apply, scroll_apply, add_comm j k, Chart.phys_add]

end

/-! ## Frequency sizes -/

variable [Freq] [Later] {c : Hy Chart} {p : Hy ℝ}

variable {a b : ℝ} {n : ℕ} {ξ η : Hy (V n)}

omit [Freq] [Later] in
private theorem rad_hint (ξ : Hy (V n)) : Ev (0 ≤ rad ξ) ∧ rad ξ ≐ ‖ξ‖ := by
  have h : Ev (‖ξ‖ ≤ rad ξ ∧ rad ξ ≤ Real.sqrt n * ‖ξ‖) :=
    .of_forall ⟨norm_le_rad ξ, rad_le ξ⟩
  exact ⟨.of_forall (rad_nonneg _), by ugrow [h]⟩

theorem freq_of_ann (hc : Chart.Valid c) (hp : High p) (ha : 0 < a)
    (h : Ev (ξ ∈ ann c p a)) : ‖ξ‖ ≐ₛ p := by
  have h' := h.mono (fun h => And.intro h.1 h.2)
  ugrow [rad_hint ξ, hp.pos, hc.buffer_sub, hc.buffer_huge.pos, ha, h']

theorem ann_of_mid (hc : Chart.Valid c) (hp : High p) (ha : 0 < a)
    (h : ‖ξ‖ ≐[Chart.mid c] p) : Ev (ξ ∈ ann c p a) := by
  change Ev ((a * c.buffer)⁻¹ ≤ rad ξ / p ∧ rad ξ / p ≤ a * c.buffer)
  rw [ev_and]
  constructor <;> ugrow [rad_hint ξ, hp.pos, hc.buffer_strict, hc.buffer_huge.pos, ha, h]

theorem ann_near (hc : Chart.Valid c) (hp : High p) (ha : 0 < a) (hab : a < b)
    (h : Ev (ξ ∈ ann c p a)) (hn : ‖η - ξ‖ ≺ₛ p) : Ev (η ∈ ann c p b) := by
  have hf := freq_of_ann hc hp ha h
  have hba := sub_pos.mpr hab
  have hb := ha.trans hab
  have he : Ev (b * rad (η - ξ) ≤ (b - a) * rad ξ) := by
    ugrow [hf, hn, rad_hint ξ, rad_hint (η - ξ), hp.pos, hba, hb]
  filter_upwards [hp.pos, h, he, hc.buffer_huge.pos] with i hp h he hc
  have lo := (le_div_iff₀ hp).mp h.1
  have hi := (div_le_iff₀ hp).mp h.2
  have hm := abs_le.mp (abs_rad_sub_rad_le η ξ)
  constructor
  · rw [le_div_iff₀ hp, inv_mul_eq_div, div_le_iff₀ (mul_pos hb hc)]
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos ha hc)] at lo
    calc p
      _ ≤ rad ξ * (a * c.buffer) := lo
      _ = a * rad ξ * c.buffer := by ring
      _ ≤ b * rad η * c.buffer := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        linarith only [he, mul_le_mul_of_nonneg_left hm.1 hb.le]
      _ = _ := by ring
  · rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ ha
    have he' : a * rad (η - ξ) ≤ _ :=
      le_trans (mul_le_mul_of_nonneg_right hab.le (rad_nonneg _)) he
    linarith only [he', mul_le_mul_of_nonneg_left hm.2 ha.le,
      mul_le_mul_of_nonneg_left hi hb.le]

theorem box_gate (hc : Chart.Valid c) (hp : High p) :
    RingGate p (box c p) :=
  fun _ h => freq_of_ann hc hp (a := 100) (by norm_num) h

theorem box_clear_of_ann (hc : Chart.Valid c) (hp : High p) (ha : 0 < a) (hab : a < 100)
    {ξ : Hy X} (h : Ev (ξ ∈ ann c p a)) : ClearGate p (box c p) ξ := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  exact (ann_near (η := freq k) hc hp ha hab h (by ugrow [hp.pos, hp.large, hk])).mono
    fun he _ => he

theorem box_clear (hc : Chart.Valid c) (hp : High p)
    {ξ : Hy X} (h : ‖ξ‖ ≐[Chart.mid c] p) : ClearGate p (box c p) ξ :=
  box_clear_of_ann hc hp one_pos (by norm_num) (ann_of_mid hc hp one_pos h)

end

/-! ## Wave estimates -/

@[expose] public section

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time dependent spatial symbols. -/
abbrev Sym (E : Type) := ℝ → PS 3 → E

/-- Ordinary phase space derivative in a spacetime direction. -/
def yd (i : Fin 4) (a : Sym E) (t : ℝ) (z : PS 3) : E :=
  pd i (fun y : T => a (y 0) (sp y, z.2)) (tx t z.1)

abbrev Mark := List (Fin 4) × SymIx

/-- Multiply by a scaled derivative of a component of the perturbation. -/
def draw (p : ℝ) (m : Mark) (a : Tensor → Sym E) (w : Tensor) : Sym E :=
  fun t z => hpds p⁻¹ m.1 w (tx t z.1) m.2 • a w t z

variable [Freq]

/-- Our standard symbol estimates, with support in an annulus
strictly inside the box, up to subpower losses. -/
structure Narrow (c : Hy Chart) (p q A : Hy ℝ) (a : Hy (Sym E)) : Prop where
  per : Ev (∀ ξ, TPer (fun y : T => a (y 0) (sp y, ξ)))
  supp : Ev (∀ t z, a t z ≠ 0 → z.2 ∈ ann c p 8)
  band (t : Hy ℝ) : TCompactBand p q A a t

/-- Estimates in the smooth regime, sharpened at the reference frequency.
We use both level constants and age budgets for `b`. -/
structure Clean (c : Hy Chart) (p : Hy ℝ) (b : Budget) (A : Hy ℝ) (a : Hy (Sym E)) :
    Prop extends Narrow c p 1 A a where
  good (t : Hy ℝ) (x ξ : Hy X) : ‖ξ‖ ≐[b] p → TGoodAt b c.D p 1 A a t x ξ

/-- Built by addition and multiplication by components of the scaled jets. -/
inductive Made (c : Hy Chart) (p A : Hy ℝ) : Hy (Tensor → Sym E) → Prop
  | start (a : Hy (Sym E)) : Narrow c p 1 A a → Made c p A (fun _ => a)
  | draw {u : Hy (Tensor → Sym E)} (m : Mark) : Made c p A u → Made c p A (draw p m u)
  | add {u v : Hy (Tensor → Sym E)} : Made c p A u → Made c p A v → Made c p A (u + v)

end

/-- Agreement on smooth perturbations. -/
def Agrees {E : Type} (k : ℕ) (u v : Tensor → E) : Prop :=
  ∀ w, TPer w → ContDiff ℝ k w → u w = v w

def Generated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Freq] (c : Hy Chart) (p A : Hy ℝ) (u : Hy (Tensor → Sym E)) : Prop :=
  ∃ (v : Hy (Tensor → Sym E)) (k : ℕ), Made c p A (@v) ∧ Ev (Agrees k u v)

abbrev Gen := ℝ → MSym 3 SymIx SymIx
abbrev Synth := ℝ → MSym 3 SymIx JetIx

def divξ (h : Sym ℝ) : Sym ℝ :=
  fun t z => ∑ i, px i (pξ i (h t)) z

section
variable [Freq]

/-- Smooth expansion for the evolution generator. In left quantization
the skew property requires a phase-divergence correction. -/
structure Left (c : Hy Chart) (p : Hy ℝ) (b : Budget) (h : Hy (Sym ℝ)) (F : Hy Gen) : Prop where
  ham : Clean c p b (c.D * p) h
  full : Clean c p b (c.D * p) F
  lower : Clean c p b c.D (fun t z => F t z + (Complex.I * h t z) • 1)
  re : Clean c p b c.D
    (fun t z => (F t z).map Complex.re)
  sym : Clean c p b (c.D / p^2)
    (fun t z => ((F t z) + (F t z)ᵀ).map Complex.re + divξ h t z • 1)
  im : Clean c p b (c.D / p)
    (fun t z => (F t z).map Complex.im + h t z • 1)

/-- Matching in Weyl order. -/
structure Centered (c : Hy Chart) (p : Hy ℝ) (h : Hy (Sym ℝ)) (F W : Hy Gen) : Prop where
  quant : Ev (∀ t, op capFreq (1/2) (W t) = op capFreq 0 (F t))
  ring (t : Hy ℝ) : RingGen p (box c p) W t
  good (b : Budget) : sharp ≤ b → b ≤ subpow → Left c p b h F →
    ∀ (t : Hy ℝ) (z : Hy (PS 3)), ‖z.2‖ ≐[b] p → Matches b c.D p h W t z

/-- Smooth expansion of the synthesis jets. -/
structure Bright (c : Hy Chart) (p : Hy ℝ) (b : Budget)
    (v : Hy (Sym (Matrix JetIx SymIx ℝ))) (J : Hy Synth) : Prop where
  prin : Clean c p b 1 v
  full : Clean c p b 1 J
  lower : Clean c p b p⁻¹ (fun t z => J t z - oscillate (v t z))
  re : Clean c p b ((p ^ 2)⁻¹)
    (fun t z => (strip (J t z)).map Complex.re - v t z)
  im : Clean c p b p⁻¹
    (fun t z => (strip (J t z)).map Complex.im)

/-- Mass symbol estimates required at all reference frequencies, with budget
ranging between level (sharp) and subpower. -/
def Funded (c : Hy Chart) (m : Hy MassSym) : Prop :=
  ∀ (b : Budget) {y : Hy T} {ξ : Hy X}, sharp ≤ b → b ≤ subpow →
    Ev (y ∈ c.zone 1) → ‖ξ‖ ≐[b] 1 →
    AllJetAt b 1 (fun z : T × X => m (y + c.step z.1) (ξ + z.2)) 0

def FundsNear (c : Hy Chart) (m m' : Hy MassSym) : Prop :=
  ∀ {y : Hy T} {ξ : Hy X}, Ev (y ∈ c.zone 1) → ‖ξ‖ ≐ₛ 1 → Tiny (dist (m y ξ) (m' y ξ))

/-- Inputs for the wave estimates. -/
structure Ready (c : Hy Chart) (p : Hy ℝ) (d : Hy Core) (m : Hy MassSym) : Prop where
  valid : Chart.Valid c
  high : High p
  bg : Background d
  funded : Funded c m

/-- A (possibly rough) metric perturbation on the chart. -/
structure Fine (p q R : Hy ℝ) (w : Hy Tensor) : Prop where
  scale : Scale q
  gap : q ≺ₛ p
  tame : Tame R
  small : R ≲ₛ p⁻¹
  nice : Nice subpow q R w
  per : Ev (TPer w)

/-- Response estimates for a metric perturbation. -/
structure Response (c : Hy Chart) (p q R : Hy ℝ) (w : Hy Tensor) (f : Hy Frame) : Prop where
  F : Narrow c p q p (f.F w)
  J : Narrow c p q 1 (f.J w)
  ΔF : Narrow c p q (p*R) (f.F w - f.F 0)
  ΔJ : Narrow c p q R (f.J w - f.J 0)
  pulse (t : Hy ℝ) (x : Hy X) (m : Hy ℝ) :
    1 ≲ₛ m → (∀ i, NiceAt subpow q (R*m) (pd i w) (tx t x)) →
    ∀ ξ : Hy X,
      (∀ i, TGoodAt subpow q p q (p*(R*m)) (yd i (f.F w - f.F 0)) t x ξ) ∧
      (∀ i, TGoodAt subpow q p q (R*m) (yd i (f.J w - f.J 0)) t x ξ) ∧
      TGoodAt subpow q p q (R*m)
        (fun s z => let v := f.F w s z - f.F 0 s z; v + vᴴ) t x ξ

/-- Estimates for a frame on a fixed background (and with fixed input mass). -/
structure Law (c : Hy Chart) (p : Hy ℝ) (d : Hy Core) (j : Hy ℤ) (m : Hy MassSym)
    (f : Hy Frame) : Prop where
  fee (b : Budget) : sharp ≤ b → b ≤ subpow → Clean c p b 1 (fee c p m)
  generateF : Generated c p p f.F
  generateJ : Generated c p 1 f.J
  response {q R : Hy ℝ} {w : Hy Tensor} : Fine p q R w → Response c p q R w f
  smooth (b : Budget) {w : Hy Tensor} : sharp ≤ b → b ≤ subpow → CNice b 1 p⁻¹ w →
    Left c p b (phase c p (d.g + w) j) (f.F (enter c j w)) ∧
    Bright c p b (plane c p d j (d.g + w)) (f.J (enter c j w))

end

/-- Properties of the construction of the frame itself. -/
class API [Data] : Prop where
  poly : ∃ n : ℕ, ∀ c p d j m,
    LinePoly n (make c p d j m).F ∧ LinePoly n (make c p d j m).J
  scroll (c : Chart) (p : ℝ) (d : Core) (j k : ℤ) (m : MassSym) :
    make c p (scroll k d) j m = make c p d (j+k) m
  law [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {d : Hy Core} {m : Hy MassSym} :
    Ready c p d m → ∀ j : Hy ℤ, Law c p d j m (make c p d j m)
  nudge [Freq] [Later] {c : Hy Chart} {p q R : Hy ℝ}
      {d d' : Hy Core} {m m' : Hy MassSym} {w w' : Hy Tensor} :
    Ready c p d m → Ready c p d' m' → Fine p q R w → Fine p q R w' →
    Nudge d d' → FundsNear c m m' → w ≋ w' →
    ∀ (j : Hy ℤ) (t : Hy ℝ),
      (make c p d j m).F w t ≋ (make c p d' j m').F w' t ∧
      (make c p d j m).J w t ≋ (make c p d' j m').J w' t ∧
      fee c p m t ≋ fee c p m' t

class CenterAPI : Prop where
  center [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {h : Hy (Sym ℝ)} {F : Hy Gen} :
    Chart.Valid c → High p → Left c p subpow h F → ∃ W : Hy Gen, Centered c p h F W

/-! ## Intertwining -/

abbrev CField := T → Ten ℂ

/-- Reading in physical space, including damping. -/
def see {E : Type} [SMul ℝ E] (c : Chart) (j : ℤ) (u : T → E) (x : T) : E :=
  let y := c.coords j x
  lamp c y • u y

/-- Apply left quantization at each time. -/
def send {ι : Type} (K : ℝ) (a : ℝ → MSym 3 SymIx ι) (z : CField)
    (y : T) : ι → ℂ :=
  act K 0 (a (y 0)) (fun x => z (tx (y 0) x)) (sp y)

structure Carried [Freq] (c : Hy Chart) (p : Hy ℝ) (F : Hy Gen) (z : Hy CField) : Prop where
  low : Low p z
  size (y : Hy T) : ‖z y‖ ≲ₛ p ^ 10
  packed {t : Hy ℝ} : Ev (t ∈ propCap) →
    Packed (Chart.mid c) p (fun x => z (tx t x))
  supp {t : Hy ℝ} {x : Hy X} : Ev (t ∈ propCap) →
    ¬ Tiny ‖z (tx t x)‖ → Chart.Reach c t x
  defect {y : Hy T} : Ev (y 0 ∈ propCap) →
    ‖pd 0 z y - send capFreq F z y‖ ≲ₛ (p ^ 550)⁻¹

structure Fitted [Freq] (c : Hy Chart) (p : Hy ℝ) (d : Hy Core) (j : Hy ℤ)
    (m : Hy MassSym) (f : Hy Frame) (w : Hy Tensor) (z : Hy CField) : Prop where
  jet (x : Hy T) :
    ‖Jets.scale p⁻¹ (jPhys (see c j (send capFreq (f.H (enter c j w)) z)) x) -
      see c j (send capFreq (f.J (enter c j w)) z) x‖ ≲ₛ (p ^ 535)⁻¹
  equation (x : Hy T) :
    ‖insertOp d (injectField ℂ w)
        (see c j (send capFreq (f.H (enter c j w)) z)) x +
      see c j (send capFreq (fee c p m) z) x‖ ≲ₛ (p ^ 535)⁻¹

local notation "N" => Freq.N

class Stitches [Data] : Prop where
  stitch [Freq] [Later] {c : Hy Chart} {d : Hy Core} {m : Hy MassSym}
      {w : Hy Tensor} {j : Hy ℤ} {z : Hy CField} :
    Ready c N d m → CNice subpow (knee N) N⁻¹ w →
    Carried c N ((make c N d j m).F (enter c j w)) z →
    Fitted c N d j m (make c N d j m) w z

end

public section

/-! ## Differentiating the insertion representation -/

section

variable {E : Type}

theorem Agrees.diff [AddCommGroup E] [Module ℝ E] {u v : Tensor → E} {k : ℕ}
    (h : Agrees k u v) {w r : Tensor}
    (hw : TPer w) (hwd : ContDiff ℝ k w)
    (hr : TPer r) (hrd : ContDiff ℝ k r) :
    linDiff u w r = linDiff v w r := by
  refine congrArg (Curve.coeff 1) (funext fun t => h _ ?_ ?_)
  · exact hw.add (hr.map (t • ·))
  · exact hwd.add (contDiff_const.smul hrd)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def drawL (p : ℝ) (m : Mark) : Tensor →ₗ[ℝ] Sym E →ₗ[ℝ] Sym E :=
  LinearMap.mk₂ ℝ (fun w a t z => hpds p⁻¹ m.1 w (tx t z.1) m.2 • a t z)
    (fun _ _ _ => funext fun _ => funext fun _ => by rw [hpds_add, Pi.add_apply, add_smul]; rfl)
    (fun c w _ => funext fun t => funext fun z => by
      rw [show hpds p⁻¹ m.1 (c • w) (tx t z.1) = c • _ from hpds_map _ _ w _ (c • LinearMap.id),
        Pi.smul_apply, smul_eq_mul, mul_smul]; rfl)
    (fun _ _ _ => funext fun _ => funext fun _ => smul_add ..)
    (fun _ _ _ => funext fun _ => funext fun _ => smul_comm ..)

theorem drawL_apply (p : ℝ) (m : Mark) (w : Tensor) (a : Sym E) :
    drawL p m w a = fun t z => hpds p⁻¹ m.1 w (tx t z.1) m.2 • a t z := rfl

theorem diff_draw {n : ℕ} {u : Tensor → Sym E}
    (h : LinePoly n u) (p : ℝ) (m : Mark) (w r : Tensor) :
    linDiff (draw p m u) w r =
      drawL p m r (u w) + drawL p m w (linDiff u w r) := by
  simpa only [linDiff_id] using! LinePoly.id.diff_map₂ h (drawL p m) w r

theorem Made.poly [Freq] {c : Hy Chart} {p A : Hy ℝ} {u : Hy (Tensor → Sym E)}
    (h : Made c p A (@u)) : ∃ n : ℕ, Ev (LinePoly n u) := by
  induction h with
  | start a _ => exact ⟨0, .of_forall (fun [_] => LinePoly.const a)⟩
  | draw m _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨1+n, hn.mono fun h => LinePoly.id.map₂ h (drawL p m)⟩
  | add _ _ ih jh =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := jh
    refine ⟨max n m, ?_⟩
    filter_upwards [hn, hm] with _ a b using (a.mono (le_max_left ..)).add (b.mono (le_max_right ..))

end

/-! ## Consequences -/

theorem fee_zero (c : Chart) (p : ℝ) : fee c p 0 = 0 := by
  funext t z
  rw [fee, tint, Pi.zero_apply, Pi.zero_apply, smul_zero]
  ext
  exact Complex.ofReal_zero

variable [Freq] {c : Hy Chart} {p : Hy ℝ} {b : Budget}

theorem Funded.zero : Funded c 0 :=
  fun _ _ _ _ _ _ _ => AllJetAt.zero

theorem Law.base {d : Hy Core} {j : Hy ℤ} {m : Hy MassSym} {f : Hy Frame}
    (h : Law c p d j m f) (hb : sharp ≤ b) (hs : b ≤ subpow) :
    Left c p b (phase c p d.g j) (f.F 0) ∧ Bright c p b (plane c p d j d.g) (f.J 0) := by
  have hz : CNice b 1 p⁻¹ (0 : Hy Tensor) :=
    ⟨.of_forall rfl, fun _ _ => AllJetAt.zero⟩
  simpa only [add_zero, map_zero] using h.smooth b hb hs hz

theorem Ready.law [Data] [API] [Later] {d : Hy Core} {m : Hy MassSym}
    (h : Ready c p d m) (j : Hy ℤ) :
    Law c p d j m (make c p d j m) := API.law h j

/-- At mid-range frequencies the generator matches the homogeneous phase. -/
theorem matches_ham [Later] (hc : Chart.Valid c) (hp : High p)
    {t : Hy ℝ} {z : Hy (PS 3)} {g : Hy Tensor} {j : Hy ℤ} {W : Hy Gen}
    (hz : ‖z.2‖ ≐[Chart.mid c] p)
    (h : Matches b c.D p (phase c p g j) W t z) :
    Matches b c.D p (c.ham g j) W t z := by
  let Y : Hy (ℝ × PS 3 → ℝ × PS 3) := fun v =>
    (t + c.D⁻¹ * v.1, (z.1 + (1:ℝ)⁻¹ • v.2.1, z.2 + p • v.2.2))
  have he : Ev (∀ᶠ v in 𝓝 0,
      c.ham g j (Y v).1 (Y v).2 = phase c p g j (Y v).1 (Y v).2) := by
    filter_upwards [ann_of_mid hc hp one_pos hz] with i hz
    have hi : Tendsto Y (𝓝 0) (𝓝 (t,z)) := by
      rw [← show Y 0 = (t,z) by simp [Y]]
      exact (by unfold Y; fun_prop : Continuous Y).continuousAt
    exact hi.eventually (phase_germ g j t hz).symm
  exact ⟨AllJetAt.congr h.ham he, h.re, h.sym,
    AllJetAt.congr h.im (he.mono fun hi => hi.mono fun v hv =>
      congrArg (fun s => (W (Y v).1 (Y v).2).map Complex.im + s • 1) hv)⟩

end

public section

/-! ## Polarization at a chart point -/

@[expose] def beam (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (g : Tensor)
    (t : ℝ) (z : PS 3) : Matrix JetIx SymIx ℂ :=
  oscillate (plane c p d j g t z)

theorem oscillate_zero : oscillate 0 = 0 := by
  ext
  simp [oscillate]

theorem beam_ann (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (g : Tensor)
    {t : ℝ} {z : PS 3} (h : (t, z) ∈ tsupport (Function.uncurry (beam c p d j g))) :
    z.2 ∈ ann c p 1 := by
  refine closure_minimal ?_
    ((ann_closed c p 1).preimage continuous_snd.snd) h
  rintro ⟨t, z⟩ hn
  refine band_mem one_pos fun he => hn ?_
  rw [Function.uncurry_apply_pair, beam, plane, tint, stamp, he, mul_zero, zero_smul, oscillate_zero]

theorem GoodPair.amp_col_lorenz [PolarBase] {g : Ten ℝ} {b : Block}
    (h : GoodPair g b) {k : X} (hk : k ≠ 0) (ρ : ℝ) (l : SymIx) :
    lorenz g (ρ • Bichar.wav (mat g) k) *ᵥ (amplitude g b k).col l = 0 := by
  rw [lorenz_smul, smul_mulVec]
  refine (congrArg (ρ • ·) (((h.root hk).kernel _).mp ?_).2).trans (smul_zero _)
  rw [← mulVec_single_one, mulVec_mulVec, h.sym_amp hk, zero_mulVec]

variable {c : Chart} {p : ℝ} {d : Core} {j : ℤ} {g : Tensor} {t : ℝ} {z : PS 3}

local notation "y" => tx t (Prod.fst z)
local notation "x" => c.phys j y
local notation "k" => c.B⁻¹ • p⁻¹ • Prod.snd z
local notation "ζ" => c.rho y • Bichar.wav (mat (g x)) k
local notation "a" => amplitude (g x) (d.block x) k

theorem beam_zone (hc : c.Works) (hy : y ∈ c.zone 1) (l : SymIx) :
    (beam c p d j g t z).col l = oscJet ζ (stamp c p y z.2 • (a).col l) := by
  rw [beam, plane_zone hc hy, oscJet_eq, Jets.plane_smul]
  funext i
  rfl

theorem beam_polar [PolarBase] (hc : c.Works) (hy : y ∈ c.zone 1)
    (hg : GoodPair (g x) (d.block x)) (hk : k ≠ 0) (l : SymIx) :
    ∃ v, (beam c p d j g t z).col l = oscJet ζ v ∧ lorenz (g x) ζ *ᵥ v = 0 := by
  refine ⟨_, beam_zone hc hy l, ?_⟩
  rw [mulVec_smul, hg.amp_col_lorenz hk, smul_zero]

theorem beam_stress [PolarBase] (hc : c.Works) (hy : y ∈ c.zone 1)
    (hg : GoodPair (g x) (d.block x)) (hk : k ≠ 0) (hs : stamp c p y z.2 = 1) :
    (2 : ℝ) • ∑ l, act₂ (quadTop (g x))
      ((beam c p d j g t z).col l) (star ((beam c p d j g t z).col l)) =
    - (c.rho y)^2 • injectVec ℂ (EAlg.dualTen (Gas.bare (mat (g x)) k)) := by
  simp only [beam_zone hc hy, hs, one_smul]
  exact hg.stress hk _

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
