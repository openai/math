module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Lyre

/-!
# Gaussian Fourier moments of the tidal symbol

On the transverse frequency plane, integrate the first Gaussian moment
of a plane wave over dilations. Sufficiently far from zero the result
is exactly the vector pole. Consequently all higher moments, obtained
by differentiation, are (up to constants) real components of pure powers.

The pole evaluation here is elementary: the transverse component
vanishes by Gaussian integration by parts; the radial component uses
FTC against the dilation and vanishing at the upper endpoint by
Fourier support.

This gives the exact principal symbols (with the constants registered
here as `Chime`). We then package the layer representation onto the
fixed box of `Normal`, finishing the proof of the normal form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZMove ZoomCalc.ZReel
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable [TubeTheory] [MomentTheory] [KPolarAPI]

namespace Third

/-! ## Planar moments -/

/-- Gaussian in one coordinate. -/
def plume (x : K) := K.exp (-(x^2))

def dot (v w : XY) := v.1*w.1 + v.2*w.2

def weight (k : XY) (t : K) (x : XY) : KC :=
  KC.phase (t * dot k x) * plume x.1 * plume x.2

def moment (k u : XY) (l : List XY) : KC :=
  ∫ᶻ t, (∫ᶻ x, ∫ᶻ y, weight k t (x, y) * ((dot u (x, y) *
    (l.map fun v => t*dot v (x, y)).prod : K) : KC)) ∂unitZ

def value : K := ∫ᶻ x, plume x
def mass : K := value^2

def z (v : XY) := (v.1 : KC) + KC.I * v.2

lemma ok (x : K) : ExpOK (-(x^2)) := .of_nonpos (neg_nonpos.mpr (sq_nonneg x))

@[scoped zmove]
lemma lift_plume {A R : Type} [Reps A R] {S : Set A} {x} (h : LiftsOn x S) :
    LiftsOn (fun t => plume (x t)) S := by unfold plume; zmove [h]; exact fun _ _ => ok _

lemma cut {x} (n : plume x ≠ 0) : Price 0 x := by
  zprice [exp_neg_support (sq_nonneg x) n]

lemma nonneg {a b : K} (h : a ≤ b) : 0 ≤ integralZ (boxZ a b) plume := by
  have := pos_of_mass_nonneg (μ := boxZ a b) (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h)
  exact integralZ_nonneg (lift_plume .id).integrableZ (fun x _ => K.exp_nonneg (ok x))

lemma value_lower : K.exp (-1) ≤ value := by
  let R := mon (-1)
  have p : 1 ≤ R := (le_abs_self _).trans (Price.one.high (by norm_num)).abs_lt_mon.le
  rw [value, volumeZ_eq_boxZ (a := -R) (b := R) (lift_plume .id),
    ← boxZ_add_k (b := 0) (lift_plume .id), ← boxZ_add_k (a := 0) (b := 1) (lift_plume .id)]
  · refine le_add_of_nonneg_of_le (nonneg (neg_nonpos.mpr (mon_pos _).le))
      (le_add_of_le_of_nonneg ?_ (nonneg p))
    rw [← unitZ_const (A := K) (K.exp _)]
    apply integralZ_mono (.const _ _) (lift_plume .id).integrableZ
    intro x hx; rw [unitZ_set_k] at hx
    exact K.exp_le_exp (ok x) (neg_le_neg (pow_le_one₀ hx.1 hx.2))
  · exact fun _ => neg_le_self (mon_pos _).le
  · intro x n
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos _).le)]
    exact abs_le.mp ((cut n).high (by norm_num)).abs_lt_mon.le

lemma price_mass : ExactPrice 0 mass := by
  have p : Price 0 value := fee 0 (lift_plume .id) (fun _ => cut)
    (fun x => by rw [sub_zero]; exact exp_neg_price (sq_nonneg x))
  have g : ExactPrice 0 (K.exp (-1)) := by
    rw [← show K.real (-1) = -1 by simp, K.exp_real]
    exact .real (Real.exp_pos _).ne'
  unfold mass
  zprice +sign [g, p, value_lower, K.exp_nonneg (show ExpOK (-1) from .of_nonpos (by norm_num))]

lemma h_cast {f : K → K} {t u x} (h : HasDifZ f t u x) :
    HasDifZ (fun t => (f t : KC)) t u (x : KC) :=
  h.linear (Algebra.linearMap K KC)

lemma plume_width : Width 0 (fun x => (plume x : KC)) := by
  refine ⟨by zmove, ⟨_, fun _ n => cut (back_ne n)⟩, fun g h p => Arc.ofK ?_⟩
  apply arc_supp
  intro t ht n
  refine Arc.exp ((h.pow 2).neg) (ok _) (fun s hs => ?_)
  zprice [cut n, p t ht, p s hs]

def tone (p x : K) : KC := KC.phase (p*x) * plume x

lemma tone_support (p : K) (n : (∫ᶻ x, tone p x) ≠ 0) : Price 0 p := by
  have h := plume_width.test (ξ := -p) 0 (fun x => by
    rw [zero_sub, neg_mul, neg_neg]; rfl) n
  zprice [h]

lemma has_tone (p x) :
    HasDifZ (tone p) x 1 ((KC.I*p - 2*x) * tone p x) := by
  have a := h_cast ((((HasDifZ.id (x := x) (v := 1)).pow 2).neg).exp (ok x))
  exact ((((HasDifZ.const p).mul .id).phase).mul a).congr_value (by
    unfold tone plume; push_cast; ring)

lemma tone_x (p : K) :
    (∫ᶻ x, tone p x * x) = KC.I*p/2 * (∫ᶻ x, tone p x) := by
  have hf : IntegrableZ (tone p) volumeZ :=
    (plume_width.lift.integrable_volumeZ plume_width.compact).mul_left (by zmove)
  have h := volumeZ_dif hf (hf.mul_left (by zmove)) (has_tone p)
  simp only [sub_mul, mul_assoc (2 : KC), integralZ_sub, integralZ_const_mul_c] at h
  rw [integralZ_congr' (fun x _ => mul_comm (tone p x) _)]
  linear_combination -h/2

lemma weight_prod (k t x) :
    weight k t x = tone (t*k.1) x.1 * tone (t*k.2) x.2 := by
  rw [weight, dot, mul_add, ← mul_assoc, ← mul_assoc, KC.phase_add, tone, tone]
  ring

def baseLine (k : XY) : KC :=
  ∫ᶻ t, (KC.I * t/2 * (∫ᶻ x, tone (t*k.1) x) * (∫ᶻ y, tone (t*k.2) y)) ∂unitZ

lemma stripe (p q : K) (u : XY) (x y : K) :
    tone p x * tone q y * dot u (x, y) =
      (u.1 * ((tone p x * x) * tone q y) + u.2 * (tone p x * (tone q y * y))) := by
  rw [dot]; push_cast; ring

lemma moment_ratio (k u : XY) :
    moment k u [] = dot u k * baseLine k := by
  rw [moment, baseLine, ← integralZ_const_mul_c]
  refine integralZ_congr' (fun t _ => ?_)
  simp only [List.map, List.prod_nil, mul_one, weight_prod, stripe,
    integralZ_add, integralZ_const_mul_c, integralZ_mul_const_c, tone_x]
  rw [dot]; push_cast; ring

lemma weight_cut {k t x} (n : weight k t x ≠ 0) : Price 0 x :=
  ⟨cut (back_ne (right_ne_zero_of_mul (left_ne_zero_of_mul n))),
    cut (back_ne (right_ne_zero_of_mul n))⟩

lemma radial_side (k x : XY) :
    (∫ᶻ t, weight k t x * dot k x ∂unitZ) =
      KC.I * (weight k 0 x - weight k 1 x) := by
  rw [unitZ, show (Cart.one : K) = 1 from rfl,
    integralZ_eq_sub (f := fun t => -KC.I * weight k t x)]
  · ring
  · unfold weight; zmove
  · unfold weight; zmove
  intro t _
  have id := HasDifZ.id (x := t) (v := 1)
  exact ((HasDifZ.const (-KC.I)).mul ((((id.mul (.const (dot k x))).phase).mul
    (.const (plume x.1 : KC))).mul (.const (plume x.2 : KC)))).congr_value (by
      rw [zero_mul, zero_add, mul_zero, mul_zero, mul_zero, one_mul, add_zero, add_zero, add_zero]
      unfold weight
      linear_combination - KC.phase (t*dot k x) * dot k x * plume x.1 * plume x.2 * KC.I_sq)

lemma radial {k : XY} (hk : ¬ Price 0 k.1) :
    moment k k [] = KC.I * mass := by
  simp only [moment, List.map, List.prod_nil, mul_one]
  zreel [0, 0, 0] => [2, 3]
  · unfold weight dot; zmove
  · exact fun _ _ n => ⟨trivial, weight_cut (left_ne_zero_of_mul n)⟩
  have endzero : (∫ᶻ x, tone k.1 x) = 0 := by
    by_contra h; exact hk (tone_support _ h)
  simp only [radial_side]
  simp only [weight_prod, integralZ_const_mul_c, integralZ_sub,
    integralZ_mul_const_c, one_mul, zero_mul, endzero, sub_zero]
  unfold tone
  simp only [zero_mul, KC.phase_zero, one_mul, ← coe_integralZ, mass, value, sq, KC.ofK_mul]

lemma zr (k : XY) : (z k).re = k.1 := by simp [z]
lemma zi (k : XY) : (z k).im = k.2 := by simp [z]

lemma nz {k : XY} (hk : ¬ Price 0 k.1) : z k ≠ 0 := by
  intro e
  apply hk
  rw [← zr, e, KC.zero_re]; exact .zero

lemma pole {k : XY} (hk : ¬ Price 0 k.1) (u : XY) :
    moment k u [] = KC.I * mass * (z u * (z k)⁻¹).re := by
  set c := z u * (z k)⁻¹
  have h : c * z k = z u := inv_mul_cancel_right₀ (nz hk) _
  have e : dot u k = dot k k * c.re := by
    have r := congrArg KC.re h
    have i := congrArg KC.im h
    rw [KC.mul_re, zr, zi, zr] at r
    rw [KC.mul_im, zr, zi, zi] at i
    rw [dot, dot, ← r, ← i]
    ring
  rw [← radial hk, moment_ratio, moment_ratio, e, KC.ofK_mul, mul_right_comm]

section
variable {k : K → XY} {v : XY} {s : K}

lemma has_dot (h : HasDifZ k 0 s v) (x) :
    HasDifZ (fun u => dot (k u) x) 0 s (dot v x) :=
  ((h.fst.mul (.const _)).add (h.snd.mul (.const _))).congr_value
    (by rw [dot, mul_zero, mul_zero, add_zero, add_zero])

lemma has_weight (h : HasDifZ k 0 s v) (x t) :
    HasDifZ (fun u => weight (k u) t x) 0 s
      (KC.I * (t * dot v x) * weight (k 0) t x) :=
  (((((HasDifZ.const t).mul (has_dot h x)).phase).mul (.const _)).mul (.const _)).congr_value (by
    rw [zero_mul, zero_add, mul_zero, mul_zero, add_zero, add_zero, weight, KC.ofK_mul]
    ring)

lemma arc_weight (h : Arc k) (p : wiggle k) (x) {t} (ht : Price 0 t) :
    Arc (fun u => weight (k u) t x) := by
  apply arc_supp
  intro _ _ n
  have ⟨a, b⟩ := weight_cut n
  unfold weight dot
  zmove [h]
  intro u hu
  rw [← mul_sub, add_sub_add_comm, ← sub_mul, ← sub_mul]
  have h₁ := (p u hu).fst
  have h₂ := (p u hu).snd
  rw [Prod.fst_sub] at h₁; rw [Prod.snd_sub] at h₂
  zprice [ht, h₁, h₂, a, b]

lemma has_moment (hk : Arc k) (p : wiggle k) (hv : HasDifZ k 0 s v) (u l) :
    HasDifZ (fun w => moment (k w) u l) 0 s (KC.I * moment (k 0) u (v :: l)) := by
  simp only [moment, List.map, List.prod_cons, ← integralZ_const_mul_c]
  zreel [0, 0, 0]
  · intro y _
    unfold weight dot
    zmove
    induction l with
    | nil => exact .const _
    | cons _ _ ih => exact .mul (by zmove) ih
  · exact fun _ _ _ _ n => ⟨trivial, weight_cut (left_ne_zero_of_mul n)⟩
  · exact fun _ h => (arc_weight hk p _ (price_unit h.1)).mul (.const _)
  · exact zero_mem_delta
  · rintro ⟨t, x, y⟩ _
    dsimp only
    exact ((has_weight hv _ _).mul (.const _)).congr_value (by
      rw [mul_zero, add_zero]
      push_cast
      ring)

def stem (k u : XY) (l : List XY) :=
  z u * (l.map z).prod * (z k)⁻¹^(l.length + 1)

def overtone (k u : XY) (l : List XY) :=
  KC.I^(l.length + 1) * mass * l.length.factorial * (stem k u l).re

lemma has_stem (hk : z (k 0) ≠ 0) (hv : HasDifZ k 0 s v) (u l) :
    HasDifZ (fun w => stem (k w) u l) 0 s
      (- ((l.length + 1 : ℕ) : KC) * stem (k 0) u (v :: l)) := by
  have a : HasDifZ (fun w => z (k w)) 0 s (z v) :=
    ((h_cast hv.fst).add ((HasDifZ.const KC.I).mul (h_cast hv.snd))).congr_value
      (by rw [z, zero_mul, zero_add])
  exact ((HasDifZ.const (z u * (l.map z).prod)).mul ((a.inv hk).pow _)).congr_value (by
    simp only [stem, List.map, List.prod_cons, List.length_cons, Nat.add_sub_cancel, zero_mul, zero_add]
    ring)

lemma has_overtone (hk : z (k 0) ≠ 0) (hv : HasDifZ k 0 s v) (u l) :
    HasDifZ (fun w => overtone (k w) u l) 0 s (KC.I * overtone (k 0) u (v :: l)) :=
  ((HasDifZ.const (KC.I^(l.length + 1)*mass*l.length.factorial)).mul
    (h_cast ((has_stem hk hv u l).linear KC.reₗ))).congr_value (by
    rw [zero_mul, zero_add, KC.reₗ_apply, neg_mul, KC.neg_re, KC.mul_re, KC.natCast_im, KC.natCast_re,
      zero_mul, sub_zero, KC.ofK_neg, KC.ofK_mul, KC.ofK_natCast, overtone, List.length_cons,
      Nat.factorial_succ, Nat.cast_mul, pow_succ' _ (l.length + 1)]
    simp only [← mul_assoc]
    rw [KC.I_mul_I]
    ring)

end

lemma harmonic {k : XY} (hk : ¬ Price 0 k.1) (u l) :
    moment k u l = overtone k u l := by
  induction l generalizing k with
  | nil =>
    rw [pole hk]
    simp only [overtone, List.length_nil, Nat.factorial_zero, Nat.cast_one, mul_one, stem, List.map,
      List.prod_nil, zero_add, pow_one]
  | cons v l ih =>
    -- Take the next derivative, reparametrizing to stay on arcs.
    obtain ⟨p, hp⟩ := exists_price v
    let j (t : K) := k + t • mon (-p) • v
    have e : j 0 = k := by unfold j; rw [zero_smul, add_zero]
    have a : HasDifZ j 0 (mon (-p))⁻¹ v :=
      ((HasDifZ.const k).add (.smul .id (.const _))).congr_value (by
        rw [zero_add, smul_zero, add_zero, inv_smul_smul₀ (mon_pos _).ne'])
    have w : wiggle j := by
      intro t ht; rw [e]; unfold j
      rw [add_sub_cancel_left]; zprice [show High 0 t from ht, hp]
    rw [← e] at hk ⊢
    refine mul_left_cancel₀ KC.I_ne_zero (((has_moment (by unfold j; zmove) w a u l).congr ?_).uniq
      (has_overtone (nz hk) a u l))
    filter_upwards [eventually_high_nhdsZ 0] with t ht
    rw [sub_zero] at ht
    have b := (w t ht).fst
    rw [Prod.fst_sub] at b
    exact ih (by zprice [hk, b])

end Third

/-! ## Contracting the moments -/
open Third Normal

def crash : K := τ₂ * 8 * 2 * (4*K.pi)

@[instance_reducible] def actualChime : Chime where
  quad := crash * mass
  fourth := -(crash * (mass * 6))
  pole := -(crash * mass / K.pi)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mult.actualChime

attribute [local instance] actualChime

namespace Third

variable {k : XY} {v w : Fin 3 → XY} {b : Fin 3 → KC}

/-- Moment combination matching `sound`. -/
def blend (v w : Fin 3 → XY) (D : Bell) (M : XY → List XY → KC) :=
  (∑ i, ∑ j, D.1.1 i j * M (v i) [v j]) -
  (∑ i, ∑ j, ∑ p, ∑ q, D.1.2 i j p q * M (v i) [v j, v p, v q]) -
  KC.I / K.pi * ∑ i, D.2 i * M (w i) []

lemma stem_cons (u v : XY) (l) :
    stem k u (v :: l) = (z u * (z k)⁻¹) * stem k v l := by
  simp only [stem, List.map, List.prod_cons, List.length_cons, pow_succ]
  ring

lemma stem_nil (u : XY) : stem k u [] = z u * (z k)⁻¹ := by
  simp [stem]

lemma pair_I (a b : KC) : (KC.I*a) * (KC.I*b) = -(a*b) := by
  rw [mul_mul_mul_comm, KC.I_mul_I, neg_one_mul]

lemma four_I (a b c d : KC) :
    (KC.I*a) * ((KC.I*b) * ((KC.I*c) * (KC.I*d))) = a*b*c*d := by
  rw [← mul_assoc, pair_I, pair_I]; ring

lemma clash (D : Bell) (hk : ¬ Price 0 k.1)
    (hv : ∀ i, z (v i) * (z k)⁻¹ = KC.I * b i)
    (hw : ∀ i, z (w i) * (z k)⁻¹ = -b i) :
    crash * blend v w D (moment k) = strike D.1 D.2 b := by
  simp only [blend, strike, harmonic hk, overtone, stem_cons, stem_nil, List.length_cons, List.length_nil,
    hv, hw, four_I, pow_succ, pow_zero, one_mul, KC.I_mul_I, Nat.factorial]
  simp only [pair_I, KC.neg_re, mul_assoc (-1 : KC) KC.I KC.I, KC.I_mul_I]
  rw [show Chime.quad = crash * mass from rfl,
    show Chime.fourth = -(crash * (mass * 6)) from rfl,
    show Chime.pole = -(crash * mass / K.pi) from rfl]
  push_cast
  rw [neg_mul _ (∑ i, ∑ j, ∑ k, ∑ l, _), ← sub_eq_add_neg,
    neg_mul (crash * mass / (K.pi : KC)), ← sub_eq_add_neg, mul_sub, mul_sub]
  congr 1
  · congr 1 <;> (simp only [Finset.mul_sum]; repeat' refine Finset.sum_congr rfl (fun _ _ => ?_))
    · ring
    · ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    linear_combination -(crash * mass / (K.pi : KC)) * (D.2 i) * (b i).re * KC.I_sq

def note (k : XY) (t : K) (x u : XY) (l : List XY) :=
  weight k t x * ((dot u x * (l.map fun v => t*dot v x).prod : K) : KC)

lemma blend_linear (v w D) (f : K → XY → List XY → KC) (μ) :
    (∫ᶻ x, blend v w D (f x) ∂μ) = blend v w D (fun u l => ∫ᶻ x, f x u l ∂μ) := by
  simp only [blend, integralZ_sub, integralZ_sum, integralZ_const_mul_c]

lemma combine (k v w D) :
    (∫ᶻ t, (∫ᶻ x, ∫ᶻ y, blend v w D (note k t (x, y))) ∂unitZ) =
      blend v w D (moment k) := by
  simp only [blend_linear]
  rfl

lemma fuse (k t x D) (f : K) (m n : V)
    (hm : ∀ i, dot (v i) x = f * m i)
    (hn : ∀ i, dot (w i) x = f * cross3 m n i) :
    weight k t x * sound t f m n D = (f : KC)^2 * blend v w D (note k t x) := by
  simp only [blend, sound, note, List.map, List.prod_nil, List.prod_cons, mul_one, hm, hn,
    quad, quart, dotProduct]
  push_cast
  simp only [mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg₂ (· - ·) ?_ ?_
    all_goals repeat' refine Finset.sum_congr rfl (fun _ _ => ?_)
    · ring
    · ring
  · refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
end Third

/-! ## Reading the symbol -/

def packet (a : ℝ) (r : KS3) (χ : Tune) (X : Polar) (f g h t : K) (d : XY) :=
  KC.phase (t * dot (g, h) d) * (τ₂ • score a r 0 0 0 t X.2 d f f (χ X.1))

lemma energy_invert (a : ℝ) (r : KS3) {χ : Tune} (hc : Lifts χ) (X : Polar) (f g h t : K) (d : XY) :
    (∫ᶻ u, lyre a r 0 0 0 χ t (u, d) X * KC.phase (word f g h (step t (u, d)))) =
      packet a r χ X f g h t d := by
  have w : Width (50*a) (fun e => score a r 0 0 0 t X.2 d e e (χ X.1)) :=
    ⟨by zmove, ⟨_, fun _ n => (scroll n).out⟩, fun _ k p =>
      arc_score _ _ _ _ _ _ _ _ k k (.const _) (fun _ h => (p _ h).price) (fun _ h => (p _ h).price)⟩
  rw [← volumeZ_neg, packet, ← w.invert f, ← integralZ_const_mul_c]
  · refine integralZ_congr' (fun u _ => ?_)
    rw [lyre_model, mul_comm, ← integralZ_const_mul_c, ← integralZ_const_mul_c]
    refine integralZ_congr' (fun e _ => ?_)
    rw [← mul_assoc, ← KC.phase_add, smul_eq_mul, ← mul_assoc, ← KC.phase_add]
    simp only [word, step, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring_nf
  · zreel [-50*a]
    · unfold word step; zmove [lift_lyre hc]
    · exact fun _ _ n => (lyre_cut (left_ne_zero_of_mul n)).1

lemma door_scale {a} (ha : 0 < a) {s X f g h} (k : InZone a s X f g h) :
    f * door (50*a) f f = 4*K.pi := by
  obtain ⟨b, m⟩ := exists_firm k.pos
  rw [door_eq m, gate, ratio_one m (by rw [sub_self]; exact .zero), one_mul, ← mul_assoc,
    show f * chip f = root f from mul_div_cancel₀ _ m.ne, root_chip k.pos] <;>
    zprice [ha, m, show Price (-10*a) f from k.upper.1, k.energy]

lemma snip_drop {a} (ha : 0 < a) (r x d) :
    snip a d * cloud a (leanDir r x d) = cloud a (leanDir r x d) := by
  by_cases n : cloud a (leanDir r x d) = 0
  · rw [n, mul_zero]
  have p := (price_lean ..).mp (cloud_cut n)
  rw [snip, cap_one, cap_one, mul_one, one_mul] <;> zprice [p.1, p.2, ha]

/-- Point in the symbol computation, frequency (-f,g,h).
Use (A,B) scaling for angular jumps to reduce to standard Gaussian;
then v,w package projections on east/north basis for tide and pole. -/
structure Panel where
  a : ℝ
  pos : 0 < a
  s : RayRow
  X : Polar
  f : K
  g : K
  h : K
  zone : InZone a s X f g h

namespace Panel

variable (p : Panel)

abbrev r := p.s.r
abbrev G := spanG p.a
abbrev c := sashC p.X.2
abbrev A := p.G / p.c
abbrev B := p.G * p.c
def d (x : XY) : XY := (p.A*x.1, p.B*x.2)
def k : XY := (p.G * (p.g/p.c), p.G * (p.h*p.c))
abbrev b := ink p.r p.X.2.1 p.X.2.2 p.f p.g p.h
abbrev E := east p.r p.X.2
abbrev N := north p.r p.X.2
abbrev n := spot (seat p.r p.X.2)

abbrev m (x) := leanDir p.r p.X.2 (p.d x)

def v (i : Fin 3) : XY := (p.f*p.G*p.E i, p.f*p.G*p.N i)
def w (i : Fin 3) : XY := (- (p.v i).2, (p.v i).1)

lemma cp : Firm 0 p.c := sashC_firm _
lemma Gp : 0 < p.G := mon_pos _

lemma ca : p.c * p.A = p.G := mul_div_cancel₀ _ p.cp.ne
lemma jac : p.A * p.B = p.G ^ 2 := by
  rw [B, mul_left_comm, mul_comm p.A, p.ca, sq]

lemma hk : ¬ Price 0 p.k.1 := by
  simp only [k, G, spanG]
  zprice [p.zone.angular, p.cp, p.pos]

lemma dot_d (x) : dot (p.g, p.h) (p.d x) = dot p.k x := by
  simp only [dot, d, k, A, B]; ring

lemma east_d (x) : p.c * (p.d x).1 = p.G*x.1 := by
  simp only [d]; rw [← mul_assoc, p.ca]

lemma north_d (x) : (p.d x).2 / p.c = p.G*x.2 := by
  simp only [d, B]; rw [mul_right_comm, mul_div_cancel_right₀ _ p.cp.ne]

lemma v_dot (x i) : dot (p.v i) x = p.f * p.m x i := by
  rw [m, leanDir, p.east_d, p.north_d]
  simp only [dot, v, E, N, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma w_dot (x i) : dot (p.w i) x = p.f * cross3 (p.m x) p.n i := by
  rw [m, leanDir, p.east_d, p.north_d, n, cross3_add, cross3_smul, cross3_smul, cross_east, cross_north]
  simp only [dot, w, v, E, N, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma haze (x) :
    p.G^2 * cloud p.a (p.m x) = 2 * plume x.1 * plume x.2 := by
  have h := p.Gp.ne'
  change p.G^2 * (2 / p.G^2 * K.exp (- (chord2 (p.m x) * (p.G^2)⁻¹))) = _
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h), plume, plume, mul_assoc, ← K.exp_add (ok _) (ok _),
    m, chord2_lean, p.east_d, p.north_d]
  congr 2
  field_simp
  ring

lemma b_eq (i) :
    p.b i = (p.f * (p.N i - KC.I * p.E i)) / z (p.g/p.c, p.h*p.c) := by
  simp only [c, N, north, sashC, foldZ_eq p.zone.equator]
  rfl

lemma v_z (i) : z (p.v i) * (z p.k)⁻¹ = KC.I * p.b i := by
  have h : z p.k = p.G * z (p.g/p.c, p.h*p.c) := by
    simp only [k, z, KC.ofK_mul]; ring
  have u : z (p.v i) = p.G * (KC.I * (p.f * (p.N i - KC.I * p.E i))) := by
    simp only [v, z, KC.ofK_mul]
    linear_combination p.f * p.G * p.E i * KC.I_sq
  rw [u, h, p.b_eq, ← div_eq_mul_inv, mul_div_mul_left, mul_div_assoc]
  exact_mod_cast p.Gp.ne'

lemma w_z (i) : z (p.w i) * (z p.k)⁻¹ = -p.b i := by
  rw [show z (p.w i) = KC.I * z (p.v i) from by
    rw [z, z, mul_add, ← mul_assoc, KC.I_mul_I, neg_one_mul]
    simp only [w, KC.ofK_neg]; rw [add_comm], mul_assoc, p.v_z, ← mul_assoc, KC.I_mul_I, neg_one_mul]

abbrev report (χ : Tune) := packet p.a p.r χ p.X p.f p.g p.h

lemma note_packet (χ t x) :
    (p.A * p.B) • p.report χ t (p.d x) =
      p.f * (crash * blend p.v p.w (χ p.X.1) (Third.note p.k t x)) := by
  rw [report, packet, p.dot_d, score_nil, snip_drop p.pos, p.jac]
  simp only [← peel, smul_eq_mul, KC.ofK_mul]
  rw [← KC.ofK_mul 2]
  apply aux (x := plume x.1) (y := plume x.2)
  · exact_mod_cast p.haze x
  · exact_mod_cast door_scale p.pos p.zone
  · exact fuse _ _ _ _ _ _ _ (p.v_dot x) (p.w_dot x)
where
  aux {g ph c s d f m x y : KC}
      (h : g * c = 2 * x * y)
      (e : f * d = 4 * K.pi)
      (r : ph * x * y * s = f^2 * m) :
      g * (ph * (τ₂ * (c * d * (8*s)))) = f * (crash * m) := by
    unfold crash
    push_cast
    linear_combination 16 * ph * K.pi * d * s * h + 32 * K.pi * d * r + 32 * K.pi * f * m * e

lemma scan (χ : Tune) :
    (∫ᶻ t, (∫ᶻ u, ∫ᶻ v, p.report χ t (u, v)) ∂unitZ) =
      p.f * strike (χ p.X.1).1 (χ p.X.1).2 p.b := by
  rw [← clash _ p.hk p.v_z p.w_z, ← combine]
  simp only [← integralZ_const_mul_c]
  refine integralZ_congr' (fun t _ => ?_)
  zreel [-200*p.a, -200*p.a] => [] valid
  · unfold report packet dot; zmove
  · intro d _ n
    exact (scroll (right_ne_zero_of_smul (right_ne_zero_of_mul n))).angle
  · intro h
    refine Stage.surf_start (Stage.surf (div_pos p.Gp p.cp.1) h.1 (fun x =>
      Stage.surf (mul_pos p.Gp p.cp.1) (h.2 _ trivial) (fun y => ?_)))
    rw [one_mul, one_smul]; exact p.note_packet χ t (x, y)

end Panel

lemma strings_symbol {a s X f g h} {χ : Tune}
    (ha : 0 < a) (zone : InZone a s X f g h) (hc : Lifts χ) :
    strings (fun t p => lyre a s.r 0 0 0 χ t p X * KC.phase (word f g h (step t p))) =
      ((f * strike (χ X.1).1 (χ X.1).2 (ink s.r X.2.1 X.2.2 f g h) : K) : KC) := by
  simp only [strings, energy_invert _ _ hc, KC.ofK_mul]
  exact Panel.scan ⟨a, ha, s, X, f, g, h, zone⟩ χ

/-! ## Casting the normal kernel into the unit box -/

attribute [local instance] actualTide

namespace Stage
open scoped ZoomCalc.ZMove.Side

def jaw (x : K) := min 1 (max 0 x)

lemma price_jaw (x) : Price 0 (jaw x) :=
  Price.one.of_le (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

lemma jaw_eq {x : K} (hx : x ∈ Set.Icc 0 1) : jaw x = x := by
  rw [jaw, max_eq_right hx.1, min_eq_right hx.2]

variable (s : Stage)

abbrev span := mon (-300*s.a)
abbrev breadth := 2*s.span
def reach (x : K) := s.span * (jaw x - jaw (1 - x))
def gaugeBox (p : Polar) : Polar := (s.reach p.2.2, s.reach p.1, s.reach p.2.1)

lemma price_reach (x) : Price (-300*s.a) (s.reach x) := by
  unfold reach span; zprice [price_jaw x, price_jaw (1 - x)]

lemma reach_one (x) : s.reach (1 - x) = -s.reach x := by
  rw [reach, reach, sub_sub_cancel, ← mul_neg, neg_sub]

lemma gaugeBox_rev (u : Param) : s.gaugeBox (rev u).1 = -s.gaugeBox u.1 := by
  exact Prod.ext (s.reach_one _) (Prod.ext (s.reach_one _) (s.reach_one _))

lemma reach_eq {x} (hx : x ∈ unitZ.set) :
    Cart.boxMap (-s.span) s.span x = s.reach x := by
  rw [unitZ_set_k] at hx
  rw [reach, jaw_eq hx, jaw_eq ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩]
  change -s.span + (s.span - -s.span)*x = _
  ring

lemma narrow {f : K → KC} (hl : LiftsOn f Set.univ)
    (hp : ∀ x, f x ≠ 0 → Price (-200*s.a) x) :
    (∫ᶻ x, f x) = ∫ᶻ x, s.breadth • f (s.reach x) ∂unitZ := by
  have l : -s.span ≤ s.span := neg_le_self (mon_pos _).le
  have h : Lifts f := hl
  rw [volumeZ_eq_boxZ (a := -s.span) (b := s.span) h (fun _ => l),
    boxZ_eq_unitZ (h.restrict _), Cart.content_k, sub_neg_eq_add, ← two_mul, ← integralZ_smul]
  · exact integralZ_congr' (fun x hx => by rw [s.reach_eq hx])
  intro x n
  rw [boxZ_set_k, Set.uIcc_of_le l]
  exact abs_le.mp ((hp x n).high (by zprice [s.tiny.1])).abs_lt_mon.le

def chest (F : K → Polar → KC) (u : Param) :=
  s.breadth^3 • F (jaw u.2) (s.gaugeBox u.1)

section
variable {A R : Type} [Reps A R] {S : Set A}

@[scoped zmove]
lemma lift_jaw {x} (h : LiftsOn x S) : LiftsOn (fun u => jaw (x u)) S :=
  .min (.const _) (.max (.const _) h)

@[scoped zmove]
lemma lift_gaugeBox {p} (h : LiftsOn p S) : LiftsOn (fun u => s.gaugeBox (p u)) S := by
  unfold gaugeBox reach; zmove [h]

lemma lift_chest {F : K → Polar → KC} (l : Lifts (Function.uncurry F)) {u}
    (hu : LiftsOn u S) : LiftsOn (fun y => s.chest F (u y)) S :=
  .smul (.const _) (l.comp (.pair (lift_jaw hu.snd) (s.lift_gaugeBox hu.fst)) (fun _ _ => trivial))
end

lemma pack_angle {F : K → Polar → KC}
    (l : Lifts (Function.uncurry F))
    (k : ∀ t p, F t p ≠ 0 → Price (-200*s.a) p) {t} (ht : t ∈ unitZ.set) :
    (∫ᶻ p : Polar, s.chest F (p, t) ∂unitZ) =
      ∫ᶻ x, ∫ᶻ y, ∫ᶻ u, F t (u, x, y) := by
  -- Decompose both sides
  symm
  zreel [-200*s.a, -200*s.a, -200*s.a] => [] valid
  · exact l.comp (.pair (.const t)
      (.pair (.snd (.snd .id)) (.pair (.fst .id) (.fst (.snd .id))))) (fun _ _ => trivial)
  · intro _ _ n
    obtain ⟨u, x, y⟩ := k _ _ n
    exact ⟨x, y, u⟩
  intro h
  rw [unitZ_prod (s.lift_chest l (.pair .id (.const t))), s.narrow h.1.1]
  swap
  · intro x n; obtain ⟨_, _, n⟩ := hit n; obtain ⟨_, _, n⟩ := hit n; exact (k _ _ n).2.1
  refine integralZ_congr' (fun x _ => ?_)
  have g := h.2 (s.reach x) trivial
  rw [unitZ_prod (s.lift_chest l (.pair (.pair (.const x) .id) (.const t))), s.narrow g.1.1]
  swap
  · intro y n; obtain ⟨_, _, n⟩ := hit n; exact (k _ _ n).2.2
  rw [← integralZ_smul]
  refine integralZ_congr' (fun y _ => ?_)
  rw [s.narrow (g.2 (s.reach y) trivial).1 (fun _ n => (k _ _ n).1), smul_smul, ← integralZ_smul]
  rw [unitZ_set_k] at ht
  refine integralZ_congr' (fun u _ => ?_)
  rw [chest, jaw_eq ht, smul_smul, ← sq, ← pow_succ]
  rfl

lemma pack_chest {F : K → Polar → KC}
    (l : Lifts (Function.uncurry F))
    (k : ∀ t p, F t p ≠ 0 → Price (-200*s.a) p) :
    integralZ unitZ (s.chest F) = strings F := by
  rw [unitZ_prod (s.lift_chest l .id),
    integralZ_swap_finite (s.lift_chest l .id)]
  exact integralZ_congr' (fun _ ht => s.pack_angle l k ht)

def arm (u : Param) := step (jaw u.2) (s.gaugeBox u.1)
def panel (i j : Fin 2) (l : K) (χ : Tune) (u : Param) (x : Polar) :=
  s.breadth^3 • lyre s.a s.r i j l χ (jaw u.2) (s.gaugeBox u.1) x

def showpiece : Kernel where
  jump := s.arm
  mat i j := s.panel i j s.h s.run
  stiff := s.panel 0 0 0 s.base
  weak := s.panel 0 0 0 s.weakPart

lemma pack_panel (i j l) {χ : Tune} (hc : Lifts χ) (X : Polar)
    (w : Polar → KC) (hw : Lifts w) :
    (∫ᶻ u, s.panel i j l χ u X * w (s.arm u) ∂unitZ) =
      strings (fun t p => lyre s.a s.r i j l χ t p X * w (step t p)) := by
  rw [← s.pack_chest]
  · exact integralZ_congr' (fun u _ => smul_mul_assoc ..)
  · unfold step; zmove [hw, lift_lyre hc]; zside
  · intro t p n
    obtain ⟨v, g⟩ := lyre_cut (left_ne_zero_of_mul n)
    exact ⟨v.mono (by zprice [s.tiny.1]), g⟩

lemma smooth {χ : Tune} (hc : Lifts χ) {l} (hl : Price (2 - 2*s.a) l) {i j} :
    Smooth (s.panel i j l χ) :=
  ⟨.smul (.const _) (lift_lyre hc (lift_jaw (.snd (.fst .id)))
      (s.lift_gaugeBox (.fst (.fst .id))) (.snd .id)),
   fun u q _ => .smul (.const _) (hol_lyre hc (by zprice [hl, s.tiny.2, price_jaw u.2]) q)⟩

lemma pack_symbol {χ : Tune} (hc : Lifts χ)
    {X f g h} (zone : InZone s.a s.toRayRow X f g h) :
    s.showpiece.symbol (s.panel 0 0 0 χ) X f g h =
      ((f * strike (χ X.1).1 (χ X.1).2 (ink s.r X.2.1 X.2.2 f g h) : K) : KC) :=
  (s.pack_panel _ _ _ hc X (fun p => KC.phase (word f g h p)) (by unfold word; zmove)).trans
    (strings_symbol s.tiny.1 zone hc)

lemma cost {x : KC} {p q} (k : Price p x) (m : q ≤ -900*s.a + p) :
    Price q (s.breadth^3 • x) := by
  unfold breadth span
  zprice [k, m]

lemma cost_arm : Price (-loss s.a) s.arm := by
  intro u
  simp only [arm, step, gaugeBox, loss]
  zprice [s.price_reach u.1.1, s.price_reach u.1.2.1, s.price_reach u.1.2.2,
    price_jaw u.2, s.tiny.1]

theorem law : Law s.a s.w s.toRayRow s.ℓ s.D s.χ s.v s.showpiece where
  jump_lifts := by change Lifts s.arm; unfold arm step; zmove
  jump_price := s.cost_arm
  reverse u := by
    change s.arm _ = -s.arm u
    simp only [arm, gaugeBox_rev, step, Prod.fst_neg, Prod.snd_neg, smul_neg]
    rfl
  smooth_mat _ _ := s.smooth s.lift_run s.hh
  smooth_stiff := s.smooth s.lift_base .zero
  smooth_weak := s.smooth s.weak_tremolo.lift .zero
  price_stiff := fun u _ => s.cost (price_model s.tiny.1 (price_jaw u.2) s.price_base)
    (by unfold loss; zprice [s.tiny.1])
  price_weak := fun u _ => s.cost (price_model s.tiny.1 (price_jaw u.2) s.weak_tremolo.price)
    (by unfold loss; zprice [s.tiny.1])
  flip n := fun u _ => s.cost (s.run_flip (price_jaw u.2) n _ _) (by unfold loss; zprice [s.tiny.1])
  error i := by
    intro u X
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, showpiece, panel]
    rw [smul_comm s.ℓ, ← smul_add, ← smul_sub, ← peel s.ℓ]
    exact s.cost (s.run_error i (price_jaw u.2) _ _) (by unfold loss; zprice [s.tiny.1])
  periodic i j u t φ z n hn := by
    simp only [showpiece, panel]
    rw [show (φ + 2*K.pi*n, z) = (φ, z) + periodX n from
      Prod.ext rfl (add_zero z).symm, lyre_period _ _ _ _ _ _ _ _ _ hn]
  reciprocity i u x := by
    simp only [showpiece, panel, arm, gaugeBox_rev, land_eq]
    rw [show (rev u).2 = u.2 from rfl, show s.ℓ^2 = s.h from rfl, lyre_reverse s.lift_run]
    simp only [← peel, smul_eq_mul, map_mul, KC.conj_ofK]
  symbol_stiff k := s.pack_symbol s.lift_base k
  symbol_weak k := by
    have z := s.pack_symbol s.weak_tremolo.lift k
    rw [s.weak_at k.time] at z
    exact z
  representation {r} hr x i := by
    rw [s.representation hr]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [← land_eq]
    exact (s.pack_panel i j s.h s.lift_run x
      (fun d => radiation s.r r (x + s.h • d) j)
      (by zmove [(s.screen hr).lifts]; zside)).symm

end Stage

lemma crash_price : ExactPrice 0 crash := by
  unfold crash τ₂; zprice []

omit [Zoom] [KAreaRender] [KAreaSym] [KGeom] in
theorem normal_provider [KBridgeTheory] [KmanTheory] : @Normal actualTide actualChime where
  quad := by
    intro
    change ExactPrice 0 (crash * mass)
    zprice [crash_price, price_mass]
  fourth := by
    intro
    change ExactPrice 0 (-(crash * (mass * 6)))
    zprice [crash_price, price_mass]
  pole := by
    intro
    change ExactPrice 0 (-(crash * mass / K.pi))
    zprice [crash_price, price_mass]
  kernel h := ⟨_, Stage.law ⟨_, _, _, _, _, _, _, h⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mult.normal_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
