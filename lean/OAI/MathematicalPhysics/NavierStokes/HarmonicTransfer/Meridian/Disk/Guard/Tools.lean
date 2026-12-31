module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.Analysis.AsymptoticField.StandardScale.Inverse

/-!
# Ordinary-scale tools for oval calibration

Neighborhoods, cutoffs; smooth division and tuning; compactly supported
inversion. Here smooth refers to `AvReg`.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology
namespace HarmonicTransfer.Meridian.Disk.Guard
open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]

variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

theorem fixed_lt_fat {a : 𝓡} (ha : Fat a) :
    ∃ r : ℝ, 0 < r ∧ fixed r < a := by
  obtain ⟨r, p, h⟩ := exists_between ha.residue_pos
  exact ⟨r, p, lt_of_residue_lt (limited_fixed r) ha.limited (by simpa)⟩

theorem lim_ball {a : 𝓡} (ha : Limited a) {x : X} (h : cmag x ≤ a) : Limited x :=
  ha.mono (h.trans (by rw [cmag_real]; exact le_abs_self a))

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem near_zero {a : 𝓡} (ha : Fat a) : ∀ᶠ x : X in aNhd 0, cmag x < a := by
  obtain ⟨r, p, h⟩ := fixed_lt_fat ha
  filter_upwards [cmag_mem_aNhd (0 : X) p] with x hx
  exact lt_trans (by simpa using hx) h

theorem near_scalar {a : 𝓡} (ha : Fat a) : ∀ᶠ x in aNhd 0, |x| < a := by
  simpa [cmag_real] using near_zero (X := 𝓡) ha

theorem av_tend [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] {f : X → Y} (hf : AvReg f)
    {x} (hx : Limited x) {y} (h : f x = y) : Tendsto f (aNhd x) (aNhd y) :=
  h ▸ (hf.at_limited hx).tendsto

theorem fst_tend (p : X × Y) : Tendsto Prod.fst (aNhd p) (aNhd p.1) := by
  rw [aNhd_prod]; exact tendsto_fst

theorem snd_tend (p : X × Y) : Tendsto Prod.snd (aNhd p) (aNhd p.2) := by
  rw [aNhd_prod]; exact tendsto_snd

/-! ## Smooth cutoffs -/

variable {a t : 𝓡}

/-- Bump supported in radius a, one up to half that radius. -/
def hat (a t : 𝓡) := cstep (2 * (1 - (a⁻¹ * t) ^ 2))

theorem hat_mem (a t : 𝓡) : hat a t ∈ Icc 0 1 := ⟨cstep_nonneg _, cstep_le_one _⟩

theorem hat_zero (ha : Fat a) (h : a ≤ |t|) : hat a t = 0 := by
  have H : 1 ≤ |a⁻¹ * t| := by
    rw [abs_mul, abs_inv, abs_of_pos ha.pos]
    rwa [le_inv_mul_iff₀ ha.pos, mul_one]
  apply cstep_zero_of_nonpos
  rw [← sq_abs]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (one_le_pow₀ H))

theorem hat_one (ha : Fat a) (h : |t| ≤ a / 2) : hat a t = 1 := by
  have H : |a⁻¹ * t| ≤ 1 / 2 := by
    rwa [abs_mul, abs_inv, abs_of_pos ha.pos, inv_mul_le_iff₀ ha.pos, ← mul_div_assoc, mul_one]
  apply cstep_one_of_one_le
  rw [← sq_abs]
  calc
    1 ≤ (2 : 𝓡) * (1 - (1 / 2) ^ 2) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) H _) _) zero_le_two

theorem hat_av (ha : Fat a) : AvReg (hat a) := by
  unfold hat
  have := ha.inv.limited
  fun_prop (disch := simp)

def pin (a t : 𝓡) := hat a t * t

theorem pin_lt (ha : Fat a) (t : 𝓡) : |pin a t| < a := by
  obtain h | h := lt_or_ge |t| a
  · rw [pin, abs_mul, abs_of_nonneg (hat_mem a t).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hat_mem a t).2) h
  · simpa [pin, hat_zero ha h] using ha.pos

theorem pin_eq (ha : Fat a) (h : |t| ≤ a / 2) : pin a t = t := by rw [pin, hat_one ha h, one_mul]

theorem pin_av (ha : Fat a) : AvReg (pin a) := (hat_av ha).mul AvReg.id

def offset (t : 𝓡) := 1 + pin (1 / 2) t

theorem fat_half : Fat (1 / 2) := fat_one.div fat_two

theorem offset_fat (t : 𝓡) : Fat (offset t) := by
  have h := abs_lt.mp (pin_lt fat_half t)
  refine fat_half.between fat_two.limited ?_ ?_
  · exact le_trans (by norm_num) (add_le_add le_rfl h.1.le)
  · exact (add_le_add le_rfl h.2.le).trans (by norm_num)

theorem offset_av : AvReg offset := (AvReg.const limited_one).add (pin_av fat_half)

theorem offset_eq (h : |t| ≤ 1 / 4) : offset t = 1 + t := by
  rw [offset, pin_eq fat_half (h.trans (by norm_num))]

/-- Safe root and reciprocal of `1+t`, correct for |t| ≤ 1/4. -/
def root (t : 𝓡) := csqrt (offset t)
def recip (t : 𝓡) := (offset t)⁻¹

@[fun_prop] theorem root_av : AvReg root := by
  intro t ht
  exact (offset_av.at_limited ht).csqrt (offset_fat t).pos (offset_fat t).unit

@[fun_prop] theorem recip_av : AvReg recip := by
  intro t ht
  exact (offset_av.at_limited ht).inv (offset_fat t).unit

theorem root_sq (h : |t| ≤ 1 / 4) : root t ^ 2 = 1 + t := by
  rw [root, sq_csqrt (offset_fat t).pos.le, offset_eq h]

theorem recip_cancel (h : |t| ≤ 1 / 4) : recip t * (1 + t) = 1 := by
  rw [recip, ← offset_eq h, inv_mul_cancel₀ (offset_fat t).ne]

@[simp] theorem root_zero : root 0 = 1 := by simp [root, offset, pin]

@[simp] theorem recip_zero : recip 0 = 1 := by simp [recip, offset, pin]

/-- Global division by `t^k`, given local quotient `d` near `|t| < a`. -/
def patch (a : 𝓡) (k : ℕ) (t f d : 𝓡) :=
  (hat a t * d + t ^ k * f) / (hat a t + (t ^ k) ^ 2)

private theorem den_fat (ha : Fat a) (ht : Limited t) (k : ℕ) :
    Fat (hat a t + (t ^ k) ^ 2) := by
  have H := ((hat_av ha).limited ht).add ((ht.pow k).pow 2)
  obtain h | h := le_total |t| (a / 2)
  · exact fat_one.mono H (by rw [hat_one ha h]; exact le_add_of_nonneg_right (sq_nonneg _))
  · have h₁ := (ha.div fat_two).mono ht.abs h
    have h₂ := (h₁.pow k).pow 2
    rw [← abs_pow, sq_abs] at h₂
    exact h₂.mono H (le_add_of_nonneg_left (hat_mem a t).1)

variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀]

omit [FiniteDimensional ℝ X₀] in
theorem patch_av (ha : Fat a) (k : ℕ) {t f d : X → 𝓡}
    (ht : AvReg t) (hf : AvReg f) (hd : AvReg d) :
    AvReg (fun x => patch a k (t x) (f x) (d x)) := by
  have hm := (hat_av ha).comp ht
  exact ((hm.mul hd).add ((ht.pow k).mul hf)).div (hm.add ((ht.pow k).pow 2))
    (fun x hx => (den_fat ha (ht.limited hx) k).unit)

theorem patch_mul (ha : Fat a) {k : ℕ} {f d : 𝓡} (ht : Limited t)
    (h : |t| ≤ a → f = t ^ k * d) :
    f = t ^ k * patch a k t f d := by
  rw [patch, ← mul_div_assoc, eq_div_iff (den_fat ha ht k).ne]
  obtain e | e := le_total |t| a
  · rw [h e]; ring
  · rw [hat_zero ha e]; ring

theorem patch_eq (ha : Fat a) {k : ℕ} {f d : 𝓡} (ht : Limited t)
    (h : f = t ^ k * d) :
    patch a k t f d = d := by
  rw [patch, div_eq_iff (den_fat ha ht k).ne, h]; ring

/-! ## Clipping parameters to globalize local families -/

/-- We can smoothly clip into arbitrarily small neighborhoods of zero. -/
class Clip (X : Type) {X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] : Prop where
  into {P : X → Prop} : (∀ᶠ x in aNhd 0, P x) →
    ∃ f : X → X, AvReg f ∧ (∀ x, P (f x)) ∧ (∀ᶠ x in aNhd 0, f x = x)

instance : Clip 𝓡 := by
  constructor
  intro P h
  obtain ⟨r, pr, hr⟩ := (aNhd_basis _).eventually_iff.mp h
  have fr := fat_fixed pr
  refine ⟨_, pin_av fr, fun x => hr (by simpa [cmag_real] using pin_lt fr x), ?_⟩
  filter_upwards [near_scalar (fr.div fat_two)] with x hx using pin_eq fr hx.le

instance [Clip X] [Clip Y] : Clip (X × Y) := by
  constructor
  intro P h
  rw [aNhd_prod] at h
  obtain ⟨U, hU, V, hV, H⟩ := mem_prod_iff.mp h
  obtain ⟨u, au, cu, eu⟩ := Clip.into (P := (· ∈ U)) hU
  obtain ⟨v, av, cv, ev⟩ := Clip.into (P := (· ∈ V)) hV
  refine ⟨fun p => (u p.1, v p.2), by fun_prop, fun p => H ⟨cu _, cv _⟩, ?_⟩
  filter_upwards [(fst_tend (0 : X × Y)).eventually eu, (snd_tend (0 : X × Y)).eventually ev]
  rintro ⟨_, _⟩ hu hv
  rw [hu, hv]

theorem globalize [Clip X] {f : X → Y} (hf : AvRegAt f 0) :
    ∃ g, AvReg g ∧ g =ᶠ[aNhd 0] f := by
  obtain ⟨c, ac, cc, ec⟩ := Clip.into hf.eventually
  refine ⟨fun x => f (c x), ?_, ec.mono (fun _ => congrArg f)⟩
  intro x hx
  exact (cc x).comp (ac.at_limited hx)

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
private theorem slice_id {f : X × Y → Y} {x y}
    (hf : AvRegAt f (x, y))
    (hd : ∀ d, Limited d → fderiv 𝓡 (fun z => f (x, z)) y d = d) :
    ∀ d, Limited d → ∃ e, Limited e ∧ fderiv 𝓡 f (x, y) (0, e) = d := by
  intro d ld
  refine ⟨d, ld, ?_⟩
  have H := hf.reg.diff.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have Q := hd d ld
  change fderiv 𝓡 (f ∘ (fun z => (x, z))) y d = d at Q
  rwa [H.fderiv] at Q

theorem implicit [Clip X] {f : X × Y → Y}
    (hf : AvReg f) (hz : f (0, 0) = 0)
    (hd : ∀ d, Limited d → fderiv 𝓡 (fun z => f (0, z)) 0 d = d) :
    ∃ g : X → Y, AvReg g ∧ g 0 = 0 ∧ (∀ᶠ x in aNhd 0, f (x, g x) = 0) := by
  have a := hf.at_limited (limited_zero.prod limited_zero)
  obtain ⟨u, au, hu, cu, -⟩ := av_implicit_param a.map (slice_id a hd)
  simp only at au hu cu
  obtain ⟨g, ag, eg⟩ := globalize (au.av (hu.symm ▸ limited_zero))
  refine ⟨g, ag, (of_aNhd eg).trans hu, ?_⟩
  filter_upwards [cu, eg] with x hx ex
  rw [ex, hx, hz]

/-! ## Compactly supported close-to-identity inversion -/

/-! Plan for `compact_inverse`. Outside a limited ball there is nothing to do.
Inside, we can use compactness, reducing to a problem local near each limited `y`.
Here the implicit-function theorem gives an inverse germ. While it is nominally
only a local inverse, *all limited* preimages of points near `y` are near `y`
(`near_back`, using uniform smallness of the displacement). This means
a global choice function selecting preimages agrees with our germ. -/

section

variable {f : X × Y → Y} {R : 𝓡}
  (hf : AvReg f) (hid : ∀ y, Limited y → f (0, y) = y)
  (hr : Limited R)
  (hout : ∀ᶠ x in aNhd 0, ∀ y, Limited y → R ≤ cmag y → f (x, y) = y)

include hf hid hr hout

private theorem near_back {y : Y} (hy : Limited y) {P : X × Y → Prop}
    (h : ∀ᶠ p in aNhd (0, y), P p) :
    ∀ᶠ p in aNhd (0, y), ∀ z, Limited z → f (p.1, z) = p.2 → P (p.1, z) := by
  -- Subtract the displacement at z. When z is in the ball everything
  -- stays near y, uniformly, since at zero the displacement vanishes.
  have ball : ∀ᶠ p in aNhd (0, y), ∀ z, cmag z ≤ R → P (p.1, p.2 - f (p.1, z) + z) := by
    have a : AvReg (fun q : (X × Y) × Y => (q.1.1, q.1.2 - f (q.1.1, q.2) + q.2)) := by fun_prop
    refine (aCompact_cmag hr).uniform_aNhd ?_
    intro z hz
    have lz := lim_ball hr hz
    exact (av_tend a ((limited_zero.prod hy).prod lz) (y := (0, y))
      (by simp [hid z lz])).eventually h
  filter_upwards [ball, h, (fst_tend (0, y)).eventually hout] with p b hp ho z lz ez
  obtain h' | h' := le_total (cmag z) R
  · simpa [ez] using b z h'
  · rw [(ho z lz h').symm.trans ez]
    exact hp

private theorem local_back (g : X × Y → Y)
    (hg : ∀ p, (∃ z, Limited z ∧ f (p.1, z) = p.2) → Limited (g p) ∧ f (p.1, g p) = p.2)
    {y : Y} (hy : Limited y) :
    ∀ᶠ p in aNhd (0, y), AvRegAt g p ∧ f (p.1, g p) = p.2 ∧ g (p.1, f p) = p.2 := by
  have hp := (limited_zero (X := X)).prod hy
  have a := hf.at_limited hp
  have e := hid y hy
  obtain ⟨u, au, L, D⟩ := av_inverse_param a.map (slice_id a (by
    intro d _
    have ee : (fun z => f (0, z)) =ᶠ[𝓝 y] id := (Asymptotic.Limited.loc hy).mono hid
    rw [ee.fderiv_eq, fderiv_id]; rfl))
  rw [e] at au D
  simp only at au D
  have eu : u (0, y) = y := by simpa [e] using of_aNhd L
  have a' := au.av (by rw [eu]; exact hy)
  have eq : g =ᶠ[aNhd (0, y)] u := by
    filter_upwards [a'.eventually, D, near_back hf hid hr hout hy L] with p ap ep bp
    obtain ⟨l, e⟩ := hg p ⟨_, ap.limited, ep⟩
    symm
    simpa [e] using bp (g p) l e
  have te := av_tend (f := fun p => (p.1, f p)) (by fun_prop) hp (y := (0, y)) (by simp [e])
  filter_upwards [(a'.congr eq).eventually, eq, D, te.eventually eq, L]
    with _ a e₁ h₁ e₂ h₂ using ⟨a, e₁.symm ▸ h₁, e₂.trans h₂⟩

/-- Smooth inverse of a family close to the identity, equal to the identity
off a fixed compact set. -/
theorem compact_inverse [Clip X] :
    ∃ G : X × Y → Y, AvReg G ∧
      ∀ᶠ x in aNhd 0, ∀ y, Limited y →
        f (x, G (x, y)) = y ∧ G (x, f (x, y)) = y := by
  -- In selecting preimages, give priority to a fixed point
  -- (useful outside the ball).
  have pick (P : Y → Prop) (y : Y) : ∃ z, ((∃ v, P v) → P z) ∧ (P y → z = y) := by
    by_cases h : P y
    · exact ⟨y, fun _ => h, fun _ => rfl⟩
    · exact ⟨Classical.epsilon P, Classical.epsilon_spec, fun hy => (h hy).elim⟩
  choose g hg ho using fun p : X × Y => pick (fun z => Limited z ∧ f (p.1, z) = p.2) p.2
  let P := fun x y => AvRegAt g (x, y) ∧ f (x, g (x, y)) = y ∧ g (x, f (x, y)) = y
  have ball : ∀ᶠ x in aNhd 0, ∀ y, cmag y ≤ R + 1 → P x y := by
    have r := hr.add limited_one
    exact (aCompact_cmag r).uniform_aNhd
      (fun _ h => local_back hf hid hr hout g hg (lim_ball r h))
  have all : ∀ᶠ x in aNhd 0, ∀ y, Limited y → P x y := by
    have out₂ : ∀ᶠ x in aNhd 0, ∀ᶠ w in aNhd x, ∀ y, Limited y → R ≤ cmag y → f (w, y) = y :=
      aNhd_eventually hout
    filter_upwards [ball, out₂, limited_zero.eventually] with x b o lx y ly
    obtain h | h := le_total (cmag y) (R + 1)
    · exact b y h
    have ef := of_aNhd o y ly (by linarith)
    have eg : g (x, y) = y := ho (x, y) ⟨ly, ef⟩
    refine ⟨?_, by rw [eg, ef], by rw [ef, eg]⟩
    refine (AvRegAt.id (lx.prod ly)).snd.congr ?_
    have near : ∀ᶠ z in aNhd y, R ≤ cmag z := by
      filter_upwards [cmag_mem_aNhd y zero_lt_one] with z hz
      have m := cmag_add_le (y - z) z
      rw [sub_add_cancel, cmag_sub_rev] at m
      simp at hz
      linarith
    filter_upwards [(fst_tend (x, y)).eventually o, (lx.prod ly).eventually,
      (snd_tend (x, y)).eventually near] with p ep lp hp
    exact ho p ⟨lp.snd, ep _ lp.snd hp⟩
  obtain ⟨c, ac, cc, ec⟩ := Clip.into all
  refine ⟨fun p => g (c p.1, p.2), ?_, ?_⟩
  · intro p lp
    exact AvRegAt.comp (x := p) (g := g) (f := fun p => (c p.1, p.2))
      (cc p.1 p.2 lp.snd).1 (by fun_prop)
  · filter_upwards [all, ec] with x hx ex y ly
    simpa [ex] using (hx y ly).2

end

/-! ## Integral calculus -/

theorem lim_unit {t : 𝓡} (ht : t ∈ uIcc 0 1) : Limited t :=
  limited_zero.uIcc limited_one ht

theorem ni_unit {f : 𝓡 → 𝓡} (hf : AvReg f) : NearlyInternalOn f (uIcc 0 1) :=
  hf.regOn.ni.mono (fun _ => lim_unit)

theorem intervalIntegral_fd {f : X → 𝓡 → 𝓡} (hf : AvReg (fun p : X × 𝓡 => f p.1 p.2))
    {x} (hx : Limited x) (d : X) :
    fderiv 𝓡 (fun y => intervalIntegral 0 1 (f y)) x d =
      intervalIntegral 0 1 (fun t => fderiv 𝓡 (fun y => f y t) x d) := by
  simpa only [cds_cons, cds_nil, dirDerivWithin_univ] using
    cds_intervalIntegral_const_av (f := f) limited_zero limited_one
      (fun _ ht => hf.at_limited (hx.prod (lim_unit ht))) [d]

/-- Factor out a variable after subtracting the value at 0. -/
theorem peel {f : X × 𝓡 → 𝓡} (hf : AvReg f) :
    ∃ g : X × 𝓡 → 𝓡, AvReg g ∧ ∀ x, Limited x → ∀ t, Limited t →
      f (x, t) = f (x, 0) + t * g (x, t) := by
  let D (x : X) := deriv (fun t => f (x, t))
  refine ⟨fun p => intervalIntegral 0 1 (fun s => D p.1 (s * p.2)), ?_, ?_⟩
  · refine AvReg.ci (AvReg.const limited_zero) (AvReg.const limited_one) ?_
    dsimp [D]
    fun_prop
  intro x hx t ht
  have a : AvReg (fun u => f (x, u)) := by fun_prop
  have H : intervalIntegral 0 t (D x) = f (x, t) - f (x, 0) :=
    intervalIntegral_eq_sub (a.regOn.ni.mono (fun _ => limited_zero.uIcc ht))
      (fun _ hu => (a.reg (limited_zero.uIcc ht hu)).diff.hasDerivAt.hasDerivWithinAt)
  rw [intervalIntegral_from_unit] at H
  · simpa using (eq_add_of_sub_eq' H.symm)
  · apply ni_unit
    simp only [D, sub_zero, zero_add]
    fun_prop

/-! ## Tuning three jets -/

/-- Three tune parameters (or three Taylor coefficients). -/
abbrev Tone := 𝓡 × 𝓡 × 𝓡

def toneEval (p : Tone) (t : 𝓡) := p.1 + t * (p.2.1 + t * p.2.2)

private theorem expand {f : X × 𝓡 → 𝓡} (hf : AvReg f) :
    ∃ (g : X → Tone) (e : X × 𝓡 → 𝓡), AvReg g ∧ AvReg e ∧
      ∀ x, Limited x → ∀ t, Limited t → f (x, t) = toneEval (g x) t + t ^ 3 * e (x, t) := by
  obtain ⟨g, hg, G⟩ := peel hf
  obtain ⟨k, hk, K⟩ := peel hg
  obtain ⟨e, he, E⟩ := peel hk
  refine ⟨fun x => (f (x, 0), g (x, 0), k (x, 0)), e, by fun_prop (disch := simp), he, ?_⟩
  intro x hx t ht
  rw [G x hx t ht, K x hx t ht, E x hx t ht]
  dsimp [toneEval]
  ring

private theorem drop {e : 𝓡 → 𝓡} (he : ContinuousAt e 0) {a : 𝓡}
    (h : ∀ᶠ t in 𝓝[≠] 0, a + t * e t = 0) :
    a = 0 ∧ ∀ᶠ t in 𝓝[≠] 0, e t = 0 := by
  have c : ContinuousAt (fun t => a + t * e t) 0 := by fun_prop
  have z : a = 0 := by
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (c.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds h
  refine ⟨z, ?_⟩
  subst a
  filter_upwards [h, self_mem_nhdsWithin] with t ht nt
  exact (mul_eq_zero.mp ((zero_add _).symm.trans ht)).resolve_left nt

private theorem unique {p q : Tone} {e : 𝓡 → 𝓡} (he : ContinuousAt e 0)
    (h : ∀ᶠ t in 𝓝 0, toneEval q t = toneEval p t + t ^ 3 * e t) :
    p = q ∧ e 0 = 0 := by
  have hx : ∀ᶠ t in 𝓝[≠] 0,
      (p.1 - q.1) + t * ((p.2.1 - q.2.1) + t * ((p.2.2 - q.2.2) + t * e t)) = 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    unfold toneEval at ht
    linear_combination -ht
  obtain ⟨u, hx⟩ := drop (by fun_prop) hx
  obtain ⟨v, hx⟩ := drop (by fun_prop) hx
  obtain ⟨w, hx⟩ := drop he hx
  exact ⟨Prod.ext (sub_eq_zero.mp u) (Prod.ext (sub_eq_zero.mp v) (sub_eq_zero.mp w)),
    tendsto_nhds_unique_of_eventuallyEq
      (he.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hx⟩

/-- Suppose a smooth family of scalar functions is zero at the base parameter;
and has tune derivative there equal to the obvious quadratic (near 0 in
the scalar input). Then we can tune for divisibility by the cube.
Here `X` accounts for parameters other than tunes. -/
theorem tune_jet [Clip X] {f : (X × Tone) × 𝓡 → 𝓡} (hf : AvReg f)
    (hz : ∀ t, Limited t → f ((0, 0), t) = 0)
    (hd : ∀ d : Tone, Limited d → ∀ᶠ t in 𝓝 0,
      fderiv 𝓡 (fun z => f ((0, z), t)) 0 d = toneEval d t) :
    ∃ (l : X → Tone) (r : X × 𝓡 → 𝓡), AvReg l ∧ AvReg r ∧ l 0 = 0 ∧
      (∀ t, Limited t → r (0, t) = 0) ∧
      (∀ᶠ x in aNhd 0, ∀ t, Limited t → f ((x, l x), t) = t ^ 3 * r (x, t)) := by
  -- Peel three times to get smooth coefficients and remainder.
  obtain ⟨g, e, hg, he, H⟩ := expand hf
  have z (t) (ht : Limited t) : toneEval 0 t = toneEval (g (0, 0)) t + t ^ 3 * e ((0, 0), t) := by
    rw [← H _ (limited_zero.prod limited_zero) _ ht, hz t ht]
    simp [toneEval]
  have ae : AvReg (fun t => e ((0, 0), t)) := by fun_prop (disch := simp)
  obtain ⟨gz, ez⟩ := unique (ae.reg limited_zero).diff.continuousAt
    ((Asymptotic.Limited.loc limited_zero).mono z)
  -- Identify the tune derivative of the coefficients. Differentiate the
  -- expansion and use uniqueness with a continuous remainder.
  have dg : ∀ d, Limited d → fderiv 𝓡 (fun z => g (0, z)) 0 d = d := by
    intro d ld
    have A : AvReg (fun t => fderiv 𝓡 (fun z => e ((0, z), t)) 0 d) := by
      fun_prop (disch := simp)
    refine (unique (A.reg limited_zero).diff.continuousAt ?_).1
    filter_upwards [hd d ld, Asymptotic.Limited.loc limited_zero] with t ht lt
    have ag : AvReg (fun z => g (0, z)) := by fun_prop (disch := simp)
    have ae : AvReg (fun z => e ((0, z), t)) := by fun_prop (disch := simp)
    have G := (ag.reg limited_zero).diff.hasFDerivAt
    have E := (ae.reg limited_zero).diff.hasFDerivAt
    have D := (G.fst.add ((G.snd.fst.add (G.snd.snd.const_mul t)).const_mul t)).add
      (E.const_mul (t ^ 3))
    have Q := D.congr_of_eventuallyEq (f₁ := fun z => f ((0, z), t))
      ((Asymptotic.Limited.loc limited_zero).mono fun _ h => H _ (limited_zero.prod h) t lt)
    rw [← ht, Q.fderiv]
    rfl
  -- Solve setting the three coefficients to zero.
  obtain ⟨l, hl, lz, c⟩ := implicit hg gz dg
  refine ⟨l, fun p => e ((p.1, l p.1), p.2), hl, by fun_prop, lz, ?_, ?_⟩
  · intro t ht
    simp only [lz]
    rcases eq_or_ne t 0 with rfl | n
    · exact ez
    simpa [gz, toneEval, n] using (z t ht).symm
  · filter_upwards [c, limited_zero.eventually] with x gx lx t lt
    rw [H _ (lx.prod (hl.limited lx)) t lt, gx]
    simp [toneEval]

end HarmonicTransfer.Meridian.Disk.Guard

end

end OAI.MathematicalPhysics.NavierStokes
