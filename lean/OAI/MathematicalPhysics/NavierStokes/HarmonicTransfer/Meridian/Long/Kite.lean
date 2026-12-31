module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow

/-!
# Drawing a pillowcase

Toward Paper II A3.2 (the disk/pillow part). We build `kite`, a first draft of the
branched projection to the disk, and prove the local properties crucial for
turning it into an area-preserving pillow for iteration:

* `panel_kite`: positively oriented on ordinary scales away from half-lattice;
* `kite_equator`: horizontal lines in a strip map into concentric circles;
* `corners` and `flower_panel`: specific models at half-lattice points.

Roadmap to the design (`x,y` flat torus coordinates, target disk the ordinary unit disk):

* Angle from a pair of waves `A,B`, a bit like sine and cosine of `πt`.
  Push the wave construction through the pillowcase symmetry by using as
  angle **twice** the argument of
  `Z = A(x) B(y) - i B(x) A(y)`. Negating (x,y) negates `Z`, as does
  adding one to either coordinate.
* Height from two **even** waves `α = H(x)` and `β = H(y)` (1 at integers,
  0 at odd half-integers). `T = tier α β` ascends in both;
  the polar Jacobian works out to a sum of good terms!
  In a middle band it depends **only** on β, as we want for the equator.
* Radius from `T`; adjusted for the different area coordinates
  at the two extremes. At T=0 the map lands at the origin.
  At T=1 (deck lattice) it opens out into the boundary circle.
  From T to radius-squared we have a monotone change of variables, singular
  only at T=0; we'll check that corner explicitly.

A sketch of the picture. Imagine building two rectangular pieces
([0,½] and [-½,0] in x, [0,½] in y), sewn along their boundaries.
By the angle formula, the first goes toward the lower half disk,
the second toward the upper. The stitches land along the horizontal axis,
corners like so:
(½,½) maps to zero,
(½,0) right of zero,
(0,½) left of zero;
the corner (0,0) opens out (like two little quarter circles
giving the two halves of the boundary by angle doubling).

Our waves are softened triangle waves with flat caps,
so near corners the formulas work out *exactly* (see `corners`).

Finally we build `stock`, for a local modification at the three
inner corners before passing to the area-preserving model.

The construction avoids dependence on general differential-topological
results in the nonstandard setting. All the numbers in `tier` and the cutoffs
are just convenient choices.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long.Kite

open Analysis.AsymptoticField Filter Set
open scoped FastCol Topology

variable [Scale]

/-! ## Wave profiles -/
section

/-- Smooth switch, 0 through 1/8, 1 from 5/24 on. -/
def crop (t : 𝓡) : 𝓡 := cstep (12 * t - 3 / 2)

/-- From peak to trough in a unit interval. Replace `1 - 2*t` by the same
formula with a cutoff on the second term (modification at the left/peak),
plus the matching modification at the right/trough. -/
def tent (t : 𝓡) := 1 - 2 * t * crop t - 2 * (1 - t) * (1 - crop (1 - t))
def B (t : 𝓡) := tent |cbar 2 t|
def A (t : 𝓡) := B (t - 1 / 2)

variable {t k : 𝓡}

lemma B_neg (t) : B (-t) = B t := by
  have h (x) : |cbar 2 (-x)| ≤ |cbar 2 x| := by
    obtain ⟨k, hk, e⟩ := cbar_eq_add 2 x
    rw [← cbar_add_int zero_le_two (-x) (neg_mem hk), neg_mul, ← neg_add, ← e]
    exact (abs_cbar_le ..).trans_eq (abs_neg _)
  exact congrArg tent ((h t).antisymm (by simpa using h (-t)))

lemma B_add_one (t) : B (t + 1) = -B t := by
  have h : |cbar 2 (t + 1)| = 1 - |cbar 2 t| := by
    rw [← cbar_cbar_add]
    obtain ⟨l, r⟩ := cbar_mem zero_lt_two t
    rcases lt_or_ge (cbar 2 t) 0 with h | h
    · rw [cbar_of_mem, abs_of_nonneg (by linear_combination l), abs_of_neg h,
        sub_neg_eq_add, add_comm]
      exact ⟨by linear_combination l, by linear_combination h⟩
    · rw [show cbar 2 t + 1 = cbar 2 t - 1 + 2 by ring, cbar_periodic zero_le_two,
        cbar_of_mem, abs_of_neg (by linear_combination r), abs_of_nonneg h, neg_sub]
      exact ⟨by linear_combination h, by linear_combination r⟩
  unfold B tent
  rw [h, sub_sub_cancel]; ring

lemma A_shift (t) : A (t + 1 / 2) = B t := by rw [A, add_sub_cancel_right]
lemma B_shift (t) : B (t + 1 / 2) = -A t := by
  rw [show t + 1 / 2 = t - 1 / 2 + 1 by ring, B_add_one]; rfl
lemma A_neg (t) : A (-t) = -A t := by rw [A, ← neg_add', B_neg, B_shift]

lemma B_add_two (hk : k ∈ cInt) (t) : B (t + k * 2) = B t := by
  simp only [B, cbar_add_int zero_le_two _ hk]
lemma A_add_two (hk : k ∈ cInt) (t) : A (t + k * 2) = A t := by
  rw [A, add_sub_right_comm, B_add_two hk]; rfl

lemma crop_zero (h : t ≤ 1 / 8) : crop t = 0 :=
  cstep_zero_of_nonpos (by linear_combination 12 * h)
lemma crop_one (h : 5 / 24 ≤ t) : crop t = 1 :=
  cstep_one_of_one_le (by linear_combination 12 * h)

-- Used for a formula on a symmetric interval about the peak.
private def slope (t : 𝓡) := crop t - crop (-t)

private lemma waves_eq (h : |t| ≤ 7 / 24) :
    A t = 2 * t ∧ B t = 1 - 2 * t * slope t := by
  obtain ⟨l, r⟩ := abs_le.mp h
  unfold A B tent slope
  rw [cbar_of_mem, cbar_of_mem, abs_of_nonpos (by linear_combination r),
    crop_one, crop_one, crop_one (t := 1 - |t|)]
  · constructor
    · ring
    · rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, crop_zero (t := -t) (by linear_combination h)]; ring
      · rw [abs_of_nonpos h, crop_zero (t := t) (by linear_combination h)]; ring
  · linear_combination h
  · linear_combination l
  · linear_combination r
  · exact ⟨by linear_combination l, by linear_combination r⟩
  · exact ⟨by linear_combination l, by linear_combination r⟩

lemma waves_small (h : |t| ≤ 1 / 8) : A t = 2 * t ∧ B t = 1 := by
  simpa [slope, crop_zero ((le_abs_self _).trans h), crop_zero ((neg_le_abs _).trans h)] using
    waves_eq (h.trans (by norm_num))

lemma crop_mono : Monotone crop :=
  fun _ _ e => monotone_cstep (by linear_combination 12 * e)

private lemma slope_mono : Monotone slope :=
  fun _ _ e => sub_le_sub (crop_mono e) (crop_mono (neg_le_neg e))

/-- Height; 1 at integers and 0 at odd half-integers. -/
def H (t : 𝓡) := (1 - A t ^ 2 + B t ^ 2) / 2

/-- Wronskian of `B,A`. -/
def W (t : 𝓡) := B t * deriv A t - A t * deriv B t

/-- Negative derivative of the height times `AB`. -/
def V (t : 𝓡) := A t * B t * (A t * deriv A t - B t * deriv B t)

/-- Both waves are appreciable. -/
def Rich (t : 𝓡) := 1 ≼ₐ A t ∧ 1 ≼ₐ B t

/-- The features we need for the angle and height to cooperate. -/
structure Shape (t : 𝓡) : Prop where
  avA : AvRegAt A t
  avB : AvRegAt B t
  sqA : A t ^ 2 ≤ 1
  sqB : B t ^ 2 ≤ 1
  dw : 1 ≤ W t
  dv : (A t * B t) ^ 2 ≤ V t
  poor : ¬ Rich t → (A t ^ 2 = 1 ∨ B t ^ 2 = 1) ∧ ∃ c, c + c ∈ cInt ∧ t ≈ₛ c

section
-- Some helpers for writing Av proofs directly.

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀] {x : X} {f : X → 𝓡}

section

omit [FiniteDimensional ℝ X₀]

private lemma one : AvRegAt (fun _ => (1 : 𝓡)) x := .const limited_one

private lemma num (n : ℕ) [n.AtLeastTwo] : AvRegAt (fun _ => (ofNat(n) : 𝓡)) x :=
  .const (limited_ofNat n)

private lemma over (n : ℕ) [n.AtLeastTwo] (h : AvRegAt f x) :
    AvRegAt (fun y => f y / ofNat(n)) x := by
  apply h.div (num n)
  have q := above_fixed (show (0 : ℝ) < ofNat(n) from Nat.ofNat_pos)
  simpa only [fixed_ofNat] using q.fat

private lemma crop_av (h : AvRegAt f x) : AvRegAt (fun y => crop (f y)) x :=
  (((num 12).mul h).sub (over 2 (num 3))).cstep

end

end

-- Work on just one chamber. A is linear there; B is high,
-- and A * B' ≤ 0 by monotonicity of the crop.
-- In particular, B A' - A B' ≥ 1.
private lemma chamber_data (h : |t| ≤ 1 / 4) :
    AvRegAt A t ∧ AvRegAt B t ∧
    A t = 2 * t ∧ deriv A t = 2 ∧ 1 / 2 ≤ B t ∧ B t ≤ 1 ∧ A t * deriv B t ≤ 0 := by
  have tl : Limited t := by ptrop [h]
  have i := AvRegAt.id tl
  have u := (num 2).mul i
  have v : AvRegAt slope t := (crop_av i).sub (crop_av i.neg)
  have e : ∀ᶠ s in aNhd t, A s = 2 * s ∧ B s = 1 - 2 * s * slope s := by
    filter_upwards [(mag_basis t).mem_of_mem (show Above (1 / 24) from ⟨by norm_num, by ctrop⟩)]
      with s hs
    apply waves_eq
    rw [cmag_real] at hs
    linear_combination h + hs + abs_sub_abs_le_abs_sub s t
  obtain ⟨a, b⟩ := of_aNhd e
  obtain ⟨ea, eb⟩ := eventually_and.mp e
  have hz : slope 0 = 0 := by simp [slope]
  have hts : 0 ≤ t * slope t := by
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg ht (hz ▸ slope_mono ht)
    · exact mul_nonneg_of_nonpos_of_nonpos ht (hz ▸ slope_mono ht)
  have bs : |slope t| ≤ 1 :=
    abs_sub_le_of_nonneg_of_le (cstep_nonneg _) (cstep_le_one _) (cstep_nonneg _) (cstep_le_one _)
  have lo : 1 / 2 ≤ B t := by
    have q : t * slope t ≤ (1 / 4) * 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      gcongr
    linear_combination -b + 2 * q
  have hi : B t ≤ 1 := by linear_combination b + 2 * hts
  have d2 := (hasDerivAt_id' t).const_mul 2
  rw [mul_one] at d2
  have da : deriv A t = 2 :=
    (d2.congr_of_eventuallyEq (nhds_le_aNhd t ea)).deriv
  have db : A t * deriv B t ≤ 0 := by
    have d := (d2.mul v.reg.diff.hasDerivAt).const_sub 1
    rw [a, (d.congr_of_eventuallyEq (nhds_le_aNhd t eb)).deriv]
    linear_combination 4 * hts + (2 * t) ^ 2 * slope_mono.deriv_nonneg (x := t)
  exact ⟨u.congr ea, (one.sub (u.mul v)).congr eb, a, da, lo, hi, db⟩

private lemma chamber (h : |t| ≤ 1 / 4) : Shape t := by
  obtain ⟨u, v, a, da, lo, hi, db⟩ := chamber_data h
  have pos : 0 < B t := half_pos zero_lt_one |>.trans_le lo
  have sq : B t ^ 2 ≤ 1 := pow_le_one₀ pos.le hi
  refine ⟨u, v, ?_, sq, ?_, ?_, ?_⟩
  · rw [a, ← sq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact pow_le_one₀ (by positivity) (by linear_combination 2 * h)
  · rw [W, da]
    linear_combination 2 * lo + db
  · rw [V, da]
    linear_combination (A t) ^ 2 * sq + (A t) ^ 2 * 2 * lo + (B t) ^ 2 * db
  · intro poor
    have thin : t ≺ₐ 1 := by
      by_contra q
      exact poor ⟨by ctrop [a, q], by ctrop [lo]⟩
    exact ⟨Or.inr (by rw [(waves_small (by ctrop [thin])).2, one_pow]), 0, by simp, by ptrop [thin]⟩

-- All the other chambers follow by quarterly/periodic symmetry.
private lemma turn (hk : k ∈ cInt) (h : Shape t) : Shape (t + (1 / 2 + k * 2)) := by
  let s := 1 / 2 + k * 2
  have a (x) : A (x + s) = B x := by rw [← add_assoc, A_add_two hk, A_shift]
  have b (x) : B (x + s) = -A x := by rw [← add_assoc, B_add_two hk, B_shift]
  have m : AvMapAt (fun y => y - s) (t + s) := by fun_prop
  have m' {g : 𝓡 → 𝓡} (hg : AvRegAt g t) : AvRegAt (fun y => g (y - s)) (t + s) :=
    m.thenAv (by simpa)
  have da : deriv A (t + s) = deriv B t := by rw [← deriv_comp_add_const, funext a]
  have db : deriv B (t + s) = -deriv A t := by rw [← deriv_comp_add_const, funext b, deriv.fun_neg]
  change Shape (t + s)
  constructor
  · exact (m' h.avB).congr (.of_forall fun y => by dsimp only; rw [← a, sub_add_cancel])
  · exact (m' h.avA).neg.congr (.of_forall fun y => by dsimp only; rw [← b, sub_add_cancel])
  · rw [a]; exact h.sqB
  · rw [b, neg_sq]; exact h.sqA
  · rw [W, a, b, da, db]
    convert h.dw using 1; unfold W; ring
  · rw [V, a, b, da, db]
    have := h.dv
    unfold V at this
    linear_combination this
  · rw [Rich, a, b, neg_sq]
    intro p
    obtain ⟨e, c, hc, near⟩ := h.poor fun r => p ⟨r.2, by ctrop [r.1]⟩
    refine ⟨e.symm, c + s, ?_, by simpa [ANear] using near⟩
    rw [show c + s + (c + s) = c + c + 1 + k * 4 by unfold s; ring]
    exact add_mem (add_mem hc (one_mem _)) (mul_mem hk (ofNat_mem _ _))

lemma shape (t) : Shape t := by
  let cover (r : 𝓡) := ∀ u, -(1 / 4) ≤ u → u ≤ r → Shape u
  have extend {r : 𝓡} (lo : 1 / 4 ≤ r) (h : cover r) : cover (r + 1 / 2) := by
    intro u hu h'
    rcases le_total u r with e | e
    · exact h u hu e
    · simpa using turn (zero_mem _) (h (u - 1 / 2) (by linear_combination e + lo)
        (by linear_combination h'))
  have base : cover (1 / 4) := fun _ l r => chamber (abs_le.mpr ⟨l, r⟩)
  obtain ⟨l, r⟩ := cbar_mem zero_lt_two (t - 5 / 4)
  obtain ⟨k, hk, eq⟩ := cbar_eq_add 2 (t - 5 / 4)
  rw [show t = (cbar 2 (t - 5 / 4) + 3 / 4) + (1 / 2 + -k * 2) by rw [eq]; ring]
  -- Cover [-1/4, 7/4]; then one more turn (+period shift) to reach t.
  exact turn (neg_mem hk) (extend (by norm_num) (extend (by norm_num) (extend le_rfl base))
    _ (by linear_combination l) (by linear_combination r.le))

end

/-! ## Radius and angle

Going from a height coordinate `t` to a squared-radius, we may
want to square the input in places, but not everywhere. We'll use
`t ↦ t * m t` with `m` nondecreasing and positive away from zero on the
positive ray. Then at `t > 0` the derivative is positive. This
construction is used in the global projection and (with a different
response `m`) in `stock` below. Here we also double the angle of
the direction `z`. -/

def shade (m : 𝓡 → 𝓡) (t : 𝓡) (z : Plane) : Plane :=
  double (t * m t) z

structure Response (m : 𝓡 → 𝓡) : Prop where
  av : AvReg m
  mono : Monotone m
  above {t} : Above t → Above (m t)

variable {x v : Plane} {f : Plane → 𝓡}

private lemma chain (m : 𝓡 → 𝓡) {df} (h : HasRegularDerivAlongAt x v f df) (k : RegularAt m (f x)) :
    HasRegularDerivAlongAt x v (fun y => m (f y)) (df * deriv m (f x)) :=
  (h.after m k).of_eq (by rw [dirDerivWithin_univ, ← toSpanSingleton_deriv]; rfl)

/-- Orientation criterion for positive heights. -/
lemma panel_shade {m : 𝓡 → 𝓡} {g : Plane → Plane} {fx fy gx gy} (M : Response m)
    (af : AvRegAt f x) (ag : AvRegAt g x) (p : Above (f x))
    (h : HasRegularDerivAlongAt x (1, 0) f fx) (k : HasRegularDerivAlongAt x (0, 1) f fy)
    (i : HasRegularDerivAlongAt x (1, 0) g gx) (j : HasRegularDerivAlongAt x (0, 1) g gy)
    (q : Above (fx * wedge (g x) gy - fy * wedge (g x) gx)) :
    Panel (fun y => shade m (f y) (g y)) x ∧ rsq (shade m (f x) (g x)) = f x * m (f x) := by
  have l := limited_one.prod limited_zero (X := 𝓡) (Y := 𝓡)
  have r := limited_zero.prod limited_one (X := 𝓡) (Y := 𝓡)
  -- The wedge condition already guarantees nonvanishing of g.
  have fat : 1 ≼ₐ rsq (g x) := by
    rw [← h.eqn, ← k.eqn, ← i.eqn, ← j.eqn] at q
    ptrop [q.fat, (af.cd l).limited, (af.cd r).limited, (ag.cd l).limited, (ag.cd r).limited]
  have pos : 0 < rsq (g x) := by ptrop [fat]
  have b := M.above p
  have c := p.mul b
  have am := M.av af.limited
  unfold shade
  refine ⟨?_, rsq_double c.pos.le (rsq_pos.mp pos)⟩
  constructor
  · exact (((af.mul (am.comp af)).csqrt c.pos c.fat).div (Asymptotic.AvRegAt.rsq ag) fat).smul
      (Asymptotic.AvRegAt.cmul ag ag)
  · rw [jac_double c.pos (rsq_pos.mp pos) (h.mul (chain m h am.reg))
        (k.mul (chain m k am.reg)) i j, div_eq_mul_inv]
    have d := b.mono (le_add_of_nonneg_right
      (mul_nonneg p.pos.le (M.mono.deriv_nonneg (x := f x))))
    apply Above.mul _ ⟨inv_pos.mpr pos, by ptrop [pos, ag.limited]⟩
    convert d.mul q using 1
    ring

variable {t : 𝓡}

/-- Smoothed positive part. -/
def clip (t : 𝓡) := t * crop t

private lemma clip_mono : Monotone clip := by
  intro x y h
  rcases le_total 0 y with hy | hy
  · exact mul_le_mul h (crop_mono h) (cstep_nonneg _) hy
  · unfold clip; rw [crop_zero, crop_zero, mul_zero, mul_zero]
    exact hy.trans (by norm_num)
    exact h.trans (hy.trans (by norm_num))

/-- Ceiling response: equals `t` near zero, levels off to one near one. -/
def high (t : 𝓡) := 1 - clip (1 - t)

lemma high_top (h : 7 / 8 ≤ t) : high t = 1 := by
  rw [high, clip, crop_zero (by linear_combination h), mul_zero, sub_zero]

lemma high_bottom (h : t ≤ 2 / 3) : high t = t := by
  rw [high, clip, crop_one (by linear_combination h), mul_one, sub_sub_cancel]

lemma high_good : Response high := by
  have mono : Monotone high := fun _ _ h => sub_le_sub_left (clip_mono (sub_le_sub_left h _)) _
  refine ⟨?_, mono, ?_⟩
  · intro t l
    have q := one.sub (.id l)
    exact one.sub (q.mul (crop_av q))
  intro t h
  have m := h.min (show Above (2 / 3) from ⟨by norm_num, by ctrop⟩)
  exact m.mono (by simpa only [high_bottom (min_le_right ..)] using mono (min_le_left t (2 / 3)))

/-! ## The map

We use `T` as the radial coordinate and `Z` for the direction (before angle doubling).
-/

/-- Knit the two heights. In the middle zone `β ≈ 1/2`, `tier` depends only on `β`,
so horizontal lines project to concentric circles; near corners it responds
symmetrically to both heights. -/
def tier (α β : 𝓡) := (α + β + (1 - α) * crop β + α * crop (β - 1 / 2)) / 3

def T (x : Plane) := tier (H x.1) (H x.2)

def Z (x : Plane) : Plane := (A x.1 * B x.2, -(B x.1 * A x.2))

/-- Our draft. Used off the deck lattice; but defined also there, with value zero. -/
def kite (x : Plane) := shade high (T x) (Z x)

/-! ### Symmetry -/

lemma kite_neg (x) : kite (-x) = kite x := by
  have t : T (-x) = T x := by simp [T, H, A_neg, B_neg]
  have z : Z (-x) = -Z x := by ext <;> simp [Z, A_neg, B_neg]
  unfold kite shade
  rw [t, z, double_neg]

lemma kite_periodic : LatticePeriodic kite := by
  have sign {k : 𝓡} (hk : k ∈ cInt) :
      ∃ e, e ^ 2 = 1 ∧ ∀ t, B (t + k) = e * B t := by
    rcases half_int_cases (a := k / 2) (by simpa) with h | h
    · exact ⟨1, by norm_num, fun t => by simpa using B_add_two h t⟩
    · refine ⟨-1, by norm_num, fun t => ?_⟩
      rw [show t + k = t + 1 + (k / 2 - 1 / 2) * 2 by ring, B_add_two h, B_add_one, neg_one_mul]
  intro k hk x
  obtain ⟨e, ee, E⟩ := sign hk.1
  obtain ⟨d, dd, D⟩ := sign hk.2
  have t : T (x + k) = T x := by
    simp only [T, H, A, Prod.fst_add, Prod.snd_add,
      add_sub_right_comm, E, D, mul_pow, ee, dd, one_mul]
  have z : Z (x + k) = (e * d) • Z x := by
    ext <;> simp only [Z, A, Prod.fst_add, Prod.snd_add, add_sub_right_comm,
      E, D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  unfold kite shade
  rw [t, z, double_smul _ _ (by ctrop [ee, dd])]

/-! ### Local orientation

In `panel_shade`'s wedge expression for the sign of the Jacobian,
one term pairs the x-derivative of T with an angular y-derivative. By
`TZ_der` this becomes

```
    L * V(x) * W(y),
```

where L is the first partial of `tier`, V measures joint change in waves and
height, and W is the Wronskian. Similarly for the other term. Both are
nonnegative; we check that away from half-lattice points,
we get strict positivity on ordinary scales in at least one of them.
The subtlety is that L is allowed to vanish for the sake of
making the equator work; `L_above` ensures that it doesn't vanish near
the y-heights where we couldn't afford it.
-/

/-- Formula for H'. -/
def h' (t) := B t * deriv B t - A t * deriv A t

/-- First partial of tier at our heights. -/
def L (x : Plane) := (1 - crop (H x.2) + crop (H x.2 - 1 / 2)) / 3

/-- Second partial of tier at our heights. -/
def R (x : Plane) :=
  (1 + (1 - H x.1) * deriv crop (H x.2) + H x.1 * deriv crop (H x.2 - 1 / 2)) / 3

lemma TZ_der (x v : Plane) :
    HasRegularDerivAlongAt x v T (L x * h' x.1 * v.1 + R x * h' x.2 * v.2) ∧
    ∃ dz, HasRegularDerivAlongAt x v Z dz ∧ wedge (Z x) dz =
      v.1 * W x.1 * (A x.2 * B x.2) - v.2 * W x.2 * (A x.1 * B x.1) := by
  have i : HasRegularDerivAlongAt x v (fun y => y) v := .id
  have a {f df} (h : HasRegularDerivAlongAt x v f df) := chain A h (shape _).avA.reg
  have b {f df} (h : HasRegularDerivAlongAt x v f df) := chain B h (shape _).avB.reg
  constructor
  · have c {f df} (h : HasRegularDerivAlongAt x v f df) := chain crop h (by unfold crop; fun_prop)
    have m {f df} (h : HasRegularDerivAlongAt x v f df) :
      HasRegularDerivAlongAt x v (H ∘ f) (df * h' (f x)) := by
      apply (((HasRegularDerivAlongAt.const 1 |>.sub ((a h).pow 2)).add
        ((b h).pow 2)).div_const 2).of_eq
      unfold h'; ring
    have X := m i.fst
    have Y := m i.snd
    apply ((X.add Y |>.add ((HasRegularDerivAlongAt.const 1 |>.sub X).mul (c Y)) |>.add
      (X.mul (c (Y.sub (.const (1 / 2)))))).div_const 3).of_eq
    unfold L R
    simp only [Function.comp_apply]
    ring
  · exact ⟨_, ((a i.fst).mul (b i.snd)).prod ((b i.fst).mul (a i.snd)).neg,
      by unfold Z W wedge; dsimp; ring⟩

lemma TZ_av (x) : AvRegAt T x ∧ AvRegAt Z x := by
  have i : AvMapAt (fun y => y) x := .id
  have a := i.fst.thenAv (shape _).avA
  have b := i.fst.thenAv (shape _).avB
  have c := i.snd.thenAv (shape _).avA
  have d := i.snd.thenAv (shape _).avB
  have m (t) : AvRegAt H t :=
    over 2 ((one.sub ((shape t).avA.pow 2)).add ((shape t).avB.pow 2))
  have X := i.fst.thenAv (m _)
  have Y := i.snd.thenAv (m _)
  refine ⟨?_, (a.mul d).prod (b.mul c).neg⟩
  have u := (one.sub X).mul (crop_av Y)
  have v := X.mul (crop_av (Y.sub (over 2 one)))
  exact over 3 (((X.add Y).add u).add v)

lemma H_ge (t) : B t ^ 2 / 2 ≤ H t := by
  unfold H; linear_combination (shape t).sqA / 2
lemma H_nonneg (t) : 0 ≤ H t := le_trans (by positivity) (H_ge t)
lemma H_le (t) : H t ≤ 1 := by
  unfold H; linear_combination ((shape t).sqB + sq_nonneg (A t)) / 2

lemma R_above (x) : Above (R x) := by
  apply (show Above (1 / 3) from ⟨by norm_num, by ctrop⟩).mono
  unfold R
  linear_combination (mul_nonneg (sub_nonneg.mpr (H_le x.1))
    (crop_mono.deriv_nonneg (x := H x.2))) / 3 +
    mul_nonneg (H_nonneg x.1) (crop_mono.deriv_nonneg (x := H x.2 - 1 / 2)) / 3

lemma L_nonneg (x) : 0 ≤ L x :=
  div_nonneg (add_nonneg (sub_nonneg.mpr (cstep_le_one _)) (cstep_nonneg _)) (by norm_num)

lemma L_above (p : ¬ Rich x.2) : Above (L x) := by
  have e : L x = 1 / 3 := by
    unfold L
    rcases ((shape x.2).poor p).1 with a | b
    · have h : B x.2 ^ 2 ≤ 1 / 4 := by
        by_contra! h; exact p ⟨by ctrop [a], by ctrop [h]⟩
      rw [H, a, crop_zero, crop_zero]; ring
      all_goals linear_combination h / 2
    · have h : A x.2 ^ 2 ≤ 1 / 4 := by
        by_contra! h; exact p ⟨by ctrop [h], by ctrop [b]⟩
      rw [H, b, crop_one, crop_one]; ring
      all_goals linear_combination h / 2
  rw [e]; exact ⟨by norm_num, by ctrop⟩

lemma credit (hx : Clear x) :
    Above (T x) ∧ Above (L x * V x.1 * W x.2 + R x * V x.2 * W x.1) := by
  have rich (p : ¬ Rich x.2) : Rich x.1 := by
    by_contra q
    obtain ⟨a, ha, na⟩ := ((shape _).poor q).2
    obtain ⟨b, hb, nb⟩ := ((shape _).poor p).2
    have near : x ≈ₛ (a, b) := by
      rw [ANear, cmag_plane]
      change max |x.1 - a| |x.2 - b| ≺ₐ _
      ptrop [na, nb]
    exact ((anear_iff_rad _ _).mp near) (hx (a, b) ⟨ha, hb⟩)
  constructor
  · have low : (B x.1 ^ 2 + B x.2 ^ 2) / 6 ≤ T x := by
      have h t : 0 ≤ crop t := cstep_nonneg _
      unfold T tier
      linear_combination ((H_ge x.1) + (H_ge x.2) +
        mul_nonneg (sub_nonneg.mpr (H_le x.1)) (h (H x.2)) +
        mul_nonneg (H_nonneg x.1) (h (H x.2 - 1 / 2))) / 3
    have fat : 1 ≼ₐ B x.1 ^ 2 + B x.2 ^ 2 := by
      by_cases p : Rich x.2
      · ctrop [p.2]
      · ctrop [(rich p).2]
    exact Above.mono ⟨by ctrop [fat], by ctrop [fat]⟩ low
  · have w (t) := Above.mono (show Above 1 from ⟨by norm_num, by ctrop⟩) (shape t).dw
    have v (t) : 0 ≤ V t := (sq_nonneg _).trans (shape t).dv
    have good {t} (h : Rich t) :=
      Above.mono ⟨by ctrop [h.1, h.2], by ctrop [h.1, h.2]⟩ (shape t).dv
    by_cases p : Rich x.2
    · exact (((R_above x).mul (good p)).mul (w _)).mono (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (L_nonneg _) (v _)) (w _).pos.le))
    · exact (((L_above p).mul (good (rich p))).mul (w _)).mono (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (R_above _).pos.le (v _)) (w _).pos.le))

/-- Positively oriented on ordinary scales, away from half-lattice points. -/
lemma panel_kite (hx : Clear x) : Panel kite x ∧ rsq (kite x) = T x * high (T x) := by
  obtain ⟨a, _, b, e⟩ := TZ_der x (1, 0)
  obtain ⟨c, _, d, f⟩ := TZ_der x (0, 1)
  obtain ⟨p, q⟩ := credit hx
  apply panel_shade high_good (TZ_av x).1 (TZ_av x).2 p a c b d
  rw [e, f]
  convert q using 1
  unfold h' V; dsimp; ring

/-- Horizontal lines in an equatorial band land on concentric circles. -/
lemma kite_equator (hx : Clear x) (l : -(7 / 24) ≤ x.2) (r : x.2 ≤ -(5 / 24)) :
    rsq (kite x) = ((2 + 2 * x.2) / 3) ^ 2 := by
  have b : H x.2 = 1 + 2 * x.2 := by
    obtain ⟨a, b⟩ := waves_eq (abs_le.mpr ⟨l, by linear_combination r⟩)
    rw [H, a, b, slope, crop_zero (by linear_combination r), crop_one (by linear_combination r)]
    ring
  have t : T x = (2 + 2 * x.2) / 3 := by
    rw [T, tier, b, crop_one (by linear_combination 2 * l), crop_zero (by linear_combination 2 * r)]
    ring
  rw [(panel_kite hx).2, t, high_bottom (by linear_combination 2 * r / 3), sq]

/-! ## Corner models

By design, near each of the three *inner* corners, the map uses
the coordinates x²-y² and 2xy in local coordinates based at
that corner (so it factors through the complex square).
At each of the two side corners this works out from the height having
a quadratic saddle, and at the corner mapping to zero
we just get a scaled complex square.

Near zero (the blown-up corner) it is a particularly simple
map: square radius → 1 − (2/3) square radius, angle → negative double angle.
(At zero itself our totalized conventions give zero.)
-/

/-- The local panel at an inner corner. -/
def flower (i : Fin 3) : Plane → Plane :=
  if i = 0 then fun x => shade high ((2 + 2 * x.1) / 3) (1, 2 * x.2)
  else if i = 1 then fun x => shade high ((1 - 2 * x.1) / 3) (-2 * x.2, -1)
  else fun x => (-(2 / 3) : 𝓡) • x

lemma panel_smul {a : 𝓡} (l : Limited a) (h : 1 ≼ₐ a) (k : Limited x) :
    Panel (fun y => a • y) x := by
  constructor
  · fun_prop (disch := assumption)
  · rw [jac_smul]; exact ⟨by ctrop [h], by ctrop [h]⟩

lemma flower_panel (i) (r : rad x ≤ 1 / 8) : Panel (flower i) x := by
  have l : Limited x := by ptrop [r]
  obtain ⟨xl, xr⟩ := abs_le.mp ((abs_fst_le_rad x).trans r)
  have p : Above (1 / 4) := ⟨by norm_num, by ctrop⟩
  have av := AvRegAt.id l
  have a := (num 2).mul av.fst
  unfold flower
  split_ifs
  · apply And.left
    apply panel_shade high_good (over 3 ((num 2).add a))
      (one.prod ((num 2).mul av.snd))
    · exact p.mono (by linear_combination 2 * xl / 3)
    iterate 4 jets
    · apply p.mono; norm_num [wedge]
  · apply And.left
    apply panel_shade high_good (over 3 (one.sub a))
      (((num 2).neg.mul av.snd).prod one.neg)
    · exact p.mono (by linear_combination 2 * xr / 3)
    iterate 4 jets
    · apply p.mono; norm_num [wedge]
  · exact panel_smul (by ptrop) (by ctrop) l

private lemma north (α) (h : |t| ≤ 1 / 8) :
    tier α (H t) = (α + 2 - 2 * t ^ 2) / 3 := by
  obtain ⟨a, b⟩ := waves_small h
  have l : 7 / 8 ≤ H t := by
    rw [H, a, b]; linear_combination 2 * sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [tier, crop_one (by linear_combination l), crop_one (by linear_combination l),
    H, a, b]
  ring

private lemma south (α) (h : |t| ≤ 1 / 8) :
    tier α (H (t + 1 / 2)) = (α + 2 * t ^ 2) / 3 := by
  obtain ⟨a, b⟩ := waves_small h
  have l : H (t + 1 / 2) ≤ 1 / 8 := by
    rw [H, A_shift, B_shift, a, b]; linear_combination 2 * sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [tier, crop_zero l, crop_zero (by linear_combination l),
    H, A_shift, B_shift, a, b]
  ring

private lemma last (r : rad x ≤ 1 / 8) :
    shade high (2 * rsq x / 3) ((2 : 𝓡) • perp x) = (-(2 / 3) : 𝓡) • cmul x x := by
  have l : 2 * rsq x / 3 ≤ 2 / 3 := by
    rw [← sq_rad]; linear_combination (2 / 3) * pow_le_pow_left₀ (rad_nonneg x) r 2
  rw [shade, high_bottom l, double_smul _ _ two_ne_zero, double,
    ← sq, csqrt_sq_eq_abs, abs_of_nonneg (by have := rsq_nonneg x; positivity),
    rsq_perp, cmul_perp, perp_cmul, perp_perp]
  by_cases h : x = 0
  · simp [h]
  · rw [mul_div_right_comm, mul_div_cancel_right₀ _ (rsq_pos.mpr h).ne', neg_smul, smul_neg]

/-- The exact models. -/
lemma corners (r : rad x ≤ 1 / 8) :
    kite x = double (1 - 2 / 3 * rsq x) (mirror x) ∧
    ∀ i, kite (pin i + x) = flower i (cmul x x) := by
  have h := (abs_snd_le_rad x).trans r
  obtain ⟨a, b⟩ := waves_small ((abs_fst_le_rad x).trans r)
  obtain ⟨c, d⟩ := waves_small h
  constructor
  · have t : T x = 1 - 2 / 3 * rsq x := by rw [T, north _ h, H, a, b]; unfold rsq; ring
    have z : Z x = (2 : 𝓡) • mirror x := by rw [Z, a, b, c, d]; ext <;> simp [mirror]
    rw [kite, t, z, shade, double_smul _ _ two_ne_zero, high_top, mul_one]
    rw [← sq_rad]; linear_combination (2 / 3) * pow_le_pow_left₀ (rad_nonneg x) r 2
  · intro i
    rw [add_comm, kite, T, Z]
    unfold pin flower
    split_ifs
    case' neg => dsimp only; rw [← last r]
    all_goals
      simp only [Prod.fst_add, Prod.snd_add, add_zero, north _ h, south _ h]
      congr 1
      · simp only [H, A_shift, B_shift, a, b, cmul, rsq]; ring
      · ext <;> simp only [A_shift, B_shift, a, b, c, d, cmul, perp,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-! ## Graft

At inner corners we will graft in a new chart. This replaces
`cmul x x` (angle doubles, radius squares) by a similar map with
the radius pulled back up near zero.
-/

/-- Floor response: equals `t` but floored to a constant near zero. -/
def low (t : 𝓡) := (1 + clip (256 * t - 1)) / 256

/-- Replacement for complex squaring. -/
def stock (x : Plane) := shade low (rsq x) x

lemma low_top (h : 1 / 128 ≤ t) : low t = t := by
  rw [low, clip, crop_one (by linear_combination 256 * h)]; ring
lemma low_bottom (h : t ≤ 1 / 256) : low t = 1 / 256 := by
  rw [low, clip, crop_zero (by linear_combination 256 * h)]; ring

lemma low_good : Response low := by
  have mono : Monotone low := by
    intro x y h
    unfold low
    linear_combination (clip_mono (show 256 * x - 1 ≤ 256 * y - 1 by gcongr)) / 256
  refine ⟨?_, mono, ?_⟩
  · intro t l
    have q := ((num 256).mul (.id l)).sub one
    exact over 256 (one.add (q.mul (crop_av q)))
  have h : Above (low 0) := by rw [low_bottom (by norm_num)]; exact ⟨by norm_num, by ctrop⟩
  exact fun _ p => h.mono (mono p.pos.le)

lemma stock_neg (x) : stock (-x) = stock x := by unfold stock shade; rw [rsq_neg, double_neg]

lemma stock_top (h : 1 / 10 ≤ rad x) : stock x = cmul x x := by
  have p := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_rad] at p
  have hp : 0 < rsq x := by linear_combination p
  rw [stock, shade, low_top (by linear_combination p), double, ← sq,
    csqrt_sq_eq_abs, abs_of_pos hp, div_self hp.ne', one_smul]

lemma stock_bottom (r : rad x ≤ 1 / 16) :
    stock x = (1 / 16 : 𝓡) • double (rsq x) x := by
  have h : rsq x ≤ 1 / 256 := by
    rw [← sq_rad]; linear_combination pow_le_pow_left₀ (rad_nonneg x) r 2
  have e : csqrt (rsq x * (1 / 256)) = 1 / 16 * rad x := by
    rw [show rsq x * (1 / 256) = (1 / 16 * rad x) ^ 2 by rw [← sq_rad]; ring,
      csqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (rad_nonneg x))]
  rw [stock, shade, low_bottom h, double, double, e, mul_div_assoc, smul_smul]
  rfl


/-- Positive where we will use it, away from zero. -/
lemma panel_stock (r : rad x ≤ 1 / 8) (hx : Above (rsq x)) :
    Panel stock x ∧ rad (stock x) ≤ 1 / 8 := by
  have a : AvRegAt (fun y => y) x := .id (by ptrop [r])
  obtain ⟨p, e⟩ := panel_shade low_good (Asymptotic.AvRegAt.rsq a) a hx (Asymptotic.CDAt.rsq
    HasRegularDerivAlongAt.id) (Asymptotic.CDAt.rsq HasRegularDerivAlongAt.id) .id .id (by
    convert (show Above 2 from ⟨by norm_num, by ctrop⟩).mul hx using 1
    unfold dot wedge rsq; dsimp; ring)
  have m : rsq x ≤ 1 := by
    rw [← sq_rad]; linear_combination pow_le_pow_left₀ (rad_nonneg x) r 2
  refine ⟨p, le_trans ?_ r⟩
  apply csqrt_le_csqrt
  rw [stock, e]
  exact mul_le_of_le_one_right hx.pos.le ((low_good.mono m).trans_eq (low_top (by norm_num)))

end HarmonicTransfer.Meridian.Long.Kite

end

end OAI.MathematicalPhysics.NavierStokes
