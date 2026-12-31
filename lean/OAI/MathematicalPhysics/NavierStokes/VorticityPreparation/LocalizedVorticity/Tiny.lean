module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.VectorCalculus.Basic

/-! # Words of small shears

Commands target plane shears of a fixed direction and pitch, interspersed
with macroscopically smooth motions supported in a ball. "Small" means
small amplitude even on the scale of this workspace. The formal net shear
profile ("yaw") matters: if zero, the intended map really is compactly
supported, and we can even conjugate such subwords by rotations, e.g.
to get other directions on the interior.

Such a word, in budget, can be played in one continuous frame, with
special guarantees in case of zero yaw (Slide.Realize). E.g., we use
these for the commutators of “Localized volume motions in cell
coordinates” in Paper I.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity
open Metric

section

/-- Periodic shear profile with Gevrey bound. -/
structure TinyProfile (Q : ℝ) (a : ℝ → ℝ) : Prop where
  per : Function.Periodic a 1
  jet (k : ℕ) (z : ℝ) : JetBoundAt k 2 (1 / Q) a z Q

/-- Plane shear. `h` is the cell size; `r` is the pitch in physical units. -/
def tinyShear (h r : ℝ) (a : ℝ → ℝ) (x : R3) : R3 :=
  x + (h * a (x 2 / r)) • unitVec 0

/-- Word built from compact commands and shear commands.
The workspace radius is `R`, cost limit per letter `Q`.
Conjugation by a rotation costs two extra letters and requires
extra room, as we'll want to use compactly supported rotations.

The indices are length bound, intended endpoint, and yaw. -/
inductive Tiny (h r R Q : ℝ) : ℕ → (R3 → R3) → (ℝ → ℝ) → Prop where
  | compact {F : Motion} (m : F.IsMove) (s : F.SupportedIn (closedBall 0 R))
      (b : F.Bound Q) : Tiny h r R Q 1 (F 1) 0
  | shear {a} (ha : TinyProfile Q a) : Tiny h r R Q 1 (tinyShear h r a) a
  | comp {m n f g a b} (hf : Tiny h r R Q m f a) (hg : Tiny h r R Q n g b) :
      Tiny h r R Q (m + n) (f ∘ g) (a + b)
  | step {m f a} (hf : Tiny h r R Q m f a) : Tiny h r R Q (m + 1) f a
  | rotate {m f} (hf : Tiny h r R Q m f 0)
      (hs : ∀ x, R / 2 < ‖x‖ → f x = x) (O : R3 ≃ₗᵢ[ℝ] R3) (det : O.toLinearMap.det = 1) :
      Tiny h r R Q (m + 2) (O ∘ f ∘ O.symm) 0

variable {h r R Q : ℝ} {m n : ℕ} {f : R3 → R3} {a : ℝ → ℝ}

theorem Tiny.weaken (hf : Tiny h r R Q m f a) (le : m ≤ n) : Tiny h r R Q n f a := by
  induction n, le using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.step

end

/-! ## Basic properties -/

open Function

variable {Q Q' : ℝ}

namespace TinyProfile
variable {a b : ℝ → ℝ}

theorem norm_le (ha : TinyProfile Q a) (x) : ‖a x‖ ≤ Q := (ha.jet 0 x).norm_le

theorem mono (ha : TinyProfile Q a) (h : 0 < Q) (le : Q ≤ Q') : TinyProfile Q' a :=
  ⟨ha.per, fun k x => ((ha.jet k x).shrink (one_div_le_one_div_of_le h le)).weaken le⟩

theorem zero (h : 0 ≤ Q) : TinyProfile Q 0 :=
  ⟨fun _ => rfl, fun _ _ => (JetBoundAt.const 0).weaken (by simpa using h)⟩

theorem neg (ha : TinyProfile Q a) : TinyProfile Q (-a) :=
  ⟨fun z => congrArg Neg.neg (ha.per z), fun k x => (ha.jet k x).neg⟩

theorem add (ha : TinyProfile Q a) (hb : TinyProfile Q' b) (h : 0 < Q) (h' : 0 < Q') :
    TinyProfile (Q + Q') (a + b) :=
  ⟨ha.per.add hb.per, fun k x =>
    ((ha.jet k x).shrink (one_div_le_one_div_of_le h (le_add_of_nonneg_right h'.le))).add
      ((hb.jet k x).shrink (one_div_le_one_div_of_le h' (le_add_of_nonneg_left h.le)))⟩

end TinyProfile

variable (h r : ℝ) (a b : ℝ → ℝ)

@[simp]
theorem tinyShear_zero : tinyShear h r 0 = id := by funext; simp [tinyShear]

theorem tinyShear_add : tinyShear h r (a + b) = tinyShear h r a ∘ tinyShear h r b := by
  funext x
  rw [add_comm a b]
  simp [tinyShear, mul_add, add_smul, add_assoc]

theorem tinyShear_inv : LeftInverse (tinyShear h r (-a)) (tinyShear h r a) ∧
    RightInverse (tinyShear h r (-a)) (tinyShear h r a) := by
  have h1 := tinyShear_add h r (-a) a
  have h2 := tinyShear_add h r a (-a)
  simp only [add_neg_cancel, neg_add_cancel, tinyShear_zero] at h1 h2
  exact ⟨congrFun h1.symm, congrFun h2.symm⟩

theorem tinyShear_bijective : Bijective (tinyShear h r a) :=
  bijective_iff_has_inverse.mpr ⟨_, tinyShear_inv h r a⟩

variable {h r a}

theorem TinyProfile.shift (ha : TinyProfile Q a) (hh : 0 ≤ h) (x) :
    ‖tinyShear h r a x - x‖ ≤ h * Q := by
  rw [tinyShear, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
    norm_mul, Real.norm_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (ha.norm_le _) hh

variable {R R' : ℝ} {n : ℕ} {f : R3 → R3}

namespace Tiny

theorem bijective (hf : Tiny h r R Q n f a) : Bijective f := by
  induction hf with
  | compact => exact Motion.bijective ..
  | shear => exact tinyShear_bijective ..
  | comp _ _ ih jh => exact ih.comp jh
  | step _ ih => exact ih
  | rotate _ _ O _ ih => exact O.bijective.comp (ih.comp O.symm.bijective)

theorem mono (hf : Tiny h r R Q n f a)
    (hR : R ≤ R') (hp : 0 < Q) (hQ : Q ≤ Q') : Tiny h r R' Q' n f a := by
  induction hf with
  | compact m s b =>
      exact .compact m (s.mono (closedBall_subset_closedBall hR)) (b.mono hQ)
  | shear ha => exact .shear (ha.mono hp hQ)
  | comp _ _ ih jh => exact .comp ih jh
  | step _ ih => exact .step ih
  | rotate _ hs O d ih =>
      exact ih.rotate (fun x hx => hs x (by linarith)) O d

/-- Tiny words are reversible with the same cost. -/
theorem reversible (hf : Tiny h r R Q n f a) :
    ∃ g, LeftInverse g f ∧ Tiny h r R Q n g (-a) := by
  induction hf with
  | @compact F m s b =>
      rw [neg_zero]
      exact ⟨_, F.symm_apply_apply _, .compact m.symm s.symm b.symm⟩
  | shear ha =>
      exact ⟨_, (tinyShear_inv ..).1, .shear ha.neg⟩
  | comp _ _ ih jh =>
      obtain ⟨_, l, i⟩ := ih
      obtain ⟨_, k, j⟩ := jh
      rw [add_comm, neg_add_rev]
      exact ⟨_, l.comp k, .comp j i⟩
  | step _ ih =>
      obtain ⟨_, l, i⟩ := ih
      exact ⟨_, l, i.step⟩
  | rotate _ hs O d ih =>
      rw [neg_zero] at ih ⊢
      obtain ⟨g, l, i⟩ := ih
      refine ⟨O ∘ g ∘ O.symm, fun x => ?_, i.rotate ?_ O d⟩
      · simp [l _]
      · intro x hx
        exact (congrArg g (hs x hx)).symm.trans (l x)

theorem inverse (hf : Tiny h r R Q n f a) {g : R3 → R3} (l : LeftInverse g f) :
    Tiny h r R Q n g (-a) := by
  obtain ⟨g', l', hg'⟩ := hf.reversible
  rw [l.eq_rightInverse (l'.rightInverse_of_surjective hf.bijective.2)]
  exact hg'

end Tiny

end VorticityPreparation.LocalizedVorticity
end

/-! ## Periodic stencils

Print centered monomials on a separated periodic set, including
flat plateaux (degree zero). Quantitative estimates independent
of the number of marks.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace VorticityPreparation.LocalizedVorticity.TinyProfile

theorem stencil {ι : Type*} {c d : ι → ℝ} {r R s B : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : R < s) (small : s ≤ 0.5)
    (sep : ∀ i j, i ≠ j → 2 * s ≤ dist (c i) (c j))
    (e : Equiv.Perm ι) (hc : ∀ i, c (e i) = c i + 1) (he : ∀ i, d (e i) = d i)
    (hB : 0 ≤ B) (hd : ∀ i, |d i| ≤ B) (n : ℕ) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧
      (∀ k x, JetBoundAt k 2 ((R - r) / 8192) f x (B * 36)) ∧
      (∀ i x, dist x (c i) ≤ r → f x = d i * (x - c i) ^ n) ∧
      (∀ x, (∀ i, R ≤ dist x (c i)) → f x = 0) ∧
      (n = 0 → ∀ x, |f x| ≤ B) ∧
      (n = 0 → (∀ i, 0 ≤ d i) → ∀ x, 0 ≤ f x) := by
  let ink (i) (u : ℝ) := d i * u ^ n * cutBall 0 r R u
  let f (x : ℝ) := ∑' i, ink i (x - c i)
  have off i x (h : R ≤ dist x (c i)) : ink i (x - c i) = 0 := by
    rw [dist_eq_norm] at h
    unfold ink
    rw [cutBall_zero hr hR (by rwa [dist_zero_right]), mul_zero]
  have blank x (h : ∀ i, R ≤ dist x (c i)) : f x = 0 := by simp [f, fun i => off i x (h i)]
  have mono i x (h : dist x (c i) < s) : f x = ink i (x - c i) :=
    tsum_eq_single i fun j ne => off j x (by
      linarith only [hs, h, sep j i ne, dist_triangle_left (c j) (c i) x,
        dist_comm x (c i), dist_comm x (c j)])
  refine ⟨f, fun x => ?_, fun k x => ?_, fun i x h => ?_, blank, ?_, ?_⟩
  · unfold f ink
    rw [← e.tsum_eq]
    simp [he, hc]
  · by_cases h : ∃ i, dist x (c i) < s
    · obtain ⟨i, hi⟩ := h
      have atom : JetBoundAt k 2 ((R - r) / 8192) (ink i) (-c i + x) (B * 36) := by
        have u : JetBoundAt k 2 ((R - r) / 8192) (fun t => t) (-c i + x) 1 := by
          apply JetBoundAt.id.weaken
          rw [add_comm (-_), ← sub_eq_add_neg, ← dist_eq_norm, max_eq_right]
          · linarith
          · exact div_nonneg (sub_nonneg.mpr hR.le) (by norm_num)
        refine ((((JetBoundAt.const (d i)).weaken (hd i)).mul (u.pow n)).mul
          (jetAt_cutBall hr hR)).weaken (by rw [one_pow, mul_one])
      apply atom.shift.congr
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi)] with y hy
      rw [mono i y hy, add_comm (-_), ← sub_eq_add_neg]
    · push Not at h
      refine (JetBoundAt.zero.weaken (mul_nonneg hB (by norm_num))).congr ?_
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hs)] with y hy
      change dist y x < s - R at hy
      refine blank y fun i => ?_
      linarith only [h i, hy, dist_triangle x y (c i), dist_comm y x]
  · rw [mono i x (h.trans_lt (hR.trans hs))]
    rw [dist_eq_norm] at h
    unfold ink
    rw [cutBall_one hR (by rwa [dist_zero_right]), mul_one]
  · rintro rfl x
    by_cases h : ∀ i, R ≤ dist x (c i)
    · rwa [blank x h, abs_zero]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [mono i x (hi.trans hs)]
    unfold ink
    rw [pow_zero, mul_one, abs_mul, abs_of_nonneg cutBall_nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) cutBall_le_one).trans (hd i)
  · rintro rfl h x
    exact tsum_nonneg fun i => mul_nonneg (by rw [pow_zero, mul_one]; exact h i) cutBall_nonneg

theorem granularity {i j : ℤ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| :=
  Int.pairwise_one_le_dist h

/-- Sample plateaux with pitch `1/m` and duty `a`. -/
public theorem sampled {m : ℕ} {a B : ℝ} (hm : 0 < m)
    (ha : a ∈ Ioc 0 (1 / 4 : ℝ))
    {d : ℤ → ℝ} (hper : Function.Periodic d m) (hd : ∀ k, |d k| ≤ B) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧
      (∀ k x, JetBoundAt k 2 (a / m / 16384) f x (B * 36)) ∧
      (∀ x, |f x| ≤ B) ∧
      (∀ (k : ℤ) x, |x - k / (m : ℝ)| ≤ a / m / 2 → f x = d k) ∧
      (∀ x, (∀ k : ℤ, a / m ≤ |x - k / (m : ℝ)|) → f x = 0) ∧
      ((∀ k, 0 ≤ d k) → ∀ x, 0 ≤ f x) := by
  have h : (0 : ℝ) < m := by positivity
  have r := div_pos ha.1 h
  have sep i j (ne : i ≠ j) : 2 * (0.5 / m) ≤ dist ((i : ℤ) / (m : ℝ)) ((j : ℤ) / (m : ℝ)) := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos h, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_trans (by norm_num) (granularity ne)) h.le
  have print := stencil (half_pos r).le (half_lt_self r)
    ((div_lt_div_iff_of_pos_right h).mpr (ha.2.trans_lt (by norm_num)))
    (div_le_self (by norm_num) (by exact_mod_cast hm)) sep (Equiv.addRight (m : ℤ))
    (by simp [add_div, h.ne']) hper ((abs_nonneg _).trans (hd 0)) hd 0
  rw [show (a / m - a / m / 2) / 8192 = a / m / 16384 by ring] at print
  obtain ⟨f, per, jet, eq, out, bound, pos⟩ := print
  simp only [Real.dist_eq, pow_zero, mul_one] at eq out
  exact ⟨f, per, jet, bound rfl, eq, out, pos rfl⟩

/-- Insert monomials of common degree at centers in one cell. -/
public theorem marks {ι : Type*} {c d : ι → ℝ} {r R s Q : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : R < s) (small : s ≤ 0.5)
    (core : ∀ i, |c i| ≤ 0.5 - s)
    (sep : ∀ i j, i ≠ j → 2 * s ≤ dist (c i) (c j))
    (hQ : 36 ≤ Q) (rad : 1 / Q ≤ (R - r) / 8192)
    (hd : ∀ i, |d i| ≤ 1) (n : ℕ) :
    ∃ f, TinyProfile Q f ∧ ∀ i x, dist x (c i) ≤ r → f x = d i * (x - c i) ^ n := by
  let z (p : ι × ℤ) := c p.1 + p.2
  have apart p q (h : p ≠ q) : 2 * s ≤ dist (z p) (z q) := by
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    by_cases e : u = v
    · subst v
      exact (sep i j (by rintro rfl; contradiction)).trans (dist_add_right _ _ (u : ℝ)).symm.le
    · have t := abs_sub (z (i, u) - z (j, v)) (c i - c j)
      rw [show z (i, u) - z (j, v) - (c i - c j) = (u : ℝ) - v by unfold z; ring] at t
      rw [Real.dist_eq]
      linarith only [granularity e, t, abs_sub (c i) (c j), core i, core j]
  obtain ⟨f, per, jet, eq, -⟩ := stencil hr hR hs small apart (d := fun p => d p.1)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)) (by simp [z, add_assoc])
    (fun _ => rfl) zero_le_one (fun p => hd p.1) n
  refine ⟨f, ⟨per, fun k x => ((jet k x).shrink rad).weaken (by simpa)⟩, ?_⟩
  intro i x
  simpa [z] using eq (i, 0) x

public theorem monomial {Q t : ℝ} (hQ : 10 ^ 7 ≤ Q) (ht : |t| ≤ 1) (n : ℕ) :
    ∃ a, TinyProfile Q a ∧ ∀ x, |x| ≤ 0.45 → a x = t * x ^ n := by
  have h := marks (r := 0.45) (R := 0.49) (c := fun _ : Unit => 0) (d := fun _ => t)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by simp) (by simp)
    (le_trans (by norm_num) hQ)
    ((one_div_le_one_div_of_le (by norm_num) hQ).trans (by norm_num)) (fun _ => ht) n
  simpa using h

end VorticityPreparation.LocalizedVorticity.TinyProfile

end

end OAI.MathematicalPhysics.NavierStokes
