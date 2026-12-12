module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.RealSection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
An external additive rounding operation to simplify reasoning modulo tiny quantities.
We avoid introducing further structure on the quotient (cf. PeriodBounds height calculus).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Nonstandard
variable [M : World] [Arith M]

private theorem exists_trim : ∃ f : ★ ℝ →+ ★ ℝ,
    (∀ x, Tiny (x - f x)) ∧
    (∀ x, Limited x → f x = realEmbed (st x)) ∧
    (∀ r x, f (realEmbed r * x) = realEmbed r * f x) := by
  let := realEmbed.toRingHom.toAlgebra
  have act (r : ℝ) (x : ★ ℝ) : r • x = realEmbed r * x := rfl
  have emb := Limited.map_real realEmbed
  let L : Submodule ℝ (★ ℝ) := {
    carrier := {x | Limited x}
    zero_mem' := Limited.zero
    add_mem' := fun hx hy => Limited.add hx hy
    smul_mem' := fun r _ hx => (emb r).mul hx
  }
  let T : Submodule ℝ (★ ℝ) := {
    carrier := {x | Tiny x}
    zero_mem' := Tiny.zero
    add_mem' := fun hx hy => Tiny.add hx hy
    smul_mem' := fun r _ hx => (emb r).mul_tiny hx
  }
  have lim (x : L) : Limited (x:★ ℝ) := x.property
  let d : L →ₗ[ℝ] T := {
    toFun := fun x => ⟨x.val - realEmbed (st x.val),
      (st_eq_iff_tiny_sub (lim x) (emb _)).mp (st_map_real ..).symm⟩
    map_add' := by
      intro x y
      ext
      simp only [Submodule.coe_add,(lim x).st_add (lim y),map_add]
      ring
    map_smul' := by
      intro r x
      ext
      simp [act,(emb r).st_mul (lim x),mul_sub]
  }
  obtain ⟨g,h⟩ := d.exists_extend
  let f := LinearMap.id - T.subtype.comp g
  refine ⟨f.toAddMonoidHom,?_,?_,fun r x => f.map_smul r x⟩
  · intro x
    change Tiny (x - (x - (g x).val))
    rw [sub_sub_cancel]
    exact (g x).property
  · intro x hx
    have e : g x = d ⟨x,hx⟩ := LinearMap.congr_fun h ⟨x,hx⟩
    change x - (g x).val = _
    rw [e]
    exact sub_sub_cancel _ _

/-- FaithfulTensor off a tiny additive error. -/
def trim : ★ ℝ →+ ★ ℝ := exists_trim.choose

variable {x y : ★ ℝ}

lemma tiny_sub_trim (x : ★ ℝ) : Tiny (x - trim x) := exists_trim.choose_spec.1 x
lemma trim_of_limited (h : Limited x) : trim x = realEmbed (st x) :=
  exists_trim.choose_spec.2.1 x h
lemma trim_real_mul (r : ℝ) (x : ★ ℝ) : trim (realEmbed r * x) = realEmbed r * trim x :=
  exists_trim.choose_spec.2.2 r x

@[simp] lemma trim_real (r : ℝ) : trim (realEmbed r) = realEmbed r := by
  rw [trim_of_limited (Limited.map_real ..),st_map_real]

lemma trim_zero_iff : trim x = 0 ↔ Tiny x := by
  constructor
  · intro h
    simpa [h] using tiny_sub_trim x
  · intro h
    rw [trim_of_limited h.limited,h.st_zero,map_zero]

lemma trim_eq : trim x = trim y ↔ Tiny (x - y) := by
  rw [← trim_zero_iff,map_sub,sub_eq_zero]

@[simp] lemma trim_trim (x : ★ ℝ) : trim (trim x) = trim x :=
  (trim_eq.mpr (tiny_sub_trim x)).symm

@[simp] lemma limited_trim : Limited (trim x) ↔ Limited x :=
  ⟨fun h => by simpa using (tiny_sub_trim x).limited.add h,
    fun h => by simpa using h.sub (tiny_sub_trim x).limited⟩

lemma trim_pos (h : 0 ≤ x) (t : ¬ Tiny x) : 0 < trim x := by
  simpa using (tiny_sub_trim x).lt_of_not_tiny t h

open Classical in
lemma trim_nonneg (h : 0 ≤ x) : 0 ≤ trim x :=
  if t : Tiny x then (trim_zero_iff.mpr t).ge else (trim_pos h t).le

@[gcongr] lemma trim_mono : Monotone (trim : ★ ℝ → ★ ℝ) :=
  fun _ _ h => sub_nonneg.mp (by rw [← map_sub]; exact trim_nonneg (sub_nonneg.mpr h))

@[simp] lemma trim_one : trim 1 = 1 := by simpa using trim_real 1
@[simp] lemma trim_natCast (n : ℕ) : trim n = n := by simpa using trim_real n
@[simp] lemma trim_intCast (z : ℤ) : trim z = z := by simpa using trim_real z
@[simp] lemma trim_ratCast (q : ℚ) : trim q = q := by simpa using trim_real q

@[simp] lemma trim_ofNat (n : ℕ) [n.AtLeastTwo] : trim ofNat(n) = ofNat(n) := trim_natCast n

lemma trim_mul (hx : Limited x) (hy : Limited y) : trim (x*y) = trim x * trim y := by
  rw [trim_of_limited (hx.mul hy),trim_of_limited hx,trim_of_limited hy,hx.st_mul hy,map_mul]

lemma trim_max (x y : ★ ℝ) : trim (max x y) = max (trim x) (trim y) := trim_mono.map_max
lemma trim_min (x y : ★ ℝ) : trim (min x y) = min (trim x) (trim y) := trim_mono.map_min
lemma trim_abs (x : ★ ℝ) : trim |x| = |trim x| := by rw [abs_eq_max_neg,trim_max,map_neg,abs_eq_max_neg]

@[expose] def zoom (ρ : ★ ℝ) : ★ ℝ →+ ★ ℝ where
  toFun x := trim (x / ρ)
  map_zero' := by simp
  map_add' x y := by rw [add_div,map_add]

variable {ρ : ★ ℝ}

lemma zoom_apply (ρ x : ★ ℝ) : zoom ρ x = trim (x / ρ) := rfl

@[simp] lemma trim_zoom (ρ x : ★ ℝ) : trim (zoom ρ x) = zoom ρ x := trim_trim _

lemma zoom_zero_iff : zoom ρ x = 0 ↔ Tiny (x / ρ) := trim_zero_iff

lemma zoom_mono (hρ : 0 ≤ ρ) : Monotone (zoom ρ) :=
  fun _ _ h => trim_mono (div_le_div_of_nonneg_right h hρ)

lemma zoom_nonneg (hρ : 0 ≤ ρ) (hx : 0 ≤ x) : 0 ≤ zoom ρ x :=
  trim_nonneg (div_nonneg hx hρ)

lemma zoom_self (hρ : ρ ≠ 0) : zoom ρ ρ = 1 := by rw [zoom_apply,div_self hρ,trim_one]
lemma zoom_small (hρ : Huge ρ) (hx : Limited x) : zoom ρ x = 0 :=
  zoom_zero_iff.mpr (hx.div_huge hρ)

end OAI.AlgebraicGeometry.ZilberPink.Grid
