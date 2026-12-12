module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.DifferentialCore
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Representability of formal power series

We use the saturation (`sheen`) of the differential-finite core,
so as to permit e.g. division-by-X whenever applicable.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function PowerSeries

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

variable [IsDomain R]

def sheen : Subalgebra K R where
  carrier := {x | ∃ a ∈ d.spin, a ≠ 0 ∧ a * x ∈ d.spin}
  add_mem' := by
    rintro x y ⟨a, ha, na, hx⟩ ⟨b, hb, nb, hy⟩
    exact ⟨_, d.spin.mul_mem ha hb, mul_ne_zero na nb, by
      rw [show a*b*(x+y) = b*(a*x) + a*(b*y) by ring]
      exact d.spin.add_mem (d.spin.mul_mem hb hx) (d.spin.mul_mem ha hy)⟩
  mul_mem' := by
    rintro x y ⟨a, ha, na, hx⟩ ⟨b, hb, nb, hy⟩
    exact ⟨_, d.spin.mul_mem ha hb, mul_ne_zero na nb, by
      rw [mul_mul_mul_comm]; exact d.spin.mul_mem hx hy⟩
  algebraMap_mem' := fun k => ⟨_, d.spin.one_mem, one_ne_zero, by simp⟩

lemma le_sheen : d.spin ≤ d.sheen :=
  fun _ h => ⟨_, d.spin.one_mem, one_ne_zero, by rwa [one_mul]⟩

lemma sheen_s : d.s ∈ d.sheen := d.le_sheen d.spin_s

lemma sheen_sat {a x} (h : a ∈ d.sheen) (ha : a ≠ 0)
    (j : a * x ∈ d.sheen) : x ∈ d.sheen := by
  obtain ⟨b, hb, nb, ba⟩ := h
  obtain ⟨c, hc, nc, m⟩ := j
  exact ⟨_, d.spin.mul_mem ba hc, mul_ne_zero (mul_ne_zero nb ha) nc, by
    rw [show b*a*c*x = b*(c*(a*x)) by ring]
    exact d.spin.mul_mem hb m⟩

lemma sheen_D {x} (h : x ∈ d.sheen) : d.D x ∈ d.sheen := by
  obtain ⟨a, ha, na, hx⟩ := h
  refine d.sheen_sat (d.le_sheen ha) na ?_
  have m : x ∈ d.sheen := ⟨a, ha, na, hx⟩
  have da := d.spin_D hx
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at da
  simpa using d.sheen.sub_mem (d.le_sheen da)
    (d.sheen.mul_mem m (d.le_sheen (d.spin_D ha)))

variable [CharZero L]

lemma sheen_faithful {x} (h : x ∈ d.sheen) (e : d.ts x = 0) : x = 0 := by
  obtain ⟨a, ha, na, hx⟩ := h
  exact (mul_eq_zero.mp (d.spin_faithful hx (by rw [map_mul, e, mul_zero]))).resolve_left na

structure Rep (f : K⟦X⟧) (x : R) : Prop where
  mem : x ∈ d.sheen
  ts : d.ts x = map d.σ f

lemma rep_zero : d.Rep 0 0 := ⟨d.sheen.zero_mem, by simp⟩
lemma rep_one : d.Rep 1 1 := ⟨d.sheen.one_mem, by simp⟩
lemma rep_X : d.Rep X d.s := ⟨d.sheen_s, by simp⟩
lemma rep_C (k : K) : d.Rep (C k) (algebraMap K R k) :=
  ⟨d.sheen.algebraMap_mem _, by rw [ts_base, map_C]⟩

section Rep

variable {d} {f g : K⟦X⟧} {x y : R}

lemma Rep.add (h : d.Rep f x) (j : d.Rep g y) : d.Rep (f+g) (x+y) :=
  ⟨d.sheen.add_mem h.mem j.mem, by simp [h.ts, j.ts]⟩

lemma Rep.mul (h : d.Rep f x) (j : d.Rep g y) : d.Rep (f*g) (x*y) :=
  ⟨d.sheen.mul_mem h.mem j.mem, by simp [h.ts, j.ts]⟩

lemma Rep.unique (h : d.Rep f x) (j : d.Rep f y) : x = y :=
  sub_eq_zero.mp (d.sheen_faithful (d.sheen.sub_mem h.mem j.mem)
    (by simp [h.ts, j.ts]))

lemma Rep.const (h : d.Rep f x) : d.ev x = d.σ (constantCoeff f) := by
  rw [← const_ts, h.ts]
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]

omit [CharZero L] in
lemma derivative_map (u : K →+* L) (f : K⟦X⟧) :
    derivative (R := L) (map u f) = map u (derivative (R := K) f) := by
  ext
  simp [coeff_derivative]

lemma Rep.D (h : d.Rep f x) : d.Rep (derivative (R := K) f) (d.D x) :=
  ⟨d.sheen_D h.mem, by rw [ts_D, h.ts, derivative_map]⟩

lemma Rep.unit (h : d.Rep f x) (hne : constantCoeff f ≠ 0) : IsUnit x :=
  d.unit_base h.const hne

lemma Rep.ne (h : d.Rep f x) (hn : f ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply hn
  apply map_injective _ d.σ.injective
  rw [← h.ts, map_zero, map_zero]

lemma Rep.sat (h : d.Rep f x) (hn : f ≠ 0) (j : d.Rep (f*g) (x*y)) : d.Rep g y := by
  refine ⟨d.sheen_sat h.mem (h.ne hn) j.mem, ?_⟩
  apply mul_left_cancel₀ (show map d.σ f ≠ 0 from
    (map_injective _ d.σ.injective).ne hn |>.trans_eq (map_zero _))
  rw [← map_mul, ← h.ts, ← map_mul, j.ts]

end Rep

def shelf : Subalgebra K K⟦X⟧ where
  carrier := {f | ∃ x, d.Rep f x}
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,j⟩; exact ⟨_, h.add j⟩
  mul_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,j⟩; exact ⟨_, h.mul j⟩
  algebraMap_mem' := fun k => ⟨_, d.rep_C k⟩

lemma shelf_mem {f} : f ∈ d.shelf ↔ ∃ x, d.Rep f x := Iff.rfl
lemma shelf_X : X ∈ d.shelf := ⟨_, d.rep_X⟩

lemma shelf_D {f} (h : f ∈ d.shelf) : derivative (R := K) f ∈ d.shelf := by
  obtain ⟨_, h⟩ := h; exact ⟨_, h.D⟩

lemma shelf_shift {f} (h : X*f ∈ d.shelf) : f ∈ d.shelf := by
  obtain ⟨x, h⟩ := h
  obtain ⟨y, rfl⟩ := d.dvd (f := x) (by rw [h.const]; simp)
  exact ⟨_, d.rep_X.sat X_ne_zero h⟩

lemma shelf_shift_pow {n : ℕ} {f} (h : X^n*f ∈ d.shelf) : f ∈ d.shelf := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (d.shelf_shift h)

lemma shelf_unit {f} (h : f ∈ d.shelf) (hn : constantCoeff f ≠ 0) :
    ∃ g ∈ d.shelf, f*g = 1 := by
  obtain ⟨x, h⟩ := h
  obtain ⟨g,e⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)).exists_right_inv
  obtain ⟨y,ey⟩ := (h.unit hn).exists_right_inv
  have hf : f ≠ 0 := by rintro rfl; simp at hn
  exact ⟨g, ⟨y, h.sat hf (by rw [e,ey]; exact d.rep_one)⟩, e⟩

def runFun (f : d.shelf) : R := (d.shelf_mem.mp f.2).choose

lemma runFun_spec (f : d.shelf) : d.Rep f (d.runFun f) :=
  (d.shelf_mem.mp f.2).choose_spec

def run : d.shelf →ₐ[K] R where
  toFun := d.runFun
  map_zero' := (d.runFun_spec 0).unique d.rep_zero
  map_one' := (d.runFun_spec 1).unique d.rep_one
  map_add' a b := (d.runFun_spec (a+b)).unique ((d.runFun_spec a).add (d.runFun_spec b))
  map_mul' a b := (d.runFun_spec (a*b)).unique ((d.runFun_spec a).mul (d.runFun_spec b))
  commutes' k := (d.runFun_spec _).unique (d.rep_C k)

lemma run_spec (f : d.shelf) : d.Rep f (d.run f) := d.runFun_spec f

lemma run_X : d.run ⟨_, d.shelf_X⟩ = d.s := (d.run_spec _).unique d.rep_X

lemma run_ev (f : d.shelf) :
    d.ev (d.run f) = d.σ (constantCoeff f.val) := (d.run_spec f).const

lemma run_D (f : d.shelf) :
    d.D (d.run f) = d.run ⟨_, d.shelf_D f.2⟩ :=
  (d.run_spec f).D.unique (d.run_spec ⟨_, d.shelf_D f.2⟩)

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
