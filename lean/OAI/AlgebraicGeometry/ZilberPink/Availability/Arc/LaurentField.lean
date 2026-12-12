module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Series
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic

/-!
# The subfield of representable Laurent series

Actually the fraction field of representable power series.
Has a formal and, per sample point, numerical view.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function PowerSeries

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

open scoped LaurentSeries

variable [IsDomain R] [CharZero L]

def ex : d.shelf := ⟨_, d.shelf_X⟩

def includePS : d.shelf →+* K⟦X⟧ := d.shelf.val.toRingHom

lemma shelf_factor {f : d.shelf} (h : f ≠ 0) :
    ∃ n : ℕ, ∃ y : d.shelf, IsUnit y ∧ f = d.ex ^ n * y := by
  have e := X_pow_order_mul_divXPowOrder (f := f.val)
  have hy := d.shelf_shift_pow (by rw [e]; exact f.property :
    X ^ (PowerSeries.order f.val).toNat * divXPowOrder f.val ∈ d.shelf)
  refine ⟨_, ⟨_, hy⟩, ?_, Subtype.ext e.symm⟩
  have hn : f.val ≠ 0 := fun hn => h (Subtype.ext hn)
  obtain ⟨z,hz,eq⟩ := d.shelf_unit hy
    (isUnit_iff_constantCoeff.mp (PowerSeries.isUnit_divided_by_X_pow_order hn)).ne_zero
  exact isUnit_iff_exists_inv.mpr ⟨⟨z,hz⟩, Subtype.ext eq⟩

lemma dvd_total (a b : d.shelf) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨n,x,hx,rfl⟩ := d.shelf_factor ha
  obtain ⟨m,y,hy,rfl⟩ := d.shelf_factor hb
  rcases le_total n m with h | h
  · exact .inl (mul_dvd_mul (pow_dvd_pow _ h) (hx.dvd))
  · exact .inr (mul_dvd_mul (pow_dvd_pow _ h) (hy.dvd))

abbrev Frac := FractionRing d.shelf
abbrev inj : d.shelf →+* d.Frac := algebraMap _ _
def base : K →+* d.Frac := d.inj.comp (algebraMap K d.shelf)

def formal : d.Frac →+* K⸨X⸩ :=
  IsFractionRing.lift (g := (algebraMap _ _).comp d.includePS)
    ((IsFractionRing.injective K⟦X⟧ K⸨X⸩).comp Subtype.val_injective)

lemma formal_inj (f : d.shelf) :
    d.formal (d.inj f) = algebraMap K⟦X⟧ K⸨X⸩ f.val := IsFractionRing.lift_algebraMap ..

lemma formal_base (k : K) : d.formal (d.base k) = algebraMap K K⸨X⸩ k := by
  rw [base, RingHom.comp_apply, formal_inj]
  exact PowerSeries.coe_C k

lemma clear (f : d.Frac) :
    ∃ n : ℕ, ∃ a : d.shelf, d.inj d.ex ^ n * f = d.inj a := by
  obtain ⟨⟨a,b⟩, eq⟩ := IsLocalization.surj (nonZeroDivisors d.shelf) f
  change f * d.inj b.val = d.inj a at eq
  obtain ⟨n,y,h,ey⟩ := d.shelf_factor (nonZeroDivisors.ne_zero b.2)
  obtain ⟨z,hz⟩ := h.exists_right_inv
  refine ⟨n, a*z, ?_⟩
  rw [map_mul, ← eq, ey, mul_assoc, ← map_mul, mul_assoc, hz, mul_one,
    map_pow, mul_comm]

structure Probe where
  atPoint : R →+* L
  fixed (k : K) : atPoint (algebraMap K R k) = d.σ k
  regular : atPoint d.s ≠ 0

namespace Probe

variable {d} (p : d.Probe)

def evalRing : d.shelf →+* L := p.atPoint.comp d.run.toRingHom

lemma injective : Injective p.evalRing := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hn
  obtain ⟨n,y,h,rfl⟩ := d.shelf_factor hn
  rw [map_mul, map_pow] at hf
  have ne : p.evalRing d.ex ≠ 0 := by
    change p.atPoint (d.run ⟨_, d.shelf_X⟩) ≠ 0
    rw [run_X]; exact p.regular
  exact mul_ne_zero (pow_ne_zero n ne) (h.map p.evalRing).ne_zero hf

def eval : d.Frac →+* L := IsFractionRing.lift p.injective

lemma eval_inj (f : d.shelf) : p.eval (d.inj f) = p.atPoint (d.run f) :=
  IsFractionRing.lift_algebraMap ..

lemma eval_ex : p.eval (d.inj d.ex) = p.atPoint d.s := by
  rw [eval_inj, ex, run_X]

lemma eval_base (k : K) : p.eval (d.base k) = d.σ k := by
  rw [base, RingHom.comp_apply, eval_inj, AlgHom.commutes, fixed]

end Probe
end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
