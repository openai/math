module

public import OAI.NumberTheory.Langlands.BallMap
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.ArithmeticGeometry.Langlands.PadicAlg
import OAI.NumberTheory.Langlands.ValuationFraction
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Extending maps of rings of integers across completion

Used for p-adic comparison coefficients.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open ArithmeticGeometry.Langlands NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

public abbrev Inte (p : ℕ) [Fact p.Prime] : Type := unitBall (QpBar p)
public abbrev IntC (p : ℕ) [Fact p.Prime] : Type := unitBall (Cp p)
public abbrev inc (p : ℕ) [Fact p.Prime] := algebraMap (Inte p) (IntC p)

public lemma inc_norm (x : Inte p) : ‖inc p x‖ = ‖x‖ :=
  norm_algebraMap' (Cp p) x.val

public lemma inc_dvd (a b : Inte p) : inc p a ∣ inc p b ↔ a ∣ b := by
  simp only [unitBall.dvd_iff_norm_le, inc_norm]

public lemma inc_approx (x : IntC p) (a : Inte p) (ha : a ≠ 0) :
    ∃ y, inc p a ∣ x - inc p y := by
  obtain ⟨y,hy⟩ := (Cp.denseRange p).exists_dist_lt x.val (norm_pos_iff.mpr ha)
  rw [dist_eq_norm] at hy
  have hyn : ‖y‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp p)]
    let z := algebraMap _ (Cp p) y
    change ‖z‖ ≤ 1
    rw [← sub_sub_cancel x.val z, sub_eq_add_neg x.val]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le x.property ?_)
    simpa only [norm_neg] using hy.le.trans a.property
  refine ⟨⟨y,hyn⟩, ?_⟩
  rw [unitBall.dvd_iff_norm_le, inc_norm]
  exact hy.le

variable {T : Type} [CommRing T]

public lemma inc_ext (hp : IsNilpotent (p : T))
    (f g : IntC p →+* T) (h : ∀ y, f (inc p y) = g (inc p y)) : f = g := by
  obtain ⟨n,hn⟩ := hp
  ext x
  obtain ⟨y,d⟩ := inc_approx x (p^n) (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have k (u : IntC p →+* T) : u x = u (inc p y) := by
    apply sub_eq_zero.mp
    simpa [hn] using map_dvd u d
  rw [k f, k g, h]

public lemma inc_lift (hp : IsNilpotent (p : T))
    (f : Inte p →+* T) :
    ∃ g : IntC p →+* T, ∀ y, g (inc p y) = f y := by
  obtain ⟨n,hn⟩ := hp
  let a := (p : Inte p)^n
  have ha : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let m := Ideal.Quotient.mk (Ideal.span {inc p a})
  let i := m.comp (inc p)
  have si : Function.Surjective i := by
    intro b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨y,d⟩ := inc_approx x _ ha
    exact ⟨y, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr d)).symm⟩
  have k : RingHom.ker i ≤ RingHom.ker f := by
    intro x hx
    have d : a ∣ x :=
      (inc_dvd ..).mp (Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hx))
    rw [RingHom.mem_ker]
    simpa [a,hn] using map_dvd f d
  exact ⟨(RingHom.liftOfSurjective i si ⟨f,k⟩).comp m,
    fun y => RingHom.liftOfSurjective_comp_apply ..⟩

/-- Coefficient map into the valuation ring of the algebraic closure. -/
public def coeff (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Inte p :=
  ((algebraMap ℚ_[p] (QpBar p)).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict
    (unitBall _) (fun x => by
      rw [mem_unitBall, RingHom.comp_apply, norm_algebraMap']
      exact x.property)

public lemma coe_coeff (x : ℤ_[p]) :
    (coeff p x).val = algebraMap ℚ_[p] (QpBar p) x :=
  PadicAlg.coe_hom (coeff p) x

public lemma nil_ext (hp : IsNilpotent (p : T)) (f g : ℤ_[p] →+* T) : f = g := by
  obtain ⟨n,hn⟩ := hp
  refine RingHom.ext fun x => ?_
  have h (u : ℤ_[p] →+* T) : u x = x.appr n := by
    simpa [hn, sub_eq_zero] using map_dvd u (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x))
  rw [h, h]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
