module

public import OAI.NumberTheory.Langlands.AG.PerfectionFlat
public import Mathlib.Algebra.GCDMonoid.Basic

/-! Perfection preserves GCD domains. -/

open CategoryTheory Filter Function

namespace OAI.NumberTheory.Langlands.AG
namespace PerfGCD
open Space

private lemma pow_gcd {R : Type} [CommMonoidWithZero R] [GCDMonoid R]
    {x y z : R} {n : ℕ} (hx : z ∣ x^n) (hy : z ∣ y^n) : z ∣ gcd x y ^ n := by
  obtain ⟨u,v,a,b,h⟩ := extract_gcd x y
  rw [a,mul_pow] at hx
  rw [b,mul_pow] at hy
  apply dvd_gcd hx hy |>.trans
  apply (gcd_mul_left' _ _ _).dvd.trans
  have k : IsUnit (gcd u (v^n)) :=
    isUnit_of_dvd_unit gcd_pow_right_dvd_pow_gcd (h.pow n)
  have l : IsUnit (gcd (u^n) (v^n)) :=
    isUnit_of_dvd_unit gcd_pow_left_dvd_pow_gcd (k.pow n)
  simpa using mul_dvd_mul (dvd_refl (gcd x y ^ n)) (isUnit_iff_dvd_one.mp l)

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {A B : CommAlgCat.{0} k} [IsDomain A] [PerfectRing B p]

variable {f : A ⟶ B} (h : PerfectEquiv p (Spec.map f))
include h

omit [PerfectRing B p] in
private lemma inj : Injective f.hom := by
  let q : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  obtain ⟨z,e⟩ := (ptSpec A).surjective q
  obtain ⟨y,rfl⟩ := h.isHomeomorph.surjective z
  rw [ptSpec_ptMap] at e
  apply (injective_iff_map_eq_zero f.hom).mpr
  intro x hx
  change x ∈ q.asIdeal
  rw [← e]
  exact show f.hom x ∈ (ptSpec B y).asIdeal from hx.symm ▸ Ideal.zero_mem _

omit h in
private lemma power (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing B p] (n : ℕ) :
    ∃ e : B ≃+* B, ∀ b, e b = b ^ (p ^ n) := by
  induction n with
  | zero => exact ⟨.refl _,by simp⟩
  | succ n ih =>
    obtain ⟨e,g⟩ := ih
    refine ⟨e.trans (pfrobEquiv B p),fun x => ?_⟩
    change pfrob B p (e x) = _
    rw [pfrob_apply,g,pow_succ,pow_mul]

omit [IsDomain A] in
private lemma lifts (x : B) :
    ∀ᶠ n : ℕ in atTop, ∃ a, f.hom a = x ^ (p ^ n) :=
  h.lift_power x

private lemma dom : IsDomain B := by
  have : Nontrivial B := (inj h).nontrivial
  have : NoZeroDivisors B := by
    constructor
    intro x y e
    obtain ⟨n,⟨a,A⟩,b,B'⟩ := ((lifts h x).and (lifts h y)).exists
    obtain ⟨g,c⟩ := power (B := B) p n
    rw [← c] at A B'
    have z : a*b = 0 := inj h (by rw [map_mul,A,B',← map_mul,e,map_zero,map_zero])
    rcases mul_eq_zero.mp z with rfl|rfl
    · exact .inl (g.injective (by rw [← A,map_zero,map_zero]))
    · exact .inr (g.injective (by rw [← B',map_zero,map_zero]))
  exact NoZeroDivisors.to_isDomain _

private lemma gcd_map [GCDMonoid A] {x y : A} {z : B}
    (hx : z ∣ f.hom x) (hy : z ∣ f.hom y) :
    z ∣ f.hom (gcd x y) := by
  obtain ⟨u,e⟩ := hx
  obtain ⟨v,r⟩ := hy
  obtain ⟨n,⟨Z,g⟩,⟨U,a⟩,V,b⟩ :=
    ((lifts h z).and ((lifts h u).and (lifts h v))).exists
  have X : x^(p^n) = Z*U := inj h (by rw [map_pow,e,mul_pow,map_mul,g,a])
  have Y : y^(p^n) = Z*V := inj h (by rw [map_pow,r,mul_pow,map_mul,g,b])
  have d := map_dvd f.hom (pow_gcd ⟨_,X⟩ ⟨_,Y⟩)
  obtain ⟨t,c⟩ := power (B := B) p n
  rwa [g,map_pow,← c,← c,map_dvd_iff] at d

public theorem of_perf [IsGCDMonoid A] : IsDomain B ∧ IsGCDMonoid B := by
  have := dom h
  obtain ⟨_⟩ := ‹IsGCDMonoid A›
  refine ⟨this,isGCDMonoid_iff_exists_gcd.mpr ⟨inferInstance,fun x y => ?_⟩⟩
  obtain ⟨n,⟨a,u⟩,b,v⟩ := ((lifts h x).and (lifts h y)).exists
  obtain ⟨t,c⟩ := power (B := B) p n
  rw [← c] at u v
  obtain ⟨z,e⟩ := t.surjective (f.hom (gcd a b))
  refine ⟨z,fun d => ?_⟩
  rw [← map_dvd_iff t (b := x), ← map_dvd_iff t (b := y),
    ← map_dvd_iff t (b := z),← u,← v,e]
  exact ⟨fun ⟨i,j⟩ => gcd_map h i j,fun i =>
    ⟨i.trans (map_dvd _ (gcd_dvd_left ..)),i.trans (map_dvd _ (gcd_dvd_right ..))⟩⟩

end PerfGCD
end OAI.NumberTheory.Langlands.AG
