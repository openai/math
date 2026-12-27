module

import Mathlib.Data.Nat.GCD.BigOperators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Lab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

attribute [-simp] End.one_def End.mul_def

/-- Exact sensor projection. -/
structure Projects (V : Subobject X) (f : X ⟶ X) : Prop where
  lands : f ≫ V.proj = 0
  fixes : V.arrow ≫ f = V.arrow

namespace Projects
variable {V : Subobject X} {f : X ⟶ X}

lemma factors (h : Projects V f) : V.Factors f := by
  rw [← Subobject.image_le_iff]
  simpa only [Subobject.kernel_proj] using Subobject.image_le_kernel_iff.mpr h.lands

lemma image (h : Projects V f) : imageSubobject f = V := by
  refine le_antisymm (Subobject.image_le_iff.mpr h.factors) ?_
  simpa only [h.fixes, Subobject.image_arrow] using imageSubobject_comp_le V.arrow f

lemma idem (h : Projects V f) : f ≫ f = f := by
  have fac : V.factorThru f h.factors ≫ V.arrow = f := by simp
  calc
    _ = (V.factorThru f h.factors ≫ V.arrow) ≫ f := by rw [fac]
    _ = _ := by rw [Category.assoc, h.fixes, fac]

end Projects

variable [LengthInf C]

private lemma erk_splice (V : Subobject Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk (f ≫ g) ≤ erk (V.arrow ≫ g) + erk (f ≫ V.proj) := by
  rw [erk_comp_eq_edefect, add_comm, erk_comp_eq_edefect, erk_comp_eq_edefect]
  rw [Subobject.image_arrow, Subobject.kernel_proj]
  exact edefect_triangle (imageSubobject f) V (kernelSubobject g)

variable {A Q : Type*} [Ring A] [Ring Q] {j : A →+* Q}

/-- Read integral arrows at one finite sensor with its target subobject. -/
structure Reading (j : A →+* Q) (X : C) where
  injective : Function.Injective j
  finite : elen X ≠ ⊤
  see : A →+* End X
  V : Subobject X

@[expose] def chart (j : A →+* Q) (d : ℕ+) : Chart Q :=
  ⟨j.range, d, d.2⟩

namespace Reading
variable (R : Reading j X) (d : ℕ+)

private def inv (_R : Reading j X) : Q → A := Function.invFun j
private lemma left (x : A) : R.inv (j x) = x := Function.leftInverse_invFun R.injective x

private abbrev op (x : A) : X ⟶ X := R.see x
private lemma op_add (x y : A) : R.op (x+y) = R.op x + R.op y := map_add R.see x y
private lemma op_neg (x : A) : R.op (-x) = - R.op x := map_neg R.see x
private lemma op_mul (x y : A) : R.op (x*y) = R.op y ≫ R.op x := map_mul R.see x y
private lemma op_nsmul (x : A) (n : ℕ) : R.op (n • x) = n • R.op x := map_nsmul R.see n x

section
include R
private lemma small_left (f : X ⟶ Y) : erk f ≠ ⊤ :=
  ne_top_of_le_ne_top R.finite (erk_le_elen_source f)
private lemma small_right (f : Y ⟶ X) : erk f ≠ ⊤ :=
  ne_top_of_le_ne_top R.finite (erk_le_elen_target f)
private lemma small (f : Y ⟶ X) (g : X ⟶ Z) : erk (f ≫ g) ≠ ⊤ :=
  ne_top_of_le_ne_top (R.small_right f) (erk_comp_le_left ..)

end
open Preadditive

private lemma erk_nsmul (f : Y ⟶ Z) (n : ℕ) : erk (n • f) ≤ erk f := by
  simpa only [comp_nsmul, Category.comp_id] using erk_comp_le_left f (n • 𝟙 Z)

private def gauge (a : Y ⟶ X) (b : X ⟶ Z) : Gauge (chart j d) where
  f x := (erk (a ≫ R.op (R.inv x) ≫ b)).toReal

  add := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [← map_add, R.left, R.left, R.left, op_add, add_comp, comp_add,
      ← ENNReal.toReal_add (R.small _ _) (R.small _ _)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨R.small _ _, R.small _ _⟩)
    exact erk_add_le ..
  neg := by
    rintro _ ⟨x,rfl⟩
    rw [← map_neg, R.left, R.left, op_neg, neg_comp, comp_neg, erk_neg]
  nsmul := by
    rintro n _ ⟨x,rfl⟩
    rw [← map_nsmul, R.left, R.left, op_nsmul, nsmul_comp, comp_nsmul]
    exact ENNReal.toReal_mono (R.small _ _) (erk_nsmul _ _)

private lemma eval (a : Y ⟶ X) (b : X ⟶ Z) (x : A) :
    (R.gauge d a b).f (j x) = (erk (a ≫ R.op x ≫ b)).toReal := by
  simp only [gauge, R.left]

/-- The test: `ρ` measures raw rank, `ξ` output leakage, `η`
rank on section inputs. -/
def test : Test (chart j d) where
  ρ := R.gauge d (𝟙 X) (𝟙 X)
  ξ := R.gauge d (𝟙 X) R.V.proj
  η := R.gauge d R.V.arrow (𝟙 X)
  ρmul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    simp only [← map_mul, eval, op_mul, Category.id_comp, Category.comp_id]
    exact ENNReal.toReal_mono (R.small_left _) (erk_comp_le_right ..)
  ξmul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    simp only [← map_mul, eval, op_mul, Category.id_comp, Category.assoc]
    exact ENNReal.toReal_mono (R.small_left _) (erk_comp_le_right ..)
  ηmul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    simp only [← map_mul, eval, op_mul, Category.comp_id, ← Category.assoc]
    exact ENNReal.toReal_mono (R.small_right _) (erk_comp_le_left ..)

  splice := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    simp only [← map_mul, eval, op_mul, Category.comp_id, Category.id_comp]
    rw [← ENNReal.toReal_add (R.small_right _) (R.small_left _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨R.small_right _, R.small_left _⟩)
      (erk_splice ..)

lemma rho (x : A) :
    (R.test d).ρ.f (j x) = (erk (R.see x)).toReal := by
  simp only [test, eval, Category.id_comp, Category.comp_id, op]

lemma xi (x : A) :
    (R.test d).ξ.f (j x) = (erk (R.see x ≫ R.V.proj)).toReal := by
  simp only [test, eval, Category.id_comp, op]

lemma eta (x : A) :
    (R.test d).η.f (j x) = (erk (R.V.arrow ≫ R.see x)).toReal := by
  simp only [test, eval, Category.comp_id, op]

lemma proj_le {x : Q} (hx : x ∈ (chart j d).A) :
    (R.test d).ξ.f x ≤ (R.test d).ρ.f x := by
  obtain ⟨y,rfl⟩ := hx
  rw [rho, xi]
  exact ENNReal.toReal_mono (R.small_left _) (erk_comp_le_left ..)

lemma sub_le {x : Q} (hx : x ∈ (chart j d).A) :
    (R.test d).η.f x ≤ (R.test d).ρ.f x := by
  obtain ⟨y,rfl⟩ := hx
  rw [rho, eta]
  exact ENNReal.toReal_mono (R.small_left _) (erk_comp_le_right ..)

variable [Algebra ℚ Q]

private lemma nonpos_iff {x : ℝ≥0∞} (h : x ≠ ⊤) : x.toReal ≤ 0 ↔ x = 0 := by
  constructor
  · intro a
    exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm a ENNReal.toReal_nonneg)).resolve_right h
  · rintro rfl; simp

lemma pass_iff (x : A) :
    (R.test d).Pass 0 (j x) 1 0 ↔ Projects R.V (R.see x) := by
  have h₁ : (R.test d).ξ.Bound 0 (j x) 0 ↔ R.see x ≫ R.V.proj = 0 := by
    rw [Gauge.bound_zero_iff, and_iff_right ⟨x,rfl⟩, xi,
      nonpos_iff (R.small_left _), erk_eq_zero]

  have h₂ : (R.test d).η.Bound 0 (j x - 1) 0 ↔ R.V.arrow ≫ R.see x = R.V.arrow := by
    rw [← j.map_one, ← map_sub, Gauge.bound_zero_iff, and_iff_right ⟨_,rfl⟩, eta,
      nonpos_iff (R.small_right _), erk_eq_zero, map_sub, map_one]
    change (R.V.arrow ≫ (R.op x - 𝟙 X) = 0) ↔ _
    rw [comp_sub, Category.comp_id, sub_eq_zero]
  exact ⟨fun h => ⟨h₁.mp h.proj, h₂.mp h.at_sub⟩, fun h => ⟨h₁.mpr h.lands, h₂.mpr h.fixes⟩⟩

lemma pass_scaled {x : Q} {a : ℕ} {ε : ℝ} (y : A)
    (eqn : (chart j d).dil a x = j y)
    (low : (erk (R.see y ≫ R.V.proj)).toReal ≤ ε)
    (high : (erk (R.V.arrow ≫ R.see (y - (d.val^a) • 1))).toReal ≤ ε) :
    (R.test d).Pass a x 1 ε := by
  have eqn' : (chart j d).dil a (x-1) = j (y - (d.val^a) • 1) := by
    rw [Chart.dil_sub, eqn, Chart.dil_nat, map_sub, map_nsmul, map_one]
    rfl
  constructor
  · refine ⟨⟨_, eqn.symm⟩, ?_⟩
    rwa [eqn, xi]
  · refine ⟨⟨_, eqn'.symm⟩, ?_⟩
    rwa [eqn', eta]

end Reading

/-! ## Lab from the denominator gauge

Using the formula for raw rank after reduction in terms of a denominator,
the "residue", "strip", and "clear" estimates in the lab are particularly
simple — just arithmetic on the denominator. No categorical transport of
tests across exponents is needed.
-/

variable [Algebra ℚ Q]

/-- Denominator gauge on a ring with integral subring. -/
structure Plastic (j : A →+* Q) extends Rk Q where
  nonneg : ∀ x, 0 ≤ r x
  faithful : ∀ {x}, r x ≤ 0 → x = 0
  D : Q → ℝ
  dadd : ∀ x y, D (x+y) ≤ D x + D y
  dz : ∀ (z : ℤ) (x), D (z • x) ≤ D x
  integral : ∀ x, x ∈ j.range ↔ D x ≤ 0
  bound : ∀ {n : ℕ}, 0 < n → ∀ {x}, x ∈ j.range →
    D ((n:ℚ)⁻¹ • x) ≤ Real.log n * r x

namespace Plastic
variable (P : Plastic j) (d : ℕ+)

private lemma split {m n : ℕ} (mn : m.Coprime n) (x : Q) :
    P.D x ≤ P.D (m • x) + P.D (n • x) := by
  obtain ⟨u, v, eqn⟩ := mn.isCoprime
  have e : u • (m • x) + v • (n • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℤ m, ← Nat.cast_smul_eq_nsmul ℤ n,
      ← mul_smul, ← mul_smul, ← add_smul, eqn, one_smul]
  exact (congrArg P.D e.symm).le.trans ((P.dadd ..).trans (add_le_add (P.dz ..) (P.dz ..)))

private abbrev part (n : ℕ) (x : Q) : Q := (n:ℚ)⁻¹ • x

private lemma part_mul (m n : ℕ) (x : Q) (hm : 0 < m) :
    m • part (m*n) x = part n x := by
  rw [part, part, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Nat.cast_mul,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma crt (w : Nat.Primes → ℕ) {x : Q} (hx : x ∈ j.range)
    (S : Finset Nat.Primes) :
    P.D (part (∏ p ∈ S, (p:ℕ)^w p) x) ≤ ∑ p ∈ S, P.D (part ((p:ℕ)^w p) x) := by
  induction S using Finset.induction with
  | empty => simpa [part] using (P.integral x).mp hx
  | @insert p S h ih =>
    let n := ∏ q ∈ S, (q:ℕ)^w q
    have nn : 0 < n := Finset.prod_pos fun q _ => pow_pos q.2.pos _
    let m := (p:ℕ)^w p
    have mm : 0 < m := pow_pos p.2.pos _
    have hm : (p:ℕ).Coprime n := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun q hq => ((Nat.coprime_primes p.2 q.2).mpr (by
        intro e; exact h ((Subtype.ext e) ▸ hq))).pow_right _
    rw [Finset.prod_insert h, Finset.sum_insert h]
    refine (P.split (show n.Coprime m from (hm.pow_left _).symm) _).trans ?_
    rw [part_mul _ _ _ mm, mul_comm m, part_mul _ _ _ nn]
    exact add_le_add le_rfl ih

private lemma strip (p : Nat.Primes) (m a : ℕ) {x : Q} (hx : x ∈ j.range) :
    P.D (part ((p:ℕ)^m) x) ≤
      P.D (part ((p:ℕ)^(m+offset d a p)) ((chart j d).dil a x)) := by
  let M := (d.val / (p:ℕ) ^ d.val.factorization p)^a
  have fac : (p:ℕ) ^ offset d a p * M = d.val ^ a := by
    rw [offset, mul_comm a, pow_mul]
    dsimp only [M]
    rw [← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
  have cop : ((p:ℕ)^m).Coprime M := (Nat.coprime_ordCompl p.2 d.2.ne').pow m a
  have eq₁ : ((p:ℕ)^m) • part ((p:ℕ)^m) x = x := by
    simpa [part] using part_mul _ 1 x (pow_pos p.2.pos m)
  have eq₂ : part ((p:ℕ)^(m+offset d a p)) ((chart j d).dil a x) =
      M • part ((p:ℕ)^m) x := by
    rw [Chart.dil_nat]
    change part _ ((d.val ^ a) • x) = _
    rw [← fac, add_comm, pow_add, mul_comm _ M]
    calc
      _ = (M * _) • part (_ * _) x := smul_comm _ _ _
      _ = _ := by rw [mul_smul, part_mul _ _ _ (pow_pos p.2.pos _)]
  refine (P.split cop _).trans ?_
  rw [eq₁, eq₂]
  exact add_le_of_nonpos_left ((P.integral _).mp hx)

private lemma prod_offset (a : ℕ) :
    ∏ p ∈ bad d, (p:ℕ) ^ offset d a p = d.val ^ a := by
  simp only [bad, offset, mul_comm a, pow_mul, Finset.prod_pow]
  have filter : ∀ p ∈ d.val.primeFactors, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp hp).1
  erw [Finset.prod_subtype_eq_prod_filter (fun p : ℕ => p ^ d.val.factorization p),
    Finset.filter_true_of_mem filter, ← Nat.prod_primeFactors_pow_factorization d.2.ne']
  rfl

private lemma residue {m b c : ℕ} {x : Q} (hm : 0 < m) (hx : x ∈ j.range)
    (h : b ≡ c [MOD m]) : P.D (part m (b • x - c • x)) ≤ 0 := by
  obtain ⟨z, eqn⟩ := (Nat.modEq_iff_dvd.mp h.symm)
  have hz : b • x - c • x = m • z • x := by
    simpa only [sub_smul, mul_smul, natCast_zsmul]
      using congrArg (fun a : ℤ => a • x) eqn
  rw [hz, part, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
  exact (P.dz _ _).trans ((P.integral _).mp hx)

variable {X : Nat.Primes → ℕ → C}
variable (R : ∀ p m, Reading j (X p m))

/-- The formula for raw rank after reduction, in terms of denominator. -/
@[expose] def Formula : Prop := ∀ (p : Nat.Primes) (m : ℕ) (x : A),
  (erk ((R p m).see x)).toReal = P.D ((((p:ℕ)^m:ℕ):ℚ)⁻¹ • j x)

private lemma compute (h : P.Formula R) (p : Nat.Primes) (m : ℕ)
    {x : Q} (hx : x ∈ (chart j d).A) :
    ((R p m).test d).ρ.f x = P.D (part ((p:ℕ)^m) x) := by
  obtain ⟨_,rfl⟩ := hx
  rw [Reading.rho]
  exact h ..

@[expose] def lab (h : P.Formula R) (f : Flag Q) : Lab Q where
  toRk := P.toRk
  nonneg := P.nonneg
  faithful := P.faithful
  toChart := chart j d
  toFlag := f
  test p m := (R p m).test d
  den := {P.D}
  den_add := by rintro _ rfl; exact P.dadd
  den_integral x := by simpa only [Set.mem_singleton_iff, forall_eq] using! P.integral x
  proj_le p m := (R p m).proj_le d
  sub_le p m := (R p m).sub_le d
  rank_bound p m x hx := by
    rw [P.compute d R h p m hx]
    exact (P.bound (pow_pos p.2.pos m) hx).trans_eq (by rw [Nat.cast_pow, Real.log_pow])

  residue p m x b c hx he := by
    rw [P.compute d R h p m ((chart j d).A.sub_mem (nsmul_mem hx b) (nsmul_mem hx c))]
    exact P.residue (pow_pos p.2.pos m) hx he
  strip p m a x hx := by
    have hx' : (chart j d).Clears a x :=
      ((chart j d).zero_clears x |>.mpr hx).mono (by omega)
    rw [P.compute d R h p m hx, P.compute d R h p _ hx']
    exact P.strip d p m a hx
  den_clear := by
    rintro _ rfl a x hx
    apply le_trans _ (Finset.sum_le_sum fun p _ => (P.compute d R h p _ hx).ge)
    have hh := P.crt (offset d a) hx (bad d)
    have eqn : part (d.val ^ a) ((chart j d).dil a x) = x := by
      rw [part, Chart.dil_nat]
      change _ • (d.val ^ a) • x = x
      rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
      exact Nat.cast_ne_zero.mpr (pow_pos d.2 a).ne'
    rw [prod_offset d a, eqn] at hh
    exact hh

end Plastic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
