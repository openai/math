module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Ops
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.GWDefs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar


@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Function
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open Crystal

variable {A B : Type} {C : Type*} [CommRing A] [CommRing B] [CommRing C] {p : ℕ}

/-! p-adic density -/

def Dense (p : ℕ) (i : A →+* B) :=
  ∀ (x : B) (n : ℕ), ∃ a, ModPower.mk p n (i a) = ModPower.mk p n x

lemma dense_weak (p : ℕ) (S : Subring A) : Dense p (inWeak p S) :=
  fun x n => Weak.dense x n

lemma Dense.ext {i : A →+* B} (d : Dense p i) [IsHausdorff (powerIdeal p C) C]
    {f g : B → C} (hf : ∀ x y, f (x+y) = f x + f y)
    (hg : ∀ x y, g (x+y) = g x + g y) (h : ∀ a, f (i a) = g (i a)) :
    ∀ x, f x = g x := by
  intro x
  apply ModPower.ext p
  intro n
  obtain ⟨a, ha⟩ := d x n
  calc
    _ = ModPower.mk p n (f (i a)) := Digits.mk_apply p (AddMonoidHom.mk' _ hf) ha.symm
    _ = ModPower.mk p n (g (i a)) := by rw [h]
    _ = _ := Digits.mk_apply p (AddMonoidHom.mk' _ hg) ha

lemma haus_pow {n : ℕ} (h : (p : C)^n = 0) : IsHausdorff (powerIdeal p C) C := by
  rw [ModPower.hausdorff_iff]
  intro x y hxy
  have := hxy n
  rwa [ModPower.mk_eq_mk, h, zero_dvd_iff, sub_eq_zero] at this

lemma haus_zero (h : (p : C) = 0) : IsHausdorff (powerIdeal p C) C :=
  haus_pow (n := 1) (by rwa [pow_one])

lemma dense_z (p : ℕ) [Fact p.Prime] : Dense p (Int.castRingHom ℤ_[p]) := by
  intro x n
  refine ⟨x.appr n, Eq.symm ?_⟩
  rw [ModPower.mk_eq_mk, map_natCast]
  exact Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)

lemma ext_z [Fact p.Prime] [IsHausdorff (powerIdeal p C) C]
    (f g : ℤ_[p] →+* C) : f = g :=
  RingHom.ext ((dense_z p).ext (map_add f) (map_add g) (by simp))

/-! Derivations -/

variable {S : Subring A}
lemma growth_deriv {S : Subring A} {x : ℕ → A} (hx : Growth S x)
    (d : A →+ A) (mul : ∀ x y, d (x*y) = x * d y + d x * y)
    (const : ∀ x ∈ S, d x ∈ S) :
    Growth S (d ∘ x) := by
  obtain ⟨s,hs,h⟩ := hx
  refine ⟨_,hs.union (hs.image d), fun n => ?_⟩
  suffices ∀ k y, Deg S s k y → Deg S (s ∪ d '' s) k (d y) from this _ _ (h n)
  intro k y hy
  induction hy with
  | const h => exact .const (const _ h)
  | add _ _ a b => rw [map_add]; exact a.add b
  | step hx hy a =>
    rw [mul]
    exact .add (.step (.inl hx) a)
      (.step (.inr ⟨_,hx,rfl⟩) (hy.subset Set.subset_union_left))


lemma growth_derivation (d : Derivation ℤ A A) (h : ∀ x ∈ S, d x ∈ S)
    (x : ℕ → A) (hx : Growth S x) : Growth S (d ∘ x) :=
  growth_deriv hx d.toLinearMap.toAddMonoidHom
    (fun a b => by
      change d (a*b) = a * d b + d a * b
      rw [mul_comm (d a)]
      exact d.leibniz ..) h

def weakDAdd (p : ℕ) (d : Derivation ℤ A A) (h : ∀ x ∈ S, d x ∈ S) :
    Weak p S →+ Weak p S :=
  Weak.mapAdd p d.toLinearMap.toAddMonoidHom (growth_derivation d h)

lemma weakDAdd_in (d : Derivation ℤ A A) (h : ∀ x ∈ S, d x ∈ S) (x : A) :
    weakDAdd p d h (inWeak p S x) = inWeak p S (d x) :=
  Weak.mapAdd_inWeak ..

def weakD (p : ℕ) (d : Derivation ℤ A A) (h : ∀ x ∈ S, d x ∈ S) :
    Derivation ℤ (Weak p S) (Weak p S) :=
  Derivation.mk' (weakDAdd p d h).toIntLinearMap (by
    change ∀ x y, weakDAdd p d h (x*y) =
      x * weakDAdd p d h y + y * weakDAdd p d h x
    intro x
    refine (dense_weak p S).ext (by simp [mul_add])
      (by intros; rw [map_add, mul_add, add_mul]; abel) ?_
    intro b
    revert x
    refine (dense_weak p S).ext (by simp [add_mul])
      (by intros; rw [map_add, add_mul, mul_add]; abel) ?_
    intro a
    rw [← map_mul, weakDAdd_in, weakDAdd_in, weakDAdd_in, d.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])

lemma weakD_in (d : Derivation ℤ A A) (h : ∀ x ∈ S, d x ∈ S) (x : A) :
    weakD p d h (inWeak p S x) = inWeak p S (d x) := weakDAdd_in ..

/-! Reduction modulo powers -/
variable {n : ℕ}

lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Reduction.powKill {f : A →+* B} (h : Reduction (p^n) f) :
    (p:B)^n = 0 := by simpa only [Nat.cast_pow] using h.kill

lemma reduce_mk (p n : ℕ) : Reduction (p^n) (ModPower.mk (R := A) p n) :=
  ⟨ModPower.mk_surjective p n, by intro; rw [ModPower.mk_eq_zero, Nat.cast_pow]⟩

lemma pow_reduce_iff {f : A →+* B} (h : (p:B)^n = 0) :
    Reduction (p^n) f ↔ Bijective (ModPower.factor p f h) := by
  constructor
  · intro hf; constructor
    · rintro x y hxy
      obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
      obtain ⟨y,rfl⟩ := ModPower.mk_surjective p n y
      rwa [ModPower.factor_mk, ModPower.factor_mk, hf.eq_iff, Nat.cast_pow,
        ← ModPower.mk_eq_mk] at hxy
    · intro y
      obtain ⟨x,rfl⟩ := hf.surjective y
      exact ⟨_, ModPower.factor_mk ..⟩
  · intro hf
    refine ⟨?_, fun {x} => ?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := hf.surjective y
      obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
      exact ⟨_, (ModPower.factor_mk ..).symm⟩
    · rw [Nat.cast_pow, ← ModPower.mk_eq_zero, ← hf.injective.eq_iff, ModPower.factor_mk, map_zero]

lemma reduction_weak {f : A →+* B} (S : Subring A) (hf : Reduction (p^n) f) :
    Reduction (p^n) (weakReduce p S n f hf.powKill) := by
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := hf.surjective y
    exact ⟨_, weakReduce_inWeak p S n _ hf.powKill x⟩
  · intro x
    rw [Nat.cast_pow, weakReduce, RingHom.comp_apply,
      map_eq_zero_iff _ ((pow_reduce_iff hf.powKill).mp hf).injective,
      Weak.reduce_eq_zero]

lemma reduction_weak_one {f : A →+* B} (S : Subring A) (hf : Reduction p f) :
    Reduction p (weakReduce p S 1 f (by rw [pow_one, hf.kill])) := by
  simpa using reduction_weak (p := p) (n := 1) (f := f) S (by simpa)

lemma coeff_natMul_G (n : ℕ) (x : LaurentPolynomial A) (i : ℤ) :
    (n * x).coeff i = n * x.coeff i := by
  rw [← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]

lemma reduction_Gmap {f : A →+* B} (hf : Reduction p f) : Reduction p (Gmap f) := by
  classical
  refine ⟨Gmap_surjective hf.surjective, fun {x} => ?_⟩
  constructor
  · intro hx
    have h (i : ℤ) : ∃ a, x.coeff i = p * a ∧ (a ≠ 0 → i ∈ x.coeff.support) := by
      by_cases e : x.coeff i = 0
      · exact ⟨0, by simp [e]⟩
      · obtain ⟨a,ha⟩ := hf.eq_zero.mp (show f (x.coeff i) = 0 by rw [← coeff_Gmap, hx]; rfl)
        exact ⟨a,ha,fun _ => Finsupp.mem_support_iff.mpr e⟩
    choose a ha he using h
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset x.coeff.support a he), ?_⟩
    ext i; rw [coeff_natMul_G]; exact ha i
  · rintro ⟨y,rfl⟩
    ext i; rw [coeff_Gmap, coeff_natMul_G, map_mul, map_natCast, hf.kill, zero_mul]; rfl

lemma reduction_Lmap {f : A →+* B} (hf : Reduction p f) : Reduction p (Lmap f) := by
  refine ⟨Lmap_surjective hf.surjective, fun {x} => ?_⟩
  constructor
  · intro hx
    have h (i : ℤ) : ∃ a, x.coeff i = p * a ∧ (i < x.order → a = 0) := by
      by_cases e : i < x.order
      · exact ⟨0, by simp [HahnSeries.coeff_eq_zero_of_lt_order e]⟩
      · obtain ⟨a,ha⟩ := hf.eq_zero.mp (show f (x.coeff i) = 0 by rw [← coeff_Lmap, hx]; rfl)
        exact ⟨a,ha,fun h => (e h).elim⟩
    choose a ha he using h
    refine ⟨LaurentSeries.mkOfBound a x.order he, ?_⟩
    ext i; rw [coeff_natMul_L]; exact ha i
  · rintro ⟨y,rfl⟩
    ext i; rw [coeff_Lmap, coeff_natMul_L, map_mul, map_natCast, hf.kill, zero_mul]; rfl

lemma regular_of_inj (f : A →+* B) (hf : Injective f) (h : IsRegular (p:B)) :
    IsRegular (p:A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro x y hxy
  apply hf; apply h.1
  simpa only [map_mul, map_natCast] using congrArg f hxy

lemma regular_L (h : IsRegular (p:A)) : IsRegular (p:LaurentSeries A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro x y hxy
  ext i; apply h.1
  simpa only [coeff_natMul_L] using congrArg (fun z => z.coeff i) hxy

lemma regular_G (h : IsRegular (p:A)) : IsRegular (p:LaurentPolynomial A) :=
  regular_of_inj _ (ι_injective false) (regular_L h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
