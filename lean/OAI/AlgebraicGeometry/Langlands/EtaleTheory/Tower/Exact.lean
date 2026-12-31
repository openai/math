module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Exactness on limits and rationalization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower

open Function Filter

variable {ℓ : ℕ} {T U V : Tower ℓ} {a b c : ℕ}

/-- Transition map. -/
def drop (T : Tower ℓ) (h : a ≤ b) : T.obj b →+ T.obj a :=
  Nat.leRecOn h (fun d => d.comp (T.step _)) (AddMonoidHom.id _)

lemma drop_self (T : Tower ℓ) (a) : T.drop (le_refl a) = AddMonoidHom.id _ := by
  rw [drop, Nat.leRecOn_self]

lemma drop_succ (T : Tower ℓ) (h : a ≤ b) :
    T.drop (Nat.le_succ_of_le h) = (T.drop h).comp (T.step b) := by
  unfold drop; rw [Nat.leRecOn_succ h]

lemma drop_one (T : Tower ℓ) (a) : T.drop (Nat.le_succ a) = T.step a := by
  rw [T.drop_succ le_rfl, drop_self]; rfl

lemma drop_drop (T : Tower ℓ) (h : a ≤ b) (k : b ≤ c) (x) :
    T.drop h (T.drop k x) = T.drop (h.trans k) x := by
  induction k using Nat.leRec with
  | refl => rw [drop_self]; rfl
  | le_succ_of_le k ih =>
    rw [T.drop_succ k, T.drop_succ (h.trans k)]
    exact ih _

lemma lim.drop (x : T.lim) (h : a ≤ b) : T.drop h (x.val b) = x.val a := by
  induction h using Nat.leRec with
  | refl => rw [drop_self]; rfl
  | le_succ_of_le h ih =>
    rw [T.drop_succ h, AddMonoidHom.comp_apply, x.compat, ih]

lemma Hom.drop (f : T.Hom U) (h : a ≤ b) (x) :
    U.drop h (f.app b x) = f.app a (T.drop h x) := by
  induction h using Nat.leRec with
  | refl => rw [drop_self,drop_self]; rfl
  | le_succ_of_le h ih =>
    rw [T.drop_succ h, U.drop_succ h, AddMonoidHom.comp_apply, f.comm, ih]
    rfl

lemma Pair.drop (p : T.Pair U V) (h : a ≤ b) (x y) :
    V.drop h (p.app b x y) = p.app a (T.drop h x) (U.drop h y) := by
  induction h using Nat.leRec with
  | refl => rw [drop_self,drop_self,drop_self]; rfl
  | le_succ_of_le h ih =>
    simp only [drop_succ _ h, AddMonoidHom.comp_apply, p.comm, ih]

/-- Finite levels: some limit point realized at each level by a late entry. -/
lemma FiniteLevels.cluster (h : T.FiniteLevels) (x : ∀ n, T.obj n) :
    ∃ y : T.lim, ∀ a, ∃ b, ∃ e : a ≤ b, T.drop e (x b) = y.val a := by
  let u := Ultrafilter.of (atTop (α := ℕ))
  have start (a : ℕ) :
      ∃ z, ∀ᶠ b in (u : Filter ℕ), ∃ e : a ≤ b, T.drop e (x b) = z := by
    have := h a
    simp only [← Ultrafilter.frequently_iff_eventually]
    apply frequently_exists.mp
    apply Eventually.frequently
    exact Ultrafilter.of_le _ ((eventually_ge_atTop a).mono (fun b e => ⟨_,e,rfl⟩))
  choose z k using start
  refine ⟨⟨z,?_⟩, fun a => (k a).exists⟩
  intro a
  obtain ⟨b,⟨e,h⟩,d,h'⟩ := ((k a).and (k (a+1))).exists
  rw [← h', ← drop_one, drop_drop]
  exact h

/-- After going far enough, every image is stable. -/
lemma FiniteLevels.stable (h : T.FiniteLevels) (a) :
    ∃ b, ∃ e : a ≤ b, ∀ x, ∃ y : T.lim, y.val a = T.drop e x := by
  by_contra! bad
  choose x hx using bad
  let z b := if e : a ≤ b then x b e else (0 : T.obj b)
  obtain ⟨y,k⟩ := h.cluster z
  obtain ⟨b,e,g⟩ := k a
  exact hx b e y (by simpa only [z, dite_eq_left e] using g.symm)

variable [Fact ℓ.Prime] {f : T.Hom U}

lemma FiniteLevels.lift (h : T.FiniteLevels) (x : U.lim)
    (hx : ∀ n, x.val n ∈ Set.range (f.app n)) :
    ∃ y : T.lim, f.lim y = x := by
  choose z hz using hx
  obtain ⟨y,k⟩ := h.cluster z
  refine ⟨y,lim.ext' ?_⟩
  intro a
  obtain ⟨b,e,g⟩ := k a
  rw [Hom.lim_val,← g,← f.drop,hz,x.drop]

lemma Exact.lim {g : U.Hom V} (h : Exact f g) (s : T.FiniteLevels) :
    Function.Exact f.lim g.lim := fun x => by
  constructor
  · intro e
    exact s.lift x fun n => (h n _).mp (congrArg (fun z => z.val n) e)
  · rintro ⟨y,rfl⟩
    exact lim.ext' fun n => (h n _).mpr ⟨y.val n,rfl⟩

lemma Hom.Injective.lim (h : f.Injective) : Function.Injective f.lim :=
  fun _ _ e => Tower.lim.ext' fun n => h n (congrArg (fun z => z.val n) e)

lemma Hom.Surjective.lim (h : f.Surjective) (s : T.FiniteLevels) :
    Function.Surjective f.lim := fun x => s.lift _ fun n => h n (x.val n)

lemma Hom.Bijective.lim (h : f.Bijective) : Function.Bijective f.lim := by
  refine ⟨Hom.Injective.lim (fun n => (h n).1), ?_⟩
  intro x
  choose z hz using fun n => (h n).2 (x.val n)
  exact ⟨⟨z,fun n => (h n).1 (by rw [← f.comm,hz,hz,x.compat])⟩, Tower.lim.ext' hz⟩

lemma pi_lim {ι : Type*} {A : ι → Tower ℓ} (p : ∀ i, T.Hom (A i))
    (h : ∀ n, Bijective (fun x i => (p i).app n x)) :
    Bijective (fun x i => (p i).lim x) := by
  constructor
  · intro x y e
    exact lim.ext' fun n => (h n).1 (funext fun i => congrArg (fun z => (z i).val n) e)
  · intro x
    choose z hz using fun n => (h n).2 (fun i => (x i).val n)
    have e n i : (p i).app n (z n) = (x i).val n := congrFun (hz n) i
    refine ⟨⟨z,fun n => (h n).1 (funext ?_)⟩, funext fun i => lim.ext' fun n => e n i⟩
    intro i; dsimp only; rw [← Hom.comm,e,e,lim.compat]

/-! ## Rationalization -/

private lemma flat : Module.Flat ℤ_[ℓ] ℚ_[ℓ] :=
  IsLocalization.flat _ (nonZeroDivisors _)

attribute [local instance] flat

lemma Exact.Q {g : U.Hom V} (h : Exact f g) (s : T.FiniteLevels) :
    Function.Exact f.Q g.Q :=
  Module.Flat.lTensor_exact ℚ_[ℓ] (h.lim s)

lemma Hom.injective_Q (h : Function.Injective f.lim) : Function.Injective f.Q :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _ h

lemma Hom.surjective_Q (h : Function.Surjective f.lim) : Function.Surjective f.Q :=
  LinearMap.lTensor_surjective ℚ_[ℓ] h

lemma Hom.bijective_Q (h : Function.Bijective f.lim) : Function.Bijective f.Q :=
  ⟨Hom.injective_Q h.1,Hom.surjective_Q h.2⟩

lemma Hom.Injective.Q (h : f.Injective) : Function.Injective f.Q := Hom.injective_Q h.lim

lemma Hom.Surjective.Q (h : f.Surjective) (s : T.FiniteLevels) : Function.Surjective f.Q :=
  Hom.surjective_Q (h.lim s)

lemma Hom.Bijective.Q (h : f.Bijective) : Function.Bijective f.Q := Hom.bijective_Q h.lim

open scoped TensorProduct

lemma pi_Q_of_lim {ι : Type*} [Finite ι] {A : ι → Tower ℓ} (p : ∀ i, T.Hom (A i))
    (h : Bijective (fun x i => (p i).lim x)) :
    Bijective (fun x i => (p i).Q x) := by
  classical
  let := Fintype.ofFinite ι
  let f := LinearMap.pi fun i => (p i).lim
  let e := TensorProduct.piRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (fun i => (A i).lim)
  let g : T.Q →ₗ[ℚ_[ℓ]] ∀ i, (A i).Q := e.toLinearMap.comp (f.baseChange _)
  have hf : Bijective (f.lTensor ℚ_[ℓ]) :=
    ⟨Module.Flat.lTensor_preserves_injective_linearMap _ h.1,LinearMap.lTensor_surjective _ h.2⟩
  have hg : Bijective g := e.bijective.comp hf
  have eq : LinearMap.pi (fun i => (p i).Q) = g := by
    refine Q_ext fun x => funext fun i => ?_
    change (p i).Q (T.of x) = e ((f.baseChange _) (1 ⊗ₜ x)) i
    rw [Hom.Q_of, LinearMap.baseChange_tmul]
    unfold e
    rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    rfl
  rw [← eq] at hg
  exact hg

lemma pi_Q {ι : Type*} [Finite ι] {A : ι → Tower ℓ} (p : ∀ i, T.Hom (A i))
    (h : ∀ n, Bijective (fun x i => (p i).app n x)) :
    Bijective (fun x i => (p i).Q x) :=
  pi_Q_of_lim p (pi_lim p h)

open scoped nonZeroDivisors

lemma localized_of (T : Tower ℓ) : IsLocalizedModule ℤ_[ℓ]⁰ T.of :=
  inferInstanceAs (IsLocalizedModule ℤ_[ℓ]⁰ (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] T.lim 1))

attribute [local instance] localized_of

private lemma factor (s : ℤ_[ℓ]⁰) :
    ∃ n, ∃ r : ℤ_[ℓ], ((ℓ ^ n : ℕ) : ℤ_[ℓ]) = r * s := by
  obtain ⟨n,u,e⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero s.property) PadicInt.irreducible_p
  exact ⟨n,u, by rw [Nat.cast_pow,← e,mul_comm]⟩

lemma clear (x : T.Q) : ∃ (n : ℕ), ∃ y, (ℓ ^ n : ℕ) • x = T.of y := by
  obtain ⟨⟨y,s⟩,e⟩ := IsLocalizedModule.surj ℤ_[ℓ]⁰ T.of x
  change (s : ℤ_[ℓ]) • x = T.of y at e
  obtain ⟨n,r,g⟩ := factor s
  exact ⟨n,r • y, by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], g,mul_smul,e,map_smul]⟩

lemma pow_smul_bijective (ℓ : ℕ) [Fact ℓ.Prime] (M : Type*)
    [AddCommGroup M] [Module ℚ_[ℓ] M] (n : ℕ) : Bijective (fun x : M => (ℓ^n : ℕ) • x) := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow]
  have h : (ℓ : ℚ_[ℓ]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out (p := ℓ.Prime)).ne_zero)
  exact bijective_iff_has_inverse.mpr ⟨_, inv_smul_smul₀ h, smul_inv_smul₀ h⟩

lemma of_eq_zero (x : T.lim) : T.of x = 0 ↔ ∃ n : ℕ, (ℓ ^ n : ℕ) • x = 0 := by
  constructor
  · intro h
    obtain ⟨s,e⟩ := (IsLocalizedModule.eq_zero_iff ℤ_[ℓ]⁰ T.of).mp h
    change (s : ℤ_[ℓ]) • x = 0 at e
    obtain ⟨n,r,g⟩ := factor s
    exact ⟨n, by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], g,mul_smul,e,smul_zero]⟩
  · rintro ⟨n,e⟩
    apply (pow_smul_bijective ℓ T.Q n).1
    simp only [← map_nsmul,e,map_zero,smul_zero]

lemma Q_zero_iff : Subsingleton T.Q ↔ ∀ x, T.of x = 0 := by
  constructor
  · intro h _; exact h.allEq ..
  · intro h; refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    obtain ⟨n,z,e⟩ := clear (x - y)
    apply (pow_smul_bijective ℓ T.Q n).1
    exact e.trans ((h z).trans (smul_zero _).symm)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
