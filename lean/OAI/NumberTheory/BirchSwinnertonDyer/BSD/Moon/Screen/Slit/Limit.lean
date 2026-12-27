module
public import OAI.NumberTheory.BirchSwinnertonDyer.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic

/-! # From ℚp/ℤp to the limit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

namespace Slit

open AlgebraicGeometry CategoryTheory.Abelian
open BSDSpec.Moon Coh
open BSDSpec.Abelian.Etale (constant free coeff red Sh)
open scoped BSDSpec.Abelian.Etale TensorProduct
open Modular.Auto Common

abbrev D (p : Nat.Primes) : Ab.{0} := .of (PMod p)

/-- Coefficient sheaf ℚp/ℤp. -/
abbrev T (p : Nat.Primes) : Sh := constant.obj (D p)

/-- Its cohomology. -/
abbrev C (p : Nat.Primes) (X : Scheme.{0}) (w : ℕ) :=
  Ext.{1} (free.obj X) (T p) w

variable (p : Nat.Primes)

local instance : PreservesFiniteLimits constant := by
  unfold constant constantSheaf
  infer_instance

local instance : PreservesFiniteColimits constant := by
  unfold constant constantSheaf
  infer_instance

abbrev j (n : ℕ) : AddCommGrpCat.of (ZMod (p.val^n)) ⟶ D p :=
  AddCommGrpCat.ofHom (PMod.ι p n)

abbrev m (a : ℕ) : D p ⟶ D p :=
  a • 𝟙 _

lemma m_apply (a) (x) : m p a x = a • x := by
  change (m p a).hom x = _
  rw [m, AddCommGrpCat.hom_nsmul, AddMonoidHom.smul_apply]
  rfl

abbrev seq (n : ℕ) : ShortComplex Ab.{0} :=
  ShortComplex.mk (j p n) (m p (p.val^n)) (by
    ext x
    change m p _ _ = 0
    rw [m_apply]
    exact (PMod.killed_iff_range n _).mpr ⟨x, rfl⟩)

lemma ses (n) : (seq p n).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).mpr fun x hx =>
    (PMod.killed_iff_range n x).mp ((m_apply p _ _).symm.trans hx)
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (PMod.ι_injective n)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun x =>
    let ⟨y, hy⟩ := PMod.nsmul_surjective _ (pow_ne_zero n p.prop.ne_zero) x
    ⟨y, (m_apply p _ _).trans hy⟩

abbrev S (n : ℕ) : ShortComplex Sh := (seq p n).map constant

lemma good (n) : (S p n).ShortExact := (ses p n).map_of_exact _

lemma square (n : ℕ) :
    red (pow_dvd_pow p.val n.le_succ) ≫ constant.map (j p n)
      = constant.map (j p (n+1)) ≫ constant.map (m p p.val) := by
  unfold red coeff
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext x
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p.val) (n+1)) x
  change PMod.ι p n (ZMod.castHom (pow_dvd_pow p.val n.le_succ) _
    (a.toZModPow (n+1))) = m p p.val (PMod.ι _ _ (a.toZModPow (n+1)))
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow _ _ n.le_succ, m_apply,
    PMod.ι_apply, PMod.ι_apply, smul_comm p.val, PMod.gen_succ]

variable {X Y : Scheme.{0}} {w : ℕ}

/-- Precomposition, i.e., action of a scheme morphism. -/
def act (f : X ⟶ Y) : C p Y w →+ C p X w :=
  (Ext.mk₀ (free.map f)).precomp _ (zero_add w)

/-- Inclusion of coefficients ℤ/pⁿ → T. -/
def atN (n : ℕ) : FinH X w (p.val^n) →+ C p X w :=
  (Ext.mk₀ (constant.map (j p n))).postcomp _ (add_zero w)

lemma comp_m (a : ℕ) (x : C p X w) :
    x.comp (Ext.mk₀ (constant.map (m p a))) (add_zero w) = a • x := by
  rw [m, Functor.map_nsmul, constant.map_id]
  let h := (x.precomp (T p) (add_zero w)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  change h (a • 𝟙 _) = _
  rw [map_nsmul, show h (𝟙 _) = x from Ext.comp_mk₀_id x]

lemma has_preimage (n : ℕ) (x : C p X w) (hx : p.val^n • x = 0) :
    ∃ y, atN p n y = x :=
  Ext.covariant_sequence_exact₂ _ (good p n) x ((comp_m p _ x).trans hx)

lemma reduce_atN (n : ℕ) (x : FinH X w (p.val^(n+1))) :
    atN p n (reduce (pow_dvd_pow p.val n.le_succ) x) = p.val • atN p (n+1) x := by
  let x : Ext.{1} (free.obj X) (coeff _) w := x
  rw [← comp_m]
  change Ext.comp (x.comp (Ext.mk₀ (red _)) rfl) (Ext.mk₀ _) rfl =
    Ext.comp (x.comp (Ext.mk₀ _) rfl) (Ext.mk₀ _) rfl
  rw [Ext.comp_assoc _ _ _ _ rfl rfl, Ext.comp_assoc _ _ _ _ rfl rfl,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, square]

lemma zero_inj (n : ℕ) (x : FinH X 0 (p.val^n)) (h : atN p n x = 0) :
    x = 0 := by
  change Ext.{1} (free.obj _) (S p n).X₁ 0 at x
  obtain ⟨y, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  change Ext.comp (Ext.mk₀ y) (Ext.mk₀ (S p n).f) rfl = 0 at h
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h
  have := (good p n).mono_f
  exact (Ext.mk₀_eq_zero_iff y).mpr ((cancel_mono (S p n).f).mp
    (h.trans Limits.zero_comp.symm))

variable {p}

def Stable (p : Nat.Primes) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ d : ℕ, ∀ (x : A) (n : ℕ), ∃ y : A, p.val^n • y = p.val^d • x

lemma Stable.of_cofin {A : Type*} [AddCommGroup A] {B : Type} [AddCommGroup B]
    (i : A ≃+ B) (h : Cofin p B) : Stable p A := by
  obtain ⟨d, hd⟩ := h.divisible_image
  refine ⟨d, fun x n => ?_⟩
  obtain ⟨y, hy⟩ := hd _ (pow_ne_zero n p.prop.ne_zero) ⟨_, i x, rfl⟩
  refine ⟨i.symm y.val, i.injective ?_⟩
  rw [map_nsmul, map_nsmul, i.apply_symm_apply]
  exact congrArg Subtype.val hy

lemma ker_bound (h : Stable p (C p X (w-1))) :
    ∃ d : ℕ, ∀ n (x : FinH X w (p.val^n)), atN p n x = 0 → p.val^d • x = 0 := by
  obtain ⟨d, hd⟩ := h
  use d
  cases w with
  | zero => exact fun n x hx => by rw [zero_inj p n x hx, smul_zero]
  | succ w =>
    intro n x hx
    let δ : C p X w →+ FinH X (w+1) (p.val^n) :=
      (good p n).extClass.postcomp _ rfl
    obtain ⟨y, rfl⟩ : ∃ y, δ y = x :=
      Ext.covariant_sequence_exact₁ _ (good p n) x hx rfl
    rw [Nat.add_sub_cancel] at hd
    obtain ⟨z, hz⟩ := hd y n
    rw [← map_nsmul, ← hz, ← comp_m]
    change Ext.comp (z.comp (Ext.mk₀ (S p n).g) (add_zero w)) (good p n).extClass rfl = 0
    rw [Ext.comp_assoc _ _ _ _ rfl rfl]
    erw [(good p n).comp_extClass, Ext.comp_zero]

/-- The comparison map on inverse limits. -/
def screen : H X w p →ₗ[ℤ_[p]] Tate p (C p X w) where
  toFun x := ⟨fun n => atN p n (x.val n), by
    have h := killed (x.val 0)
    have e : x.val 0 = 0 := by
      exact (one_nsmul _).symm.trans ((congrArg (· • x.val 0) (pow_zero p.val).symm).trans h)
    rw [e, map_zero], fun n => by rw [← reduce_atN, x.property]⟩
  map_add' x y := Tate.ext fun n => map_add (atN p n) (x.val n) (y.val n)
  map_smul' a x := Tate.ext fun n => by
    change atN _ _ ((a • x).val n) = _
    rw [h_residue, map_nsmul]; rfl

lemma screen_pull (f : X ⟶ Y) (x : H Y w p) :
    screen (pull f x) = Tate.map (act p f) (screen x) :=
  Tate.ext fun n =>
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (free.map f)) (x.val n)
      (Ext.mk₀ (constant.map (j p n))) (zero_add _)

lemma screen_n (x : H X w p) (n : ℕ) :
    screen x n = atN p n (x.val n) := rfl

/-- Bounded kernel also gives bounded cokernel on limits. -/
lemma screen_isogeny (h : Stable p (C p X (w-1))) :
    ∃ a : ℕ, a ≠ 0 ∧
      (∀ x : H X w p, screen x = 0 → a • x = 0) ∧
      ∀ y : Tate p (C p X w), ∃ x, screen x = a • y := by
  obtain ⟨d, hd⟩ := ker_bound h
  refine ⟨_, pow_ne_zero d p.prop.ne_zero, ?_, ?_⟩
  · exact fun x hx => Subtype.ext (funext fun n =>
      hd n (x.val n) (DFunLike.congr_fun hx n))
  intro y
  choose z hz using fun n => has_preimage p n (y n) (y.pow_smul n)
  have compat (n) : reduce (pow_dvd_pow p.val n.le_succ) (p.val^d • z (n+1)) =
      p.val^d • z n := by
    rw [map_nsmul, ← sub_eq_zero, ← smul_sub]
    apply hd
    rw [map_sub, reduce_atN, hz, hz, y.step, sub_self]
  refine ⟨⟨fun n => p.val^d • z n, compat⟩, Tate.ext fun n => ?_⟩
  rw [screen_n]
  exact (map_nsmul (atN p n) _ _).trans (congrArg _ (hz n))

lemma inverted {R A B : Type*} [CommRing R] [Algebra R ℂ]
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (f : A →ₗ[R] B) (a : ℕ) (ha : a ≠ 0)
    (h : ∀ x, f x = 0 → a • x = 0) (k : ∀ y, ∃ x, f x = a • y) :
    Function.Bijective (f.baseChange ℂ) := by
  have uniq (x x') (e : f x = f x') : a • x = a • x' := by
    rw [← sub_eq_zero, ← smul_sub]
    apply h
    rw [map_sub, e, sub_self]
  choose t ht using k
  let g : B →ₗ[R] A := {
    toFun y := a • t y
    map_add' y z := by
      rw [← smul_add]
      apply uniq
      rw [ht, map_add, ht, ht, smul_add]
    map_smul' r y := by
      simp only [RingHom.id_apply]
      rw [smul_comm r]
      apply uniq
      rw [ht, map_smul, ht, smul_comm]
  }
  have gf (x) : g (f x) = (a*a) • x := by
    rw [mul_smul]
    exact uniq _ _ (by rw [ht, map_nsmul])
  have nz : ((a*a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero ha ha
  constructor
  · have left (x) :
        g.baseChange ℂ (f.baseChange ℂ x) = ((a*a : ℕ) : ℂ) • x := by
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, gf,
          Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]
    intro x x' e
    exact smul_right_injective _ nz (by dsimp only; rw [← left, ← left, e])
  intro y
  induction y with
  | add y z hy hz =>
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨z, rfl⟩ := hz
    exact ⟨_, map_add _ y z⟩
  | tmul c y =>
    refine ⟨(a : ℂ)⁻¹ • (c ⊗ₜ t y), ?_⟩
    rw [map_smul, LinearMap.baseChange_tmul, ht, TensorProduct.tmul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by exact_mod_cast ha)]

variable {K : Type} [Field K] [Algebra ℚ_[p] ℂ]
  {V : BSDSpec.Trace.Rho (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)}
  {f : X ⟶ Spec (.of K)}

/-- Reduce to the Tate module on T-cohomology, assuming stabilization. -/
lemma computes
    (h : Stable p (C p (geo f) (w-1)))
    (i : ℂ ⊗[ℤ_[p]] Tate p (C p (geo f) w) ≃ₗ[ℂ] V)
    (hi : ∀ σ x, i (1 ⊗ₜ Tate.map (act p (galois f σ)) x) = V.ρ σ (i (1 ⊗ₜ x))) :
    Computes f w p V := by
  obtain ⟨a, ha, k, b⟩ := screen_isogeny h
  let e := LinearEquiv.ofBijective _ (inverted screen a ha k b)
  refine computes_iff.mpr ⟨e.trans i, fun σ x => ?_⟩
  change i (screen.baseChange ℂ _) = V.ρ σ (i (screen.baseChange ℂ _))
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, screen_pull, hi]

/-- Variant using a small group model. -/
lemma via_model
    {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    (cofin : ∀ n, Cofin p (M n))
    (g : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → M w →+ M w)
    (e : ∀ n, C p (geo f) n ≃+ M n)
    (he : ∀ σ x, e w (act p (galois f σ) x) = g σ (e w x))
    (i : ℂ ⊗[ℤ_[p]] Tate p (M w) ≃ₗ[ℂ] V)
    (hi : ∀ σ x, i (1 ⊗ₜ Tate.map (g σ) x) = V.ρ σ (i (1 ⊗ₜ x))) :
    Computes f w p V := by
  let t : Tate p (C p (geo f) w) ≃ₗ[ℤ_[p]] Tate p (M w) := {
    __ := Tate.map (e w)
    invFun := Tate.map (e w).symm
    left_inv x := Tate.ext fun _ => (e w).symm_apply_apply _
    right_inv x := Tate.ext fun _ => (e w).apply_symm_apply _
  }
  refine computes (.of_cofin (e _) (cofin _))
    ((LinearEquiv.baseChange _ ℂ _ _ t).trans i) fun σ x => ?_
  have h : t (Tate.map (act p (galois f σ)) x) = Tate.map (g σ) (t x) :=
    Tate.ext fun n => he σ (x n)
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, h, hi]

end Slit

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
