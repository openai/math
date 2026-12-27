module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Criterion in terms of de Rham values.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function
namespace BSD.Common.EC

open P6.Patch Function Filter _root_.Matrix Matrix Plate
open scoped LocalNorm

variable {p : Nat.Primes} {j : Warp p}
variable {E : EC ℚ} {y : E.cofShape → ℤ}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
variable {χ : Γ →* R} {f : R →+* ℂ}
variable (test : Test p χ j f)
variable {K : Port p}
variable {z : Γ → E.cofShape → R}

/-! ### Finite presentation after a character test -/

private lemma back {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (l : V →ₗ[k] W) :
    ∃ h : W →ₗ[k] V, ∀ x ∈ l.range, l (h x) = x := by
  obtain ⟨u,hu⟩ := l.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨h,rfl⟩ := u.exists_extend
  refine ⟨h, fun x hx => ?_⟩
  have e := DFunLike.congr_fun hu ⟨x,hx⟩
  exact congrArg Subtype.val e

private def sided (j : Warp p) (w : ℂ →+ ℚ_[p]) : Prop :=
  ∀ x y, w (j.base x * y) = x * w y

include test

private lemma pieces :
    ∃ I : Type, ∃ _ : Fintype I, ∃ c : I → ℂ, ∃ w : I → ℂ →+ ℚ_[p],
      (∀ i, sided j (w i)) ∧ ∀ a, f a = ∑ i, c i * j.base (w i (f a)) := by
  let := j.base.toAlgebra
  cases test with
  | @mk O _ _ _ _ _ _ _ φ _ _ ψ he =>
    let b := Module.finBasis ℤ_[p] O
    obtain ⟨h,hh⟩ := back (Fintype.linearCombination ℚ_[p] (ψ ∘ b))
    refine ⟨_, inferInstance, ψ ∘ b, fun i => ((LinearMap.proj i).comp h).toAddMonoidHom, ?_, ?_⟩
    · exact fun i x y => congrFun (h.map_smul x y) i
    intro a
    simp_rw [mul_comm ((ψ ∘ b) _)]
    refine (hh _ ?_).symm

    refine ⟨fun i => b.repr (φ a) i, ?_⟩
    change ∑ i, j.base (b.repr (φ a) i) * ψ (b i) = ψ (φ a)
    simp_rw [← he, ← map_mul, ← Algebra.smul_def, ← map_sum, b.sum_repr]

variable {w : ℂ →+ ℚ_[p]}

private lemma cont_piece (hw : sided j w) : Continuous (w ∘ f) := by
  cases test with
  | @mk O _ _ _ _ _ _ _ φ hc _ ψ he =>
    let u : O →ₗ[ℤ_[p]] ℚ_[p] := {
      w.comp ψ.toAddMonoidHom with
      map_smul' := by
        intro a x
        change w (ψ (a • x)) = _
        rw [Algebra.smul_def, map_mul, he, hw]
        rfl
    }
    exact (IsModuleTopology.continuous_of_linearMap u).comp hc

variable (law : Law (E.gear p χ) z)

include law

private lemma law_piece (hw : sided j w) (σ τ) (one : f (χ σ) = 1) :
    w ∘ f ∘ z (σ * τ) = (w ∘ f ∘ z σ) +
      ((E.cof.act p σ).map (algebraMap ℤ_[p] ℚ_[p])) *ᵥ (w ∘ f ∘ z τ) := by
  unfold sided at hw
  rw [law, act_eq, E.gear_apply]
  ext
  simp [mulVec, dotProduct, one, test.comm, hw]
  rfl

variable (cont : Continuous z)
include cont

private lemma exists_wire (triv : ∀ g, f (χ (K.res g)) = 1) (hw : sided j w) :
    ∃ t : E.wire K, ∀ g i, t g i = w (f (z (K.res g) i)) := by
  let V := (E.cof.over p K.emb).V
  refine ⟨CRep.Z1.mk (M := V) (fun g => w ∘ f ∘ z (K.res g)) ?_ ?_, fun g i => rfl⟩
  · exact continuous_pi fun i =>
      (cont_piece test hw).comp ((continuous_apply i).comp (cont.comp K.res.continuous))
  · intro g h
    rw [map_mul]
    exact law_piece test law hw _ _ (triv g)

/-- Existence of presentations as in PassBK. -/
lemma Test.exists_presentation (triv : ∀ g, f (χ (K.res g)) = 1) :
    ∃ I : Type, ∃ _ : Fintype I, ∃ c : I → ℂ, ∃ t : I → E.wire K,
      ∀ g i, f (z (K.res g) i) = ∑ u, c u * j.base (t u g i) := by
  obtain ⟨I,_,c,w,hw,h⟩ := pieces test
  choose t ht using fun u => exists_wire test law cont triv (hw u)
  exact ⟨I,inferInstance,c,t,fun g i => by simp only [ht]; exact h _⟩

/-! ### Values and criterion -/

omit law cont

lemma Test.eventually_triv (hc : Continuous χ) :
    ∀ᶠ K : Port p in atTop, ∀ g, f (χ (K.res g)) = 1 :=
  Port.eventually_res p (test.near hc)

omit test

variable {S : Finset Nat.Primes} {b : ℤ_[p]}
variable {I : Type} [Fintype I] {c : I → ℂ} {t : I → E.wire K}

/-- Dual exponential prescription for a test and presentation. -/
def BKValue (E : EC ℚ) (y : E.cofShape → ℤ) (j : Warp p) (χ : Γ →* R)
    (S : Finset Nat.Primes) (b : ℤ_[p]) (f : R →+* ℂ) (c : I → ℂ) (t : I → E.wire K) : Prop :=
  ∀ g : GalAbs ℚ_[p], E.readingPeriod y * ∑ u, c u * j.iso (g (E.bdReading K (t u))) =
    j.base b * E.twS S (fun q => f (χ (ratPlace q).arithFrob)) * (f (χ ((ratPlace p).loc g)))⁻¹

include test in
lemma Crit.value (h : E.Crit y p χ S b z)
    (triv : ∀ g, f (χ (K.res g)) = 1)
    (pres : ∀ g i, f (z (K.res g) i) = ∑ u, c u * j.base (t u g i)) :
    E.BKValue y j χ S b f c t :=
  (pass_bk_iff (z := rinse f z) pres y (Port.sees_of_res (pushC f χ) triv) _).mp (h j f test)

include law cont in
/-- Interpolation iff for every test, having a field splitting the complex character
and a presentation there that meets the prescription. Given Crit, in fact any
presentation at any such field works (`Crit.value`); such presentations always
exist there (`Test.exists_presentation`). -/
theorem crit_bk_iff (hc : Continuous χ) :
    E.Crit y p χ S b z ↔
    ∀ j f, Test p χ j f →
      ∃ K : Port p, (∀ g, f (χ (K.res g)) = 1) ∧
        ∃ I : Type, ∃ _ : Fintype I, ∃ c : I → ℂ, ∃ t : I → E.wire K,
          (∀ g i, f (z (K.res g) i) = ∑ u, c u * j.base (t u g i)) ∧
          E.BKValue y j χ S b f c t := by
  constructor
  · intro h j f test
    obtain ⟨K,triv⟩ := (test.eventually_triv hc).exists
    obtain ⟨I,_,c,t,pres⟩ := test.exists_presentation law cont triv
    exact ⟨K,triv,I,inferInstance,c,t,pres,h.value test triv pres⟩
  · intro h j f test
    obtain ⟨K,triv,I,_,c,t,pres,val⟩ := h j f test
    exact (pass_bk_iff (z := rinse f z) pres y (Port.sees_of_res (pushC f χ) triv) _).mpr val

/-! ### Algebraicity -/

include test in
lemma Test.isAlgebraic (g : Γ) : IsAlgebraic ℚ (f (χ g)) := by
  let r := pushC f χ
  have : Finite (MonoidHom.mrange r) := test.finite
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (((Group.isUnit g).map r.mrangeRestrict).isOfFinOrder)
  apply IsAlgebraic.of_pow hn
  rw [show f (χ g) ^ n = 1 from congrArg Subtype.val h]
  exact isAlgebraic_one

def warpTint (j : Warp p) (σ : AlgAut) : Warp p :=
  ⟨j.iso.trans σ.toRingEquiv, fun x =>
    (congrArg σ (j.compat x)).trans ((alg_fixed.mp (qbarComplex_mem_alg x)) σ)⟩

include test
lemma Test.warpTint (σ : AlgAut) :
    Test p χ (warpTint j σ) (σ.toRingEquiv.toRingHom.comp f) := by
  cases test with
  | mk φ hc hf ψ he =>
    exact Test.mk φ hc hf (σ.toRingEquiv.toRingHom.comp ψ) (fun x => congrArg σ (he x))

variable (h : E.Crit y p χ S b z)
  (hy : y ≠ 0) (hb : b ≠ 0)
  (triv : ∀ g, f (χ (K.res g)) = 1)
  (pres : ∀ g i, f (z (K.res g) i) = ∑ u, c u * j.base (t u g i))
include h hy hb
include triv pres

lemma Crit.normalized (g : GalAbs ℚ_[p]) :
    (∑ u, c u * j.iso (g (E.bdReading K (t u)))) / j.base b =
      E.twS S (fun q => f (χ (ratPlace q).arithFrob)) / E.readingPeriod y *
        (f (χ ((ratPlace p).loc g)))⁻¹ := by
  have hb' : j.base b ≠ 0 := (map_ne_zero j.base).mpr (fun he => hb (Subtype.ext he))
  rw [div_mul_eq_mul_div, div_eq_div_iff hb' (E.readingPeriod_ne hy), mul_comm,
    h.value test triv pres g, mul_assoc, mul_comm (j.base b)]

lemma Crit.identity :
    (∑ u, c u * j.iso (E.bdReading K (t u))) / j.base b =
      E.twS S (fun q => f (χ (ratPlace q).arithFrob)) / E.readingPeriod y := by
  simpa using h.normalized test hy hb triv pres 1

lemma Crit.identity_isAlgebraic :
    IsAlgebraic ℚ ((∑ u, c u * j.iso (E.bdReading K (t u))) / j.base b) := by
  apply mem_alg.mp
  apply alg_fixed.mpr
  intro σ
  simp only [map_div₀, map_sum, map_mul]
  let r := σ.toRingEquiv.toRingHom.comp f
  have e (g) : r (χ g) = f (χ g) := alg_fixed.mp (mem_alg.mpr (test.isAlgebraic g)) σ
  have triv' : ∀ g, r (χ (K.res g)) = 1 := fun g => (e _).trans (triv g)
  have pres' (g i) : r (z (K.res g) i) = ∑ u, σ (c u) * (warpTint j σ).base (t u g i) := by
    change σ (f _) = _
    rw [pres, map_sum]
    simp only [map_mul]
    rfl
  refine (h.identity (test.warpTint σ) hy hb triv' (c := fun u => σ (c u)) pres').trans ?_
  rw [h.identity test hy hb triv pres]
  simp only [show σ.toRingEquiv.toRingHom.comp f = r from rfl, e]

lemma Crit.normalized_isAlgebraic (g : GalAbs ℚ_[p]) :
    IsAlgebraic ℚ ((∑ u, c u * j.iso (g (E.bdReading K (t u)))) / j.base b) := by
  rw [h.normalized test hy hb triv pres, ← h.identity test hy hb triv pres]
  exact (h.identity_isAlgebraic test hy hb triv pres).mul (test.isAlgebraic _).inv

omit triv pres
include law cont

/-- Interpolation implies algebraicity at all tests. -/
theorem Crit.period_ratio_isAlgebraic (hc : Continuous χ) :
    IsAlgebraic ℚ (E.twS S (fun q => f (χ (ratPlace q).arithFrob)) / E.readingPeriod y) := by
  obtain ⟨K,triv⟩ := (test.eventually_triv hc).exists
  obtain ⟨I,_,c,t,pres⟩ := test.exists_presentation law cont triv
  rw [← h.identity test hy hb triv pres]
  exact h.identity_isAlgebraic test hy hb triv pres

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
