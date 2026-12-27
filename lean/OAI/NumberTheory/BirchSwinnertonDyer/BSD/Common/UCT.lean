module

public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP

/-!
# Universal coefficient sequence for reduction

If a complex of p-adic modules reduces termwise by the injective scalar
`p ^ n`, the mod-`p ^ n` cohomology sits naturally between reduction
and torsion of integral cohomology. Across reduction levels the transition
on torsion multiplies by a power of `p`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex

universe u

variable {p : Nat.Primes} {A B : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}

/-- Termwise reduction by a regular scalar. -/
def IsReduction (n : ℕ) (f : A ⟶ B) : Prop :=
  IsSES (((p : ℤ_[p]) ^ n) • 𝟙 A) f

namespace IsReduction

variable {n : ℕ} {f : A ⟶ B} (h : IsReduction n f) (i : ℤ)

include h

lemma ses : IsSES (((p : ℤ_[p]) ^ n) • 𝟙 A) f := h

lemma surjective : Function.Surjective (f.f i) :=
  (h.ses.f i).surj

lemma exact_term : Function.Exact (fun x ↦ (p : ℤ_[p]) ^ n • x) (f.f i) :=
  (h.ses.f i).ex

lemma killed_term (x : B.X i) : (p : ℤ_[p]) ^ n • x = 0 := by
  obtain ⟨x, rfl⟩ := h.surjective i x
  rw [← map_smul]
  exact (h.exact_term i).apply_apply_eq_zero x

lemma killed (x : B.homology i) : (p : ℤ_[p]) ^ n • x = 0 := by
  obtain ⟨x, hx, rfl⟩ := B.exists_cls i x
  rw [← B.cls_smul, ← B.cls_zero i]
  exact B.cls_congr _ (h.killed_term i x)

lemma exact₂ : Function.Exact (fun x ↦ (p : ℤ_[p]) ^ n • x) (homologyMap f i) := by
  have e := h.ses.exact₂ i
  rw [homologyMap_smul, homologyMap_id] at e
  exact e.ex

lemma exact₁ : Function.Exact (h.ses.δ i) (fun x ↦ (p : ℤ_[p]) ^ n • x) := by
  have e := h.ses.exact₁ i
  rw [homologyMap_smul, homologyMap_id] at e
  exact e.ex

/-- Canonical injection from reduced cohomology. -/
def incl : ModPow p n (A.homology i) →ₗ[ℤ_[p]] B.homology i :=
  ModPow.liftₗ p n (homologyMap f i).hom.toAddMonoidHom fun _ ↦ by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    exact h.killed i _

@[simp] lemma incl_mk (x : A.homology i) :
    h.incl i (ModPow.mk p n x) = homologyMap f i x :=
  ModPow.liftₗ_mk p n (homologyMap f i).hom.toAddMonoidHom _ x

lemma incl_injective : Function.Injective (h.incl i) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x
  rw [incl_mk, h.exact₂ i _, ModPow.mk_eq_zero]
  rintro ⟨y, rfl⟩
  exact ⟨y, by simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩

/-- Canonical projection to torsion. -/
def proj : B.homology i →ₗ[ℤ_[p]] FGP.tors p n (A.homology (i+1)) :=
  (h.ses.δ i).hom.codRestrict _ fun x ↦
    (Submodule.mem_torsionBy_iff ..).mpr ((h.exact₁ i).apply_apply_eq_zero x)

lemma coe_proj (x : B.homology i) :
    (h.proj i x : A.homology (i+1)) = h.ses.δ i x := rfl

lemma proj_surjective : Function.Surjective (h.proj i) := by
  intro y
  have hy := (Submodule.mem_torsionBy_iff ..).mp y.prop
  obtain ⟨x, hx⟩ := (h.exact₁ i _).mp hy
  exact ⟨x, Subtype.ext hx⟩

lemma exact : Function.Exact (h.incl i) (h.proj i) := by
  intro x
  rw [Subtype.ext_iff, coe_proj, Submodule.coe_zero, (h.ses.exact₃ i).ex x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨ModPow.mk p n y, h.incl_mk i y⟩
  · rintro ⟨y, rfl⟩
    induction y
    rw [incl_mk]
    exact ⟨_, rfl⟩

lemma incl_bijective [Subsingleton (FGP.tors p n (A.homology (i+1)))] :
    Function.Bijective (h.incl i) :=
  ⟨h.incl_injective i, fun y ↦ (h.exact i y).mp (Subsingleton.elim ..)⟩

section
variable [Module.Finite ℤ_[p] (A.homology i)]
  [Module.Finite ℤ_[p] (A.homology (i+1))]

lemma finite : Finite (B.homology i) :=
  finite_of_exact (h.exact i) (h.incl_injective i) (h.proj_surjective i)

lemma alog_modPow :
    alog p (B.homology i) =
      alog p (ModPow p n (A.homology i)) + alog p (FGP.tors p n (A.homology (i+1))) :=
  alog_exact p (h.exact i) (h.incl_injective i) (h.proj_surjective i)

/-- Length formula for cohomology at finite precision. -/
lemma alog :
    alog p (B.homology i) =
      n * Module.finrank ℤ_[p] (A.homology i) +
      alog p (FGP.tors p n (A.homology i)) +
      alog p (FGP.tors p n (A.homology (i+1))) := by
  rw [h.alog_modPow, FGP.alog_modPow]

end

section
variable {A' B' : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  {f' : A' ⟶ B'} (h' : IsReduction n f')
  (a : A ⟶ A') (b : B ⟶ B') (w : a ≫ f' = f ≫ b)

include w

lemma incl_natural (x : ModPow p n (A.homology i)) :
    h'.incl i (ModPow.map p n (homologyMap a i).hom.toAddMonoidHom x) =
      homologyMap b i (h.incl i x) := by
  induction x
  rw [ModPow.map_mk, incl_mk, incl_mk]
  exact ConcreteCategory.congr_hom (homologyMap_square w i) _

lemma proj_natural (x : B.homology i) :
    (h'.proj i (homologyMap b i x) : A'.homology (i+1)) =
      homologyMap a (i+1) (h.proj i x) :=
  h.ses.δ_natural_apply h'.ses a a b (by simp) w i x

end

section
variable {B' : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  {m : ℕ} {f' : A ⟶ B'} (h' : IsReduction m f') (le : m ≤ n)
  (t : B ⟶ B') (w : f ≫ t = f')

include w

lemma incl_desc (x : ModPow p n (A.homology i)) :
    h'.incl i (ModPow.desc le x) = homologyMap t i (h.incl i x) := by
  induction x
  rw [ModPow.desc_mk, incl_mk, incl_mk, ← ModuleCat.comp_apply, ← homologyMap_comp, w]

include le in
lemma proj_desc (x : B.homology i) :
    (h'.proj i (homologyMap t i x) : A.homology (i+1)) =
      (p : ℤ_[p]) ^ (n - m) • (h.proj i x : A.homology (i+1)) := by
  have e := h.ses.δ_natural_apply h'.ses ((p : ℤ_[p]) ^ (n-m) • 𝟙 A) (𝟙 A) t
    (by simp [smul_smul, ← pow_add, show m + (n - m) = n by omega]) (by rw [Category.id_comp, w]) i x
  rw [homologyMap_smul, homologyMap_id] at e
  exact e

/-- Bounded torsion implies that sufficiently long transitions
factor through reduction of integral cohomology. Together with
`incl_desc` and `incl_injective`, this exhibits a pro-isomorphism. -/
lemma range_desc [Module.Finite ℤ_[p] (A.homology (i+1))]
    (bound : m + Common.alog p (Submodule.torsion ℤ_[p] (A.homology (i+1))) ≤ n) :
    Set.range (homologyMap t i) = Set.range (h'.incl i) := by
  have le : m ≤ n := by omega
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    apply (h'.exact i _).mp
    rw [Subtype.ext_iff, h.proj_desc i h' le t w]
    apply (Submodule.mem_torsionBy_iff ..).mp
    have hu : Submodule.torsion ℤ_[p] (A.homology (i+1)) ≤ FGP.tors p (n-m) _ :=
      (FGP.tors_of_le p (by omega)).ge
    apply hu
    exact FGP.tors_le p n (h.proj i x).prop
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := ModPow.desc_surjective le y
    exact ⟨_, (h.incl_desc i h' le t w x).symm⟩

end

end IsReduction

namespace IsReduction

variable {C : ℕ → CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  {f : ∀ n, A ⟶ C n} (h : ∀ n, IsReduction n (f n)) (i : ℤ)
  [Module.Finite ℤ_[p] (A.homology i)]
  [Module.Finite ℤ_[p] (A.homology (i+1))]

include h

lemma slope : ∀ᶠ n in Filter.atTop,
    Common.alog p ((C (n+1)).homology i) =
    Common.alog p ((C n).homology i) + Module.finrank ℤ_[p] (A.homology i) := by
  filter_upwards [FGP.eventually_alog_modPow p (A.homology i),
    Filter.eventually_ge_atTop
      (Common.alog p (Submodule.torsion ℤ_[p] (A.homology (i+1))))]
    with n hn hn'
  rw [(h _).alog_modPow, (h _).alog_modPow, hn,
    FGP.tors_of_le p hn', FGP.tors_of_le p (hn'.trans (Nat.le_succ n)), add_right_comm]

lemma second_difference (n : ℕ) :
    2 * Common.alog p ((C (n+1)).homology i) =
    Common.alog p ((C n).homology i) +
    Common.alog p ((C (n+2)).homology i) +
    FGP.mult p (A.homology i) (n+1) +
    FGP.mult p (A.homology (i+1)) (n+1) := by
  rw [(h _).alog, (h _).alog, (h _).alog, Nat.add_mul n 1, Nat.add_mul n 2]
  have e := FGP.second_difference p n (A.homology i)
  have e' := FGP.second_difference p n (A.homology (i+1))
  omega

end IsReduction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
