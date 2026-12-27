module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# No escape to the tail

On admissible parity totals (`Sums p A`), torsion lengths add, per
parity (`Sums.price`). Also, projections are still jointly monic after
localization (`Sums.ext`); in particular a rational identification on
the individual degrees making the family based suffices also after
taking totals (`Sums.based`).

We do *not* assume localization commutes with infinite products.
Instead, we show that the torsion of a parity total really is the
product of torsions. Indeed its length dominates every finite subsum;
hence it dominates even the sum, the length of the product. Since
admissibility ensures this length is finite, this forces the inclusion
of the total's torsion into the product to be an isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Probe SharedCat P3.Vol

variable {P : Probe.{0}} {p : ℕ} {W : P.RAb} {A : ℤ → P.RAb} {i : ZMod 2}

local notation:max "F" => Frac.functor (some p)
local notation:max "♭" => CategoryTheory.Functor.map F
local notation:max "𝒬" => Frac.obj (some p)
local notation:max "η" => Frac.ι (some p)
local notation:max "τ" x:max => kernel (η x)

lemma entropy_tot [P.Saturated] (A : ℤ → P.RAb) (i : ZMod 2) :
    (tot A i).entropy = ∑' n : Idx i, (A n).entropy := by
  let e : tot A i ≅ RAb.pi (fun n : Idx i => A n) :=
    limit.isoLimitCone ⟨_, RAb.piIsLimit _⟩
  rw [RAb.entropy_iso e, RAb.entropy_pi]

lemma price_lower :
    (∑' n : Idx i, (τ (A n)).entropy) ≤ (τ (tot A i)).entropy := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  let K (n : S) := τ (A n.val)
  let f : ⨁ K ⟶ tot A i :=
    biproduct.desc fun n ↦ kernel.ι _ ≫ tot.ι A _ n.val.property
  have pr (n : S) : f ≫ tot.π A _ n.val.property = biproduct.π K n ≫ kernel.ι _ := by
    apply biproduct.hom_ext'; intro k
    by_cases e : k = n
    · subst k; simp [f]
    · have ne : k.val.val ≠ n.val.val := fun h ↦ e (Subtype.ext (Subtype.ext h))
      simp [f, tot.ι_π_ne _ ne, biproduct.ι_π_ne_assoc _ e]
  have : Mono f := by
    refine ⟨fun a b eq ↦ biproduct.hom_ext _ _ fun n ↦ ?_⟩
    rw [← cancel_mono (kernel.ι (η (A n.val))), assoc, assoc, ← pr, ← assoc, eq, assoc]
  have z : f ≫ η _ = 0 := by
    apply biproduct.hom_ext'; intro k; unfold f
    rw [biproduct.ι_desc_assoc, assoc, ← Frac.ι_map,
      kernel.condition_assoc, zero_comp, comp_zero]
  let g := kernel.lift _ f z
  have : Mono g := mono_of_mono_fac (kernel.lift_ι _ f z)
  rw [← Finset.sum_attach]
  exact (elen_biproduct K).ge.trans (elen_le_of_mono g)

variable [P.Saturated]

namespace Sums

variable (h : Sums p A)
include h

/-- Unit torsion is the product of unit torsions. -/
lemma product (i : ZMod 2) :
    ∃ e : τ (tot A i) ≅ tot (fun n ↦ τ (A n)) i,
      e.hom ≫ tot.map (fun n ↦ kernel.ι (η (A n))) i = kernel.ι (η (tot A i)) := by
  have a := tot.exact_map (i := i) fun n ↦ ExactPair.kernel (η (A n))
  have := tot.mono_map (fun n ↦ kernel.ι (η (A n))) (fun n ↦ inferInstance) i
  have z : kernel.ι (η (tot A i)) ≫ tot.map (fun n ↦ η (A n)) i = 0 := by
    refine tot.ext fun _ _ ↦ ?_
    rw [assoc, tot.map_π, ← Frac.ι_map, kernel.condition_assoc, zero_comp, zero_comp]
  let e := a.lift _ z
  have : Mono e := mono_of_mono_fac (a.lift_f _ z)
  have : IsIso e := isIso_of_mono_of_elen_le e
    ((entropy_tot _ _).le.trans price_lower) (h i).finite_kernel_ι
  exact ⟨asIso e, a.lift_f _ z⟩

lemma price (i : ZMod 2) :
    (τ (tot A i)).entropy = ∑' n : Idx i, (τ (A n)).entropy := by
  obtain ⟨e, _⟩ := h.product i
  exact (RAb.entropy_iso e).trans (entropy_tot _ i)

private lemma inject :
    Mono (♭ (tot.map (fun n ↦ η (A n)) i)) := by
  obtain ⟨e, he⟩ := h.product i
  have a : ExactPair (kernel.ι (η (tot A i))) (tot.map (fun n ↦ η (A n)) i) := by
    rw [← he, exactPair_epi_comp_iff]
    exact tot.exact_map fun n ↦ ExactPair.kernel _
  apply (a.map F).mono_iff.mpr
  exact ((ExactPair.kernel _).map F).mono_iff.mp inferInstance

lemma ext {f g : W ⟶ 𝒬 (tot A i)}
    (eq : ∀ n hn, f ≫ ♭ (tot.π A n hn) = g ≫ ♭ (tot.π A n hn)) :
    f = g := by
  let a := tot.map (fun n ↦ η (A n)) i
  let b := tot.lift (i := i) fun n hn ↦ ♭ (tot.π A n hn)
  have ab : η (tot A i) ≫ b = a :=
    tot.ext fun _ _ ↦ by rw [assoc, tot.lift_π, tot.map_π, Frac.ι_map]
  have : Mono (♭ a) := h.inject
  have : Mono b := mono_of_mono_fac (show b ≫ η _ = ♭ a by
    rw [← Frac.ι_map, ← Frac.map_ι, ← Functor.map_comp, ab])
  rw [← cancel_mono b]
  exact tot.ext fun n hn ↦ by rw [assoc, assoc, tot.lift_π, eq]

lemma zero (z : ∀ n, IsZero (𝒬 (A n))) (i : ZMod 2) : IsZero (𝒬 (tot A i)) :=
  (IsZero.iff_id_eq_zero _).mpr (h.ext fun n _ ↦ (z n).eq_of_tgt _ _)

lemma based {b : 𝒬 W ⟶ 𝒬 (A 1)} (iso : IsIso b)
    (z : ∀ n ≠ 1, IsZero (𝒬 (A n))) : Based A b := by
  refine ⟨⟨(IsZero.iff_id_eq_zero _).mpr (h.ext fun n hn ↦
    (z n (by rintro rfl; simp at hn)).eq_of_tgt _ _), ?_⟩, h⟩
  have h1 : ((1 : ℤ) : ZMod 2) = 1 := by simp
  have eq : ♭ (tot.ι A 1 h1) ≫ ♭ (tot.π A 1 h1) = 𝟙 _ := by simp [← Functor.map_comp]
  have : IsIso (♭ (tot.ι A 1 h1)) := by
    refine ⟨_, eq, h.ext fun n hn ↦ ?_⟩
    by_cases e : n = 1
    · subst n; rw [assoc, eq, comp_id, id_comp]
    · exact (z n e).eq_of_tgt _ _
  unfold odd
  infer_instance

lemma member (n : ℤ) : Adm p (A n) := by
  let f := tot.ι A n rfl
  let g := tot.π A n rfl
  have w : f ≫ g = 𝟙 _ := tot.ι_π ..
  have : Mono f := mono_of_mono_fac w
  refine (h n).of_exact (h n) (ExactPair.of_isKernel
    (show f ≫ (𝟙 _ - g ≫ f) = 0 by rw [comp_sub, comp_id, ← assoc, w, id_comp, sub_self])
    (KernelFork.IsLimit.ofι _ _ (fun k _ ↦ k ≫ g) (fun k hk ↦ ?_) (fun k _ a ha ↦ ?_)))
  · rw [assoc]
    exact (sub_eq_zero.mp (by simpa using hk)).symm
  · rw [← ha, assoc, w, comp_id]

lemma iso {B : ℤ → P.RAb} (e : ∀ n, A n ≅ B n) : Sums p B := by
  intro i
  have := tot.isIso_map (fun n ↦ (e n).hom) i fun _ ↦ inferInstance
  exact (h i).iso (asIso (tot.map (fun n ↦ (e n).hom) i))

lemma budget : ∑' n, (τ (A n)).entropy < ⊤ := by
  rw [← ENNReal.tsum_fiberwise _ (fun n : ℤ ↦ (n : ZMod 2)), tsum_fintype]
  refine lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun i _ ↦ ?_)
  change ∑' n : Idx i, (τ (A n)).entropy ≠ ⊤
  rw [← h.price]
  exact (h i).finite_kernel_ι

end Sums

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
