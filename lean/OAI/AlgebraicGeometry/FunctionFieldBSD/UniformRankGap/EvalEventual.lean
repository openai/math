module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalLocal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Integral
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalAlgebra
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.SplitAt
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

/-!
# Eventual splitting of evaluation

Suppose a homeomorphic endomorphism `Q` is contracting on local rings
(e.g. a Frobenius). For a vector bundle on an integral proper variety,
after pushing forward by powers of `Q`, evaluation becomes injective with
bundle cokernel (assuming that the pushforwards are bundles).
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function Filter Module IsLocalRing

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
attribute [local instance] OAI.AlgebraicGeometry.FunctionFieldBSD.Gamma3.instLoc

/-- Splitting of evaluation in terms of a finite k-basis. -/
@[expose] public def EvalSplit (M : X.Mod) (π : X ⟶ Sp k) : Prop :=
  letI := Module.compHom M.Sections π.spSections
  ∃ r : ℕ, ∃ v : Basis (Fin r) k M.Sections, ∀ x, ∃ u, u ∘ₗ fromFree (⇑v) x = LinearMap.id

private def Separates (M : X.Mod) (x : X) (I : Ideal (X.𝒪 x)) : Prop :=
  ∀ s : M.Sections, s x () ∈ I • (⊤ : Submodule (X.𝒪 x) (M x)) → s = 0

variable {M : X.Mod}

private lemma Separates.mono {x : X} {I J : Ideal (X.𝒪 x)}
    (h : M.Separates x I) (le : J ≤ I) : M.Separates x J :=
  fun s hs => h s (Submodule.smul_mono le le_rfl hs)

private lemma separates_fwd (f : X ⟶ Y) (hf : Topology.IsInducing f) (x : X)
    (I : Ideal (Y.𝒪 (f x))) :
    (M.fwd f).Separates (f x) I ↔ M.Separates x (I.map (f.map𝒪 x)) := by
  unfold Separates
  have b := (M.isPush_counit f).bijective_sections
  have s := (M.isPush_counit f).bijective_of_isInducing hf x
  rw [b.surjective.forall]
  apply forall_congr' fun z => ?_
  rw [Map.sections_apply, ← (M.counit f x).mem_smul_top_iff s,
    ← map_zero (M.counit f).sections, b.injective.eq_iff]

section

variable (π : X ⟶ Sp k) [IsProper π]

include π in
private lemma separates_pow [IsIntegral X] [IsLocallyNoetherian X]
    (hm : M.VB) (x : X) :
    ∃ n : ℕ, M.Separates x (maximalIdeal _ ^ n) := by
  let := Module.compHom M.Sections π.spSections
  have := hm.fp.finite_sections π
  have := (hm x).finite
  have : IsNoetherianRing (X.𝒪 x) := inferInstanceAs (IsNoetherianRing (X.Os x))
  exact (M.evalScalar π x).exists_pow_smul_separating (hm.sections_stalk_injective x)
    (Ideal.IsPrime.ne_top inferInstance)

variable [IsAlgClosed k]

private lemma separates_basis (hm : M.VB) {x : X} (hx : IsClosed {x}) :
    letI := Module.compHom M.Sections π.spSections
    ∀ v : Basis ι k M.Sections,
    M.Separates x (maximalIdeal _) ↔
      ∃ u, u ∘ₗ fromFree (⇑v) x = LinearMap.id := by
  let := Module.compHom M.Sections π.spSections
  intro v
  rw [fromFree_split_iff π hx (hm x), Separates, v.equivFun.symm.surjective.forall]
  refine forall_congr' (fun c => ?_)
  rw [LinearEquiv.map_eq_zero_iff]
  change (M.evalScalar π x (v.equivFun.symm c) ∈ _ → _) ↔ _
  simp only [Basis.equivFun_symm_apply, map_sum, LinearMap.map_smulₛₗ]
  rfl

include π in
private lemma separates_locus (hm : M.VB) :
    ∃ U : Set X, IsOpen U ∧ (∀ x, IsClosed {x} →
      (M.Separates x (maximalIdeal _) ↔ x ∈ U)) ∧ (U = Set.univ → M.EvalSplit π) := by
  let := Module.compHom M.Sections π.spSections
  have := hm.fp.finite_sections π
  let v := finBasis k M.Sections
  refine ⟨_, (fromFree (⇑v)).isOpen_splitAt (X.𝒪.vb_free _).fp.ft hm.fp,
    fun x hx => separates_basis π hm hx v, fun e => ⟨_, v, fun x => ?_⟩⟩
  exact e.ge (Set.mem_univ x)

end

-- A compactness observation using closed points rather than a Jacobson lemma.
private lemma eventually_univ {X : Type} [TopologicalSpace X] [CompactSpace X] [T0Space X]
    (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hm : ∀ x, IsClosed {x} → Monotone (fun n => x ∈ U n))
    (hc : ∀ x, IsClosed {x} → ∃ n, x ∈ U n) :
    ∀ᶠ n in atTop, U n = Set.univ := by
  have full {V : Set X} (o : IsOpen V) (c : ∀ x, IsClosed {x} → x ∈ V) : V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    obtain ⟨y,hy,h⟩ := o.isClosed_compl.exists_closed_singleton ⟨x,hx⟩
    exact hy (c y h)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (full (isOpen_iUnion ho) (fun x h => Set.mem_iUnion.mpr (hc x h))).ge
  refine eventually_atTop.mpr ⟨t.sup id, fun n hn => full (ho n) (fun x hx => ?_)⟩
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact hm x hx ((Finset.le_sup (f := id) hi).trans hn) hu

/-- After sufficiently many pushes, evaluation splits locally. -/
public lemma VB.eventually_evalSplit [IsAlgClosed k] [IsIntegral X] (hm : M.VB)
    (π : X ⟶ Sp k) [IsProper π]
    (Q : X ⟶ X)
    (hq : ∀ x, Ideal.map (Q.mapOs x) (maximalIdeal _) ≤ maximalIdeal _ ^ 2)
    (f : ℕ → (X ⟶ X)) (f₀ : f 0 = 𝟙 X) (fs : ∀ n, f (n+1) = f n ≫ Q)
    (hh : ∀ n, IsHomeomorph (f n)) (vb : ∀ n, (M.fwd (f n)).VB) :
    ∀ᶠ n in atTop, (M.fwd (f n)).EvalSplit π := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  let J n (x : X) := Ideal.map ((f n).mapOs x) (maximalIdeal _)
  have shr n x : J (n+1) x ≤ J n x ^ 2 := by
    unfold J
    erw [fs, Scheme.Hom.comp_mapOs, ← Ideal.map_map, ← Ideal.map_pow]
    exact Ideal.map_mono (hq _)
  have small n x : J n x ≤ maximalIdeal _ ^ (2^n) := by
    induction n with
    | zero =>
      unfold J
      erw [pow_zero, pow_one, f₀, Scheme.Hom.id_mapOs, Ideal.map_id]
      exact le_rfl
    | succ n ih =>
      rw [pow_succ, pow_mul]
      exact (shr _ _).trans (Ideal.pow_right_mono ih _)

  choose U ho hu hs using fun n => separates_locus π (vb n)
  let V n := (f n) ⁻¹' U n
  have loc n x (hx : IsClosed {x}) :
      M.Separates x (J n x) ↔ x ∈ V n := by
    have hy : IsClosed {f n x} := by simpa using (hh n).isClosedMap _ hx
    exact (separates_fwd _ (hh n).isInducing x _).symm.trans (hu n _ hy)

  have mono x (hx : IsClosed {x}) : Monotone (fun n => x ∈ V n) :=
    monotone_nat_of_le_succ fun n h =>
      (loc _ x hx).mp <| ((loc _ x hx).mpr h).mono
        ((shr n x).trans (Ideal.pow_le_self (by decide)))
  have cover x (hx : IsClosed {x}) : ∃ n, x ∈ V n := by
    obtain ⟨n,hn⟩ := separates_pow π hm x
    exact ⟨n,(loc _ _ hx).mp <| hn.mono
      ((small n x).trans (Ideal.pow_le_pow_right Nat.lt_two_pow_self.le))⟩

  filter_upwards [eventually_univ V
    (fun n => (ho n).preimage (hh n).continuous) mono cover] with n e
  apply hs
  apply (hh n).surjective.preimage_injective
  exact e

end OAI.NumberTheory.Transcendence.ModSh
