module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Weil
import Mathlib.RingTheory.Unramified.LocalStructure
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPoint
import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.EtAbsolute

/-!
# Semilinear trace formula via absolutely factoring Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open CategoryTheory.Limits OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [Field k] (X : SchFT k)

-- As in Geo.RET.Reduce.
private lemma lqf {X Y : Scheme} (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  let := (f.appLE U V e).hom.toAlgebra
  have := (Etale.etale_appLE (f := f) hU hV e).toAlgebra
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

private lemma finite_fixed [IsAlgClosed k] (F : X ⟶ X) [Etale (FrobFixed.eqMap F)] :
    Finite (FrobFixed.Fixed F) := by
  rcases isEmpty_or_nonempty (FrobFixed.Fixed F) with _|⟨⟨x⟩⟩
  · infer_instance
  have p : 0 < Nat.card (FrobFixed.Fixed F) := by
    rw [FrobFixed.card, Nat.card_pos_iff]
    refine ⟨⟨(equalizer.lift x.val (x.2.2.trans (Category.comp_id _).symm))
      (IsLocalRing.closedPoint k)⟩, ?_⟩
    have := lqf (FrobFixed.eqMap F)
    exact Set.finite_univ_iff.mp ((FrobFixed.eqMap F).finite_preimage Set.finite_univ)
  exact (Nat.card_pos_iff.mp p).2

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private abbrev absF (n : ℕ) : X.X ⟶ X.X :=
  X.X.iterateFrobenius p (X.natCast_zero p (CharP.cast_eq_zero k p)) n

private lemma absF_pt (n : ℕ) {R : Type} [CommRing R] [CharP R p] (x : Sp R ⟶ X.X) :
    x ≫ absF X p n = Sp.map (iterateFrobenius R p n) ≫ x := by
  rw [← Scheme.iterateFrobenius_Sp]
  exact Scheme.iterateFrobenius_naturality ..

private lemma fixed_etale (F : X ⟶ X) {n : ℕ} (hn : 0 < n)
    (f : X.X ⟶ X.X) (eq : F.hom = absF X p n ≫ f) :
    Etale (FrobFixed.eqMap F) := by
  let i := equalizer.ι F.hom (𝟙 _)
  have fixed : i ≫ F.hom = i := (equalizer.condition ..).trans (Category.comp_id _)
  have : FormallyUnramified (FrobFixed.eqMap F) := by
    apply FormallyUnramified.of_hom_ext
    intro R S φ sur sq a b e _
    cases subsingleton_or_nontrivial R
    · have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
      exact isInitialOfIsEmpty.hom_ext _ _
    have : CharP R p := charP_of_injective_ringHom (Sp.pre (a ≫ i ≫ X.π)).injective _
    have sub : RingHom.ker φ.hom ≤ RingHom.ker (iterateFrobenius R p n) := by
      intro x hx
      rw [RingHom.mem_ker, iterateFrobenius_def, ← Ideal.mem_bot, ← sq]
      exact Ideal.pow_le_pow_right (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)
        (Ideal.pow_mem_pow hx _)
    let v := φ.hom.liftOfSurjective sur ⟨_,sub⟩
    have he : v.comp φ.hom = iterateFrobenius R p n := φ.hom.liftOfSurjective_comp ..
    have fixed : i ≫ absF X p n ≫ f = i :=
      (congrArg (i ≫ ·) eq.symm).trans fixed
    rw [← cancel_mono i, ← fixed, ← Category.assoc, ← Category.assoc b,
      ← Category.assoc _ (absF ..), ← Category.assoc _ (absF ..),
      absF_pt, absF_pt, ← he, Sp.map_comp]
    simpa only [Category.assoc] using!
      congrArg (fun t => Sp.map v ≫ t ≫ i ≫ f) e
  exact Etale.of_formallyUnramified_of_flat _

lemma semi_trace [EtaleOrientation] [CycleThm.{1}] [FixedPointThm.{1}]
    [IsAlgClosed k] [IsProjective X.π]
    {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
    {n : ℕ} (hn : 0 < n)
    (σ : k →+* k) (hσ : ∀ x, (σ x) ^ (p^n) = x)
    (f : X.X ⟶ X.X) (hf : f ≫ X.π = X.π ≫ Sp.map σ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Finite (semiFixed X f σ) ∧
    ∑ i ∈ Finset.range (2*d+1), (-1)^i * LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ i f) =
      (Nat.card (semiFixed X f σ) : ℚ_[ℓ]) := by
  let t := iterateFrobenius k p n
  have h1 : Sp.map t ≫ Sp.map σ = 𝟙 _ := by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext hσ)
  have h2 : Sp.map σ ≫ Sp.map t = 𝟙 _ := by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext fun x =>
      (map_pow σ x (p^n)).trans (hσ x))
  let F : X ⟶ X := ⟨absF X p n ≫ f, by
    have ha : absF X p n ≫ X.π = X.π ≫ Sp.map t := by
      unfold t; rw [← Scheme.iterateFrobenius_Sp]
      exact (Scheme.iterateFrobenius_naturality ..).symm
    rw [Category.assoc, hf, ← Category.assoc, ha, Category.assoc, h1, Category.comp_id]⟩
  have := fixed_etale X p F hn f rfl
  have := finite_fixed X F
  let e : semiFixed X f σ ≃ FrobFixed.Fixed F := Equiv.subtypeEquivRight fun x => by
    refine and_congr_right fun _ => ?_
    change _ ↔ x ≫ absF X p n ≫ f = _
    rw [← Category.assoc, absF_pt, Category.assoc]
    constructor
    · intro g
      rw [g, ← Category.assoc, h1, Category.id_comp]
    · intro g
      exact ((Category.id_comp _).symm.trans (congrArg (· ≫ x ≫ f) h2.symm)).trans
        ((Category.assoc ..).trans (congrArg (Sp.map σ ≫ ·) g))
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  have pull (i) : Et.pullQ ℓ i f = Et.pullQ ℓ i F.hom := by
    rw [show F.hom = absF X p n ≫ f from rfl, etQ_comp, absF, etQ_absolute, LinearMap.id_comp]
  simp_rw [pull, Nat.card_congr e, FrobFixed.card]
  obtain ⟨z⟩ := EtBasis.nonempty hℓ
  exact FixedPointThm.trace (etaleQ.strong z)
    ⟨SmoothOfRelativeDimension.smooth d X.π, inferInstance⟩ hd F inferInstance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
