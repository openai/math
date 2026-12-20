module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Descent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.HS
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FFChar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strong
import OAI.NumberTheory.Transcendence.Geo.Limit.Local

/-!
# From geometric Strong Tate to the finite-field theorem
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

/-- The geometric input. -/
public structure Adequate {Ω : Type} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (ℓ : ℕ) [Fact ℓ.Prime] (X : SchFT Ω) : Prop where
  tate : StrongTate p ℓ X
  weight : ∀ᶠ n in highly, ∀ x : HZ ℓ X.X 1, pullZ ℓ 1 (motion p X n) x = x → x = 0

variable {k Ω : Type} [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  {Y : SchFT k} {X : SchFT Ω} (c : Geo Y X)
  {ℓ : ℕ} [Fact ℓ.Prime] (h : (ℓ : k) ≠ 0)

/-- Consequences over the finite field. -/
public structure Conclusion : Prop where
  cycleQ : Surjective (cycleQ ℓ c h {geometric k Ω})
  cycleZ (S : Set Gal(Ω/k)) (hs : geometric k Ω ∈ S) : Surjective (cycleZ ℓ c h S)
  br : Finite (AddCommGroup.primaryComponent (br Y.X) ℓ)


lemma setup : HS.Setup c.hom (galMap c (geometric k Ω)) := by
  refine .mk c.pb (galMap_fst ..) (.inr fun x => ?_) (galMap_snd ..)
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, ← FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  exact AlgEquiv.apply_symm_apply _ x

section
open Limits

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] [FFAlg Ω]

omit [IsAlgClosure k Ω] in
lemma compatible : ∀ᶠ n in highly, motion p X n ≫ c.hom = c.hom := by
  have : IsFP X.π := {}
  have : IsFP Y.π := {}
  have : IsFP (terminal.from (Sp k)) := Spread.Tower.isFP_spec_finiteType k
  have : IsFP (terminal.from Y.X) := by
    rw [terminal.hom_ext (terminal.from Y.X) (Y.π ≫ terminal.from (Sp k))]
    infer_instance
  exact (tendsto_iterateFrobenius Ω p).eventually (MotivicAction.absolute X.π c.hom)


variable [CharP k p] (a : Adequate p ℓ X)
  [HS.{0}] [Descent] (fin : FiniteCoh ℓ X.X)
include c a fin

lemma rational :
    Surjective (LinearMap.liftBaseChange ℚ_[ℓ] (c1Q (.of_field Y.π h)).toIntLinearMap) := by
  -- A high motion fixes every arithmetic pullback. Thus arithmetic H¹
  -- restricts to zero; arithmetic H² restricts to geometric divisor span.
  obtain ⟨n, comm, wt, st⟩ := ((compatible c p).and (a.weight.and a.tate)).exists
  have zero (y) : pullZ ℓ 1 c.hom y = 0 :=
    wt _ (by rw [← pullZ_comp_apply, comm])
  let g := Good.of_field Y.π h
  have inj := Hochschild.injectiveQ (setup c) g fin (show (1:ℤ)+1=2 by rfl) zero
  intro y
  have geom : pullQ ℓ 2 c.hom y ∈ spanQ (g.pull c.hom) := by
    obtain ⟨q, y, rfl⟩ := exists_smul_toQ y
    rw [map_smul, pullQ_toQ]
    apply Submodule.smul_mem
    apply toQ_span
    have := fin.finiteZ 2
    rw [mem_spanZ, toBrZ_pull]
    exact st _ (by rw [← brPullZ_comp_apply, comm])
  obtain ⟨z,hz⟩ := Descent.descend p c h ⟨_,mem_invQ_of_pull ℓ c _ y⟩ geom
  exact ⟨z, inj (congrArg Subtype.val hz)⟩

lemma conclude : Conclusion c h := by
  let g := Good.of_field Y.π h
  have sur := rational c h p a fin
  have ar := Hochschild.finite (setup c) g fin
  have sp : spanQ g = ⊤ := by
    have t := LinearMap.range_eq_top.mpr sur
    rw [LinearMap.range_liftBaseChange] at t
    exact t
  have integral (y) : y ∈ spanZ g := by
    have := ar.finiteZ 2
    rw [← saturated, sp]
    trivial
  constructor
  · intro x
    obtain ⟨y,hy⟩ := Hochschild.liftQ (setup c) g fin x.val (x.2 _ rfl)
    obtain ⟨z,rfl⟩ := sur y
    exact ⟨z,Subtype.ext hy⟩
  · intro S hs x
    obtain ⟨y,hy⟩ := Hochschild.liftZ (setup c) g fin x.val (x.2 _ hs)
    have hy' : y ∈ LinearMap.range (LinearMap.liftBaseChange ℤ_[ℓ] (c1Z g).toIntLinearMap) := by
      rw [LinearMap.range_liftBaseChange]
      exact integral y
    obtain ⟨z,rfl⟩ := hy'
    exact ⟨z,Subtype.ext hy⟩
  · apply Tate.finite_primary _ _ ar.finiteBrTorsion
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨y,rfl⟩ := toBrZ_surjective g x
    exact toBrZ_zero_of_span g (integral y)

end

public lemma of_adequate [HS.{0}] [Descent] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness] [IsProper X.π]
    (adequate : ∀ [IsAlgClosed Ω] [FFAlg Ω]
      (p : ℕ) [Fact p.Prime] [CharP Ω p],
      ℓ ≠ p → (ℓ : Ω) ≠ 0 → Adequate p ℓ X) :
    Conclusion c h := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : FFAlg Ω := ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have h' : (ℓ : Ω) ≠ 0 := by rwa [← map_natCast (algebraMap k Ω), map_ne_zero]
  have := (algebraMap k Ω).charP (algebraMap k Ω).injective (ringChar Ω)
  have ne : ℓ ≠ ringChar Ω := by rintro rfl; exact h' (by simp)
  have : Fact (ringChar Ω).Prime := ⟨ff_prime Ω⟩
  exact conclude c h _ (adequate _ ne h') (FiniteCoh.of_proper X.π h')

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
