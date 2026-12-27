module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Regulator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Anti.Anti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Form.TwistLocal

/-!
# Local factors

Here over ℚ. At the old good places, component groups are still trivial
after extension. At the old bad places, split completely, we just need
the base Tamagawa input. For twists we factor 2 through the restriction,
recovering Tamagawa triviality even at new ramified primes.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common BSDSpec.Abelian BSDSpec.P8.VII NumberField

variable {F : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
variable {A : AV ℚ}

local notation "G" => Gal(F/ℚ)
local notation "U" => upper A F
local notation "d₀" => Module.finrank ℚ F

namespace Factors

private lemma split (w : FPlace F)
    (i : F →ₐ[ℚ] ℚ_[w.p]) :
    Surjective (algebraMap ℚ_[w.p] w.Completion) := by
  let j := IsScalarTower.toAlgHom ℚ ℚ_[w.p] w.Completion
  let f := j.comp i
  rw [← Set.range_eq_univ]
  rw [← (algebraMap_isometry ℚ_[w.p] w.Completion).isClosedEmbedding.isClosed_range.closure_eq]
  apply Dense.closure_eq
  apply Dense.mono _ w.dense
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := (f.restrictNormal' F).surjective x
  exact ⟨i x, (f.restrictNormal_commutes F x).symm⟩

private lemma behavior (w : FPlace F) (s : Nonempty (F →ₐ[ℚ] (w.below ℚ).Completion)) :
    w.ramificationIdx ℚ = 1 ∧ (U).tamagawa w = A.tamagawa (w.below ℚ) := by
  rw [w.below_rat] at s ⊢
  have hs := split w s.some
  constructor
  · let e := LinearEquiv.ofBijective (Algebra.linearMap ℚ_[w.p] w.Completion)
      ⟨(algebraMap ℚ_[w.p] w.Completion).injective, hs⟩
    have d : w.localDegree = 1 := e.symm.finrank_eq.trans (Module.finrank_self _)
    rw [w.localDegree_eq] at d
    exact Nat.eq_one_of_dvd_one ⟨_, d.symm⟩
  have sq := IsScalarTower.algebraMap_eq ℚ ℚ_[w.p] w.Completion
  let v := ratPlace w.p
  let l : FiniteLocal v.toPrime := ⟨w.Completion, w.p, by
    rw [sq]
    exact hs.denseRange.comp v.dense (continuous_algebraMap ..), by
      intro x
      rw [sq, RingHom.comp_apply, norm_algebraMap']
      exact v.norm_le_one_iff x⟩
  change (A.bc ((algebraMap F w.Completion).comp (algebraMap ℚ F))).localTamagawa = _
  rw [← IsScalarTower.algebraMap_eq]
  exact A.tamagawa_eq_completion v l

section

variable {k : Type} [NontriviallyNormedField k] [LocalFld k]

private lemma tame_iff (B : AV k) : B.localTamagawa = 1 ↔
    Surjective (B.special.neutralι.onPts (LocalRes k)) := by
  rw [← AddMonoidHom.range_eq_top, ← AddSubgroup.index_eq_one]
  rfl

private lemma tame_of (B C : AV k) (h : B.localTamagawa = 1)
    (f : B.Hom C) (sur : Surjective (f.onPts k)) : C.localTamagawa = 1 := by
  rw [tame_iff] at h ⊢
  rintro y
  obtain ⟨y, rfl⟩ := Door.reduction C y
  obtain ⟨x, rfl⟩ := sur y
  rw [B.reducePts_naturality]
  obtain ⟨z, hz⟩ := h (B.reducePts x)
  rw [← hz]
  exact ⟨_, GS.neutralMap_app ..⟩

end

end Factors
open Factors

namespace Firm

variable (r : Firm A F)
include r

lemma goodRam : A.GoodRam F := by
  intro w
  rcases r.doors (w.below ℚ) with h|h
  · exact .inr (behavior (A := A) w h).1
  · exact .inl h.1

lemma period [IsTotallyReal F] (dim : A.dim = 2) :
    (U).period = A.period ^ d₀ / discr F := by
  have h : 0 < (discr F : ℝ) := by
    rw [Int.cast_pos, ← Int.sign_eq_one_iff_pos, sign_discr,
      IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero]
  have e := A.period_bc_totallyReal F r.goodRam
  rw [dim, abs_of_pos h, Real.sq_sqrt h.le] at e
  rw [eq_div_iff h.ne', mul_comm]
  exact e

lemma tame_upper (w : FPlace F) : (U).tamagawa w = 1 := by
  rcases r.doors (w.below ℚ) with h|⟨g, -⟩
  · exact (behavior w h).2.trans (r.tame _)
  · exact ((g.kills 1).bc w (.inl g)).tamagawa_eq_one

lemma tame_weil (v : FPlace ℚ) : (Weil F A).tamagawa v = 1 :=
  ((U).tamagawa_res v).trans (Finset.prod_eq_one fun _ _ => r.tame_upper _)

lemma tame_form {χ : BSDSpec.P8.VII.Char G} (T : Form A χ) (hi : Injective χ) (v : FPlace ℚ) :
    T.B.tamagawa v = 1 := by
  let B := (Weil F A).locAV v
  let C := T.B.locAV v
  rcases r.doors v with split|⟨g, oddle, h⟩
  · obtain ⟨f, hf⟩ := T.retract split.some
    apply tame_of B C (r.tame_weil v) f
    exact fun x => ⟨_, congr($(hf).app (.id _) x)⟩
  have odd : ((2:ℕ) : LocalRes v.Completion) ≠ 0 := by
    have := v.charP_localRes
    exact fun e => oddle ((Nat.prime_dvd_prime_iff_eq v.p.property Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff _ v.p.val _).mp e))
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  by_cases hr : ∀ τ ∈ localInertia v.Completion, Form.localSign χ v i τ = 1
  · exact (T.local_good v i odd g hr).localTamagawa_eq_one
  -- New ramification. Doubles lift through trace, and local points are
  -- uniquely n-divisible for n prime to the residue characteristic.
  have hush := h.resolve_right (fun hu => hr (Form.localSign_inertia v i hu))
  push Not at hr
  obtain ⟨τ, hτ, hne⟩ := hr
  have neg := (Int.units_eq_one_or _).resolve_left hne
  have onto : Surjective χ := by
    intro y
    rcases Int.units_eq_one_or y with rfl|rfl
    · exact ⟨_, map_one χ⟩
    · exact ⟨_, neg⟩
  have d : Nat.card G = 2 :=
    (Nat.card_congr (Equiv.ofBijective _ ⟨hi, onto⟩)).trans (by simp)
  have hp := Anti.div_transfer (A := A.locAV v) g odd hush (Form.localSign χ v i)
    ⟨τ, hτ, neg⟩ C (T.localIso v i) (T.localIso_action v i)
  apply tame_of B C (r.tame_weil v) (T.trace.baseChange _)
  intro x
  obtain ⟨y, rfl⟩ := (hp _ odd).2 x
  have e : T.β ≫ T.trace = (2 : ℕ) • 𝟙 _ := by rw [T.β_trace, d]
  exact ⟨_, congr($(e).app (algebraMap ℚ v.Completion) y)⟩

end Firm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
