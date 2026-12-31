module

public import OAI.ArithmeticGeometry.Langlands.AlgHeckeChar.AlgHecke
public import OAI.ArithmeticGeometry.Langlands.Avatar.Correction

import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FiniteIdeleStructure

/-!
# Balanced characters: existence and algebraicity

Late here we do not need control of ramification beyond the level.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Avatar

open NumberTheory.Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

open Topology

private lemma avoiding (s : Set (QpBar p)ˣ) (hs : s.Finite) :
    ∃ H : Subgroup (QpBar p)ˣ, (H : Set (QpBar p)ˣ) ∈ 𝓝 1 ∧ ∀ x ∈ s, x ∈ H → x = 1 := by
  let t := (Units.val '' s) \ {1}
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    ((hs.image Units.val).sdiff.isClosed.isOpen_compl.mem_nhds (show 1 ∈ tᶜ by simp [t]))
  let ε := min r 1
  have he : 0 < ε := lt_min hr one_pos
  let a (x : (QpBar p)ˣ) := dist (x : QpBar p) 1
  have norm (x) (hx : a x < ε) : ‖(x : QpBar p)‖ = 1 := by
    have h := IsUltrametricDist.dist_triangle_max (x : QpBar p) 1 0
    have h' := IsUltrametricDist.dist_triangle_max (1 : QpBar p) x 0
    rw [dist_comm 1 (x : QpBar p)] at h'
    have hx' := hx.trans_le (min_le_right r 1)
    simp only [dist_zero_right,norm_one] at h h'
    unfold a at hx'
    grind
  let H : Subgroup (QpBar p)ˣ :=
    { carrier := {x | a x < ε}
      one_mem' := by simp [a,he]
      mul_mem' := by
        intro x y hx hy
        change dist ((x : QpBar p) * y) 1 < ε
        apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (x : QpBar p) _)
        apply max_lt _ hx
        rw [dist_eq_norm_sub, ← mul_sub_one,norm_mul,norm x hx,one_mul, ← dist_eq_norm_sub]
        exact hy
      inv_mem' := by
        intro x hx
        change dist ↑(x⁻¹) (1 : QpBar p) < ε
        rw [dist_eq_norm_sub, ← one_mul ‖_‖]
        nth_rw 1 [← norm x hx]
        rw [← norm_mul,mul_sub_one,Units.mul_inv, ← dist_eq_norm_sub,dist_comm]
        exact hx }
  refine ⟨H,?_,?_⟩
  · exact (isOpen_lt (Units.continuous_val.dist continuous_const) continuous_const).mem_nhds H.one_mem
  · intro x hx hx'
    by_contra hne
    exact hr' (Metric.mem_ball.mpr (lt_of_lt_of_le hx' (min_le_left r 1)))
      ⟨⟨x, hx, rfl⟩, fun h => hne (Units.ext h)⟩

theorem exists_char {k : (F →+* QpBar p) → ℤ} {w : ℤ} (h : LabelBalanced k w) :
    ∃ χ : AlgHeckeChar F (QpBar p), χ.label = k := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv (p := p)
  obtain ⟨H,hH,havoid⟩ := avoiding _ (h.finite_labelPower_units ι.toRingHom)
  let L := Idele.level ∅ ⊓ H.comap (pCorr k).toMonoidHom
  have hL : (L : Set (Idele F)) ∈ 𝓝 1 :=
    Filter.inter_mem ((Idele.isOpen_level ∅).mem_nhds (Idele.level ∅).one_mem)
      ((pCorr k).continuous.tendsto' _ _ (map_one (pCorr k)) hH)
  have hk (x : Fˣ) (hx : Idele.principal F x ∈ L) : labelPower k x = 1 := by
    apply havoid
    · have hx' : x ∈ sUnits ∅ := hx.1
      rw [sUnits_empty] at hx'
      obtain ⟨y,rfl⟩ := hx'
      exact ⟨y,rfl⟩
    · have he : labelPower k x = pCorr k (Idele.principal F x) :=
        Units.ext <| by rw [labelPower_val,pCorr_principal k pEmbeddingRes_surjective]
      rw [he]; exact hx.2
  obtain ⟨χ,e,-⟩ := AlgHeckeChar.exists_of_open k L hL hk
  exact ⟨_,e⟩

lemma algebraic {A : Type} [Field A] [CharZero A] (χ : AlgHeckeChar F A) (x : Idele F) :
    IsAlgebraic ℚ (χ.φ x : A) := by
  let H := χ.φ.ker.map (IdeleClass.mk F).toMonoidHom
  have : H.FiniteIndex := IdeleClass.finiteIndex_of_isOpen
    ((IdeleClass.isOpenQuotientMap_mk F).isOpenMap _
      (χ.φ.ker.isOpen_of_mem_nhds χ.smooth))
  obtain ⟨y,hy,hxy⟩ := H.pow_index_mem (IdeleClass.mk F x)
  change χ.φ y = 1 at hy
  change IdeleClass.mk F y = _ at hxy
  obtain ⟨a,ha⟩ := (IdeleClass.mk_eq_one (x ^ H.index / y)).mp (by
    rw [map_div,map_pow,← hxy,div_self'])
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero (show H.index ≠ 0 from Subgroup.FiniteIndex.index_ne_zero))
  have e := congrArg χ.φ ha
  rw [χ.principal,map_div,hy,div_one,map_pow] at e
  rw [← Units.val_pow_eq_pow_val,← e,Units.val_inv_eq_inv_val,labelPower_val]
  apply IsAlgebraic.inv
  rw [isAlgebraic_iff_isIntegral]
  apply IsIntegral.prod
  intro τ _
  rw [← map_zpow₀]
  exact (IsIntegral.map τ.toRatAlgHom (Algebra.IsIntegral.isIntegral _))

end OAI.ArithmeticGeometry.Langlands.Avatar
