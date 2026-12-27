module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Echo.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade.Leaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Shades on a branch; unramified separation and Frobenius
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open P2 P2.Primary Model Slot NumberField

namespace Slot

section
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

private theorem gap (hun : v.ramificationIdx ℚ = 1) {x : 𝓞 K} (hx : x ∈ v.asIdeal) :
    v.abs x ≤ (v.p : ℝ)⁻¹ := by
  have h : v.abs x < 1 := (v.abs_lt_one_iff_mem x).mpr hx
  by_cases hz : x = 0
  · simp [hz]
  have hd : v.localDegree = v.inertiaDeg ℚ := by rw [v.localDegree_eq,hun,one_mul]
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (v.abs x * (v.p:ℝ)^n)^v.localDegree = 1 := by
    have e := FinitePlace.apply_mul_absNorm_pow_eq_one (FinitePlace.mk v.toPrime) hz
    rw [FinitePlace.maximalIdeal_mk] at e
    refine ⟨multiplicity v.asIdeal (Ideal.span {x}),?_⟩
    rw [mul_pow,FPlace.abs_apply,v.norm_pow_localDegree,pow_right_comm,hd,
      ← Nat.cast_pow,← v.q_eq_p_pow,v.q_eq]
    exact e
  have he : v.abs x * (v.p:ℝ)^n = 1 :=
    (pow_eq_one_iff_of_nonneg (mul_nonneg (v.abs.nonneg _) (by positivity))
      v.localDegree_pos.ne').mp hn
  cases n with
  | zero => simp [h.ne] at he
  | succ n =>
    rw [← one_div,le_div_iff₀ (Ink.p_pos _),← he]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast v.p.2.one_lt.le)
      (by simp)) (v.abs.nonneg _)

private theorem frob_near [IsGalois ℚ K] (hun : v.ramificationIdx ℚ = 1)
    (n : ℕ) {x : K} (hx : IsIntegral ℤ x) :
    v.abs ((v.frobOver ℚ ^ n) x - x ^ (v.p:ℕ)^n) ≤ (v.p:ℝ)⁻¹ := by
  have h := gap v hun (v.frobOver_pow ℚ n ⟨x,hx⟩)
  rw [v.below_rat] at h
  exact h

private theorem residue_separates [IsGalois ℚ K] (hun : v.ramificationIdx ℚ = 1)
    {g k : Gal(K/ℚ)} (hne : g ≠ k) :
    ∃ x : 𝓞 K, 1 ≤ v.abs (g x - k x) := by
  have hu : v.inertiaOver ℚ = ⊥ := by
    rw [← Subgroup.card_eq_one,v.card_inertiaOver ℚ,hun]
  by_contra! h
  have e : g * k⁻¹ ∈ v.inertiaOver ℚ :=
    (v.mul_inv_mem_inertiaOver_iff ℚ g k).mpr fun x => (v.abs_lt_one_iff_mem _).mp (h x)
  rw [hu,Subgroup.mem_bot,mul_inv_eq_one] at e
  exact hne e

end

end Slot

namespace Model.Shade

variable {F E : Level} (s : Shade F) (v : FPlace F)

theorem small : Echo.Small (s.branch v) := by
  intro x
  rw [norm_branch]
  exact v.abs_le_one ⟨_,IsIntegral.map s.τ x.2⟩

private theorem advance_all (n : ℕ) :
    let σ := (ofTint .all trivial).branch v
    Echo.Advance σ σ n := by
  intro σ x
  let s : Shade F := ofTint .all trivial
  let y := (x : s.K)
  obtain ⟨a,ha⟩ : ∃ a : ℚ, algebraMap ℚ s.K a = y := by
    obtain ⟨a,ha⟩ := y.2
    exact ⟨a,Subtype.ext ha⟩
  have hi : IsIntegral ℤ a := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := s.K), ha]
    exact x.2
  rw [← map_pow,← map_sub,norm_branch]
  change v.abs (s.τ (y-y^(v.p:ℕ)^n)) ≤ _
  rw [← ha,map_sub,map_pow,s.τ.commutes,
    ← map_pow,← map_sub,v.abs_algebraMap]
  have h := frob_near (v.below ℚ) (v.below ℚ).ramificationIdx_self n hi
  rw [v.p_below ℚ, Subsingleton.elim ((v.below ℚ).frobOver ℚ ^ n) 1] at h
  exact h

@[expose] def selected (h : E ≤ F) (g : E.G) : E →+* CPlus v.p :=
  (ofTint (.single E g) h).branch v

theorem residue (h : E ≤ F) (hun : E.Unram v.p) {g k : E.G} (hne : g ≠ k) :
    ∃ x : 𝓞 E, 1 ≤ ‖selected v h g x - selected v h k x‖ := by
  let := (Level.incl h).toAlgebra
  have hu : (v.below E).ramificationIdx ℚ = 1 := by
    rw [← Level.unram_iff_ramificationIdx,v.p_below E]
    exact hun
  obtain ⟨x,hx⟩ := residue_separates (v.below E) hu (inv_injective.ne hne)
  refine ⟨x,?_⟩
  change 1 ≤ ‖CPlus.embed v (algebraMap E F (g⁻¹ x)) -
    CPlus.embed v (algebraMap E F (k⁻¹ x))‖
  rw [← map_sub,← map_sub,CPlus.norm_embed,← FPlace.abs_apply,v.abs_algebraMap]
  exact hx

theorem pair_all (j i : ℤ) :
    let σ := (ofTint .all trivial).branch v
    Echo.Pair j σ (j-i) σ := by
  intro
  rcases le_total 0 i with hi|hi
  · exact Or.inr ⟨i.toNat,by omega,advance_all v _⟩
  · exact Or.inl ⟨(-i).toNat,by omega,advance_all v _⟩

theorem pair_selected (h : E ≤ F) (w : FPlace E)
    (hw : InPart v (.single E w)) (hun : E.Unram w.p) (g : E.G) (j i : ℤ) :
    Echo.Pair j (selected v h g) (j-i) (selected v h (g * w.frobOver ℚ ^ i)) := by
  let := (Level.incl h).toAlgebra
  obtain rfl : v.below E = w := by
    obtain ⟨_,hw⟩ := hw
    exact Place.finite.inj hw
  let z := (v.below E).frobOver ℚ
  have aux (g k : E.G) (n : ℕ) (he : z ^ n * g⁻¹ = k⁻¹) :
      Echo.Advance (selected v h g) (selected v h k) n := by
    intro x
    change ‖CPlus.embed v (algebraMap E F (k⁻¹ x)) -
      CPlus.embed v (algebraMap E F (g⁻¹ x)) ^ (v.p:ℕ)^n‖ ≤ _
    rw [← map_pow,← map_sub,← map_pow,← map_sub,CPlus.norm_embed,
      ← FPlace.abs_apply,v.abs_algebraMap,← he,AlgEquiv.mul_apply,
      ← v.p_below E]
    exact frob_near _ ((Level.unram_iff_ramificationIdx _).mp hun) n
      (IsIntegral.map g⁻¹ x.2)
  change Echo.Pair j _ (j-i) (selected v h (g * z ^ i))
  rcases le_total 0 i with hi|hi
  · refine Or.inr ⟨i.toNat,by omega,aux _ _ _ ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hi]
    group
  · refine Or.inl ⟨(-i).toNat,by omega,aux _ _ _ ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -i)]
    group

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade
