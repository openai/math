module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.ArithmeticGeometry.Langlands.IntegerMap

/-! # Word meet over an unramified, single-period slit -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter _root_.NumberField

variable {p : Nat.Primes} {F : GField}

private lemma primes : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite

open scoped nonZeroDivisors in
private lemma eventual_unit (x : F) (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : F →+* Cp p, 1 ≤ ‖ι x‖ := by
  obtain ⟨⟨_,z,hz,rfl⟩,y,e⟩ := IsLocalization.exists_integer_multiple
    (Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰) x⁻¹
  have hz := Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)
  change (y:F) = algebraMap ℤ (𝓞 F) z • x⁻¹ at e
  rw [algebraMap_smul,zsmul_eq_mul] at e
  filter_upwards [primes.eventually (eventually_gt_atTop z.natAbs)] with p hp ι
  have he : ‖(z : Cp p)‖ = 1 := by
    rw [← norm_natAbs, ← map_natCast (algebraMap ℚ_[p.val] _),norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz hp)
  calc 1 = ‖ι y‖ * ‖ι x‖ := by
          rw [← norm_mul, ← map_mul,e,inv_mul_cancel_right₀ hx,map_intCast,he]
       _ ≤ ‖ι x‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_integer_le_one ι y)

def SplitsSlit (p : Nat.Primes) (F : GField) : Prop :=
  ∀ g h : F.G, g ≠ h → ∀ (ι : F →+* Cp p) (k : ℤ), IsCoprime (seed ι (k,g)) (seed ι (k,h))

theorem splitsSlit [BoxBranchAPI] (F : GField) :
    ∀ᶠ p : Nat.Primes in cofinite, SplitsSlit p F := by
  refine eventually_all.mpr fun g => eventually_all.mpr fun h => eventually_all.mpr fun hn => ?_
  obtain ⟨x,hx⟩ : ∃ x : 𝓞 F, h⁻¹ x ≠ g⁻¹ x := by
    by_contra! hg
    have e : (h⁻¹).toRingEquiv.toRingHom = (g⁻¹).toRingEquiv.toRingHom :=
      IsFractionRing.ringHom_ext (A:=𝓞 F) hg
    apply inv_injective.ne hn
    ext y
    exact DFunLike.congr_fun e.symm y
  filter_upwards [eventual_unit _ (sub_ne_zero.mpr hx)] with p hp ι k
  have b := BoxBranchAPI.branch (readColor ι g) (-k)
  apply mem_boxPair.mp
  rw [← boxScale_zero p]
  refine (b.match_diff ?_).scale
  rw [Ne,b.sheet_iff _ _ le_rfl]
  intro he
  apply not_lt_of_ge (hp ι)
  rw [map_sub]
  simpa [readColor] using he x

private theorem slice_inf (ι : F →+* Cp p) (m n : ℤ × F.G →₀ ℕ)
    (hd : ∀ z z', m z ≠ 0 → n z' ≠ 0 → z ≠ z' → IsCoprime (seed ι z) (seed ι z')) (d : ℚ) :
    boxSlice p (word ι m) d ⊔ boxSlice p (word ι n) d =
      boxSlice p (word ι (m ⊓ n)) d := by
  apply le_antisymm (sup_le (slice_anti (word_dvd ι inf_le_left) le_rfl)
    (slice_anti (word_dvd ι inf_le_right) le_rfl))
  let r := m ⊓ n
  have h : IsCoprime (word ι (m-r)) (word ι (n-r)) := by
    refine IsCoprime.prod_left fun z hz => IsCoprime.prod_right fun z' hz' => IsCoprime.pow ?_
    simp only [Finsupp.mem_support_iff,Finsupp.tsub_apply,r,Finsupp.inf_apply] at hz hz'
    exact hd z z' (by omega) (by omega) (by rintro rfl; omega)
  obtain ⟨a,b,h⟩ := h
  have he : a * word ι m + b * word ι n = word ι r := by
    simpa only [add_mul,mul_assoc,← word_add,tsub_add_cancel_of_le inf_le_left,
      tsub_add_cancel_of_le inf_le_right,one_mul,r] using congrArg (· * word ι r) h
  apply (boxPair_le _).mpr
  refine ⟨?_, Submodule.mem_sup_left (boxSlice_scale _ _ _)⟩
  rw [← he]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (boxSlice_left _ _ _))
    (Ideal.mul_mem_left _ _ (boxSlice_left _ _ _))

private theorem one_sheet (X Y : Profile F.G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ u k g j h,
      X.roll p u (k,g) ≠ 0 → Y.roll p u (j,h) ≠ 0 → k = j := by
  obtain ⟨a,ha⟩ := X.exists_timeBound
  obtain ⟨b,hb⟩ := Y.exists_timeBound
  have ht : Tendsto (fun p : Nat.Primes => logP p) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp primes)
  filter_upwards [ht.eventually (eventually_gt_atTop (a+b))] with p hp u k g j h hx hy
  rw [Profile.roll_apply] at hx hy
  have hk : |u + k * logP p| ≤ a := ha _ hx
  have hj : |u + j * logP p| ≤ b := hb _ hy
  have hi : |(k:ℝ) - j| < 1 := by
    rw [abs_le] at hk hj
    rw [← mul_lt_mul_iff_left₀ (logP_pos p.val),← abs_of_pos (logP_pos p.val),
      ← abs_mul,abs_of_pos (logP_pos p.val),abs_lt]
    constructor <;> linarith
  have : |k - j| < 1 := by exact_mod_cast hi
  rw [abs_lt] at this
  omega

theorem wide_slit [BoxBranchAPI] (X Y : Profile F.G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : F →+* Cp p) H,
      slotIdeal ι X 0 H ⊔ slotIdeal ι Y 0 H = slotIdeal ι (X ⊓ Y) 0 H := by
  filter_upwards [splitsSlit F,one_sheet X Y] with p sp uniq ι H
  funext i u
  simp only [Pi.sup_apply,slotIdeal,Pi.zero_apply,pow_zero,one_mul,rollN_inf]
  apply slice_inf
  rintro ⟨k,g⟩ ⟨j,h⟩ hx hy hn
  rw [rollN_apply] at hx hy
  obtain rfl := uniq u k g j h (by intro e; simp [e] at hx) (by intro e; simp [e] at hy)
  exact sp g h (by rintro rfl; contradiction) ι k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
