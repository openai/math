module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Local ramification bound for p-power roots of unity

Over a base where p is a uniformizer, upper groups strictly past n
fix all roots of unity of order dividing p^n. Apply recovery from
mass: nonidentity masses at the cyclotomic level sum to at most n,
by the product of displacements; and each is at most one.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open LocalFld IntermediateField WithZero Common.Herbrand Polynomial

section
variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}


private lemma prod_root_dvd (s : Finset ι) (x : ι → R) (hi : Function.Injective x)
    (P : R[X]) (h : ∀ i ∈ s, P.eval (x i) = 0) :
    ∏ i ∈ s, (1 - x i) ∣ P.eval 1 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi' ih =>
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (h _ (Finset.mem_insert_self i s))
    rw [Finset.prod_insert hi',eval_mul,eval_sub,eval_X,eval_C]
    refine mul_dvd_mul_left _ (ih Q fun j hj ↦ ?_)
    have hji : x j - x i ≠ 0 :=
      sub_ne_zero.mpr (fun e ↦ hi' (hi e ▸ hj))
    simpa [hji] using h j (Finset.mem_insert_of_mem hj)

private lemma prod_dvd (s : Finset ι) (x : ι → R) (hi : Function.Injective x)
    (m : ℕ) (hx : ∀ i, x i ^ m = 1) (hne : ∀ i ∈ s, x i ≠ 1) :
    ∏ i ∈ s, (1 - x i) ∣ (m : R) := by
  have : ∀ i ∈ s, (∑ j ∈ Finset.range m, X ^ j : R[X]).eval (x i) = 0 := by
    intro i h
    rw [eval_geom_sum]
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hne i h))
    rw [geom_sum_mul,hx,sub_self,zero_mul]
  simpa [eval_geom_sum] using prod_root_dvd s x hi _ this


private lemma single_dvd (x : R) (hne : x ≠ 1) (p n : ℕ) (hx : x ^ (p^n) = 1) :
    (1-x) ∣ (p : R) := by
  induction n with
  | zero => exact (hne (by simpa using hx)).elim
  | succ n ih =>
    by_cases h : x ^ (p^n) = 1
    · exact ih h
    rw [pow_succ, pow_mul] at hx
    apply dvd_trans (show 1-x ∣ 1-x ^ (p^n) by
      rw [← neg_sub, ← neg_sub (x ^ _), neg_dvd,dvd_neg]; exact sub_one_dvd_pow_sub_one ..)
    simpa using prod_dvd {()} (fun _ ↦ x ^ (p^n)) (fun _ _ _ ↦ rfl) p (fun _ ↦ hx) (fun _ _ ↦ h)

end

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

section
variable (E : Type*) [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

private lemma displacement_bound (g : Gal(E/F)) (ζ : E) (hζ : ‖ζ‖ ≤ 1) :
    val E (g ζ - ζ) ≤ exp (-(jump (localLower F E) g : ℤ)) := by
  cases e : jump (localLower F E) g with
  | zero =>
    rw [Nat.cast_zero,neg_zero,exp_zero,val_le_one]
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_neg,norm_gal_apply,max_self]; exact hζ
  | succ i =>
    have hg : g ≠ 1 := by rintro rfl; simp at e
    exact (mem_localLower_val F E g i).mp
      (((isLower_localLower F E).lt_jump hg _).mp (by simp [e])) _ hζ


private lemma jump_bound [Fintype Gal(E/F)] [DecidableEq Gal(E/F)]
    (p n : ℕ) (hp : val F (p : F) = exp (-1)) (hp0 : p ≠ 0)
    (ζ : E) (hζ : ζ ^ (p^n) = 1)
    (hi : Function.Injective (fun g : Gal(E/F) ↦ g ζ))
    (σ : Gal(E/F)) (hne : σ ≠ 1) :
    jump (localLower F E) σ + ∑ g ∈ Finset.univ.erase 1, jump (localLower F E) g ≤
      (n+1) * localRam F E := by
  have hz : ‖ζ‖ = 1 :=
    (pow_left_strictMonoOn₀ (pow_ne_zero n hp0)).injOn (norm_nonneg _) zero_le_one
      (by simp [← norm_pow,hζ])
  have hz0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  let x (g : Gal(E/F)) : LocalInt E := ⟨g ζ / ζ, by
    change ‖_‖ ≤ _; rw [norm_div,norm_gal_apply,hz]; simp⟩
  have xi : Function.Injective x := by
    intro g h e
    apply hi; exact (div_left_inj' hz0).mp (congrArg Subtype.val e)
  have x1 : x 1 = 1 := Subtype.ext (div_self hz0)
  have hx (g) : x g ^ (p^n) = 1 := by
    apply Subtype.ext; simp [x,div_pow,← map_pow,hζ]

  obtain ⟨π,hπ⟩ := exists_uniformizer E
  have hd (g) : π ^ jump (localLower F E) g ∣ 1 - x g := by
    rw [LocalInt.dvd_iff, ← LocalInt.norm_coe, ← LocalInt.norm_coe, ← val_le_val]
    simp only [SubmonoidClass.coe_pow, map_pow,hπ,← exp_nsmul,nsmul_eq_mul,mul_neg,mul_one]
    change val E (1 - g ζ / ζ) ≤ _
    rw [one_sub_div hz0,← neg_sub, map_div₀,Valuation.map_neg,(val_eq_one E).mpr hz,div_one]
    exact displacement_bound F E g ζ hz.le
  have h :
      π ^ (jump (localLower F E) σ + ∑ g ∈ Finset.univ.erase 1, jump (localLower F E) g)
        ∣ (p : LocalInt E)^(n+1) := by
    rw [pow_add,pow_succ',← Nat.cast_pow,← Finset.prod_pow_eq_pow_sum]
    apply mul_dvd_mul
    · exact (hd σ).trans (single_dvd _ (by rw [← x1];exact xi.ne hne) p n (hx σ))
    · exact (Finset.prod_dvd_prod_of_dvd _ _ (fun g _ ↦ hd g)).trans
        (prod_dvd _ x xi _ hx (fun g hg ↦ by rw [← x1]; exact xi.ne (Finset.mem_erase.mp hg).1))
  rw [LocalInt.dvd_iff, ← LocalInt.norm_coe, ← LocalInt.norm_coe, ← val_le_val] at h
  simp only [SubmonoidClass.coe_pow, SubringClass.coe_natCast, map_pow,hπ] at h
  rw [← map_natCast (algebraMap F E), LocalFld.val_algebraMap,hp,
    ← pow_mul,mul_comm (localRam F E),← exp_nsmul,← exp_nsmul,exp_le_exp] at h
  simpa only [nsmul_eq_mul,mul_neg,mul_one,neg_le_neg_iff,Int.ofNat_le] using h

lemma localUpperOver_cyclo (p n : ℕ) (hp : val F (p : F) = exp (-1)) (hp0 : p ≠ 0)
    (ζ : E) (hζ : ζ ^ (p^n) = 1)
    (hi : Function.Injective (fun g : Gal(E/F) ↦ g ζ))
    {r : ℝ} (hr : n < r) : localUpperOver F E r = ⊥ := by
  classical
  let := Fintype.ofFinite Gal(E/F)
  refine bot_unique (fun σ hσ ↦ Subgroup.mem_bot.mpr ?_)
  by_contra hs
  have hb := ((isUpper_localUpperOver F E).mem_iff hs (by linarith)).mp hσ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), _root_.ite_eq_left rfl] at hb
  unfold localUpperOver at hb
  rw [(isLower_localLower F E).mass_eq hs] at hb
  apply (show (n : ℝ) + 1 < r + 1 from by linarith).not_ge
  apply hb.trans
  apply le_trans (add_le_add le_rfl (Finset.sum_le_sum
    (g := fun g ↦ (jump (localLower F E) g : ℝ) / Nat.card (localLower F E 0))
    (fun g hg ↦ by
      have hg' := (Finset.mem_erase.mp hg).1
      rw [_root_.ite_eq_right hg', ← (isLower_localLower F E).mass_eq hg']
      exact min_le_right ..)))
  rw [← Finset.sum_div,← add_div,card_localLower_zero,div_le_iff₀ (Nat.cast_pos.mpr (localRam_pos ..))]
  exact_mod_cast jump_bound F E p n hp hp0 ζ hζ hi σ hs

end


open scoped LocalNorm

theorem localUpper_fix_cyclo (p n : ℕ) (hp : val F (p : F) = exp (-1)) (hp0 : p ≠ 0)
    {r : ℝ} (hr : n < r) (σ : GalAbs F) (hσ : σ ∈ localUpper F r)
    (ζ : AlgebraicClosure F) (hζ : ζ ^ (p^n) = 1) :
    σ ζ = ζ := by
  have : NeZero (orderOf ζ) := ⟨(Nat.pos_of_dvd_of_pos
    (orderOf_dvd_of_pow_eq_one hζ) (pow_pos (Nat.pos_of_ne_zero hp0) _)).ne'⟩
  have : Normal F F⟮ζ⟯ := normal_iff_forall_map_le.mpr (fun g ↦ by
    rw [map_le_iff_le_comap,adjoin_simple_le_iff]
    change g ζ ∈ F⟮ζ⟯
    obtain ⟨k,_,hk⟩ := (IsPrimitiveRoot.orderOf ζ).eq_pow_of_pow_eq_one
      (show (g ζ) ^ orderOf ζ = 1 by rw [← map_pow,pow_orderOf_eq_one,map_one])
    exact hk ▸ _root_.pow_mem (mem_adjoin_simple_self F ζ) k)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) ζ)
  have : IsGalois F F⟮ζ⟯ := ⟨⟩
  let z : F⟮ζ⟯ := ⟨ζ,mem_adjoin_simple_self F ζ⟩
  have hi : Function.Injective (fun g : Gal(F⟮ζ⟯/F) ↦ g z) := by
    intro g h he
    suffices g.toAlgHom = h.toAlgHom from AlgEquiv.ext (fun x ↦ by simpa using DFunLike.congr_fun this x)
    apply adjoin_algHom_ext
    rintro _ rfl
    exact he

  have h : GalAbs.quotient F⟮ζ⟯.val σ = 1 := by
    rw [← Subgroup.mem_bot,
      ← localUpperOver_cyclo F F⟮ζ⟯ p n hp hp0 z (Subtype.ext hζ) hi hr,
      ← map_localUpper F⟮ζ⟯.val r]
    exact ⟨σ,hσ,rfl⟩
  change σ (F⟮ζ⟯.val z) = _
  rw [← GalAbs.quotient_apply,h]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
