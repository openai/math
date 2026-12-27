module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Stable rank of an endomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

/-- Length of the invertible part in rank limit. -/
def stableRank (z : End X) : ℝ := ⨅ n : ℕ, rk (z ^ n).coeHom

private lemma rk_bdd (z : End X) : BddBelow (Set.range (fun n : ℕ ↦ rk (z ^ n).coeHom)) :=
  ⟨0, by rintro _ ⟨n,rfl⟩; exact rk_nonneg _⟩

theorem tendsto_rk_pow (z : End X) :
    Tendsto (fun n : ℕ ↦ rk (z ^ n).coeHom) atTop (𝓝 (stableRank z)) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ ?_) (rk_bdd z)
  rw [pow_succ, End.coeHom_mul]
  exact rk_comp_le_right ..

theorem le_stableRank {z : End X} {r : ℝ} (h : ∀ n : ℕ, r ≤ rk (z ^ n).coeHom) :
    r ≤ stableRank z := le_ciInf h

theorem stableRank_nonneg (z : End X) : 0 ≤ stableRank z :=
  le_stableRank fun _ ↦ rk_nonneg _

theorem stableRank_le_rk_pow (z : End X) (n : ℕ) : stableRank z ≤ rk (z ^ n).coeHom :=
  ciInf_le (rk_bdd z) n

theorem stableRank_le_rk (z : End X) : stableRank z ≤ rk z.coeHom := by
  simpa only [pow_one] using stableRank_le_rk_pow z 1

theorem stableRank_le_len (z : End X) : stableRank z ≤ len X :=
  (stableRank_le_rk z).trans (rk_le_len_source _)

theorem stableRank_eq_len_iff (z : End X) : stableRank z = len X ↔ IsUnit z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ le_antisymm (stableRank_le_len z) (le_stableRank fun n ↦ ?_)⟩
  · have := mono_of_len_le_rk (hz ▸ stableRank_le_rk z)
    exact (z.isUnit_iff).mpr (isIso_of_mono_of_len_le _ le_rfl)
  · have := ((z ^ n).isUnit_iff).mp (hz.pow n)
    exact (rk_of_mono _).ge

@[simp] theorem stableRank_one : stableRank (1 : End X) = len X :=
  (stableRank_eq_len_iff _).mpr isUnit_one

@[simp] theorem stableRank_zero : stableRank (0 : End X) = 0 :=
  le_antisymm ((stableRank_le_rk _).trans (by simp)) (stableRank_nonneg _)

theorem stableRank_of_idempotent {e : End X} (he : IsIdempotentElem e) :
    stableRank e = rk e.coeHom := by
  refine le_antisymm (stableRank_le_rk e) (le_stableRank ?_)
  rintro (_|n)
  · simpa using rk_le_len_source e.coeHom
  · have : e ^ (n+1) = e := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, he.eq]
    rw [this]

theorem stableRank_mul_le_left {x y : End X} (h : Commute x y) :
    stableRank (x * y) ≤ stableRank x := by
  refine le_stableRank fun n ↦ (stableRank_le_rk_pow _ n).trans ?_
  rw [h.mul_pow, End.coeHom_mul]
  exact rk_comp_le_right ..

theorem stableRank_mul_le_right {x y : End X} (h : Commute x y) :
    stableRank (x * y) ≤ stableRank y := h.eq ▸ stableRank_mul_le_left h.symm

omit [Abelian C] [Length C] in
lemma endSquare_pow {x : End X} {y : End Y} {f : X ⟶ Y}
    (h : x.coeHom ≫ f = f ≫ y.coeHom) (n : ℕ) :
    (x ^ n).coeHom ≫ f = f ≫ (y ^ n).coeHom := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, End.coeHom_mul, End.coeHom_mul, Category.assoc, ih,
      ← Category.assoc, h, Category.assoc]

theorem stableRank_shortExact {S : ShortComplex C} (h : S.ShortExact)
    {x : End S.X₁} {y : End S.X₂} {z : End S.X₃}
    (h₁ : x.coeHom ≫ S.f = S.f ≫ y.coeHom)
    (h₂ : y.coeHom ≫ S.g = S.g ≫ z.coeHom) :
    stableRank y = stableRank x + stableRank z := by
  have := h.mono_f
  have := h.epi_g
  have e := S.exact_iff_image_eq_kernel.mp h.exact
  have e₁ (n : ℕ) : rk (x ^ n).coeHom = rk (S.f ≫ (y ^ n).coeHom) := by
    rw [← endSquare_pow h₁, rk_comp_mono]
  have e₂ (n : ℕ) : rk (z ^ n).coeHom = rk ((y ^ n).coeHom ≫ S.g) := by
    rw [endSquare_pow h₂, rk_epi_comp]
  apply le_antisymm
  · refine ge_of_tendsto ((tendsto_rk_pow x).add (tendsto_rk_pow z)) (.of_forall fun n ↦ ?_)
    refine (stableRank_le_rk_pow _ (n+n)).trans ?_
    rw [pow_add, End.coeHom_mul, e₁, e₂, add_comm]
    simp only [rk_comp_eq_dirDist, e]
    exact dirDist_triangle ..
  · refine le_stableRank fun n ↦ (add_le_add (stableRank_le_rk_pow _ n)
      (stableRank_le_rk_pow _ n)).trans ?_
    rw [e₁, e₂]
    conv_rhs => rw [← size_inf_add_rk_comp _ S.g]
    refine add_le_add_left ?_ _
    rw [← size_imageSubobject]
    apply size_mono
    apply le_inf
    · rw [Subobject.image_comp]
      exact Subobject.push_le_image ..
    · rw [← endSquare_pow h₁, ← e, Subobject.image_comp]
      exact Subobject.push_le_image ..

theorem stableRank_le_of_mono {x : End X} {y : End Y} {f : X ⟶ Y} [Mono f]
    (h : x.coeHom ≫ f = f ≫ y.coeHom) : stableRank x ≤ stableRank y := by
  refine le_stableRank fun n ↦ (stableRank_le_rk_pow _ n).trans ?_
  rw [← rk_comp_mono _ f, endSquare_pow h]
  exact rk_comp_le_right ..

theorem stableRank_le_of_epi {x : End X} {y : End Y} {f : X ⟶ Y} [Epi f]
    (h : x.coeHom ≫ f = f ≫ y.coeHom) : stableRank y ≤ stableRank x := by
  refine le_stableRank fun n ↦ (stableRank_le_rk_pow _ n).trans ?_
  rw [← rk_epi_comp f, ← endSquare_pow h]
  exact rk_comp_le_left ..


theorem stableRank_congr {x y : End X} {S : Subobject X}
    (h : S.push x.coeHom ≤ S)
    (h₁ : S.arrow ≫ x.coeHom = S.arrow ≫ y.coeHom)
    (h₂ : x.coeHom ≫ S.proj = y.coeHom ≫ S.proj) : stableRank x = stableRank y := by
  let a := End.coeEnd (Subobject.subRestrict _ h)
  let b := End.coeEnd (Subobject.quotMap _ h)
  have i : a.coeHom ≫ S.arrow = S.arrow ≫ x.coeHom := Subobject.subRestrict_arrow _ h
  have j : S.proj ≫ b.coeHom = x.coeHom ≫ S.proj := Subobject.proj_quotMap _ h
  exact (stableRank_shortExact S.subSC_shortExact i j.symm).trans
    (stableRank_shortExact S.subSC_shortExact (i.trans h₁) (j.trans h₂).symm).symm

theorem stableRank_pinch (p x : End X) (e : p * p = p) (h : p * x * p = x * p) :
    stableRank (p*x*p + (1-p)*x*(1-p)) = stableRank x := by
  rw [show p*x*p + (1-p)*x*(1-p) = x - p*x*(1-p) by
    rw [sub_mul, one_mul, sub_mul, mul_sub x, mul_one, h]; abel]
  let S := imageSubobject p.coeHom
  symm
  apply stableRank_congr (S := S)
  · unfold S
    rw [← Subobject.image_comp, ← End.coeHom_mul, ← h, mul_assoc,
      End.coeHom_mul, Subobject.image_comp]
    exact Subobject.push_le_image ..
  · have : S.arrow ≫ (p*x*(1-p)).coeHom = 0 := by
      rw [← Subobject.le_kernel_iff]
      exact Subobject.image_le_kernel_iff.mpr (by
        rw [← End.coeHom_mul, mul_assoc, sub_mul, one_mul, e, sub_self, mul_zero]; simp)
    rw [End.coeHom_sub, Preadditive.comp_sub, this, sub_zero]
  · have : p.coeHom ≫ S.proj = 0 := by rw [← Subobject.image_le_kernel_iff, S.kernel_proj]
    rw [End.coeHom_sub, Preadditive.sub_comp, mul_assoc, End.coeHom_mul, Category.assoc, this,
      comp_zero, sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
