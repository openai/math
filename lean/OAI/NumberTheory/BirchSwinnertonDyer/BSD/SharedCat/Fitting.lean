module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StableRank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Fitting decomposition in a complete length category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

variable [Length.Complete C]

def stableIm (z : End X) : Subobject X :=
  ⨅ n : ℕ, imageSubobject (z ^ n).coeHom

def stableKer (z : End X) : Subobject X :=
  ⨆ n : ℕ, kernelSubobject (z ^ n).coeHom

lemma tendsto_stableIm (z : End X) :
    Tendsto (fun n : ℕ ↦ imageSubobject (z ^ n).coeHom) atTop (𝓝 (stableIm z)) := by
  refine tendsto_atTop_iInf (antitone_nat_of_succ_le fun n ↦ ?_)
  rw [pow_succ, End.coeHom_mul, Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma tendsto_stableKer (z : End X) :
    Tendsto (fun n : ℕ ↦ kernelSubobject (z ^ n).coeHom) atTop (𝓝 (stableKer z)) := by
  refine tendsto_atTop_iSup (monotone_nat_of_le_succ fun n ↦ ?_)
  rw [pow_succ', End.coeHom_mul, Subobject.kernel_comp]
  exact Subobject.kernel_le_pull ..

lemma size_stableIm (z : End X) : size (stableIm z) = stableRank z :=
  tendsto_nhds_unique ((continuous_size.tendsto _).comp (tendsto_stableIm z)) (tendsto_rk_pow z)

lemma size_stableKer (z : End X) : size (stableKer z) = len X - stableRank z := by
  refine tendsto_nhds_unique ((continuous_size.tendsto _).comp (tendsto_stableKer z))
    ((tendsto_const_nhds.sub (tendsto_rk_pow z)).congr (fun i ↦ ?_))
  rw [Function.comp_apply]
  exact (eq_sub_of_add_eq (size_kernel_add_rk _)).symm

lemma stable_isCompl (z : End X) : IsCompl (stableIm z) (stableKer z) := by
  have hi : size (stableIm z ⊓ stableKer z) = 0 := by
    refine tendsto_nhds_unique ((continuous_size.tendsto _).comp
      ((tendsto_stableIm z).inf_nhds (tendsto_stableKer z))) ?_
    have hi : Tendsto (fun n : ℕ ↦ n+n) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ Nat.le_add_right ..) tendsto_id
    rw [← sub_self (stableRank z)]
    refine ((tendsto_rk_pow z).sub ((tendsto_rk_pow z).comp hi)).congr (fun n ↦ ?_)
    simp only [Function.comp_apply, pow_add, End.coeHom_mul]
    exact (eq_sub_of_add_eq (size_inf_add_rk_comp ..)).symm
  refine ⟨disjoint_iff.mpr (size_eq_zero.mp hi), codisjoint_iff.mpr ((size_eq_len_iff _).mp ?_)⟩
  simpa only [hi, zero_add, size_stableIm, size_stableKer, add_sub_cancel]
    using size_inf_add_size_sup (stableIm z) (stableKer z)

lemma stableIm_push_le {x : End X} {y : End Y} {f : X ⟶ Y}
    (h : x.coeHom ≫ f = f ≫ y.coeHom) : (stableIm x).push f ≤ stableIm y := by
  refine le_of_tendsto_of_tendsto' (((continuous_push f).tendsto _).comp (tendsto_stableIm x))
    (tendsto_stableIm y) (fun n ↦ ?_)
  rw [Function.comp_apply, ← Subobject.image_comp, endSquare_pow h, Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma stableKer_push_le {x : End X} {y : End Y} {f : X ⟶ Y}
    (h : x.coeHom ≫ f = f ≫ y.coeHom) : (stableKer x).push f ≤ stableKer y := by
  refine le_of_tendsto_of_tendsto' (((continuous_push f).tendsto _).comp (tendsto_stableKer x))
    (tendsto_stableKer y) (fun n ↦ ?_)
  rw [Function.comp_apply, Subobject.push_le_iff_le_pull, ← Subobject.kernel_comp,
    ← endSquare_pow h, Subobject.kernel_comp]
  exact Subobject.kernel_le_pull ..

lemma kernel_le_stableKer (z : End X) : kernelSubobject z.coeHom ≤ stableKer z :=
  le_iSup_of_le 1 (by simp)

lemma le_stableIm {z : End X} {S : Subobject X} (h : S ≤ S.push z.coeHom) :
    S ≤ stableIm z := by
  refine le_iInf fun n ↦ (show S ≤ imageSubobject (z ^ n).coeHom from ?_)
  induction n with
  | zero =>
    rw [pow_zero, End.coeHom_one, ← Subobject.push_top, Subobject.push_id]
    exact le_top
  | succ n ih =>
    rw [pow_succ', End.coeHom_mul, Subobject.image_comp]
    exact h.trans (Subobject.push_mono _ ih)

omit [Length.Complete C] in
lemma push_eq_self_of_disjoint_kernel {f : X ⟶ X} {S : Subobject X} (h : S.push f ≤ S)
    (d : Disjoint S (kernelSubobject f)) : S.push f = S := by
  by_contra ne
  have e := size_inf_add_size_push f S
  rw [d.eq_bot, size_bot, zero_add] at e
  exact (size_strictMono (h.lt_of_ne ne)).ne e

lemma push_eq_self_of_le_stableIm {z : End X} {S : Subobject X} (h : S.push z.coeHom ≤ S)
    (hS : S ≤ stableIm z) : S.push z.coeHom = S :=
  push_eq_self_of_disjoint_kernel h
    ((stable_isCompl z).disjoint.mono hS (kernel_le_stableKer z))

lemma stableKer_le_stableIm_one_sub (z : End X) : stableKer z ≤ stableIm (1-z) := by
  refine le_stableIm (push_eq_self_of_disjoint_kernel (stableKer_push_le ?_) ?_).ge
  · simp [Preadditive.sub_comp, Preadditive.comp_sub]
  refine (stable_isCompl z).symm.disjoint.mono_right (le_stableIm ?_)
  let S := kernelSubobject (1 - z).coeHom
  have h := Subobject.le_kernel_iff.mp (show S ≤ _ from le_rfl)
  rw [End.coeHom_sub, End.coeHom_one, Preadditive.comp_sub, Category.comp_id,
    sub_eq_zero] at h
  exact le_of_eq (by
    simpa only [Subobject.image_comp, Subobject.image_arrow]
      using congrArg (fun f ↦ imageSubobject f) h)

lemma stableIm_mul {x y : End X} (h : Commute x y) :
    stableIm (x * y) = stableIm x ⊓ stableIm y := by
  have lo {x y : End X} (h : Commute x y) : stableIm (x*y) ≤ stableIm x :=
    le_of_tendsto_of_tendsto' (tendsto_stableIm _) (tendsto_stableIm _) fun n ↦ by
      rw [h.mul_pow, End.coeHom_mul, Subobject.image_comp]
      exact Subobject.push_le_image ..
  refine le_antisymm (le_inf (lo h) (by rw [h.eq]; exact lo h.symm)) (le_stableIm ?_)
  have s {x y : End X} (h : Commute x y) :
      (stableIm x ⊓ stableIm y).push x.coeHom = stableIm x ⊓ stableIm y := by
    refine push_eq_self_of_le_stableIm (le_inf
      ((Subobject.push_mono _ inf_le_left).trans (stableIm_push_le rfl))
      ((Subobject.push_mono _ inf_le_right).trans (stableIm_push_le ?_))) inf_le_left
    exact congrArg End.coeHom h.eq
  rw [End.coeHom_mul, Subobject.push_comp, inf_comm, s h.symm, inf_comm, s h]

/-- Recurrent Fitting summand (invertible side). -/
def live (z : End X) : End X :=
  End.coeEnd (Subobject.splitProj (stable_isCompl z))

lemma live_idempotent (z : End X) : IsIdempotentElem (live z) :=
  End.coeHom_injective (Subobject.splitProj_idem _)

lemma image_live (z : End X) : imageSubobject (live z).coeHom = stableIm z :=
  Subobject.image_splitProj _

lemma kernel_live (z : End X) : kernelSubobject (live z).coeHom = stableKer z :=
  Subobject.kernel_splitProj _

lemma rk_live (z : End X) : rk (live z).coeHom = stableRank z := by
  rw [← size_imageSubobject, image_live, size_stableIm]

lemma live_eq_zero (z : End X) : live z = 0 ↔ stableRank z = 0 := by
  rw [← rk_live, rk_eq_zero]
  exact End.coeHom_injective.eq_iff.symm

lemma live_square {x : End X} {y : End Y} {f : X ⟶ Y}
    (h : x.coeHom ≫ f = f ≫ y.coeHom) :
    (live x).coeHom ≫ f = f ≫ (live y).coeHom :=
  (Subobject.comm_splitProj_iff _ _ _).mpr ⟨stableIm_push_le h, stableKer_push_le h⟩

lemma live_commute {x y : End X} (h : Commute x y) : Commute (live x) y :=
  End.coeHom_injective (live_square (congrArg End.coeHom h.symm.eq)).symm

lemma live_mul_eq_iff (x e : End X) :
    live x * e = e ↔ imageSubobject e.coeHom ≤ stableIm x := by
  rw [← image_live, Subobject.image_le_image_idem_iff,
    ← End.coeHom_mul, End.coeHom_injective.eq_iff]
  exact congrArg End.coeHom (live_idempotent x).eq

lemma live_eq_one (z : End X) : live z = 1 ↔ IsUnit z := by
  rw [← mul_one (live z), live_mul_eq_iff, End.coeHom_one, ← Subobject.push_top,
    Subobject.push_id, top_le_iff, ← size_eq_len_iff, size_stableIm, stableRank_eq_len_iff]

@[simp] lemma live_one : live (1 : End X) = 1 := (live_eq_one _).mpr isUnit_one

@[simp] lemma live_zero : live (0 : End X) = 0 := (live_eq_zero _).mpr stableRank_zero

lemma live_one_sub (x : End X) : live (1-x) * (1-live x) = 1-live x := by
  rw [live_mul_eq_iff, End.coeHom_sub, End.coeHom_one, Subobject.image_id_sub_of_idem,
    kernel_live]
  · exact stableKer_le_stableIm_one_sub x
  · exact congrArg End.coeHom (live_idempotent x).eq

lemma live_mul {x y : End X} (h : Commute x y) : live (x*y) = live x * live y := by
  have hx : Commute x (x*y) := (Commute.refl x).mul_right h
  have hy : Commute y (x*y) := h.symm.mul_right (Commute.refl y)
  have c : Commute (live (x*y)) (live x * live y) := live_commute
    ((live_commute hx).symm.mul_right (live_commute hy).symm)
  have h' := live_commute (live_commute h.symm).symm
  calc
    _ = live x * live y * live (x*y) := by
        symm
        rw [mul_assoc]
        have : imageSubobject (live (x*y)).coeHom ≤ stableIm x ⊓ stableIm y := by
          rw [image_live, stableIm_mul h]
        rw [(live_mul_eq_iff ..).mpr (this.trans inf_le_right)]
        exact (live_mul_eq_iff ..).mpr (this.trans inf_le_left)
    _ = live x * live y := by
        rw [← c.eq, live_mul_eq_iff, stableIm_mul h]
        simp only [le_inf_iff, ← live_mul_eq_iff]
        exact ⟨by rw [← mul_assoc, (live_idempotent _).eq],
          by rw [h'.eq, ← mul_assoc, (live_idempotent _).eq]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
