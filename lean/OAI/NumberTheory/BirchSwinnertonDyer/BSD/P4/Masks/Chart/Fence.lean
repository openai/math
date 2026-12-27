module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Joint moving suppression

Two-table comparison variant from the P3 triangle argument, with joint
jets between an outer table and varying inner tables on another slot.
Moving constructions of two-variate masks at the archimedean cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Jets

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : ProCompletion C} {R : Run P} {I I' J : Type}

/-- Three-input convolution level. -/
def triangle (j k : R.Jet) (h s t D : ℝ) : Subobject (R.L h) :=
  combine (fun x => j.van h (s*x))
    (combine (fun x => k.van h (t*x)) (fun x => R.tail h (D*x))) 1

variable {j k : R.Jet} {h s t D : ℝ}

open Subobject

lemma le_triangle (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : 0 ≤ D) :
    j.van h s ⊔ k.van h t ⊔ R.tail h D ≤ triangle j k h s t D := by
  refine le_combine_iff.mpr (fun x => ?_)
  rcases le_or_gt x 0 with h|h
  · simp [j.van_top _ (mul_nonpos_of_nonneg_of_nonpos hs h)]
  rcases le_or_gt 1 x with hx|hx
  · refine le_sup_of_le_right (le_combine_iff.mpr (fun y => ?_))
    rcases le_or_gt y 0 with hy|hy
    · simp [k.van_top _ (mul_nonpos_of_nonneg_of_nonpos ht hy)]
    · simp [R.tail_eq_top _ (mul_nonpos_of_nonneg_of_nonpos hD
        (show 1-x-y ≤ 0 by linarith))]
  rw [sup_assoc]
  refine sup_le_sup (j.van_anti _ (mul_le_of_le_one_right hs hx.le))
    (le_combine_iff.mpr (fun y => ?_))
  rcases le_or_gt y 0 with hy|hy
  · simp [k.van_top _ (mul_nonpos_of_nonneg_of_nonpos ht hy)]
  rcases le_or_gt 1 y with g|g
  · simp [R.tail_eq_top _ (mul_nonpos_of_nonneg_of_nonpos hD (show 1-x-y ≤ 0 by linarith))]
  exact sup_le_sup (k.van_anti _ (mul_le_of_le_one_right ht g.le))
    (R.tail_anti _ (mul_le_of_le_one_right hD (by linarith)))

lemma triangle_le (hs : 0 < s) (ht : 0 < t) (hD : 0 < D)
    {u v d : ℝ} (le : u/s + v/t + d/D ≤ 1) :
    R.image d (triangle j k h s t D) ≤
      R.image d (j.van h u) ⊔ R.image d (k.van h v) := by
  have key : triangle j k h s t D ≤ j.van h u ⊔ (k.van h v ⊔ R.tail h d) := by
    refine (combine_le _ _ _ (u/s)).trans ?_
    rw [mul_div_cancel₀ _ hs.ne']
    refine sup_le_sup le_rfl ((combine_le _ _ _ (v/t)).trans ?_)
    rw [mul_div_cancel₀ _ ht.ne']
    exact sup_le_sup le_rfl (R.tail_anti _ ((div_le_iff₀' hD).mp (by linarith)))
  have := R.image_mono d key
  rwa [R.image_sup, R.image_sup, R.image_tail, sup_bot_eq] at this

/-- Fence, one triangle for each pair of the nested bit. -/
def fence (A : Chart R I) (EA : I → Chart R J) (sA : I → Set J)
    (h f g D : ℝ) : Subobject (R.L h) :=
  ⨅ i, ⨅ j ∈ sA i, triangle (A.jet i) ((EA i).jet j) h
    (A.dep i * f) ((EA i).dep j * g) D

variable (A : Chart R I) (B : Chart R I')
variable (EA : I → Chart R J) (EB : I' → Chart R J)
variable (sA : I → Set J) (sB : I' → Set J)

/-- Almost two large common kernels. -/
def Strong (d η : ℝ) : Prop :=
  ∃ f > 0, ∃ g > 0, ∃ D > 0, 1/f + 1/g + d/D ≤ 1 ∧ ∀ h,
    (1 - η) * len (R.slot h d) ≤
    size (R.image d (A.fence EA sA h f g D ⊓ B.fence EB sB h f g D)) +
    size (R.image d (A.fence EA sAᶜ h f g D ⊓ B.fence EB sBᶜ h f g D))

variable {A B EA EB}

lemma fence_le (ha : A.Pos) (he : ∀ i, (EA i).Pos)
    {d f g : ℝ} (hf : 0 < f) (hg : 0 < g) (hD : 0 < D) (le : 1/f + 1/g + d/D ≤ 1)
    (i j) (hj : j ∈ sA i) :
    R.image d (A.fence EA sA h f g D) ≤
      R.image d ((A.jet i).van h (A.dep i)) ⊔
      R.image d (((EA i).jet j).van h ((EA i).dep j)) := by
  refine (R.image_mono d (iInf_le_of_le i (iInf₂_le j hj))).trans
    (triangle_le (mul_pos (ha i) hf) (mul_pos (he i j) hg) hD ?_)
  rwa [← div_div, div_self (ha i).ne', ← div_div ((EA i).dep j), div_self (he i j).ne']

namespace Pair

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C']
variable {P' : ProCompletion C'} {R' : Run P'}
variable {A' : Chart R' I} {B' : Chart R' I'} {EA' : I → Chart R' J} {EB' : I' → Chart R' J}
variable [Finite I] [Finite I'] [Finite J] {W : Comparison R R'}

lemma pair_fence (p : Pair W A A') (e : ∀ i, Pair W (EA i) (EA' i))
    (ha : A.Pos) (he : ∀ i, (EA i).Pos)
    {f g} (hf : 0 < f) (hg : 0 < g) (hD : 0 < D) :
    (W.cuts h).pair (A.fence EA sA h f g D) (A'.fence EA' sA h f g D) := by
  let L := W.cuts h
  refine L.iInf fun i => L.iInf fun j => L.iInf fun _ => ?_
  rw [← p.dep i, ← (e i).dep j]
  exact L.level (L.conv (L.scale ((p.jet i).flags h) (mul_pos (ha i) hf))
    (L.conv (L.scale (((e i).jet j).flags h) (mul_pos (he i j) hg)) (L.scale (W.depth h) hD))) _

lemma strong (p : Pair W A A') (q : Pair W B B')
    (e : ∀ i, Pair W (EA i) (EA' i)) (e' : ∀ i, Pair W (EB i) (EB' i))
    (ha : A.Pos) (hb : B.Pos) (he : ∀ i, (EA i).Pos) (he' : ∀ i, (EB i).Pos)
    {sA sB d η} (g : A.Strong B EA EB sA sB d η) :
    A'.Strong B' EA' EB' sA sB d η := by
  obtain ⟨f,hf,g,hg,D,hD,le,h⟩ := g
  refine ⟨f,hf,g,hg,D,hD,le,fun b => ?_⟩
  have len : len (R'.slot b d) = W.scale * len (R.slot b d) := by
    rw [R'.len_slot, R.len_slot, W.weight_eq, mul_left_comm]
  have joint sA sB :=
    (W.cuts b).inf (p.pair_fence sA e ha he hf hg hD) (q.pair_fence sB e' hb he' hf hg hD)
  rw [W.size_image (joint sA sB), W.size_image (joint sAᶜ sBᶜ), len, ← mul_add,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h b) W.scale_nonneg

end Pair

private lemma kernel_move (R : Run P) (h d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    size (kernelSubobject (R.move (le_add_of_nonneg_right hc : h ≤ h+c)
      (sub_le_sub_right (le_add_of_nonneg_right hc) d))) ≤ c * R.weight := by
  have hu : h ≤ h+c := le_add_of_nonneg_right hc
  have hl : h-(d-c) = h+c-d := by ring
  have := R.mono_move hu hl
  have e := size_kernel_add_rk
    (R.short h (sub_le_self d hc) ≫ R.move hu hl.le)
  rw [rk_comp_mono, rk_of_epi, Run.short, R.move_move, R.len_slot, R.len_slot] at e
  rw [← add_le_add_iff_right (max (d-c) 0 * R.weight), e, ← add_mul]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith [le_max_left (d-c) 0])
    (by linarith [le_max_right (d-c) 0])) R.weight_nonneg

lemma moving {c d η : ℝ} (hc : 0 ≤ c)
    (F G F' G' : R.slot h d ⟶ R.slot (h+c) d)
    (add : F + F' = R.move (le_add_of_nonneg_right hc) (by linarith))
    (add' : G + G' = R.move (le_add_of_nonneg_right hc) (by linarith))
    {U V : Subobject (R.slot h d)}
    (hF : U ≤ kernelSubobject F) (hG : U ≤ kernelSubobject G)
    (hF' : V ≤ kernelSubobject F') (hG' : V ≤ kernelSubobject G')
    (large : (1 - η) * len (R.slot h d) ≤ size U + size V) :
    rk (F - G) ≤ η * len (R.slot h d) + c * R.weight := by
  have sup : U ⊔ V ≤ kernelSubobject (F - G) := by
    apply sup_le
    · rw [le_kernel_iff, Preadditive.comp_sub, le_kernel_iff.mp hF, le_kernel_iff.mp hG, sub_self]
    · have : F - G = G' - F' := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm G', add, add']
      rw [this, le_kernel_iff, Preadditive.comp_sub, le_kernel_iff.mp hG', le_kernel_iff.mp hF', sub_self]
  have inf : size (U ⊓ V) ≤ c * R.weight := by
    refine le_trans (size_mono ?_) (kernel_move R h d hc)
    rw [← add, le_kernel_iff, Preadditive.comp_add,
      le_kernel_iff.mp (inf_le_left.trans hF),
      le_kernel_iff.mp (inf_le_right.trans hF'), add_zero]
  linarith [size_inf_add_size_sup U V, size_mono sup, size_kernel_add_rk (F - G)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart
