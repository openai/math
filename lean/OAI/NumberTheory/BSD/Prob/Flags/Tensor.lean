module

public import OAI.NumberTheory.BSD.Prob.Flags.Rect
public import OAI.NumberTheory.BSD.C05.Flags.Dual
public import OAI.NumberTheory.BSD.C14.Dual.Rect
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Tensor product of flags: convolution, linearity, naturality

`Rect.tensor` computes the usual upper convolution of filtrations. This gives an
effective way to prove cone-linearity (and bypass finite distributive frames).
We also give a dual description as an infimum of crosses and deduce preservation
of binary lattice operations separately in each variable.

For `OAI.NumberTheory.ShaFiniteness.Push` maps commuting with `box`, we get a one-sided comparison. Equality
follows e.g. if they also preserve joins.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OrderDual
open scoped unitInterval OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Rect

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P] (R : Rect L M P)

include R in
lemma total_eq : total P = total L * total M := R.len_top

lemma push_left : Push (total M) R.left := R.embed_left.toPush
lemma push_right : Push (total L) R.right := R.embed_right.toPush

lemma len_tensor (x : F L) (y : F M) :
    len (R.tensor x y) = len x * total M + total L * len y := by
  rw [tensor, len_cadd, R.embed_left.toGrade.len_pushF, R.embed_right.toGrade.len_pushF,
    mul_comm _ (len x)]

lemma tensor_mono {x x' : F L} {y y' : F M} (hx : x ≤ x') (hy : y ≤ y') :
    R.tensor x y ≤ R.tensor x' y' :=
  cadd_mono (R.push_left.pushF_mono hx) (R.push_right.pushF_mono hy)

lemma tensor_shift (x : F L) (y : F M) (s t : ℝ) :
    R.tensor (shift x s) (shift y t) = shift (R.tensor x y) (s + t) := by
  rw [tensor, tensor, R.push_left.pushF_shift, R.push_right.pushF_shift, cadd_shift]

lemma tensor_shift_left (x : F L) (y : F M) (s : ℝ) :
    R.tensor (shift x s) y = shift (R.tensor x y) s := by
  rw [tensor, tensor, R.push_left.pushF_shift, cadd_shift_left]

lemma tensor_shift_right (x : F L) (y : F M) (s : ℝ) :
    R.tensor x (shift y s) = shift (R.tensor x y) s := by
  rw [tensor, tensor, R.push_right.pushF_shift, cadd_shift_right]

lemma tensor_dil (x : F L) (y : F M) (s : ℝ) :
    R.tensor (dil s x) (dil s y) = dil s (R.tensor x y) := by
  rw [tensor, tensor, R.push_left.pushF_dil, R.push_right.pushF_dil, dil_cadd]

@[simp]
lemma tensor_anchor (s t : ℝ) :
    R.tensor (anchor s) (anchor t) = anchor (s + t) := by
  rw [tensor, R.push_left.pushF_anchor, R.push_right.pushF_anchor, cadd_anchor, shift_anchor]

lemma tensor_anchor_left (s : ℝ) (y : F M) :
    R.tensor (anchor s) y = shift (pushF R.right y) s := by
  rw [tensor, R.push_left.pushF_anchor, anchor_cadd]

lemma tensor_anchor_right (x : F L) (t : ℝ) :
    R.tensor x (anchor t) = shift (pushF R.left x) t := by
  rw [tensor, R.push_right.pushF_anchor, cadd_anchor]

@[simp]
lemma tensor_zero_zero : R.tensor 0 0 = 0 := by
  rw [tensor_zero, R.push_left.pushF_zero]

lemma simple_tensor {x : F L} {y : F M} (hx : Simple x) (hy : Simple y) :
    Simple (R.tensor x y) :=
  (hx.pushF R.push_left).cadd (hy.pushF R.push_right)

lemma capped_tensor {x : F L} {y : F M} (hx : Capped x) (hy : Capped y) :
    Capped (R.tensor x y) := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨c, d, hc, hd⟩ := hy
  refine ⟨a + c, b + d, ?_, ?_⟩
  · rw [← R.tensor_anchor]
    exact R.tensor_mono ha hc
  · rw [← R.tensor_anchor]
    exact R.tensor_mono hb hd

@[fun_prop]
lemma continuous_tensor : Continuous (fun z : F L × F M => R.tensor z.1 z.2) := by
  show Continuous ((fun z : F P × F P => cadd z.1 z.2) ∘
    fun z : F L × F M => (pushF R.left z.1, pushF R.right z.2))
  refine continuous_cadd.comp (Continuous.prodMk ?_ ?_)
  · exact R.push_left.continuous_pushF.comp continuous_fst
  · exact R.push_right.continuous_pushF.comp continuous_snd

/-! ## Two convolution formulas -/

lemma dualF_tensor (x : F L) (y : F M) :
    dualF (R.tensor x y) = R.dual.tensor (dualF x) (dualF y) := by
  rw [tensor, dualF_cadd, R.push_left.dualF_pushF, R.push_right.dualF_pushF]
  rfl

lemma box_le_cut_tensor (x : F L) (y : F M) (a b : ℝ) :
    R.box (cut x a) (cut y b) ≤ cut (R.tensor x y) (a + b) := by
  rw [box_eq_inf, ← R.push_left.cut_pushF, ← R.push_right.cut_pushF]
  exact inf_le_cut_cadd ..

lemma scut_tensor (x : F L) (y : F M) (t : ℝ) :
    scut (R.tensor x y) t = ⨆ a, R.box (scut x a) (scut y (t - a)) := by
  simp only [tensor, scut_cadd', R.push_left.scut_pushF, R.push_right.scut_pushF, box_eq_inf]

lemma box_le_scut_tensor (x : F L) (y : F M) (a b : ℝ) :
    R.box (scut x a) (scut y b) ≤ scut (R.tensor x y) (a + b) := by
  rw [scut_tensor]
  exact le_iSup_of_le a (by rw [add_sub_cancel_left])

lemma scut_tensor' (x : F L) (y : F M) (t : ℝ) :
    scut (R.tensor x y) t = ⨆ a, ⨆ b, ⨆ (_ : t < a + b), R.box (cut x a) (cut y b) := by
  simp only [tensor, scut_cadd, R.push_left.cut_pushF, R.push_right.cut_pushF, box_eq_inf]

lemma cut_tensor (x : F L) (y : F M) (t : ℝ) :
    cut (R.tensor x y) t = ⨅ a, R.cross (cut x a) (cut y (t - a)) := by
  calc
    _ = (@ofDual P) (scut (dualF (R.tensor x y)) (-t)) := by rw [scut_dualF, neg_neg]; rfl
    _ = _ := by
      rw [dualF_tensor, scut_tensor, ← (Equiv.neg ℝ).iSup_comp]
      simp only [ofDual_iSup, scut_dualF, Equiv.neg_apply, neg_neg,
        show ∀ a : ℝ, -(-t - -a) = t - a by intro; ring]
      rfl

lemma cut_tensor_le_cross (x : F L) (y : F M) (a b : ℝ) :
    cut (R.tensor x y) (a + b) ≤ R.cross (cut x a) (cut y b) := by
  rw [cut_tensor]
  exact iInf_le_of_le a (by rw [add_sub_cancel_left])

lemma cut_tensor' (x : F L) (y : F M) (t : ℝ) :
    cut (R.tensor x y) t = ⨅ a, ⨅ b, ⨅ (_ : a + b < t), R.cross (cut x a) (cut y b) := by
  apply le_antisymm
  · exact le_iInf₂ fun a b => le_iInf fun h =>
      (antitone_cut _ h.le).trans (R.cut_tensor_le_cross ..)
  · apply le_cut_of_forall_lt
    intro s h
    rw [cut_tensor]
    exact le_iInf fun a => iInf₂_le_of_le a (s - a) (iInf_le _ (by simpa))

lemma tensor_inf_left (x x' : F L) (y : F M) :
    R.tensor (x ⊓ x') y = R.tensor x y ⊓ R.tensor x' y :=
  cut_ext fun _ => by simp only [cut_tensor, cut_inf, cross_inf_left, iInf_inf_eq]

lemma tensor_inf_right (x : F L) (y y' : F M) :
    R.tensor x (y ⊓ y') = R.tensor x y ⊓ R.tensor x y' :=
  cut_ext fun _ => by simp only [cut_tensor, cut_inf, cross_inf_right, iInf_inf_eq]

lemma tensor_sup_left (x x' : F L) (y : F M) :
    R.tensor (x ⊔ x') y = R.tensor x y ⊔ R.tensor x' y :=
  scut_ext fun _ => by simp only [scut_tensor, scut_sup, box_sup_left, iSup_sup_eq]

lemma tensor_sup_right (x : F L) (y y' : F M) :
    R.tensor x (y ⊔ y') = R.tensor x y ⊔ R.tensor x y' :=
  scut_ext fun _ => by simp only [scut_tensor, scut_sup, box_sup_right, iSup_sup_eq]

lemma tensor_cadd (x x' : F L) (y y' : F M) :
    R.tensor (cadd x x') (cadd y y') = cadd (R.tensor x y) (R.tensor x' y') := by
  apply eq_of_len_eq _ (by simp only [len_tensor, len_cadd]; ring)
  refine le_iff_scut.2 fun t => ?_
  rw [scut_tensor]
  refine iSup_le fun a => ?_
  rw [scut_cadd', scut_cadd', box_iSup_left]
  refine iSup_le fun b => ?_
  rw [box_iSup_right]
  refine iSup_le fun c => ?_
  rw [box_inf, scut_cadd']
  refine le_iSup_of_le (b + c) (inf_le_inf (R.box_le_scut_tensor ..) ?_)
  rw [show t - (b + c) = a - b + (t - a - c) by ring]
  exact R.box_le_scut_tensor ..

lemma tensor_chord (x x' : F L) (y y' : F M) (t : I) :
    R.tensor (chord x x' t) (chord y y' t) = chord (R.tensor x y) (R.tensor x' y') t := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, tensor_cadd, tensor_dil, tensor_dil]

/-! ## Naturality -/

section Natural

variable {L' M' P' : Type*} [RankLat L'] [RankLat M'] [RankLat P'] (S : Rect L' M' P')
variable {f : L → L'} {g : M → M'} {k : P → P'} {a b c : ℝ}

lemma le_pushF_tensor (hf : Push a f) (hg : Push b g) (hk : Push c k)
    (h : ∀ u v, S.box (f u) (g v) ≤ k (R.box u v)) (x : F L) (y : F M) :
    S.tensor (pushF f x) (pushF g y) ≤ pushF k (R.tensor x y) := by
  refine le_iff_scut.2 fun t => ?_
  rw [scut_tensor, hk.scut_pushF, scut_tensor]
  refine iSup_le fun s => ?_
  rw [hf.scut_pushF, hg.scut_pushF]
  exact (h ..).trans (hk.mono (le_iSup_of_le s le_rfl))

lemma pushF_tensor_le (hf : Push a f) (hg : Push b g) (hk : Push c k)
    (h : ∀ u v, k (R.cross u v) ≤ S.cross (f u) (g v)) (x : F L) (y : F M) :
    pushF k (R.tensor x y) ≤ S.tensor (pushF f x) (pushF g y) := by
  refine le_iff_cut.2 fun t => ?_
  rw [hk.cut_pushF, cut_tensor, cut_tensor]
  refine le_iInf fun s => ?_
  rw [hf.cut_pushF, hg.cut_pushF]
  exact (hk.mono (iInf_le _ s)).trans (h ..)

private lemma push_iSup {Q : Type*} [RankLat Q] {k : P → Q} {c : ℝ}
    (hk : Push c k) (hsup : ∀ u v, k (u ⊔ v) = k u ⊔ k v) {ι : Type*} (x : ι → P) :
    k (⨆ i, x i) = ⨆ i, k (x i) :=
  map_iSup_of_continuous hk.continuous hk.bot hsup x

lemma pushF_tensor_of_sup (hf : Push a f) (hg : Push b g) (hk : Push c k)
    (hsup : ∀ u v, k (u ⊔ v) = k u ⊔ k v)
    (h : ∀ u v, k (R.box u v) = S.box (f u) (g v)) (x : F L) (y : F M) :
    pushF k (R.tensor x y) = S.tensor (pushF f x) (pushF g y) := by
  refine scut_ext fun t => ?_
  simp only [hk.scut_pushF, scut_tensor, push_iSup hk hsup, h, hf.scut_pushF, hg.scut_pushF]

lemma pushF_tensor (hf : Push a f) (hg : Push b g) (hk : Embed c k)
    (h : ∀ u v, k (R.box u v) = S.box (f u) (g v)) (x : F L) (y : F M) :
    pushF k (R.tensor x y) = S.tensor (pushF f x) (pushF g y) :=
  R.pushF_tensor_of_sup S hf hg hk.toPush hk.sup h x y

end Natural

section Assoc

variable {N Q T T' : Type*} [RankLat N] [RankLat Q] [RankLat T] [RankLat T']
variable (R' : Rect P N T) (S : Rect M N Q) (S' : Rect L Q T') {k : T → T'} {c : ℝ}

lemma scut_tensor_tensor_left (x : F L) (y : F M) (z : F N) (t : ℝ) :
    scut (R'.tensor (R.tensor x y) z) t =
      ⨆ a, ⨆ b, R'.box (R.box (scut x a) (scut y b)) (scut z (t - a - b)) := by
  simp only [scut_tensor, box_iSup_left]
  apply le_antisymm
  · refine iSup₂_le fun s a => le_iSup₂_of_le a (s - a) ?_
    rw [show t - a - (s - a) = t - s by ring]
  · refine iSup₂_le fun a b => le_iSup₂_of_le (a + b) a ?_
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]

lemma scut_tensor_tensor_right (x : F L) (y : F M) (z : F N) (t : ℝ) :
    scut (S'.tensor x (S.tensor y z)) t =
      ⨆ a, ⨆ b, S'.box (scut x a) (S.box (scut y b) (scut z (t - a - b))) := by
  simp only [scut_tensor, box_iSup_right]

lemma le_pushF_tensor_assoc (hk : Push c k)
    (h : ∀ u v w, S'.box u (S.box v w) ≤ k (R'.box (R.box u v) w))
    (x : F L) (y : F M) (z : F N) :
    S'.tensor x (S.tensor y z) ≤ pushF k (R'.tensor (R.tensor x y) z) := by
  refine le_iff_scut.2 fun t => ?_
  rw [hk.scut_pushF, scut_tensor_tensor_left, scut_tensor_tensor_right]
  exact iSup₂_le fun a b => (h ..).trans (hk.mono (le_iSup₂_of_le a b le_rfl))

lemma pushF_tensor_assoc_of_sup (hk : Push c k)
    (hsup : ∀ u v, k (u ⊔ v) = k u ⊔ k v)
    (h : ∀ u v w, k (R'.box (R.box u v) w) = S'.box u (S.box v w))
    (x : F L) (y : F M) (z : F N) :
    pushF k (R'.tensor (R.tensor x y) z) = S'.tensor x (S.tensor y z) := by
  refine scut_ext fun t => ?_
  simp only [hk.scut_pushF, scut_tensor_tensor_left, scut_tensor_tensor_right,
    push_iSup hk hsup, h]

lemma pushF_tensor_assoc (hk : Embed c k)
    (h : ∀ u v w, k (R'.box (R.box u v) w) = S'.box u (S.box v w))
    (x : F L) (y : F M) (z : F N) :
    pushF k (R'.tensor (R.tensor x y) z) = S'.tensor x (S.tensor y z) :=
  R.pushF_tensor_assoc_of_sup R' S S' hk.toPush hk.sup h x y z

end Assoc

end OAI.NumberTheory.BSD.Rect
