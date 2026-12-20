module

public import OAI.NumberTheory.BSD.C05.Flags.Push

public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

variable {X Y Z : Type*} [Flags X] [Flags Y] [Flags Z]

/-- A monotone operation commuting with translations and preserving mean. -/
structure MeanMap (f : X → Y) : Prop where
  mono : Monotone f
  shift_eq (x : X) (s : ℝ) : f (shift x s) = shift (f x) s
  len_eq (x : X) : len (f x) = len x

namespace MeanMap

variable {f : X → Y}

lemma id : MeanMap (fun x : X => x) := ⟨monotone_id, fun _ _ => rfl, fun _ => rfl⟩

lemma comp {g : Y → Z} (hg : MeanMap g) (hf : MeanMap f) : MeanMap (g ∘ f) where
  mono := hg.mono.comp hf.mono
  shift_eq x s := by simp [hf.shift_eq, hg.shift_eq]
  len_eq x := by simp [hg.len_eq, hf.len_eq]

variable (hf : MeanMap f)
include hf

lemma gap_le (x y : X) : gap (f x) (f y) ≤ gap x y := by
  rw [gap_eq, gap_eq, hf.len_eq, ← hf.len_eq (x ⊓ y)]
  exact sub_le_sub le_rfl (len_mono (le_inf (hf.mono inf_le_left) (hf.mono inf_le_right)))

lemma d1_le (x y : X) : d1 (f x) (f y) ≤ d1 x y := by
  rw [d1_eq, d1_eq]
  exact add_le_add (hf.gap_le ..) (hf.gap_le ..)

lemma call_le (x y : X) (s : ℝ) : call (f x) (f y) s ≤ call x y s := by
  rw [call, ← hf.shift_eq]
  exact hf.gap_le ..

lemma dist_le (x y : X) : dist (f x) (f y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← area_bt, ← area_bt, area, area]
  exact mul_le_mul_of_nonneg_left (integral_mono
    ((integrableOn_call ..).add (integrableOn_call ..))
    ((integrableOn_call ..).add (integrableOn_call ..))
    fun s => add_le_add (hf.call_le _ _ s) (hf.call_le _ _ s)) (by norm_num)

lemma continuous : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
  simpa using hf.dist_le x y).continuous

end MeanMap

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

open HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]

namespace RIso

variable (τ : RIso L L)

/-- Soften 'x' with respect to a symmetry τ, allowing slack 'B'. -/
def soft (B : ℝ) (x : F L) : F L :=
  halfChord (x ⊓ shift (pushF τ x) B) (x ⊔ shift (pushF τ x) (-B))

lemma soft_eq (B) (x) : τ.soft B x =
    halfChord (x ⊓ shift (pushF τ x) B) (x ⊔ shift (pushF τ x) (-B)) := by unfold soft; rfl

lemma monotone_soft (B) : Monotone (τ.soft B) :=
  fun _ _ h => chord_mono (inf_le_inf h (shift_mono _ (τ.toPush.pushF_mono h)))
    (sup_le_sup h (shift_mono _ (τ.toPush.pushF_mono h))) _

lemma soft_shift (B) (x) (s) : τ.soft B (shift x s) = shift (τ.soft B x) s := by
  rw [soft, soft, τ.toPush.pushF_shift, halfChord_eq, halfChord_eq,
    shift_chord, shift_inf, shift_sup,
    shift_right_comm _ s B, shift_right_comm _ s (-B)]

lemma soft_of_fixed {B} (hB : 0 ≤ B) {x} (hx : pushF τ x = x) : τ.soft B x = x := by
  rw [soft, hx, inf_eq_left.mpr (le_shift x hB),
    sup_eq_left.mpr (shift_le x (neg_nonpos.mpr hB)), halfChord_self]

lemma soft_anchor {B} (hB : 0 ≤ B) (s) : τ.soft B (anchor s) = anchor s :=
  τ.soft_of_fixed hB (τ.toPush.pushF_anchor s)

lemma inCap_soft {B} (hB : 0 ≤ B) {x a b} (hx : InCap a b x) : InCap a b (τ.soft B x) :=
  ⟨(τ.soft_anchor hB a).ge.trans (τ.monotone_soft _ hx.1),
    (τ.monotone_soft _ hx.2).trans (τ.soft_anchor hB b).le⟩

lemma _root_.OAI.NumberTheory.ShaFiniteness.Simple.soft {x} (hx : Simple x) (τ : RIso L L) (B) : Simple (τ.soft B x) :=
  (hx.inf ((hx.pushF τ.toPush).shift _)).chord (hx.sup ((hx.pushF τ.toPush).shift _)) _

lemma pushF_soft {f : L → M} {c : ℝ} (hf : Embed c f) (σ : RIso M M)
    (h : ∀ u, f (τ u) = σ (f u)) (B) (x) : pushF f (τ.soft B x) = σ.soft B (pushF f x) := by
  have e : pushF f (pushF τ x) = pushF σ (pushF f x) := by
    refine cut_ext fun t => ?_
    rw [hf.toPush.cut_pushF, τ.toPush.cut_pushF, σ.toPush.cut_pushF, hf.toPush.cut_pushF, h]
  rw [soft, halfChord_eq, hf.pushF_chord, hf.pushF_inf, hf.pushF_sup,
    hf.toPush.pushF_shift, hf.toPush.pushF_shift, e, soft, halfChord_eq]

lemma pushF_soft_comm (σ : RIso L L) (h : σ * τ = τ * σ) (B) (x) :
    pushF σ (τ.soft B x) = τ.soft B (pushF σ x) :=
  τ.pushF_soft σ.embed τ (fun _ => by rw [← mul_apply, h, mul_apply]) B x

lemma pushF_soft_self (B) (x) : pushF τ (τ.soft B x) = τ.soft B (pushF τ x) :=
  τ.pushF_soft_comm τ rfl B x

lemma pushF_soft_preserve (σ : RIso L L) (h : σ * τ = τ * σ) (B)
    {x u} (hu : pushF σ x ≤ shift x u) :
    pushF σ (τ.soft B x) ≤ shift (τ.soft B x) u := by
  rw [pushF_soft_comm _ _ h, ← soft_shift]
  exact τ.monotone_soft B hu

variable (hτ : τ * τ = 1)
include hτ

lemma pushF_soft_le {B} (hB : 0 ≤ B) (x) : pushF τ (τ.soft B x) ≤ shift (τ.soft B x) B := by
  rw [pushF_soft_self, soft, ← pushF_mul, hτ, pushF_one, soft, halfChord_eq, halfChord_eq,
    shift_chord, shift_inf, shift_sup, shift_neg_shift]
  exact chord_mono
    (le_inf inf_le_right (inf_le_left.trans ((le_shift _ hB).trans (le_shift _ hB))))
    (sup_le le_sup_right (((shift_le _ (neg_nonpos.mpr hB)).trans (le_shift _ hB)).trans
      le_sup_left)) _

private lemma aux (B) (x) :
    x ⊔ shift (pushF τ x) B = shift (pushF τ (x ⊔ shift (pushF τ x) (-B))) B := by
  rw [τ.embed.pushF_sup, τ.toPush.pushF_shift, ← pushF_mul, hτ, pushF_one, shift_sup,
    shift_neg_shift, sup_comm]

lemma len_soft (B) (x) : len (τ.soft B x) = len x := by
  have h := len_val x (shift (pushF τ x) B)
  rw [τ.aux hτ, len_shift, len_shift, len_pushF, len_pushF] at h
  rw [soft, len_halfChord]
  linarith only [h]

lemma meanMap_soft (B) : MeanMap (τ.soft B) :=
  ⟨τ.monotone_soft B, τ.soft_shift B, τ.len_soft hτ B⟩

lemma dist_soft (B) (x y) : dist (τ.soft B x) (τ.soft B y) ≤ dist x y :=
  (τ.meanMap_soft hτ B).dist_le x y

lemma d1_soft (B) (x y) : d1 (τ.soft B x) (τ.soft B y) ≤ d1 x y :=
  (τ.meanMap_soft hτ B).d1_le x y

lemma soft_energy {B} (hB : 0 ≤ B) (x) :
    B * d1 x (τ.soft B x) ≤ size x ^ 2 - size (τ.soft B x) ^ 2 := by
  let u := x ⊓ shift (pushF τ x) B
  let v := x ⊔ shift (pushF τ x) (-B)
  have hmv : d1 x (τ.soft B x) ≤ len v - len x := by
    have g := gap_chord_le u v x x halfTime
    rw [← halfChord_eq, ← halfChord_eq, halfChord_self,
      gap_of_le (show u ≤ x from inf_le_left), gap_of_ge (show x ≤ v from le_sup_left)] at g
    change gap (τ.soft B x) x ≤ (1 - 1 / 2) * 0 + 1 / 2 * (len v - len x) at g
    have e := gap_sub_rev x (τ.soft B x)
    rw [len_soft τ hτ] at e
    rw [d1_eq]
    linarith only [g, e]
  refine (mul_le_mul_of_nonneg_left hmv hB).trans ?_
  have e := size_sq_sort x (shift (pushF τ x) B)
  rw [τ.aux hτ, size_sq_shift, size_sq_shift, size_pushF, size_pushF, len_pushF, len_pushF] at e
  have h : size (τ.soft B x) ^ 2 ≤
      (1 - 1 / 2) * size u ^ 2 + 1 / 2 * size v ^ 2 - (1 - 1 / 2) * (1/2) * dist u v ^ 2 :=
    size_sq_chord_le u v halfTime
  linarith only [e, h, sq_nonneg (dist u v)]

end RIso

end OAI.NumberTheory.ShaFiniteness
