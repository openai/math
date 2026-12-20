module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Basic

/-!
# Interval lattice homomorphisms; scaling maps
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OrderDual

variable {α β ι : Type*} [Lattice α] [Lattice β]
  {a b x y z w : α} {c d : β} {r : α → ℝ}
  {s : β → ℝ} {f : α → β}
  {γ : Type*} [Lattice γ] {c' d' : γ} {t : γ → ℝ} {g : β → γ}
  {k k' : ℝ}

namespace LatMapOn

theorem id (a b : α) : LatMapOn a b a b id :=
  ⟨rfl,rfl,fun _ _ => rfl, fun _ _ => rfl⟩

theorem of_global (f : α → β) (h₁ : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (h₂ : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (a b : α) :
    LatMapOn a b (f a) (f b) f :=
  ⟨rfl,rfl,fun _ _ => h₁ ..,fun _ _ => h₂ ..⟩

variable (h : LatMapOn a b c d f)
include h

theorem mono : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rw [← inf_eq_left, ← h.inf hx hy, inf_eq_left.mpr hxy]

theorem mem (hx : x ∈ Icc a b) : f x ∈ Icc c d :=
  let hab := hx.1.trans hx.2
  ⟨h.lo.ge.trans (h.mono (left_mem_Icc.mpr hab) hx hx.1),
    (h.mono hx (right_mem_Icc.mpr hab) hx.2).trans h.hi.le⟩

theorem le (hab : a ≤ b) : c ≤ d :=
  h.lo.ge.trans (h.mem (left_mem_Icc.mpr hab)).2

theorem dual :
    LatMapOn (toDual b) (toDual a) (toDual d) (toDual c) (fun x => toDual (f (ofDual x))) :=
  ⟨h.hi,h.lo,
    fun hx hy => h.sup (dual_mem_Icc hx) (dual_mem_Icc hy),
    fun hx hy => h.inf (dual_mem_Icc hx) (dual_mem_Icc hy)⟩

theorem interval (hx : a ≤ x) (hy : y ≤ b) : LatMapOn x y (f x) (f y) f :=
  have hs := Icc_subset_Icc hx hy
  ⟨rfl,rfl,fun hx hy => h.inf (hs hx) (hs hy), fun hx hy => h.sup (hs hx) (hs hy)⟩

theorem fmeet {s : Finset ι} {p : ι → α} (hx : x ∈ Icc a b) (hp : ∀ i ∈ s, p i ∈ Icc a b) :
    f (fmeet x s p) = fmeet (f x) s (fun i => f (p i)) :=
  map_fmeet_of_mem f (fun _ _ => h.inf) (fun _ _ => inf_mem_Icc) hx hp

theorem fjoin {s : Finset ι} {p : ι → α} (hx : x ∈ Icc a b) (hp : ∀ i ∈ s, p i ∈ Icc a b) :
    f (fjoin x s p) = fjoin (f x) s (fun i => f (p i)) :=
  map_fjoin_of_mem f (fun _ _ => h.sup) (fun _ _ => sup_mem_Icc) hx hp

theorem le_iff (hinj : InjOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x ≤ f y ↔ x ≤ y :=
  ⟨fun hxy => inf_eq_left.mp
    (hinj (inf_mem_Icc hx hy) hx ((h.inf hx hy).trans (inf_eq_left.mpr hxy))),
    h.mono hx hy⟩

theorem pull (hs : IsValOn c d s) (hab : a ≤ b) : IsValOn a b (s ∘ f) where
  le := hab
  mono _ hx _ hy hxy := hs.mono (h.mem hx) (h.mem hy) (h.mono hx hy hxy)
  val hx hy := by
    simp only [Function.comp_apply]
    rw [h.inf hx hy, h.sup hx hy]
    exact hs.val (h.mem hx) (h.mem hy)

theorem pull_strict (hs : IsStrictOn c d s) (hab : a ≤ b) (hinj : InjOn f (Icc a b)) :
    IsStrictOn a b (s ∘ f) :=
  ⟨h.pull hs.toIsValOn hab, fun _ hx _ hy hxy =>
    hs.strict (h.mem hx) (h.mem hy) ((h.mono hx hy hxy.le).lt_of_ne
      (fun he => hxy.ne (hinj hx hy he)))⟩

end LatMapOn

theorem LatMapOn.comp (h : LatMapOn c d c' d' g) (hf : LatMapOn a b c d f) :
    LatMapOn a b c' d' (g ∘ f) where
  lo := (congrArg g hf.lo).trans h.lo
  hi := (congrArg g hf.hi).trans h.hi
  inf hx hy := (congrArg g (hf.inf hx hy)).trans (h.inf (hf.mem hx) (hf.mem hy))
  sup hx hy := (congrArg g (hf.sup hx hy)).trans (h.sup (hf.mem hx) (hf.mem hy))

namespace ScaleOn

theorem id (a b : α) (r : α → ℝ) : ScaleOn a b r a b r id 1 :=
  ⟨.id _ _, zero_le_one, fun _ => (one_mul _).symm⟩

theorem comp (h : ScaleOn c d s c' d' t g k) (hf : ScaleOn a b r c d s f k') :
    ScaleOn a b r c' d' t (g ∘ f) (k * k') where
  toLatMapOn := h.toLatMapOn.comp hf.toLatMapOn
  nonneg := mul_nonneg h.nonneg hf.nonneg
  scale hx := by rw [Function.comp_apply, h.scale (hf.mem hx), hf.scale hx, mul_assoc]

variable (h : ScaleOn a b r c d s f k)
include h

theorem sub (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    s (f x) - s (f y) = k * (r x - r y) := by
  rw [← sub_sub_sub_cancel_right _ _ (s c), h.scale hx, h.scale hy, ← mul_sub,
    sub_sub_sub_cancel_right]

theorem interval (hx : a ≤ x) (hy : y ≤ b) :
    ScaleOn x y r (f x) (f y) s f k :=
  ⟨h.toLatMapOn.interval hx hy, h.nonneg, fun hz =>
    h.sub (Icc_subset_Icc hx hy hz) ⟨hx,hz.1.trans (hz.2.trans hy)⟩⟩

theorem dual :
    ScaleOn (toDual b) (toDual a) (fun x => -r (ofDual x))
      (toDual d) (toDual c) (fun y => -s (ofDual y))
      (fun x => toDual (f (ofDual x))) k where
  toLatMapOn := h.toLatMapOn.dual
  nonneg := h.nonneg
  scale {x} hx := by
    rw [neg_sub_neg, neg_sub_neg, ← h.hi]
    have hx' : ofDual x ∈ Icc a b := dual_mem_Icc hx
    exact h.sub (right_mem_Icc.mpr (hx'.1.trans hx'.2)) hx'

theorem gap (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    rankGap s (f x) (f y) = k * rankGap r x y := by
  rw [rankGap, ← h.inf hx hy]
  exact h.sub hx (inf_mem_Icc hx hy)

theorem dist (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    rankDist s (f x) (f y) = k * rankDist r x y := by
  rw [rankDist, ← h.sup hx hy, ← h.inf hx hy]
  exact h.sub (sup_mem_Icc hx hy) (inf_mem_Icc hx hy)

theorem inj (hr : IsStrictOn a b r) (hk : 0 < k) : InjOn f (Icc a b) := by
  intro x hx y hy he
  apply (hr.dist_eq_zero hx hy).mp
  apply (mul_eq_zero.mp _).resolve_left hk.ne'
  rw [← h.dist hx hy, he, rankDist_self]

end ScaleOn
end OAI.NumberTheory.BSD.RADCOM
