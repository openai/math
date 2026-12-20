module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map

/-!
# Specialization-like maps

These are monotone, scaling lengths, but not necessarily preserving
lattice operations. They contract gaps and distances modulo scaling.
For any given pair exactness for meet is equivalent to exactness for join
(under strictness assumptions).
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OrderDual

variable {α β : Type*} [Lattice α] [Lattice β]

/-- Monotone map multiplying lengths by k. -/
structure MonoScaleOn (a b : α) (r : α → ℝ) (c d : β) (s : β → ℝ)
    (f : α → β) (k : ℝ) : Prop where
  lo : f a = c
  hi : f b = d
  mono : MonotoneOn f (Icc a b)
  nonneg : 0 ≤ k
  scale {x} : x ∈ Icc a b → s (f x) - s c = k * (r x - r a)

variable {a b x y : α} {c d : β} {r : α → ℝ}
  {s : β → ℝ} {f : α → β} {k : ℝ}

theorem ScaleOn.monoScaleOn (h : ScaleOn a b r c d s f k) :
    MonoScaleOn a b r c d s f k :=
  ⟨h.lo, h.hi, h.mono, h.nonneg, h.scale⟩

namespace MonoScaleOn

variable (h : MonoScaleOn a b r c d s f k)
include h

theorem mem (hx : x ∈ Icc a b) : f x ∈ Icc c d :=
  let hab := hx.1.trans hx.2
  ⟨h.lo.ge.trans (h.mono (left_mem_Icc.mpr hab) hx hx.1),
    (h.mono hx (right_mem_Icc.mpr hab) hx.2).trans h.hi.le⟩

theorem le (hab : a ≤ b) : c ≤ d :=
  h.lo.ge.trans (h.mem (left_mem_Icc.mpr hab)).2

theorem sub (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    s (f x) - s (f y) = k * (r x - r y) := by
  rw [← sub_sub_sub_cancel_right _ _ (s c), h.scale hx, h.scale hy, ← mul_sub,
    sub_sub_sub_cancel_right]

theorem coscale (hx : x ∈ Icc a b) :
    s d - s (f x) = k * (r b - r x) := by
  rw [← h.hi]; exact h.sub (right_mem_Icc.mpr (hx.1.trans hx.2)) hx

theorem interval (hx : a ≤ x) (hy : y ≤ b) :
    MonoScaleOn x y r (f x) (f y) s f k :=
  ⟨rfl,rfl,h.mono.mono (Icc_subset_Icc hx hy), h.nonneg, fun hz =>
    h.sub (Icc_subset_Icc hx hy hz) ⟨hx,hz.1.trans (hz.2.trans hy)⟩⟩

theorem dual :
    MonoScaleOn (toDual b) (toDual a) (fun x => -r (ofDual x))
      (toDual d) (toDual c) (fun y => -s (ofDual y))
      (fun x => toDual (f (ofDual x))) k where
  lo := h.hi
  hi := h.lo
  mono _ hx _ hy hxy := h.mono (dual_mem_Icc hy) (dual_mem_Icc hx) hxy
  nonneg := h.nonneg
  scale hx := by rw [neg_sub_neg, neg_sub_neg]; exact h.coscale (dual_mem_Icc hx)

theorem inf_le (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f (x ⊓ y) ≤ f x ⊓ f y :=
  le_inf (h.mono (inf_mem_Icc hx hy) hx inf_le_left)
    (h.mono (inf_mem_Icc hx hy) hy inf_le_right)

theorem le_sup (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x ⊔ f y ≤ f (x ⊔ y) :=
  h.dual.inf_le (dual_mem_Icc hx) (dual_mem_Icc hy)

theorem gap_le (hs : IsValOn c d s) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    rankGap s (f x) (f y) ≤ k * rankGap r x y := by
  rw [rankGap, rankGap, ← h.sub hx (inf_mem_Icc hx hy)]
  exact sub_le_sub_left
    (hs.mono (h.mem (inf_mem_Icc hx hy)) (inf_mem_Icc (h.mem hx) (h.mem hy))
      (h.inf_le hx hy)) _

theorem dist_le (hs : IsValOn c d s) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    rankDist s (f x) (f y) ≤ k * rankDist r x y := by
  rw [rankDist, rankDist, ← h.sub (sup_mem_Icc hx hy) (inf_mem_Icc hx hy)]
  exact sub_le_sub
    (hs.mono (sup_mem_Icc (h.mem hx) (h.mem hy)) (h.mem (sup_mem_Icc hx hy))
      (h.le_sup hx hy))
    (hs.mono (h.mem (inf_mem_Icc hx hy)) (inf_mem_Icc (h.mem hx) (h.mem hy))
      (h.inf_le hx hy))

theorem inf_of_sup (hr : IsValOn a b r) (hs : IsStrictOn c d s)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (sup : f (x ⊔ y) = f x ⊔ f y) :
    f (x ⊓ y) = f x ⊓ f y := by
  apply hs.eq_of_le (h.mem (inf_mem_Icc hx hy)) (inf_mem_Icc (h.mem hx) (h.mem hy))
    (h.inf_le hx hy)
  have hsu := h.scale (sup_mem_Icc hx hy)
  rw [sup] at hsu
  linarith only [hsu, congrArg (k * ·) (hr.val hx hy), hs.val (h.mem hx) (h.mem hy),
    h.scale hx, h.scale hy, h.scale (inf_mem_Icc hx hy)]

theorem sup_of_inf (hr : IsValOn a b r) (hs : IsStrictOn c d s)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (inf : f (x ⊓ y) = f x ⊓ f y) :
    f (x ⊔ y) = f x ⊔ f y :=
  h.dual.inf_of_sup hr.dual hs.dual (dual_mem_Icc hx) (dual_mem_Icc hy) inf

end MonoScaleOn
end OAI.NumberTheory.BSD.RADCOM
