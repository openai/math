module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Face
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Masks and face restrictions

Masking on a set of external labels amounts to restricting the probe
and then extending back by zeros. It isn't monotone in the set of labels
in general; entries may cancel before masking. But it doesn't increase
the probe if we mask on the minimum face of a sum of recorded scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Probe

variable {D : ProbeData} {L M : Type} [Finite L] [Finite M]

/-- The probe masking out everything off `S`. -/
def mask (S : Set L) : Probe D L :=
  push (Subtype.val : S → L) 1

theorem mask_mul (S : Set L) (x : Probe D L) :
    mask S * x = push (Subtype.val : S → L) (pull Subtype.val x) := by
  rw [mask, ← projection, one_mul]

theorem mask_range {f : L → M} (hf : Function.Injective f) :
    (mask (Set.range f) : Probe D M) = push f 1 := by
  let e := Equiv.ofInjective f hf
  change _ = push (Subtype.val ∘ e) _
  rw [push_comp, push_equiv, pull_one]
  rfl

theorem mask_range_mul {f : L → M} (hf : Function.Injective f) (x : Probe D M) :
    mask (Set.range f) * x = push f (pull f x) := by
  rw [mask_range hf, ← projection, one_mul]

@[simp] theorem mask_empty : (mask ∅ : Probe D L) = ⊥ := by
  rw [mask, Subsingleton.elim (1 : Probe D ↥(∅ : Set L)) ⊥, push_bot]

@[simp] theorem mask_univ : (mask Set.univ : Probe D L) = 1 := by
  rw [← Set.range_id, mask_range Function.injective_id, push_id]

@[simp] theorem pull_mask (f : M → L) (S : Set L) :
    pull f (mask S : Probe D L) = mask (f ⁻¹' S) := by
  have h : Cartesian (fun m : f ⁻¹' S => (⟨f m, m.2⟩ : S)) Subtype.val Subtype.val f :=
    ⟨fun _ => rfl, fun j k e =>
      ⟨⟨k, show f k ∈ S by rw [← e]; exact j.2⟩, ⟨Subtype.ext e.symm, rfl⟩,
        fun _ a => Subtype.ext a.2⟩⟩
  rw [mask, base_change h, pull_one, mask]

@[simp] theorem mask_mul_mask (S T : Set L) :
    (mask S : Probe D L) * mask T = mask (S ∩ T) := by
  let f := (Subtype.val : S → L) ∘
    (Subtype.val : ↥((Subtype.val : S → L) ⁻¹' T) → S)
  have e : Set.range f = S ∩ T := by
    ext l
    exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i.1.2, i.2⟩,
      fun h => ⟨⟨⟨l, h.1⟩, h.2⟩, rfl⟩⟩
  rw [mask_mul, pull_mask, ← e, mask_range (f := f)
    (Subtype.val_injective.comp Subtype.val_injective), mask, ← push_comp]

theorem point_mask (S : Set L) (l : L) [Decidable (l ∈ S)] :
    (mask S : Probe D L).point l = if l ∈ S then 0 else ⊥ := by
  rw [point_eq, pull_mask]
  split
  next h =>
    rw [show (fun _ : Unit => l) ⁻¹' S = Set.univ by ext; simp [h]]
    simp
  next h =>
    rw [show (fun _ : Unit => l) ⁻¹' S = ∅ by ext; simp [h]]
    simp

end Probe

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B : Ports C} {I J L : Type} {F : Format (H × ℝ) I} {s : I → ℝ}
variable {f : L → I → Mor A.obj B.obj} {w : L → Mor A.obj B.obj}

theorem Legal.mask (h : Legal good A B F s f) (S : Set L) :
    Legal good A B F s (S.indicator f) :=
  ⟨h.source, h.target, h.scores, fun l i => by
    by_cases a : l ∈ S
    · rw [Set.indicator_of_mem a]; exact h.runs ..
    · rw [Set.indicator_of_notMem a]; exact .zero ..⟩

theorem Runnable.mask (h : Runnable good A B w) (S : Set L) :
    Runnable good A B (S.indicator w) :=
  ⟨h.source, h.target, fun l => by
    by_cases a : l ∈ S
    · rw [Set.indicator_of_mem a]; exact h.runs ..
    · rw [Set.indicator_of_notMem a]; exact .zero ..⟩

theorem Legal.maskInside (h : Legal good A B F s f) (S : Set I) :
    Legal good A B F s (fun l => S.indicator (f l)) :=
  ⟨h.source, h.target, h.scores, fun l i => by
    by_cases a : i ∈ S
    · rw [Set.indicator_of_mem a]; exact h.runs ..
    · rw [Set.indicator_of_notMem a]; exact .zero ..⟩

namespace Scene

open Analysis.Langlands

variable [Zero H] (p : Scene C H good) [Finite I] [Finite J] [Finite L]

theorem mask_token (h : Legal good A B F s f) (S : Set L) :
    Probe.mask S * p.token A B F s f = p.token A B F s (S.indicator f) := by
  rw [Probe.mask_mul, p.pull_token h, p.push_token (h.pull _)]
  congr 1
  funext l i
  by_cases a : l ∈ S
  · rw [Set.indicator_of_mem a]
    exact gather_single (x := fun l : S => f l i) (f := Subtype.val) ⟨l, a⟩ rfl
      fun _ e ne => (ne (Subtype.ext e)).elim
  · rw [Set.indicator_of_notMem a]
    exact gather_zero (by rintro ⟨_, ha⟩ rfl; exact (a ha).elim)

theorem mask_arrow (h : Runnable good A B w) (S : Set L) :
    Probe.mask S * p.arrow A B w = p.arrow A B (S.indicator w) := by
  unfold arrow
  rw [p.mask_token h.legal]
  congr 1
  funext l i
  by_cases a : l ∈ S <;> simp [a]

theorem token_face (h : Legal good A B F s f)
    {e : I → ℝ} (he : F.LocalSum e) (r : ℝ) (hr : ∀ l i, f l i ≠ 0 → r ≤ e i) :
    p.token A B F s (fun l => {i | e i = r}.indicator (f l)) ≤ p.token A B F s f := by
  refine p.le_iff.mpr fun x => ?_
  rw [p.price_token_bg (h.maskInside _), p.price_token_bg h, wExtend_le]
  have he' : (F.prod x.F).LocalSum (fun i => e i.1) :=
    he.comp Prod.fst fun y => ⟨y, fun _ _ a => a.1⟩
  refine le_of_eq_of_le ?_ (p.law.face_le (h.tensor x.legal).total he' r ?_)
  · congr 1
    funext i
    by_cases a : e i.1 = r <;> simp [a]
  · intro i hi
    obtain ⟨l, hl⟩ : ∃ l, f l i.1 ≠ 0 := by
      by_contra! a
      exact hi (by simp [a])
    exact hr l _ hl

/-- Mask to a minimum face of tag scores. The tag itself may be scored already. -/
theorem mask_tag_face (hs : F.LocalSum s) (a : L → I)
    {e} (he : F.LocalSum e) (r : ℝ) (hr : ∀ l, r ≤ e (a l)) :
    Probe.mask {l | e (a l) = r} * p.tag F s a ≤ p.tag F s a := by
  classical
  rw [tag, p.mask_token ((Runnable.scalar ..).spot hs a)]
  refine le_of_eq_of_le ?_ (p.token_face ((Runnable.scalar ..).spot hs a) he r ?_)
  · congr 1
    funext l i
    by_cases h : a l = i
    · subst i
      by_cases ha : e (a l) = r <;> simp [ha]
    · by_cases ha : e (a l) = r <;> simp [Set.indicator, ha, spot_ne h]
  · intro l i hi
    have eq : a l = i := by by_contra h; exact hi (spot_ne h _)
    rw [← eq]; exact hr l

theorem mask_tag_face_on (hs : F.LocalSum s) (a : L → I)
    {e} (he : F.LocalSum e) (r : ℝ) {S : Set L} (hr : ∀ l ∈ S, r ≤ e (a l))
    {z : Probe p.data L} (hz : Probe.mask S * z = z) :
    Probe.mask {l | e (a l) = r} * (p.tag F s a * z) ≤ p.tag F s a * z := by
  rw [← hz, Probe.mask_mul S, ← Probe.projection', ← Probe.projection',
      p.pull_tag hs, Probe.pull_mask, ← mul_assoc]
  exact Probe.push_mono _ (mul_le_mul_left (p.mask_tag_face hs (fun l : S => a l) he r
    (fun l : S => hr _ l.2)) _)

theorem arrow_tag_face (h : Runnable good A B w) (hs : F.LocalSum s) (a : L → I)
    {e} (he : F.LocalSum e) (r : ℝ) (hr : ∀ l, w l ≠ 0 → r ≤ e (a l)) :
    p.arrow A B ({l | e (a l) = r}.indicator w) * p.tag F s a ≤
      p.arrow A B w * p.tag F s a := by
  rw [← p.mask_arrow h, mul_assoc, mul_comm (p.arrow ..)]
  refine p.mask_tag_face_on hs a he r (S := {l | w l ≠ 0}) hr ?_
  rw [p.mask_arrow h]
  congr 1
  funext l
  by_cases hl : w l = 0 <;> simp [hl]

theorem mask_record_pair {x y} {a : L → I} {b : L → J} {z : State p.data L}
    (ha : p.record x a ≤ z) (hb : p.record y b ≤ z)
    (e : I → ℝ) (d : J → ℝ) (h : ∀ l, 0 ≤ e (a l) + d (b l)) :
    Probe.mask {l | e (a l) + d (b l) = 0} * z.val ≤ z.val := by
  rw [← sup_eq_right.mpr (sup_le ha hb)]
  simp only [State.val_sup, val_record, score]
  rw [p.tag_mul (.single ..) (.single ..), ← mul_assoc]
  apply mul_le_mul_left
  exact p.mask_tag_face (Format.LocalSum.prod (.single ..) (.single ..)) (fun l => (a l, b l))
    (Format.LocalSum.prod (.single x e) (.single y d)) 0 h

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
