module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.MultiknotLaw

/-!

# Prototype matrices: diagonal and projection

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

open Stem

variable {C : Context} {P : Pool C} {s : Set ℝ} {S T U : Stem C}

namespace Stem

lemma down_eq {n k} (l : k ≤ n) : S.down n k = S.res l := dite_eq_left l
lemma down_lt {n k} (l : n < k) : S.down n k = 0 := dite_eq_right l.not_ge

lemma Alive.down_id (a : S.Alive s) {k} (hk : 0 < k) : S.down k k = 𝟙 _ := by
  rw [down_eq le_rfl,a.id hk]

lemma chipQ_over (P : Pool C) (Y : Primary) (j) :
    (P.chip Y j).rational.over (C.inBlockQ P.active) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (chip_over P Y j ..)

lemma chipQ_ne (P : Pool C) (Y : Primary) {i j} (ne : i ≠ j) :
    (P.chip Y i).rational ≫ (P.chip Y j).rational = 0 := by
  unfold Proj.Hom.rational
  rw [← Functor.map_comp,P.chip_ne Y ne,Functor.map_zero]

variable (S T) (P : Pool C) (Y : Primary)

lemma link_congr (f g : S.Links T) (h : ∀ j, 0 < j → j ≤ Y.height → f j = g j) :
    S.link T P Y f = S.link T P Y g :=
  Finset.sum_congr rfl (fun i _ => by rw [h i (pos i) (high i)])

lemma link_zero : S.link T P Y (fun _ => 0) = 0 := by simp [link]

lemma link_add (f g : S.Links T) :
    S.link T P Y (fun j => f j + g j) = S.link T P Y f + S.link T P Y g := by
  simp [link,Finset.sum_add_distrib]

end Stem

namespace FreshZone

variable (z : FreshZone P s) (a : S.Alive s)
include z a

lemma blades (Y : Primary) :
    Multiknot.Law (C.inBlockQ s) (C.inBlockQ P.active) (C.inBlockQ (s ∪ P.active))
      (fun i => (P.chip Y (i : Index Y)).rational) (S.blade P Y) where
  toSpan :=
    have h : Multiknot.Span (fun i => P.chip Y (i : Index Y)) (S.bladeZ P Y) :=
      Multiknot.span_blade _ _ z.cross (fun i => a.over (pos i))
        (fun _ => chip_over P Y _) (fun _ => P.chip_idem ..)
    h.push _
  cross := z.crossQ
  left i := a.q_over (pos i)
  right := D_over P Y
  cut _ := chipQ_over P Y _

lemma link_id (Y : Primary) :
    S.link S P Y (fun _ => 𝟙 _) = 𝟙 _ :=
  (z.blades a Y).sum_id

lemma prototype_id_zero (Y : Primary) (h : ∀ j, 0 < j → j ≤ Y.height → 𝟙 (S.q j) = 0) :
    𝟙 (S.prototype P Y) = 0 := by
  rw [← z.link_id a, ← S.link_zero S P Y]
  exact S.link_congr S P Y _ _ h

lemma link_link (b : T.Alive s) (Y : Primary) (f : S.Links T) (g : T.Links U)
    (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s)) :
    S.link T P Y f ≫ T.link U P Y g = S.link U P Y (fun j => f j ≫ g j) := by
  have m := z.blades b Y
  unfold link
  apply sum_comp_sum (fun _ _ n => m.miss _ _ n ..)
  intro i
  rw [m.chain _ _ _ (hf i (pos i) (high i)) _ _ m.right.id, Category.id_comp]
  exact ((z.blades a Y).leave _ _ _ m.right.id).symm

variable {n : ℕ} {M : Raw C.R.AQ} {Y : Primary} {H : Knot (S.q n) (P.D Y).rational M}

lemma shot_rack (h : Y.height ≤ n) (v : S.Hooks n) :
    S.shot P Y H ≫ S.rack P Y H h v =
    ∑ i : Index Y,
      let l := (high i).trans h
      H.map H (S.res l ≫ v l) (P.chip Y i).rational := by
  have b := z.blades a Y
  unfold shot pour rack
  apply sum_comp_sum (fun _ _ ne => b.miss _ _ ne ..)
  intro i
  rw [b.chain _ _ _ (a.down_over n (pos i)) _ _ b.right.id, Category.id_comp,
    Category.comp_id,down_eq ((high i).trans h)]

lemma rack_shot (tight : H.Tight) (h : Y.height ≤ n) (v : S.Hooks n)
    (hv : ∀ {k}, 0 < k → ∀ l : k ≤ n, (v l).over (C.inBlockQ s))
    (sec : ∀ {k}, 0 < k → ∀ l : k ≤ n, v l ≫ S.res l = 𝟙 _) :
    S.rack P Y H h v ≫ S.shot P Y H = 𝟙 _ := by
  have b := z.blades a Y
  rw [← b.sum_id]
  unfold rack shot pour
  apply sum_comp_sum
  · intro i j ne
    rw [tight.map_comp' _ _ z.crossQ b.right (hv (pos i) _) b.right.id,
      Category.id_comp,b.leave _ _ _ b.right.id,Category.comp_id,
      b.enter _ _ ((hv (pos i) _).comp (a.down_over n (pos j))),
      chipQ_ne P Y (fun e => ne (Subtype.ext e)),Knot.map_zero₂]
  · intro i
    rw [tight.map_comp' _ _ z.crossQ b.right (hv (pos i) _) b.right.id,
      Category.id_comp,down_eq ((high i).trans h),sec (pos i)]

end FreshZone

lemma Stem.chip_sum_index (P : Pool C) (Y : Primary) :
    P.chip Y 0 + ∑ i : Index Y, P.chip Y i = 𝟙 _ := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach _ (P.chip Y), ← Finset.sum_insert (by simp)]
  rw [show insert 0 (Finset.Icc 1 Y.height) = Finset.range (Y.height+1) by
    ext; rw [Finset.mem_insert,Finset.mem_Icc,Finset.mem_range]; omega]
  exact P.chip_sum Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
