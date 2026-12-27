module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Proto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw

/-!

# Support of prototype operations

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

open Stem

variable {C : Context} {P : Pool C} {s : Set ℝ}

namespace FreshZone
variable (z : FreshZone P s)

lemma empty (P : Pool C) : FreshZone P ∅ :=
  ⟨Set.empty_subset _,Set.disjoint_empty _⟩

include z

lemma apart : Disjoint (C.model.spread s) P.supp :=
  C.model.spread_disjoint z.axes P.active_subset z.free.symm

lemma cross : Cross (C.inBlock s) (C.inBlock P.active) (C.inBlock (s ∪ P.active)) := by
  unfold Context.inBlock
  rw [C.model.spread_union]
  exact C.R.palette.live.crossUnion z.apart

lemma crossQ : Cross (C.inBlockQ s) (C.inBlockQ P.active) (C.inBlockQ (s ∪ P.active)) := by
  unfold Context.inBlockQ
  rw [C.model.spread_union]
  exact C.R.paletteAQ.live.crossUnion z.apart

end FreshZone

namespace Stem
variable {S T : Stem C}

lemma hold_alive {X : Raw C.R.A} (x : X.over (C.inBlock s)) : (hold X).Alive s where
  over _ := x
  res_over _ _ := fun _ _ => (C.mem_inBlockQ _).mpr (x ..)
  id _ := rfl
  comp _ _ _ := Category.id_comp _

lemma chip_over (P : Pool C) (Y : Primary) (j : ℕ) :
    (P.chip Y j).over (C.inBlock P.active) :=
  (Pool.shows_chip ..).over P

lemma D_over (P : Pool C) (Y : Primary) :
    (P.D Y).rational.over (C.inBlockQ P.active) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (P.overD ..)

lemma widen {s t : Set ℝ} (st : s ⊆ t) {A B : Raw C.R.AQ} {f : A ⟶ B}
    (h : f.over (C.inBlockQ s)) : f.over (C.inBlockQ t) :=
  fun _ _ => C.inBlockQ_mono st (h ..)

private lemma over_sum {A B : Raw C.R.AQ} {α : Type} [Fintype α] {f : α → (A ⟶ B)}
    (h : ∀ i, (f i).over (C.inBlockQ s)) : Proj.Hom.over (∑ i, f i) (C.inBlockQ s) := by
  exact Finset.sum_induction f (fun g => g.over (C.inBlockQ s))
    (fun _ _ hx hy => hx.add hy) .zero (fun i _ => h i)

namespace Alive

variable (a : S.Alive s)
include a

lemma q_over {n} (h : 0 < n) : (S.q n).over (C.inBlockQ s) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (a.over h ..)

lemma down_over (n) {k} (h : 0 < k) : (S.down n k).over (C.inBlockQ s) := by
  unfold down
  split
  · exact a.res_over h _
  · exact .zero

lemma reed_over (P : Pool C) (Y : Primary) : (S.reed P Y).over (C.inBlock (s ∪ P.active)) :=
  Multiknot.over_sum _ _
    (fun i _ _ => C.inBlock_mono Set.subset_union_left (a.over (pos i) ..))
    (fun i _ _ => C.inBlock_mono Set.subset_union_right (chip_over P Y i ..))

lemma prototype_over (P : Pool C) (Y : Primary) :
    (S.prototype P Y).over (C.inBlockQ (s ∪ P.active)) :=
  fun _ _ => (C.mem_inBlockQ _).mpr (a.reed_over P Y ..)

lemma blade_over (P : Pool C) (Y : Primary) (i) :
    (S.blade P Y i).Over (C.inBlockQ (s ∪ P.active)) := by
  have h : (S.bladeZ P Y i).Over (C.inBlock (s ∪ P.active)) :=
    Multiknot.over_blade _ _ (a.reed_over P Y) i
  exact ⟨fun _ _ => (C.mem_inBlockQ _).mpr (h.hom ..),
    fun _ _ => (C.mem_inBlockQ _).mpr (h.inv ..)⟩

variable {V Y : Primary} {n : ℕ} {A M : Raw C.R.AQ}

lemma pour_over {H : Knot (S.q n) A M} {u : A ⟶ (P.D Y).rational}
    (hh : H.Over (C.inBlockQ (s ∪ P.active))) (hu : u.over (C.inBlockQ P.active)) :
    (S.pour P Y H u).over (C.inBlockQ (s ∪ P.active)) :=
  over_sum (fun i => hh.map (a.blade_over P Y i)
    (widen Set.subset_union_left (a.down_over n (pos i)))
    (widen Set.subset_union_right hu))

variable {H : Knot (S.q n) (P.D Y).rational M}

lemma shot_over (hh : H.Over (C.inBlockQ (s ∪ P.active))) :
    (S.shot P Y H).over (C.inBlockQ (s ∪ P.active)) :=
  a.pour_over hh (D_over P Y).id

lemma rack_over (hh : H.Over (C.inBlockQ (s ∪ P.active))) (h : Y.height ≤ n)
    (v : S.Hooks n) (hv : ∀ {k}, 0 < k → ∀ e : k ≤ n, (v e).over (C.inBlockQ s)) :
    (S.rack P Y H h v).over (C.inBlockQ (s ∪ P.active)) :=
  over_sum (fun i => (a.blade_over P Y i).map hh
    (widen Set.subset_union_left (hv (pos i) ((high i).trans h)))
    (widen Set.subset_union_right (D_over P Y).id))

lemma link_over (b : T.Alive s) (P : Pool C) (Y : Primary) (f : S.Links T)
    (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s)) :
    (S.link T P Y f).over (C.inBlockQ (s ∪ P.active)) :=
  over_sum (fun i => (a.blade_over P Y i).map (b.blade_over P Y i)
    (widen Set.subset_union_left (hf i (pos i) (high i)))
    (widen Set.subset_union_right (D_over P Y).id))

lemma tread_over {f : P.D V ⟶ P.D Y} (hf : f.over (C.inBlock P.active)) :
    (S.tread P f).over (C.inBlockQ (s ∪ P.active)) := by
  apply over_sum
  exact fun i => a.pour_over (a.blade_over P V i) (fun _ _ => (C.mem_inBlockQ _).mpr (hf ..))

lemma hand_over (P : Pool C) (g : V ⟶ Y) :
    (S.hand P g).over (C.inBlockQ (s ∪ P.active)) :=
  a.tread_over ((Pool.shows_mapD C g).over P)

end Alive
end Stem
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
