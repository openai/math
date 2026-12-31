module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Reel
public import Mathlib.Data.Finsupp.Order

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

section Prod

variable {I : ℕ → Type} {A B X Y : Type} [Reel X I A] [Reel Y I B]

instance : Reel (X × Y) I (A × B) where
  rows x := uf.map₂ (fun _ p q i => (p i,q i)) (rows x.1) (rows x.2)
  rows_injective := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    dsimp only at h
    ultra at h
    congr 1
    · apply rows_injective; ultra [h] with n hn
      exact funext fun i => (Prod.mk.inj (congrFun hn i)).1
    · apply rows_injective; ultra [h] with n hn
      exact funext fun i => (Prod.mk.inj (congrFun hn i)).2

lemma Draw.pair {x : X} {y : Y} {f : RowSeq I A} {g : RowSeq I B} (hx : Draw x f) (hy : Draw y g) :
    Draw (x,y) (fun n i => (f n i, g n i)) := by
  change uf.map₂ _ (rows x) (rows y) = _
  rw [hx.rows_eq, hy.rows_eq]; rfl

lemma Draw.fst {x : X × Y} {f : RowSeq I (A × B)} (hx : Draw x f) :
    Draw x.1 (fun n i => (f n i).1) := by
  rw [draw_iff]
  filter_upwards [((draw x.1).pair (draw x.2)).iff.mp hx] with n h
  intro i; rw [← h]

lemma Draw.snd {x : X × Y} {f : RowSeq I (A × B)} (hx : Draw x f) :
    Draw x.2 (fun n i => (f n i).2) := by
  rw [draw_iff]
  filter_upwards [((draw x.1).pair (draw x.2)).iff.mp hx] with n h
  intro i; rw [← h]

instance [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]
    [AddCommGroup Y] [AddCommGroup B] [ReelAdd Y I B] :
    ReelAdd (X × Y) I (A × B) where
  rows_add x y := by
    rw [((draw x.1).pair (draw x.2)).rows_eq, ((draw y.1).pair (draw y.2)).rows_eq]
    exact ((draw x.1).add (draw y.1)).pair ((draw x.2).add (draw y.2))

instance [LE X] [LE A] [ReelOrd X I A]
    [LE Y] [LE B] [ReelOrd Y I B] :
    ReelOrd (X × Y) I (A × B) where
  rows_le {x y} := by
    rw [Prod.le_def, (draw x.1).le (draw y.1), (draw x.2).le (draw y.2),
      ((draw x.1).pair (draw x.2)).rows_eq, ((draw y.1).pair (draw y.2)).rows_eq]
    rw [← eventually_and]
    simp only [← forall_and]
    rfl

namespace Slices
@[scoped ultra_rule]
lemma reel_pair {x : X} {y : Y} {f : RowSeq I A} {g : RowSeq I B}
    (hx : Draw x f) (hy : Draw y g) :
    (reel hx, reel hy) = reel (hx.pair hy) := rfl

@[scoped ultra_rule]
lemma reel_fst {x : X × Y} {f : RowSeq I (A × B)} (hx : Draw x f) :
    (reel hx).1 = reel hx.fst := rfl

@[scoped ultra_rule]
lemma reel_snd {x : X × Y} {f : RowSeq I (A × B)} (hx : Draw x f) :
    (reel hx).2 = reel hx.snd := rfl
end Slices

end Prod

variable {I : ℕ → Type} {J A X : Type} [AddCommGroup A] [AddCommGroup X]
  [Reel X I A] [ReelAdd X I A] {x : J →₀ X} {f : RowSeq I (J →₀ A)}

namespace ReelLine

open Classical in
def line (x : J →₀ X) : RowSeq I (J →₀ A) :=
  fun n i => Finsupp.onFinset x.support
    (fun j => if j ∈ x.support then reps (x j) n i else 0)
    fun j h => by by_contra e; simp [e] at h

omit [ReelAdd X I A] in
lemma support (x : J →₀ X) (n) (i) :
    (line x n i).support ⊆ x.support :=
  Finsupp.support_onFinset_subset

lemma draw_get (x : J →₀ X) (j : J) :
    Draw (x j) (fun n i => line x n i j) := by
  classical
  simp only [line, Finsupp.onFinset_apply]
  by_cases hj : j ∈ x.support
  · simp only [ite_eq_left hj]; exact draw _
  · simp only [ite_eq_right hj, Finsupp.notMem_support_iff.mp hj]
    exact draw_zero

end ReelLine

instance : Reel (J →₀ X) I (J →₀ A) where
  rows x := uf.cls (ReelLine.line x)
  rows_injective := by
    intro x y h
    ext j
    apply ((ReelLine.draw_get x j).eq (ReelLine.draw_get y j)).mpr
    filter_upwards [uf.cls_eq.mp h] with n hn
    intro i; rw [hn]

lemma Draw.get (h : Draw x f) (j : J) : Draw (x j) (fun n i => f n i j) := by
  apply (ReelLine.draw_get x j).iff.mpr
  filter_upwards [uf.cls_eq.mp h] with n hn
  intro i; rw [hn]

lemma Draw.support (h : Draw x f) :
    ∀ᶠ n in uf.f, ∀ i, (f n i).support ⊆ x.support := by
  filter_upwards [uf.cls_eq.mp h] with n hn
  rw [← hn]; exact ReelLine.support x n

lemma draw_fin (s : Finset J)
    (hs : ∀ᶠ n in uf.f, ∀ i, (f n i).support ⊆ s)
    (hj : ∀ j : J, Draw (x j) (fun n i => f n i j)) : Draw x f := by
  classical
  refine uf.cls_eq.mpr ?_
  have hg : ∀ᶠ n in uf.f, ∀ j ∈ s ∪ x.support, ∀ i, ReelLine.line x n i j = f n i j := by
    rw [eventually_all_finset]
    exact fun j _ => (ReelLine.draw_get x j).iff.mp (hj j)
  filter_upwards [hs,hg] with n hn hg
  ext i j
  by_cases h : j ∈ s ∪ x.support
  · exact hg j h i
  · simp only [Finset.mem_union, not_or] at h
    rw [Finsupp.notMem_support_iff.mp (fun hz => h.2 (ReelLine.support x n i hz)),
      Finsupp.notMem_support_iff.mp (fun hz => h.1 (hn i hz))]

lemma Draw.single {a : X} {f : RowSeq I A} (h : Draw a f) (j : J) :
    Draw (Finsupp.single j a) (fun n i => Finsupp.single j (f n i)) := by
  classical
  refine draw_fin {j} (Eventually.of_forall fun n i => Finsupp.support_single_subset) ?_
  intro k
  simp only [Finsupp.single_apply]
  split
  · exact h
  · exact draw_zero

instance : ReelAdd (J →₀ X) I (J →₀ A) where
  rows_add x y := by
    classical
    rw [(draw x).rows_eq, (draw y).rows_eq]
    change Draw (x + y) (fun n i => reps x n i + reps y n i)
    refine draw_fin (x.support ∪ y.support) ?_ fun j => ((draw x).get j).add ((draw y).get j)
    filter_upwards [(draw x).support, (draw y).support] with n hx hy
    exact fun i => (Finsupp.support_add).trans (Finset.union_subset_union (hx i) (hy i))

instance [Preorder A] [Preorder X] [ReelOrd X I A] :
    ReelOrd (J →₀ X) I (J →₀ A) where
  rows_le {x y} := by
    classical
    change (∀ᶠ n in uf.f, ∀ i j, ReelLine.line x n i j ≤ ReelLine.line y n i j) ↔ _
    constructor
    · exact fun h j => ((ReelLine.draw_get x j).le (ReelLine.draw_get y j)).mpr
        (h.mono fun n hn i => hn i j)
    · intro h
      have hg : ∀ᶠ n in uf.f, ∀ j ∈ x.support ∪ y.support,
          ∀ i, ReelLine.line x n i j ≤ ReelLine.line y n i j := by
        rw [eventually_all_finset]
        exact fun j _ => ((ReelLine.draw_get x j).le (ReelLine.draw_get y j)).mp (h j)
      filter_upwards [hg] with n hn
      intro i j
      by_cases e : j ∈ x.support ∪ y.support
      · exact hn j e i
      · simp only [Finset.mem_union, not_or] at e
        rw [Finsupp.notMem_support_iff.mp (fun hz => e.1 (ReelLine.support x n i hz)),
            Finsupp.notMem_support_iff.mp (fun hz => e.2 (ReelLine.support y n i hz))]

namespace Slices

@[scoped ultra_rule]
lemma reel_get (h : Draw x f) (j : J) : reel h j = reel (h.get j) := rfl

@[scoped ultra_rule]
lemma reel_single {a : X} {f : RowSeq I A} (h : Draw a f) (j : J) :
    Finsupp.single j (reel h) = reel (h.single j) := rfl

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
