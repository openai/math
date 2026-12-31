module

public import Mathlib.Order.Filter.Cocardinal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Placement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Recovering epoch indiscernibility

Suppose we have a stage with epoch times distributed as in `Placement`, recentered
so epoch 0 remains anchored. This can be expressed as a self-reading property:
generic ranks involving arbitrary epochs are ultralimits of ranks involving
only epoch 0, obtained by merging profiles at those times.

If the generic ranks within epoch 0 are separately known invariant under
common time translation, then our stage meets the mixed-epoch
indiscernibility criterion of packet stabilization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} (T : Stage G ℝ S)
variable {κ : Type}

/-- Evaluate variables in a single epoch, assigning profiles arbitrarily. -/
def assign (i : ℝ) (x : Pack → MP G κ → Profile G) :
    ∀ {a}, SlotVar G κ a → S.pred a
  | _, .slot p f => T.slot p (.single i (x p f))

/-- Translation invariance of all generic term lengths within epoch 0. -/
def Translates : Prop :=
  ∀ {κ : Type} (x : Pack → MP G κ → Profile G) (z : TimeGroup G)
    {a} (t : PPTerm (SlotVar G κ) a),
    S.len (t.eval (assign T 0 fun p f => (x p f).right z)) = S.len (t.eval (assign T 0 x))

/-- Self-reading at epoch 0. -/
def Reads : Prop :=
  ∀ {κ : Type} (e : κ → ℝ) {a} (t : PPTerm (SlotVar G κ) a),
    Tendsto (fun u => S.len (t.eval (assign T 0 (fun _ => merge (clock u ∘ e)))))
      orderFrame.f (𝓝 (S.len (t.eval (slotEval S.toRawPP T.slot e))))

theorem indisc (h : Reads T) (ht : Translates T) : T.Indisc := by
  intro κ _ _ e e' he he' a t
  let f (a : κ → ℝ) := S.len (t.eval (assign T 0 fun _ => merge a))
  refine tendsto_nhds_unique (h e t) ?_
  change orderFrame.f.map (fun u => f (clock u ∘ e)) ≤ _
  rw [clock_indisc he he' f]
  · exact h e' t
  intro a c
  unfold f
  rw [← ht (fun _ => merge a) (pureTime c)]
  simp only [← merge_right]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
end
end

/-!
## Comparing term lengths through a filter of windows

Two sets of inputs, specializing to within little-o of window scale,
must give equal generic term lengths if those terms themselves specialize exactly.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Filter

variable {C : Ac} {S : RankPP C} {V : C → Type}
variable {I : Type} (L : Filter I) (w : I → S.Window)

/-- A term specializes exactly in window W on inputs x. -/
@[expose] def Exact (W : S.Window) {a} (t : PPTerm V a)
    (x : ∀ {a}, V a → S.pred a) : Prop :=
  W.sp (t.eval x) = t.eval (fun v => W.sp (x v))

/-- Distance of images is little-o of window scale. -/
@[expose] def Approach {a} (x y : S.pred a) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, dist ((w i).sp x) ((w i).sp y) ≤ (w i).scale * ε

theorem lengths_eq [L.NeBot] (hp : ∀ᶠ i in L, 0 < (w i).scale)
    {a} (t : PPTerm V a) (x y : ∀ {a}, V a → S.pred a)
    (hx : ∀ᶠ i in L, Exact (w i) t x)
    (hy : ∀ᶠ i in L, Exact (w i) t y)
    (hv : ∀ {a} (v : V a), Approach L w (x v) (y v)) :
    S.len (t.eval x) = S.len (t.eval y) := by
  have aux {a} (t : PPTerm V a) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in L,
      dist (t.eval fun v => (w i).sp (x v)) (t.eval fun v => (w i).sp (y v)) ≤
      (w i).scale * ε := by
    induction t generalizing ε with
    | var v => exact hv v ε hε
    | top | bot =>
      simp only [PPTerm.eval, dist_self]
      exact hp.mono fun _ hi => mul_nonneg hi.le hε.le
    | sup s t hs ht =>
      filter_upwards [hs _ (half_pos hε), ht _ (half_pos hε)] with i hs ht
      simp only [PPTerm.eval]
      refine (le_add_of_nonneg_right dist_nonneg).trans ((dist_sup_add_dist_inf ..).trans ?_)
      exact (add_le_add hs ht).trans (by rw [← mul_add, add_halves])
    | inf s t hs ht =>
      filter_upwards [hs _ (half_pos hε), ht _ (half_pos hε)] with i hs ht
      simp only [PPTerm.eval]
      refine (le_add_of_nonneg_left dist_nonneg).trans ((dist_sup_add_dist_inf ..).trans ?_)
      exact (add_le_add hs ht).trans (by rw [← mul_add, add_halves])
    | map f t ht =>
      exact (ht ε hε).mono fun i hi => ((w i).dst.dist_map ..).trans hi
    | pre f t ht =>
      exact (ht ε hε).mono fun i hi => ((w i).dst.dist_pre ..).trans hi
  by_contra hne
  obtain ⟨ε,hε,hlt⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨i,hi,ex,ey,hd⟩ := (hp.and (hx.and (hy.and (aux t ε hε)))).exists
  unfold Exact at ex ey
  rw [← ex, ← ey, dist_eq_rdist] at hd
  apply hlt.not_ge
  apply le_of_mul_le_mul_left _ hi
  rw [← abs_of_pos hi, ← abs_mul, abs_of_pos hi, mul_sub]
  rw [← (w i).len, ← (w i).len]
  exact (abs_rk_sub_le_rdist ..).trans hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
end

/-!
## Horizon echoes imply translation invariance

We use two facts, proved separately:
1. Exact specialization of terms in fresh slots (always), and active slots
   (for all but countably many horizons).
2. Echo: through windows in bins zooming in at z, at small depth,
   the active slot for profile f and fresh slot for profile f.right z
   approach each other after specialization.

Consequently for each term the generic ranks on the active inputs and
on the translated fresh inputs agree, for all but countably many horizons.
Applying this also for `z=1` yields the translation invariance on active inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} (T : Stage G ℝ S)

/-- Bin cell and depth encoded as a strip. -/
def win (j i : ℝ) (s : Strip G) : S.Window :=
  T.horizon j i s.cell s.age

/-- Thin echo comparison of early and late inputs. -/
def Echo : Prop :=
  ∀ {i j : ℝ}, i < j → ∀ (p : Pack) (f : Profile G) (z : TimeGroup G),
    Approach (thin z) (win T j i) (T.slot p (.single j f))
      (T.slot p (.single i (f.right z)))

def FreshExact : Prop :=
  ∀ {i j : ℝ}, i < j → ∀ (s : Strip G) {κ : Type} {a}
    (t : PPTerm (SlotVar G κ) a) (x : Pack → MP G κ → Profile G),
    Exact (win T j i s) t (assign T i x)

def ActiveExact (j : ℝ) : Prop :=
  ∀ {κ : Type} {a} (t : PPTerm (SlotVar G κ) a) (x : Pack → MP G κ → Profile G),
    ∀ᶠ i in cocountable, i < j → ∀ s,
      Exact (win T j i s) t (assign T j x)

theorem win_pos {i j : ℝ} (h : i < j) (s : Strip G) :
    0 < (win T j i s).scale := by
  rw [win, T.scale h _ s.pos.le]
  exact mul_pos s.cell.area_pos s.pos

variable [∀ z : TimeGroup G, (thin z).NeBot]

theorem echo_term (he : Echo T) (hf : FreshExact T) {j : ℝ} (ha : ActiveExact T j)
    {κ : Type} {a} (t : PPTerm (SlotVar G κ) a) (x : Pack → MP G κ → Profile G)
    (z : TimeGroup G) :
    ∀ᶠ i in cocountable, i < j →
      S.len (t.eval (assign T j x)) =
      S.len (t.eval (assign T i fun p f => (x p f).right z)) := by
  filter_upwards [ha t x] with i hi hij
  refine lengths_eq (thin z) (win T j i) (.of_forall (win_pos T hij)) _ _ _
    (.of_forall (hi hij)) (.of_forall fun s => hf hij s t _) ?_
  rintro _ ⟨p,f⟩
  exact he hij p (x p f) z

private theorem pick {p : ℝ → Prop} (hp : ∀ᶠ i in cocountable, p i) :
    ∃ i < 0, p i := by
  by_contra! h
  have h0 : (Set.Iio (0 : ℝ)).Countable :=
    (mem_cocountable.mp hp).mono (fun i hi => h i hi)
  exact (isOpen_Iio.measure_pos MeasureTheory.volume Set.nonempty_Iio).ne' (h0.measure_zero _)

theorem translates (he : Echo T) (hf : FreshExact T) (ha : ActiveExact T 0) :
    Translates T := by
  intro κ x z a t
  obtain ⟨i,hi,h,h'⟩ := pick ((echo_term T he hf ha t x z).and
    (echo_term T he hf ha t (fun p f => (x p f).right z) 1))
  rw [h hi, h' hi]
  simp only [Profile.right_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
end
end
