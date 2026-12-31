module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Canvas
import Mathlib.MeasureTheory.Group.Integral

/-!
# Mesh pigment
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open MeasureTheory Real
open scoped ContDiff

variable {D : Deck}

namespace Pack

variable (A : Pack D)

def oil : Pigment (Node D) where
  dash _ p := {
    f := fun x => p.inc (x + A.offset)
    nonneg := fun x => p.nonneg _
    smooth := p.smooth.comp (contDiff_id.add contDiff_const)
    compact := by
      refine .of_support_subset_isCompact (isCompact_closedBall (p.center - A.offset)
        (3/4 * D.mesh p.s)) (fun x hx => ?_)
      rw [Metric.mem_closedBall,Real.dist_eq,sub_sub_eq_add_sub]
      exact Node.focus hx
  }
  apart h h' i := by
    obtain ⟨ε,he,k⟩ := Node.separated h h'
    refine ⟨ε,he,fun u v hu hv => ?_⟩
    simpa using k (u+A.offset) (v+A.offset) hu.ne' hv.ne'

lemma oil_total (i : ℕ) (s : Finset (Node D)) (x : ℝ) :
    A.oil.total i s x = ∑ p ∈ s, p.inc (x+A.offset) := by
  rw [Pigment.total, Win.sum_apply]
  rfl

lemma oil_spot (i : ℕ) (p : Node D) (x : ℝ) :
    A.oil.spot i p x = ∑ q ∈ Finset.Iic p, q.inc (x+A.offset) := oil_total ..

lemma oil_dash_mass (i : ℕ) (p : Node D) :
    (A.oil.dash i p).mass = ∫ x, p.inc x :=
  integral_add_right_eq_self p.inc A.offset

lemma oil_free (i : ℕ) :
    (A.oil.spot i (Node.freeEnd D)).mass = 1 := by
  have e : (A.oil.spot i (Node.freeEnd D)).f = fun x => Free.leaf (x+A.offset) :=
    funext fun x => (A.oil_spot i _ _).trans (Node.sum_freeEnd D _)
  rw [Win.mass,e, integral_add_right_eq_self,Free.mass]

variable {A} {i : ℕ} {p : Node D} {x : ℝ}

lemma oil_hull (h : 0 < A.oil.spot i p x) :
    x+A.offset ∈ p.hull := by
  obtain ⟨q,hq,k⟩ := A.oil.exists_pos i (s:=Finset.Iic p) h
  exact Node.hull_mono (Finset.mem_Iic.mp hq) (Node.focus_hull k.ne')

lemma oil_short : (A.oil.spot i p).Short scale :=
  ⟨p.center - A.offset - (Free.T+1), p.center - A.offset + (Free.T+1),
    by unfold scale; linarith [Free.T_ge],
    fun x h => by
      constructor <;> linarith [Node.hull_span (oil_hull h) p.center_mem,
        Node.hull_span p.center_mem (oil_hull h)]⟩

lemma oil_range (hp : p.Neutral) (h : 0 < A.oil.spot i p x) : |x| ≤ scale := by
  have hl := hp.pos _ (oil_hull h)
  have hu := hp.le _ (oil_hull h)
  unfold scale
  rw [abs_le]; constructor <;>
    linarith [A.offset_lb,A.offset_ub,D.scales,Free.T_ge]

end Pack

variable {A : Pack D} {I J : Finset ℕ} {i : ℕ} {q : Query A I} {F : Set ℕ}

namespace Query

/-- Actual tuple of windows for a query. -/
def wind (q : Query A I) : Windows := A.oil.stamp q

def paper (q : Query A I) (F : Set ℕ) : Windows := A.oil.paper q F

lemma thinner : Thinner I A.r (q.paper F) q.wind :=
  fun _ _ => A.oil.paper_le _ _ _

lemma thin_proj (q : Query A J) (I) : Thinner I A.r q.wind (q.project I).wind := by
  intro i hi
  exact le_of_eq (congrArg (A.oil.spot i) (q.project_apply hi).symm)

lemma hull (q : Query A I) {x : ℝ} (h : 0 < q.wind i x) :
    x + A.offset ∈ (q i).hull := Pack.oil_hull h

lemma hit_mask {hr : A.r ∈ I} {x : CMP.Box}
    (hx : x ∈ (fan hr q.wind).mask) : q.Hit x.t := by
  intro i hi
  rw [Pack.lag_eq]; exact q.hull (Fan.pos hx hi)

lemma height (q : Query A I) (i) (x) :
    exp (x+A.offset) * q.wind i x ≤ Free.thick (x+A.offset) + (q i).fee := by
  change _ * A.oil.spot i _ _ ≤ _
  rw [A.oil_spot]
  exact Node.thick_le (fun _ hp => Node.s_mono (Finset.mem_Iic.mp hp)) _

end Query

variable {E : Point} {X : Sys E.R Area}

namespace Run

variable (c : Run X D)

lemma spot_short (A : Pack D) (i : ℕ) (p : Node D) :
    (A.oil.spot i p).Short c.a.h := Pack.oil_short.mono c.span

lemma wind_tight (q : Query A I) : Tight c.a.h I A.r q.wind :=
  fun _ _ => c.spot_short A _ _

lemma spot_paid {p : Node D} (hp : p.Neutral)
    {s : Finset (Node D)} (hs : s ⊆ Finset.Iic p) :
    c.a.Small (A.oil.total i s) := by
  have le : A.oil.total i s ≤ A.oil.spot i p := A.oil.total_mono i hs
  refine ⟨(c.spot_short A i p).of_le le, fun x h =>
    (Pack.oil_range hp (h.trans_le (le x))).trans c.room, ?_⟩
  exact ((c.button.inc s (fun _ h => hp.lower (Finset.mem_Iic.mp (hs h)))).translate A.offset).congr
    (fun x => (A.oil_total i s x).symm)

lemma ink_paid (fi : I ⊆ D.base)
    (h : q.Neutral) {s : Box (A.leaves I) (Node D)} (le : s ≤ Box.rect q) :
    c.a.Good I A.r (A.oil.ink s) := by
  refine ⟨c.face fi,fun i hi => ?_⟩
  have hi : i ∈ A.leaves I := hi
  rw [A.oil.ink_on hi]
  apply c.spot_paid (h i hi)
  rw [← Box.rect_apply q hi]
  exact Box.sub le i

lemma wind_paid (fi : I ⊆ D.base) (h : q.Neutral) :
    c.a.Good I A.r q.wind :=
  ⟨c.face fi,fun _ hi => c.spot_paid (h _ hi) le_rfl⟩

lemma small_zero : c.a.Small 0 := by
  refine ⟨⟨0,0,by linarith [c.pos],by simp⟩,by simp,?_⟩
  exact (Jet.zero _).mono (zero_le_one.trans c.button.ge)

open scoped Classical in
lemma paper_paid (fi : I ⊆ D.base) (h : q.Neutral) :
    c.a.Good I A.r (q.paper F) := by
  refine ⟨c.face fi,fun i hi => ?_⟩
  by_cases hf : i ∈ F
  · rw [Query.paper, A.oil.paper_mem hf]
    exact c.spot_paid (h i hi) (Finset.erase_subset ..)
  rw [Query.paper, A.oil.paper_not hf]
  exact c.small_zero

end Run

lemma Box.size_le_work {s : Box (A.leaves I) (Node D)} (fi : I ⊆ D.base)
    (h : ∀ i ∈ A.leaves I, s i ⊆ D.stock) :
    (s.size : ℝ) ≤ D.work := by
  have le : s.size ≤ (A.leaves I).card * D.stock.card := by
    calc
      _ ≤ ∑ _i ∈ A.leaves I, D.stock.card :=
        Finset.sum_le_sum (fun _ hi => Finset.card_le_card (h _ hi))
      _ = _ := by simp
  unfold Deck.work
  calc
    _ ≤ ((A.leaves I).card : ℝ) * D.stock.card := by exact_mod_cast le
    _ ≤ _ := mul_le_mul_of_nonneg_right (A.leaves_card fi) (by positivity)

lemma Query.Neutral.size (h : q.Neutral) {s : Box (A.leaves I) (Node D)}
    (le : s ≤ Box.rect q) (fi : I ⊆ D.base) :
    (s.size : ℝ) ≤ D.work :=
  Box.size_le_work fi (fun _ hi _ hx =>
    ((h _ hi).lower ((Box.mem_rect hi).mp (Box.sub le _ hx))).stock)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
