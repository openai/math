module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Console
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
import OAI.NumberTheory.Langlands.LMS.LimitBasic

/-!
# Rebased sample receivers

For every Loeb sample we construct the pure LMS limit (rebased raw systems).
`Rx` is the relation interpreting a raw point array as actual points in those
limits at every Loeb sample, via strong representatives.

This is before aggregation. Every sample matters, not just a.e.; hence the
automatic boundedness, integrability and later the chopped-tail argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

structure Receiver (R : Printer P L) (i : I) where
  rows : Row.Limit P.V.ultra (fun r => (P.K r.2).cat) L.cat
  row_rep {a A} : R.Rep a A → rows.Rep (fun r => a r.2) A
  mark {A B} (e : Row.Iso A B) (r : Tick) {x y f} :
    R.Mark e r.2 (f : Row.Iso x y) → rows.Mark e r f
  S : ∀ j : P.Ix i, LMS (P.K j.n).cat
  f : ∀ j : P.Ix i, LMS.Resize j.ref 1 (S j)
  site : P.Sample i → LMS L.cat
  lim (e) : VLimit rows (fun r => S (seed e r)) (site e)

namespace Receiver

variable (H : Receiver R i) {a b : P.Table} {A B : Row L.cat}

abbrev Points (A) := ∀ e, H.site e A

abbrev channel (ha : R.Rep a A) e := (H.lim e).row (H.row_rep ha)
abbrev signals (x : P.Data i a) (e : P.Sample i) (r : Tick) :=
  H.f (seed e r) (x (seed e r))

/-- Pointwise strong reception. -/
def Rx (ha : R.Rep a A) (x : P.Data i a) (u : H.Points A) : Prop :=
  ∀ e, (H.channel ha e).Strong (H.signals x e) (u e)

theorem receive (ha : R.Rep a A) (x : P.Data i a)
    (h : ∀ e, BT.Tame P.V.ultra (H.signals x e)) :
    ∃ u, H.Rx ha x u := by
  have hl e := ((H.channel ha e).rep_iff _).mpr (h e).bounded
  choose u hu using hl
  exact ⟨u, fun e => ⟨hu e, h e⟩⟩

theorem ref (ha : R.Rep a A) : H.Rx ha (fun j => j.ref _) (fun _ => 0) := fun e =>
  (BT.Limit.Strong.zero _).congr (.of_forall fun r => ((H.f (seed e r)).map_center _).symm)

namespace Rx
variable {H} {ha : R.Rep a A} {x y : P.Data i a} {u v : H.Points A}

theorem move (hx : H.Rx ha x u) (t : ℝ) :
    H.Rx ha (fun j => shift (x j) t) (fun e => shift (u e) t) := by
  intro e
  refine ((hx e).shift t).congr (.of_forall fun r => ?_)
  rw [signals, signals, Resize.map_shift, one_mul]

theorem meet (hx : H.Rx ha x u) (hy : H.Rx ha y v) :
    H.Rx ha (fun j => x j ⊓ y j) (fun e => u e ⊓ v e) := fun e =>
  ((hx e).inf (hy e)).congr (.of_forall fun r => ((H.f (seed e r)).map_inf ..).symm)

theorem reads_dist (hx : H.Rx ha x u) (hy : H.Rx ha y v) :
    Reads (fun j => dist (x j) (y j)) (fun e => dist (u e) (v e)) := by
  intro e
  refine ((hx e).tendsto_dist (hy e)).congr fun r => ?_
  rw [signals, signals, Resize.dist_eq, one_mul]

theorem reads_sq (hx : H.Rx ha x u) (hy : H.Rx ha y v) :
    Reads (fun j => dist (x j) (y j) ^ 2) (fun e => dist (u e) (v e) ^ 2) :=
  fun e => (hx.reads_dist hy e).pow _

theorem reads_rk (hx : H.Rx ha x u) (sound : P.Sound) :
    Reads (fun j => rk (x j)) (fun e => rk (u e)) := by
  intro e
  refine ((H.channel ha e).tendsto_rk (hx e).rep).congr fun r => ?_
  rw [signals, Resize.rk_eq, Ix.ref, sound.heat_rk, sub_zero, one_mul]

theorem act (hx : H.Rx ha x u) (hb : R.Rep b B) (g : A.Iso B) {z : P.Data i b}
    (h : ∀ᶠ j in P.big i, ∃ f, R.Mark g j.n f ∧ j.src.act f (x j) = z j) :
    H.Rx hb z (fun e => (H.site e).act g (u e)) := by
  intro e
  refine (H.lim e).strong_act_ae _ (hx e) _ ?_
  filter_upwards [(seed_tendsto e).eventually h] with r hr
  obtain ⟨f, hf, eq⟩ := hr
  refine ⟨f, H.mark g r hf, ?_⟩
  rw [signals, signals, ← Resize.map_act, eq]

theorem exists_act (hx : H.Rx ha x u) (hb : R.Rep b B) (g : A.Iso B) :
    ∃ z, H.Rx hb z (fun e => (H.site e).act g (u e)) := by
  classical
  let z : P.Data i b := fun j =>
    if h : ∃ f : (a j.n).Iso (b j.n), R.Mark g j.n f then j.src.act h.choose (x j) else 0
  refine ⟨z, hx.act hb g ?_⟩
  filter_upwards [(P.big_stage i).eventually (R.ae_mark ha hb g)] with j hj
  refine ⟨_, hj.exists.choose_spec, ?_⟩
  dsimp only [z]
  rw [dite_eq_left hj.exists]

theorem reseat (hx : H.Rx ha x u) (hb : R.Rep b A) : ∃ z, H.Rx hb z u := by
  simpa only [LMS.act_refl] using hx.exists_act hb (.refl _)

variable {hb : R.Rep b B} {z : P.Data i b} {w : H.Points B}

theorem sum (hx : H.Rx ha x u) (hz : H.Rx hb z w)
    (h : A.Same B) (g : ∀ n, (a n).Same (b n)) :
    H.Rx (R.rep_sum ha hb h g) (fun j => j.src.sum (g _) (x j) (z j))
      (fun e => (H.site e).sum h (u e) (w e)) := fun e =>
  ((H.lim e).strong_sum (hx e) (hz e) h (fun r => g r.2)).congr
    (.of_forall fun r => ((H.f (seed e r)).map_sum ..).symm)

theorem mul (hx : H.Rx ha x u) (hz : H.Rx hb z w) :
    H.Rx (R.rep_mul ha hb) (fun j => j.src.mul (x j) (z j))
      (fun e => (H.site e).mul (u e) (w e)) := fun e =>
  ((H.lim e).strong_mul (hx e) (hz e)).congr
    (.of_forall fun r => ((H.f (seed e r)).map_mul ..).symm)

end Rx
end Receiver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
