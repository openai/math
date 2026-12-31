module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Sweep.Crown
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Berg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.PrismWide
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Recovering whole ramps from slices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Mixed Arith

variable {p : Nat.Primes} {a : Params p} {R : Arith}

namespace Sweep
variable (q : Sweep a)

variable [IsAlgClosed (C p)] [Full R] {s : Spindle R} (D : Chamber a)
    (hx : 0 < (q.X s).rank)

abbrev row := (q.X s).row hx

/-- Whole scores at the sites. -/
def flag (i : D.Site) : R.generic (q.row hx) :=
  (q.row hx).ofScore ⟨_,(q.crown_range s (D.jump i) (D.height_mem i).1).l2⟩

variable [HaveSun]

/-- Whole ramps: ordinary specialization of the flags. -/
def atPlace (v : R.Place) (i : D.Site) : v.system (q.row hx) :=
  v.canSun (q.flag D hx i)

/-- Whole ramps, evaluated. -/
def tip {v : R.Place} (e : v.Eval) (i : D.Site) : e.system (q.row hx) :=
  v.sections.rep (q.atPlace D hx v i) e

/-- Sliced evaluated ramps. -/
def splinter {v : R.Place} (e : v.Eval) (t : q.Index) (i : D.Site) : e.system (q.row hx) :=
  (q.layer s (D.jump i) t).pt e hx (t * D.height i)

variable [EvalRank] {v : R.Place} (e : v.Eval)

lemma good (i) : v.sections.Good (q.atPlace D hx v i) :=
  v.canSpec.good_app _

private lemma sends (i) :
    (v.canSpec.prismEval e (q.row hx)).Sends (q.crown s (D.jump i) (D.height i))
      ⟨q.tip D hx e i⟩ := by
  change (v.canSpec.prismEval e (q.row hx)).Sends _ ⟨v.sections.rep (v.canSpec.app _) e⟩
  rw [v.canSpec.rep_app]
  exact v.canSpec.sends_evalApp e (q.flag D hx i)

variable {A} (hs : s.Valid A Set.univ 1)
include hs

private lemma sp (i t) :
    (v.canSpec.prismEval e (q.row hx)).Sends (q.band s (D.jump i) (D.height i) t)
      ⟨q.splinter D hx e t i⟩ :=
  (q.layer_good hs ..).sends_eval e hx (mul_nonneg t.2.1 (D.height_mem i).1)

lemma rank (i) : rk (q.tip D hx e i) = (q.weight / (q.X s).rank) * D.height i := by
  have : RankCC (e.Total (q.row hx)) := BTMetric.rankCC _
  have z : rk (0 : e.Total (q.row hx)) = 0 := by
    rw [Weight.rk_def, Weight.val_zero, LMS.rk_zero, mul_zero]
  have m := (q.sends D hx e i).rk_sub
  rw [z, sub_zero, q.mean _ (D.height_mem i).1 hs] at m
  rw [div_mul_eq_mul_div, eq_div_iff hx.ne', mul_comm]
  exact m

lemma lub (i) : IsLUB (Set.range (q.splinter D hx e · i)) (q.tip D hx e i) := by
  have x := q.sends D hx e i
  have y := q.sp D hx e hs i
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (y t).mono x (q.band_le _ (D.height_mem i).1 hs t)
  · apply x.le (y := ⟨z⟩)
    intro l u
    obtain ⟨t,ht⟩ := q.band_covers (D.jump i) (D.height_mem i).1 hs u
    exact ((Prism.strip_mono _ _ _) ht).trans (((y t).strip_le l u).trans
      (sup_le_sup (hz ⟨t,rfl⟩) le_rfl))

private lemma net (ε : ℝ) (he : 0 < ε) :
    ∃ m : Finset q.Index, ∀ t, ∃ u ∈ m, ∀ i,
      q.splinter D hx e t i ≤ shift (q.splinter D hx e u i) ε := by
  classical
  let d := ε / a.peak
  have hd : 0 < d/2 := half_pos (div_pos he a.peak_pos)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := 0) (b := q.T)).elim_finite_subcover
    (fun t : q.Index => Set.Ioo (t - d/2) (t + d/2)) (fun _ => isOpen_Ioo)
    (fun t ht => Set.mem_iUnion.mpr ⟨⟨t,ht⟩, sub_lt_self t hd, lt_add_of_pos_right _ hd⟩)
  let f (t : q.Index) : q.Index := ⟨max 0 (t - d/2), le_max_left ..,
    max_le q.pos.le ((sub_le_self (t:ℝ) hd.le).trans t.2.2)⟩
  refine ⟨m.image f, fun t => ?_⟩
  obtain ⟨z, hz, lo, hi⟩ := Set.mem_iUnion₂.mp (hm t.2)
  have l : (f z : ℝ) ≤ t := max_le t.2.1 lo.le
  have c : (t:ℝ) - f z ≤ d := by
    have : (z:ℝ) - d/2 ≤ f z := le_max_right ..
    linarith
  refine ⟨_,Finset.mem_image_of_mem f hz, fun i => ?_⟩
  have a1 := q.sp D hx e hs i
  have hm := D.height_mem i
  exact (a1 t).mono ((a1 (f z)).addConst ε)
    (q.band_dom _ hm.1 hs l ((mul_le_mul_of_nonneg_left hm.2 (sub_nonneg.mpr l)).trans
      ((le_div_iff₀ a.peak_pos).mp c)))

omit hs
variable {N : Ac.{0}} [Tensor N] [Rows N] {S : LMS N}

/-- Single-row preservation conditions; use for identity or literal sampling. -/
structure Window {P : Ac.{0}} [Tensor P] [Rows P] {S' : LMS P} {U : Row P} {V : Row N}
    (f : S' U → S V) : Prop where
  isometry : Isometry f
  mono : Monotone f
  rank x : rk (f x) = rk x
  shift' x r : f (shift x r) = shift (f x) r
  sup x y : f (x ⊔ y) = f x ⊔ f y
  gap' x y : gap (f x) (f y) = gap x y

omit [HaveSun] [EvalRank] in
lemma window_id (U : Row N) : Window (S := S) (V := U) (S' := S) (U := U) (fun z => z) :=
  ⟨isometry_id, monotone_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [Rack.NatTransferWorks.{0,0}]
include hs

lemma harvest {g : Rack.Gens S (C p)} (on : Jensen.On S D.box.trunk g)
    {V} {f : e.system (q.row hx) → S V} (w : Window f)
    (slices : ∀ t, Berg D.center_mem g (fun i => f (q.splinter D hx e t i))) :
    Berg D.center_mem g (fun i => f (q.tip D hx e i)) := by
  have : RankCC (e.system (q.row hx)) := BTMetric.rankCC _
  have : Nonempty q.Index := ⟨⟨q.T, q.pos.le, le_rfl⟩⟩
  apply Berg.lub on slices
  · intro ε he
    obtain ⟨m,k⟩ := q.net D hx e hs ε he
    refine ⟨m, fun t => ?_⟩
    obtain ⟨u,hu,r⟩ := k t
    exact ⟨u,hu,fun i => (w.mono (r i)).trans_eq (w.shift' ..)⟩
  · intro i
    have l := q.lub D hx e hs i
    constructor
    · rintro _ ⟨t,rfl⟩
      exact w.mono (l.1 ⟨t,rfl⟩)
    · intro z hz
      apply map_le_of_gap (Set.range_nonempty _) l f w.sup w.gap'
      rintro _ ⟨t,rfl⟩
      exact hz ⟨t,rfl⟩
  · simp only [w.rank, q.rank D hx e hs]
    exact D.test.h.smul_mem _ D.height_shift

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
