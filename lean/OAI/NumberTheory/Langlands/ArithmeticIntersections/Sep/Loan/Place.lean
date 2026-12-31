module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.Horizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
import OAI.NumberTheory.Langlands.AssemblyReprise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DuoSync
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.RepeatCoherence
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Carrying quiz wins

Through embeddings, row functors, and tensoring on a dormant row.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan

variable {C D : Ac.{0}} [Tensor C] [Tensor D] [Rows C] [Rows D]
  [QLinear C] [QLinear D] {S : LMS C} {T : LMS D}
  {A : Row C} {B : Row D} {p : Parcel} {r : ℝ}

open scoped Ac

section

structure Carries
    (f : S (A.reps p.I) → T (B.reps p.I)) : Prop where
  origin : f 0 = 0
  metric (x y) : dist (f x) (f y) = dist x y
  move (x t) : f (shift x t) = shift (f x) t
  join (x y) : f (x ⊔ y) = f x ⊔ f y
  gate (g : MatIso p.I p.I) (x) : f (S.gate g x) = T.gate g (f x)
  two (x) : dist (T.mul (f x) (f x)) 0 = dist (S.mul x x) 0

end

namespace Carries

variable {f : S (A.reps p.I) → T (B.reps p.I)} (hf : Carries f)
include hf

lemma zeroDist (x) : dist (f x) 0 = dist x 0 := by
  rw [← hf.origin, hf.metric]


lemma rank (x) : rk (f x) = rk x := by
  have h := congrArg (· ^ 2) (hf.zeroDist (shift x 1))
  simp only [hf.move, BTMetric.dist_shift_left_sq, hf.zeroDist, S.mass, T.mass,
    S.rk_zero, T.rk_zero] at h
  linarith

lemma gap_eq' (x y) : gap (f x) (f y) = gap x y := by
  rw [gap_eq, ← hf.join, hf.rank, hf.rank, ← gap_eq]

lemma le_eq (x y) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, hf.gap_eq', gap_eq_zero]

lemma report (x : p.T → S (A.reps p.I)) :
    Quiz.report r (f ∘ x) = Quiz.report r x := by
  funext i g j t
  cases t <;> simp only [Quiz.report, Function.comp_apply, ← hf.gate, ← hf.move,
    hf.gap_eq', hf.metric]

lemma detect (x) : Quiz.Detect (f x) ↔ Quiz.Detect x := by
  unfold Quiz.Detect
  rw [hf.two, hf.rank, hf.zeroDist]

lemma win (x : p.T → S (A.reps p.I)) :
    p.quiz.Wins r (f ∘ x) ↔ p.quiz.Wins r x := by
  have lower (i t) : shift 0 t ≤ f (x i) ↔ shift 0 t ≤ x i := by
    rw [← hf.origin, ← hf.move, hf.le_eq]
  have upper (i t) : f (x i) ≤ shift 0 t ↔ x i ≤ shift 0 t := by
    rw [← hf.origin, ← hf.move, hf.le_eq]
  constructor <;> rintro ⟨s,l,u,d,e⟩
  · simp only [hf.report, Function.comp_apply, lower, upper, ← hf.gate, ← hf.move,
      ← hf.join, hf.detect] at s l u d e
    exact ⟨s,l,u,d,e⟩
  · constructor <;> simp only [hf.report, Function.comp_apply, lower, upper, ← hf.gate,
      ← hf.move, ← hf.join, hf.detect] <;> assumption

lemma won (h : p.Won S A r) : p.Won T B r :=
  let ⟨_, hx⟩ := h
  ⟨_, (hf.win _).mpr hx⟩

lemma reflect (hs : Function.Surjective f) (h : p.Won T B r) : p.Won S A r := by
  obtain ⟨x,hx⟩ := h
  choose y hy using fun i => hs (x i)
  exact ⟨y, (hf.win _).mp ((funext hy : f ∘ y = x).symm ▸ hx)⟩

end Carries

lemma wonOver {F : RowFun C D} (a : F.Over A) :
    p.Won (T.pull F) A r ↔ p.Won T a.row r := by
  let b := a.reps p.I
  have hf : Carries (B := a.row) (b.run T) :=
    { origin := b.run_zero T
      metric := b.dist_run T
      move := b.run_shift T
      join := map_sup _
      gate := a.run_gate T
      two := fun x => by
        change dist (T.mul (b.run T x) _) _ = _
        rw [← b.run_mul, ← (b.mul b).run_zero T, (b.mul b).dist_run] }
  exact ⟨hf.won, hf.reflect (b.run T).surjective⟩

lemma wonEmbedding {S' : LMS C} (e : S.Embedding S') :
    p.Won S A r → p.Won S' A r :=
  Carries.won (f := e.toFun)
    { origin := e.map_zero _
      metric := e.dist_map
      move := e.map_shift
      join := e.map_sup
      gate := fun _ => e.map_act _
      two := fun x => by rw [← e.map_mul, e.dist_zero] }

lemma wonIso {A' : Row C} (e : A.Iso A') (h : p.Won S A r) : p.Won S A' r :=
  (wonOver (F := RowFun.id C) (A := A) ⟨A', e.symm⟩).mp
    ((wonOver ⟨A, .refl A⟩).mpr h)

section Repeat

variable (A Z : Row C) (I : Type) [Finite I] [Nonempty I]

def splitRep : Row.Iso ((A * Z).reps I) (A.reps I * Z) where
  toIsoA :=
    ((A * Z).repsIso I).trans
      (((tRight Z.obj).mapBipro (A.repData I)).iso.symm)
  same := .rfl

variable {I}

set_option backward.isDefEq.respectTransparency.types false in
omit [QLinear C] in
lemma inc (i : I) :
    (A * Z).inc i ≫ₐ (splitRep A Z I).hom = (tRight Z.obj).map (A.inc i) := by
  simp only [splitRep, IsoA.trans_hom, IsoA.symm_hom]
  rw [← Mor.seq_assoc, Row.inc_iso]
  exact BiproData.incl_iso_inv ..

lemma square (g : MatIso I I) :
    (splitRep A Z I).trans ((A.gate g).mul (.refl Z)) =
      ((A * Z).gate g).trans (splitRep A Z I) := by
  apply Row.Iso.ext
  apply Row.inc_ext
  intro i
  change (A * Z).inc i ≫ₐ (splitRep A Z I).hom ≫ₐ (tRight Z.obj).map (A.gate g).hom =
    _ ≫ₐ ((A * Z).gate g).hom ≫ₐ _
  rw [← Mor.seq_assoc, inc, ← AF.map_seq, Row.inc_gate,
    raₐ% Row.inc_gate, AF.map_finsum, Mor.finsum_seq]
  simp only [AF.map_qsmul, Mor.qsmul_seq, inc]

end Repeat

section Two

variable {A' B' : Row C}

def energy (x : S A) := dist x 0

omit [QLinear C] in
lemma energy_act (x : S A) (e : A.Iso A') : energy (S.act e x) = energy x := by
  unfold energy
  rw [← S.act_zero e, S.dist_act]

omit [QLinear C] in
lemma energy_mul_zero (x : S A) :
    energy (S.mul x (0 : S B')) = energy x := by
  unfold energy
  rw [← S.mul_zero_zero A B', S.dist_mul_left]

omit [QLinear C] in
lemma energy_double (x : S A) :
    energy (S.mul (S.mul x (0 : S B')) (S.mul x (0 : S B'))) = energy (S.mul x x) := by
  -- ((x*0)*(x*0)) ~ ((x*0)*x)*0 ~ x*(x*0)
  rw [← S.act_mulAssoc, energy_act, energy_mul_zero,
    ← energy_act _ (.mulComm ..), S.act_mulComm, ← S.act_mulAssoc, energy_act, energy_mul_zero]

end Two

/-- Tensoring on a dormant row. -/
lemma wonTensor (Z : Row C) : p.Won S A r → p.Won S (A * Z) r := by
  apply Carries.won (f := fun x => S.act (splitRep A Z p.I).symm (S.mul x 0))
  constructor
  · rw [S.mul_zero_zero, S.act_zero]
  · intro x y; rw [S.dist_act, S.dist_mul_left]
  · intro x t; rw [S.shift_mul, S.act_shift]
  · intro x y; rw [S.mul_sup_left, S.act_sup]
  · intro g x
    unfold LMS.gate
    apply S.act_injective (splitRep A Z p.I)
    rw [S.act_act_symm, ← S.act_trans, ← square, S.act_trans, S.act_act_symm, S.act_mul, S.act_zero]
  · intro x
    rw [← S.act_mul]
    exact (energy_act ..).trans (energy_double x)

lemma wonTensorLeft (Z : Row C) (h : p.Won S A r) : p.Won S (Z * A) r :=
  wonIso (.mulComm ..) (wonTensor Z h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan
end

/-!
# Quiz wins on limits and blow-ups

Use boundedness to represent, closedness to pass to limit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan

open _root_.Filter _root_.Topology

variable {C : Ac.{0}} [Tensor C] [Rows C]

structure Through (S : ℕ → LMS C) (sys : LMS C) (l : Filter ℕ) (d : ℕ → ℝ) where
  pos (i) : 0 < d i
  rep {A} : (∀ i, S i A) → sys A → Prop
  zero (A) : rep (fun _ => 0) (0 : sys A)
  act {A B} {x} {a : sys A} (hx : rep x a) (e : A.Iso B) :
    rep (fun i => (S i).act e (x i)) (sys.act e a)
  shift {A} {x} {a : sys A} (hx : rep x a) (r : ℝ) :
    rep (fun i => BT.shift (x i) (d i * r)) (BT.shift a r)
  mul {A B} {x y} {a : sys A} {b : sys B} (hx : rep x a) (hy : rep y b) :
    rep (fun i => (S i).mul (x i) (y i)) (sys.mul a b)
  sup {A} {x y} {a b : sys A} (hx : rep x a) (hy : rep y b) :
    rep (x ⊔ y) (a ⊔ b)
  metric {A} {x y} {a b : sys A} (hx : rep x a) (hy : rep y b) :
    Tendsto (fun i => dist (x i) (y i) / d i) l (𝓝 (dist a b))
  rank {A} {x} {a : sys A} (hx : rep x a) :
    Tendsto (fun i => rk (x i) / d i) l (𝓝 (rk a))
  of_bound {A} (x : ∀ i, S i A) (r : ℝ)
    (hx : ∀ i, BT.shift 0 (-(d i * r)) ≤ x i ∧ x i ≤ BT.shift 0 (d i * r)) :
    ∃ a, rep x a

variable {S : ℕ → LMS C} {T : LMS C} {l : Filter ℕ} {d : ℕ → ℝ}
  (V : Through S T l d) {A : Row C} {p : Parcel} {r : ℝ}
  {x y : ∀ i, S i A} {a b : T A}

lemma through_gap (hx : V.rep x a) (hy : V.rep y b) :
    Tendsto (fun i => gap (x i) (y i) / d i) l (𝓝 (gap a b)) := by
  simp only [gap_eq, sub_div]
  exact (V.rank (V.sup hx hy)).sub (V.rank hy)

variable [l.NeBot]

lemma through_le (hx : V.rep x a) (hy : V.rep y b) (h : ∀ᶠ i in l, x i ≤ y i) :
    a ≤ b := by
  rw [← gap_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq (through_gap V hx hy) tendsto_const_nhds ?_
  filter_upwards [h] with i hi
  rw [gap_eq_zero.mpr hi, zero_div]

lemma through_detect (hx : V.rep x a) (h : ∀ᶠ i in l, Quiz.Detect (x i)) :
    Quiz.Detect a := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((V.metric (V.mul hx hx) (V.zero _)).pow 2)
    ((((V.metric hx (V.zero _)).pow 2).const_mul _).add (((V.rank hx).pow 2).const_mul _)) ?_
  filter_upwards [h] with i hi
  rw [div_pow, hi, div_pow, div_pow, add_div, mul_div_assoc, mul_div_assoc]

variable [QLinear C]

lemma through_wins
    {x : ∀ i, p.T → S i (A.reps p.I)} {z : p.T → T (A.reps p.I)}
    (hx : ∀ t, V.rep (fun i => x i t) (z t))
    (h : ∀ᶠ i in l, p.quiz.Wins (d i * r) (x i)) :
    p.quiz.Wins r z := by
  have cross (g : MatIso p.I p.I) (t u) :
      V.rep (fun i => shift ((S i).gate g (x i t)) (d i * r * u))
        (shift (T.gate g (z t)) (r * u)) := by
    simp only [mul_assoc]
    exact V.shift (V.act (hx t) _) _
  constructor
  · refine p.quiz.closed.mem_of_tendsto
      (f := fun i => Quiz.report (d i * r) (x i)) ?_ (h.mono fun _ => Quiz.Wins.success)
    simp only [Quiz.report, tendsto_pi_nhds]
    intro t g s
    rintro (_|u) <;> simp only [← div_div]
    · exact (V.metric (hx t) (V.act (hx s) _)).div_const _
    · exact (through_gap V (hx t) (cross ..)).div_const _
  · exact fun t => through_le V (V.shift (V.zero _) _) (hx t) (h.mono fun _ hi => by
      rw [mul_neg, mul_left_comm]
      exact hi.lower t)
  · exact fun t => through_le V (hx t) (V.shift (V.zero _) _) (h.mono fun _ hi => by
      rw [mul_left_comm]
      exact hi.upper t)
  · exact fun t => through_detect V (hx t) (h.mono fun _ hi => hi.detect t)
  · exact fun t g s u => through_detect V (V.sup (hx t) (cross g s u))
      (h.mono fun _ hi => hi.detect_sup ..)

include V in
lemma through_won (h : ∀ᶠ i in l, p.Won (S i) A (d i * r)) : p.Won T A r := by
  have chooseX (i) : ∃ x : p.T → S i (A.reps p.I),
      (p.Won (S i) A (d i * r) → p.quiz.Wins (d i * r) x) ∧
      ∀ t, shift 0 (-(d i * |p.quiz.cap * r|)) ≤ x t ∧ x t ≤ shift 0 (d i * |p.quiz.cap * r|) := by
    by_cases hi : p.Won (S i) A (d i * r)
    · obtain ⟨x,hx⟩ := hi
      have b : p.quiz.cap * (d i * r) ≤ d i * |p.quiz.cap * r| := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (V.pos i).le
      exact ⟨x, fun _ => hx, fun t =>
        ⟨(shift_mono_right _ (neg_le_neg b)).trans (hx.lower t),
          (hx.upper t).trans (shift_mono_right _ b)⟩⟩
    · have b := mul_nonneg (V.pos i).le (abs_nonneg (p.quiz.cap * r))
      exact ⟨fun _ => 0, fun h => (hi h).elim, fun t =>
        ⟨shift_le _ (neg_nonpos.mpr b), le_shift _ b⟩⟩
  choose x hx hb using chooseX
  choose z hz using fun t => V.of_bound _ _ (fun i => hb i t)
  exact ⟨_, through_wins V hz (h.mono hx)⟩

lemma wonBlow {Y : Step → LMS C} {s} (V : Blow Y s l)
    (h : ∀ᶠ i in l, p.Won (Y (s i)) A (Step.rate i * r)) :
    p.Won V.sys A r :=
  through_won { V with pos := Step.rate_pos } h

lemma wonLimit {u : Ultrafilter ℕ} (L : LMS.Limit u S T)
    (h : ∀ᶠ i in u, p.Won (S i) A r) : p.Won T A r :=
  through_won (l := (u : Filter ℕ)) (d := fun _ => 1) (S := S)
    { pos := fun _ => zero_lt_one
      rep := fun {_} => (L.row _).Strong
      zero _ := .zero _
      act hx e := L.strong_act hx e
      shift hx r := by simpa only [one_mul] using hx.shift r
      mul hx hy := L.strong_mul hx hy
      sup hx hy := hx.sup hy
      metric hx hy := by simpa only [div_one] using hx.tendsto_dist hy
      rank hx := by simpa only [div_one] using (L.row _).tendsto_rk hx.rep
      of_bound {B} x r hx := by
        have hz := BT.Limit.Strong.zero (L.row B)
        exact strong_between L (hz.shift _) (hz.shift _) hx }
    (by simpa only [one_mul])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan
end

/-!
# Mobile placements for quiz wins

* On a floor, carry a win from the original row and system
  into each step (decorating with zero).
* Accumulate rows for wins at different steps and scales
  into a sequence of rank-one rows by tensoring.
* Thus the widening horizon produces measured wins: given small-scale
  wins in a floor at rank one, get wins at **all** scales in a local
  system on neutral rank-one bundles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan

open LMS _root_.Filter _root_.Topology

section Floor

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
  {S Y : LMS C} {A : Row C} {p : Parcel} {r : ℝ}

lemma won_gauge (g : Regauge S Y) (hz : g.go (0 : S A) = 0) :
    p.Won Y A r → p.Won S A r := by
  have hz' := g.keeps_zero_reps hz p.I
  apply Carries.reflect _ g.go.surjective
  exact {
    origin := hz'
    metric := (g.isom _).dist_eq
    move := g.move
    join := map_sup _
    gate := fun _ => g.act _
    two := fun x => by
      have h := (g.isom _).dist_eq (S.mul x x) (S.mul 0 0)
      rwa [g.mul, g.mul, hz', S.mul_zero_zero, Y.mul_zero_zero] at h }

lemma won_rebase [DecorKit] (e : S.Embedding Y) (h : p.Won S A r) :
    ∃ B : Row (decor S).C, B.dim = A.dim ∧ p.Won (rebase e) B r := by
  let B := (decor S).pack (A := A) (0 : S A)
  refine ⟨B, rfl, wonEmbedding (Flow.Image.intoStep e) ?_⟩
  refine won_gauge (back S) ?_ ((wonOver ((decor S).frame B)).mpr h)
  exact S.act_zero ((decor S).frame B).iso

end Floor

section Accumulate

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
  {p : Parcel} (S : ℕ → LMS C) (r : ℕ → ℝ)

lemma accumulate (n : ℕ) :
    ∃ A : Row C, A.dim = 1 ∧
      ∀ i < n, (∃ B, Row.dim B = 1 ∧ p.Won (S i) B (r i)) → p.Won (S i) A (r i) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih
    by_cases h : ∃ B, Row.dim B = 1 ∧ p.Won (S n) B (r n)
    · obtain ⟨B,hB,hb⟩ := h
      refine ⟨A * B, by simp [hA, hB], fun i hi hp => ?_⟩
      obtain rfl|hi := (Nat.lt_succ_iff_lt_or_eq.mp hi).symm
      · exact wonTensorLeft A hb
      · exact wonTensor B (ha i hi hp)
    · refine ⟨A, hA, fun i hi hp => ?_⟩
      obtain hi|rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
      · exact ha i hi hp
      · exact (h hp).elim

end Accumulate

variable [CompletionTheory.{0}] {R : Arith} {v : R.Place}
  {p : Parcel} {r : ℝ}

lemma won_horizon {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
    {S : Step → LMS C} (H : Widen.Horizon S v)
    (h : ∀ᶠ i in atTop, ∃ A, Row.dim A = 1 ∧ p.Won (S (.loc i)) A (Step.rate i * r)) :
    ∃ A : Row R.B, A.bdl.Neutral ∧ A.dim = 1 ∧ p.Won v.system A r := by
  choose B d g using accumulate (p := p) (fun i => S (.loc i)) (fun i => Step.rate i * r)
  obtain ⟨A, hA⟩ := H.lift B (fun i => (d i).trans (d _).symm)
  have ha : A.dim = 1 := ((H.e 0).dim A).symm.trans (by
    change ((H.e 0).row A).dim = 1
    rw [hA, d])
  refine ⟨H.f.row A, H.neutral A.obj, (H.f.dim A).trans ha, ?_⟩
  refine (wonOver (H.f.here A)).mp (wonEmbedding H.loc (wonBlow H.duo.loc ?_))
  filter_upwards [H.duo.large h] with i hi
  apply wonLimit (H.lim _)
  filter_upwards [H.large (eventually_gt_atTop i)] with n hn
  refine (wonOver ((H.e n).here A)).mpr ?_
  change p.Won (S (.loc i)) ((H.e n).row A) _
  rw [hA]
  exact g n i hn hi

public theorem wonPlace [DecorKit]
    {F B : Type} [Field F] [NumberField F] {s : Assay F B} {S : LMS s.fabric.C} {X : Floor s S}
    (H : Widen.Horizon X.system v)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ A, Row.dim A = 1 ∧ p.Won S A t)
    (hr : 0 < r) :
    ∃ A : Row R.B, A.bdl.Neutral ∧ A.dim = 1 ∧ p.Won v.system A r := by
  have ht : Tendsto (fun i => Step.rate i * r) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using Step.tendsto_rate.mul_const r, .of_forall fun i => mul_pos (Step.rate_pos i) hr⟩
  apply won_horizon H
  filter_upwards [ht.eventually h] with i hi
  obtain ⟨A, d, g⟩ := hi
  obtain ⟨_, d', g'⟩ := won_rebase (X.emb (.loc i)) g
  exact ⟨_, d'.trans d, g'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan
end
