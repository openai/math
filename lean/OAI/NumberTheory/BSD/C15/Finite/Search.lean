module

public import OAI.NumberTheory.BSD.C15.Finite.Action
public import OAI.NumberTheory.BSD.C15.Finite.Gradient
public import OAI.NumberTheory.BSD.C15.PK.Test
public import OAI.NumberTheory.BSD.C15.Independent.Detection
import OAI.NumberTheory.BSD.C15.Finite.Charge

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C15.Search
open PK Mixed AC
open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {X : Case} {S : ArithSys}

@[expose] public section

/-- Parameters fixed before choosing second primes. -/
structure Rate where
  n : ℕ
  ρ : ℚ
  npos : 0 < n
  pos : 0 < ρ
  lt : ρ < 0.0001

namespace Rate
variable (r : Rate) (S : ArithSys) (q : Nat.Primes)

def duration := (r.ρ : ℝ) * logp q

lemma dpos : 0 < r.duration q := mul_pos (by exact_mod_cast r.pos) (logp_pos q)

variable [BarePlace.EvalGap]

def point := (S.place q).point (r.duration q) (r.dpos q)

lemma point_ok : PlaceOK S (r.point S q) (some q) :=
  placeOK_local S q (r.dpos q)

end Rate

variable (F : Bank X S)

def Tested [BarePlace.EvalGap] (r : Rate) (q : Nat.Primes)
    (s : Shape) (z : Axis) (U : (F.obj s).DCut) : Prop :=
  ∀ k : Weier, ∃ V ≤ (r.point S q).dspec _ U,
    0.98 * len U ≤ len V ∧
    (F.test (r.point S q) (some q) s V).Kill
      (k.weight z + q.val • k.weight z)
      (fermat q (k.pencil X.E z)) (0.05 * r.n)

/-- Line, initial cut, and net. -/
structure Trail where
  W : Net
  p : Pair
  valid : p.Valid
  c : ℚ
  m : ℕ
  start : (F.obj (p.line c m)).DCut

namespace Trail

variable {F} (T : Trail F) (i j : ℕ)

def rung := T.p.rung T.c T.m i

def f := F.actPow (T.rung j) (T.rung i) (T.W.form X.E T.p.z) (T.W.depth (j - i))

def J := (T.f 0 i).dmap T.start

theorem unary : (T.rung i).Unary T.p.z ((T.m : ℚ) - i) := T.valid.rung_unary ..

theorem step : (T.rung j).Step (T.rung i) (T.W.depth (j - i) • T.W.weight T.p.z) := by
  rw [Net.depth_weight]
  exact T.valid.rung_step ..

private theorem step1 : (T.rung (i + 1)).Step (T.rung i) (T.W.depth 1 • T.W.weight T.p.z) := by
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] using T.step i (i + 1)

theorem nonneg {i j : ℕ} (h : i ≤ j) : 0 ≤ T.W.depth ((j : ℚ) - i) :=
  T.W.depth_nonneg (sub_nonneg.mpr (by exact_mod_cast h))

end Trail
end

private lemma Rate.rebates [BarePlace.EvalGap] (r : Rate) (S : ArithSys)
    (ps : Finset Nat.Primes) :
    Point.Rebates ps (fun q => r.point S q) r.duration :=
  Point.rebates_point_unit S.place _ r.dpos S.n_place
    (fun _ _ h => S.coprime_place h) ps

namespace Trail

variable {F : Bank X S} (T : Trail F)

private lemma f_add (i d : ℕ) : T.f i (i + d) =
    F.actPow (T.rung (i + d)) (T.rung i) (T.W.form X.E T.p.z) (T.W.depth d) := by
  rw [f, Nat.cast_add, add_sub_cancel_left]

variable [_root_.OAI.NumberTheory.BSD.C15.PK.TestAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]

private def ladder : Ladder S.A where
  B i := F.obj (T.rung i)
  f := T.f
  refl i := by
    rw [f, sub_self, Net.depth_zero]
    exact F.actPow_zero (T.unary i).toValid _
  comp {i j k} hij hjk := by
    rw [f, f, f]
    rw [show (k : ℚ) - i = (j - i) + (k - j) by ring, Net.depth_add]
    exact (F.actPow_add (T.step _ _) (T.step _ _)
      (T.W.sec_gen (T.unary i).mem) (T.nonneg hij) (T.nonneg hjk)).symm
  start := T.start

variable [BarePlace.EvalGap] [SupOrdAPI] {r : Rate} {q : Nat.Primes}

/-- Each tested cut takes a large loss over a block. -/
private lemma loss (hq : q ∈ T.W.ps) (hg : X.E.Good q)
    (i : ℕ) (ht : Tested F r q (T.rung i) T.p.z (T.J i)) :
    0.98 * len (T.J i) ≤ Ladder.loss (r.point S q)
      (F.obj (T.rung (i + T.W.block r.n q))) (F.obj (T.rung i))
      (T.f i (i + T.W.block r.n q)) (T.J i) := by
  obtain ⟨V, hv, hlen, he⟩ := ht .X
  have hkill := T.W.kill_block (T.unary i).mem hq hg r.npos r.lt he
    (F.kill_prime q (r.dpos q) (T.unary i).toValid V le_rfl)
  have hstep := T.step i (i + T.W.block r.n q)
  rw [Nat.cast_add, add_sub_cancel_left] at hstep
  rw [Ladder.loss, T.f_add]
  exact hlen.trans (len_mono (le_inf hv (hkill.le_dker (r.point_ok S q) hstep)))

variable [SectionsAPI] [Horiz.OKAPI] [MulAPI]

/-- Application of `Net.Rich.failure` to the trail's shortening maps. -/
public lemma failure (r : Rate) (R : ℝ)
    (hrich : T.W.Rich r.n r.ρ R ((T.c : ℝ) ^ 2) (Net.budget X.E).degree T.m)
    (hm : 0 < T.m)
    (hsemi : ∀ {s : Shape} {a p U}, s.Center a p U →
      (F.obj s).Semistable (energy X U))
    (hne : T.start ≠ ⊥)
    (hgood : (F.obj (T.p.line T.c T.m)).DGood T.start)
    (hfee : (F.obj (T.p.line T.c T.m)).fee T.start ≤ R * T.m * len T.start)
    (hps : ∀ q ∈ T.W.ps, X.E.Good q)
    (ht : ∀ q ∈ T.W.ps, ∀ i : ℕ,
      Tested F r q (T.rung i) T.p.z (T.J i)) :
    ∃ i : ℕ, 2 * i < T.m ∧ ∃ U ≤ T.J i, U ≠ ⊥ ∧
      (F.gen (T.rung i) U).Kill (T.W.weight T.p.z) (T.W.form X.E T.p.z) (T.W.depth 1) := by
  obtain ⟨i, hi, hker⟩ : ∃ i : ℕ, 2 * i < T.m ∧ T.J i ⊓ (T.f i (i + 1)).dker ≠ ⊥ := by
    refine hrich.failure (c := S.coord) T.ladder (r.rebates ..)
      (Net.budget_nonneg _) ?_ ?_ hne hgood hfee ?_ ?_
    · intro i
      change (F.obj (T.rung (i + 1))).Integral (S.coord.tw _ (F.obj (T.rung i))) (T.f i (i + 1))
      rw [f_add, Nat.cast_one]
      exact F.mulLaw.integral (T.step1 i) (T.W.ok T.valid.color_z)
    · intro q hq i j hij
      exact F.actPow_regular (r.point_ok S q) (T.step i j)
        (T.W.sec (T.unary i).mem (hps q hq)) (T.nonneg hij)
    · intro i hi U hU
      obtain ⟨_, _, _, hc, he⟩ := T.valid.rung_energy T.c X hm hi
      exact (mul_le_mul_of_nonneg_right he (len_nonneg U)).trans ((hsemi hc).le_fee hU)
    · exact fun q hq i _ => T.loss hq (hps q hq) i (ht q hq i)
  rw [T.f_add, Nat.cast_one] at hker
  exact ⟨i, hi, _, inf_le_left, hker,
    F.kill_gen_of_le (T.step1 i) (T.W.sec_gen (T.unary i).mem)
      (T.W.depth_pos zero_lt_one) inf_le_right⟩

end Trail

/-- Width threshold for the coordinate-detection obstruction. -/
public def Rate.obstruction (r : Rate) (q : Nat.Primes) : ℚ :=
  30 * (2 + ↑(q.val + 1) * (0.05 * r.n + 2 + 2))

variable [_root_.OAI.NumberTheory.BSD.C15.PK.TestAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap] [_root_.OAI.NumberTheory.BSD.SupOrdAPI]
  [_root_.OAI.NumberTheory.BSD.C15.PK.SectionsAPI]
  [_root_.OAI.NumberTheory.BSD.Mixed.DetectionAPI]

public theorem Tested.not_detect {F : Bank X S} {r : Rate} {q : Nat.Primes}
    {s z U} (h : Tested F r q s z U) (hg : X.E.Good q)
    {w : ℚ} (hs : s.Unary z w) (hw : r.obstruction q < w) (hne : U ≠ ⊥)
    (k : Weier) (P : ShaFiniteness.Algebraic X.E)
    (hk : (F.gen s U).Kill (k.weight z) (k.testAt X.E z P) 2) :
    ¬ Detect (k.coord P) q := by
  intro hd
  have hg' : ∀ p, some q = some p → X.E.Good p := by rintro _ ⟨⟩; exact hg
  have hloc := r.point_ok S q
  obtain ⟨V, hv, hlen, he⟩ := h k
  have vne : V ≠ ⊥ := by
    have hpos : 0 < len U := by simpa using strictMono_len (bot_lt_iff_ne_bot.mpr hne)
    rintro rfl
    rw [DCut.len_bot] at hlen
    exact not_lt_of_ge hlen (by positivity)
  unfold Rate.obstruction at hw
  obtain ⟨j, hj⟩ := F.exists_not_kill_pencil hloc hg' hs k (by positivity) hw vne
  have hp := k.pairPK X.E hs.mem hg'
  exact hj (hd.kill hp he ((hk.dspec hloc hs.toValid (hd.sec hp)).thin hv) j)

end OAI.NumberTheory.BSD.C15.Search
