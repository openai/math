module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.Pulse.Condition
public import OAI.NumberTheory.Langlands.Slab
public import OAI.NumberTheory.Langlands.Score.ExtLevel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The budget across slope bins

We use the reserve as in the elimination criterion: for a cut in a
product wire, at each upper piece of the slope filtration, take the
tilted degree minus pairing, of the intersection with this piece.
On a slope bin, the reserve difference is our budget that the degree
in a conditioned trial needs to match.

For narrow bins (width at most ε), we have a conditioned trial
meeting a budget that allows error ε per unit of graded rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

namespace Run.Pulse

variable {T : Run I 0} (a : T.Pulse A)

def f (r : EReal) : T.V.pred A := a.degree.hn.geE r

def part (z : T.V.pred (A ⊗ₒ B)) (r : EReal) := z ⊓ T.V.ten.cyl B (a.f r)

def mass (s : Slab) : ℝ := s.diff fun r => rk (a.f r)

def share (z : T.V.pred (A ⊗ₒ B)) (s : Slab) : ℝ :=
  s.diff fun r => rk (a.part z r)

def layer (z : T.V.pred (A ⊗ₒ B)) (t : ℝ) : ℝ :=
  rk (a.part z t) - if t < 0 then rk z else 0

def pair (z : T.V.pred (A ⊗ₒ B)) : ℝ := ∫ t : ℝ, a.layer z t

def reserve (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) (r : EReal) : ℝ :=
  (a.up y (a.part z r)).toReal - a.pair (a.part z r)

theorem anti : Antitone a.f := a.degree.hn.geE_antitone

theorem part_anti (z : T.V.pred (A ⊗ₒ B)) : Antitone (a.part z) :=
  fun _ _ h => inf_le_inf_left _ (T.V.ten.cyl_mono _ (a.anti h))

theorem mass_nonneg (s : Slab) : 0 ≤ a.mass s :=
  sub_nonneg.mpr (rk_mono (a.anti s.le))

theorem share_nonneg (z : T.V.pred (A ⊗ₒ B)) (s : Slab) : 0 ≤ a.share z s :=
  sub_nonneg.mpr (rk_mono (a.part_anti z s.le))

theorem total (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) :
    Slab.whole.diff (a.reserve y z) = (a.up y z).toReal - a.pair z := by
  have h : a.pair (⊥ : T.V.pred (A ⊗ₒ B)) = 0 := by simp [pair, layer, part]
  simp [Slab.diff, reserve, part, f, h]

theorem mass_zero_iff (s : Slab) :
    a.mass s = 0 ↔ a.f s.a = a.f s.b := by
  rw [mass, Slab.diff, sub_eq_zero]
  exact ⟨fun h => (eq_of_le_of_rk_ge (a.anti s.le) h.le).symm, congrArg _⟩

theorem reserve_zero {s : Slab} (h : a.mass s = 0) (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) :
    s.diff (a.reserve y z) = 0 := by
  simp [Slab.diff, reserve, part, (a.mass_zero_iff s).mp h]

theorem share_zero {s : Slab} (h : a.mass s = 0) (z : T.V.pred (A ⊗ₒ B)) :
    a.share z s = 0 := by
  simp [share, Slab.diff, part, (a.mass_zero_iff s).mp h]

-- Slopes bounded

private theorem bonus_bound (J : CutTilt (T.V.pred A)) :
    ∃ c : ℝ, ∀ p, J.bonus p ≤ c * rk p := by
  induction J with
  | nil => exact ⟨0, by simp⟩
  | cons j J ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨j.1 + c, fun p => ?_⟩
    rw [CutTilt.bonus_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (rk_mono inf_le_left) j.1.2) (h p)

private theorem slope_bound : ∃ u v : ℝ, a.degree.hn.InRange u v := by
  obtain ⟨x, hx⟩ := I.N_exists A
  obtain ⟨c, hc⟩ := bonus_bound a.tilt
  refine ⟨-(0 + I.K x a.label), 0 + I.K x a.label + c, ?_⟩
  constructor
  · rw [Degree.constant_le_hn_iff]
    intro p
    change (T.D a.label + a.tilt.degree) p ≤
      ↑((T.D a.label + a.tilt.degree).total - _)
    rw [Degree.total_add, CutTilt.total_degree, Degree.add_apply, CutTilt.degree_apply,
      T.V.rk_top, neg_mul, sub_neg_eq_add, add_right_comm (T.D a.label).total,
      EReal.coe_add]
    exact add_le_add (T.bounds hx _ _).2 (EReal.coe_le_coe_iff.mpr (a.tilt.bonus_mono le_top))
  · rw [Degree.hn_le_constant_iff]
    intro p
    change (T.D a.label + a.tilt.degree) p ≤ _
    rw [Degree.add_apply, CutTilt.degree_apply, add_mul, EReal.coe_add]
    exact add_le_add (T.bounds hx _ _).1 (EReal.coe_le_coe_iff.mpr (hc p))

private theorem ends : ∃ K : ℝ, 0 < K ∧ a.f ↑(-K) = ⊤ ∧ a.f ↑K = ⊥ := by
  obtain ⟨u, v, l, r⟩ := a.slope_bound
  let k := |u| + |v| + 1
  have h : 0 < k ∧ -k ≤ u ∧ v < k := by
    unfold k
    constructor
    · linarith [abs_nonneg u, abs_nonneg v]
    constructor
    · linarith [neg_abs_le u, abs_nonneg v]
    · linarith [le_abs_self v, abs_nonneg u]
  refine ⟨k, h.1, top_unique ?_, bot_unique ?_⟩
  · rw [f, Score.geE_coe]
    simpa [h.2.1] using l (-k)
  · rw [f, Score.geE_coe]
    simpa [h.2.2.not_ge] using r k

theorem outer : ∃ K : ℝ, ∀ s : Slab, s.Outer K → a.mass s = 0 := by
  obtain ⟨K, _, l, r⟩ := a.ends
  refine ⟨K, fun s hs => (a.mass_zero_iff _).mpr (le_antisymm ?_ (a.anti s.le))⟩
  rcases hs with h | h
  · exact le_top.trans (l.ge.trans (a.anti h))
  · exact (a.anti h).trans (r.le.trans bot_le)

-- Pairing inequalities

open MeasureTheory Set

private theorem integrable (z : T.V.pred (A ⊗ₒ B)) : Integrable (a.layer z) := by
  obtain ⟨K, pos, l, r⟩ := a.ends
  let s := Icc (-K) K
  have h₁ : Antitone (fun t : ℝ => rk (a.part z t)) :=
    fun _ _ h => rk_mono (a.part_anti z (EReal.coe_le_coe_iff.mpr h))
  have h₂ : Antitone (fun t : ℝ => if t < 0 then rk z else 0) := by
    intro x y h
    dsimp only
    by_cases hy : y < 0
    · simp only [hy, h.trans_lt hy, ↓reduceIte, le_refl]
    · rw [ite_eq_right hy]
      split
      · exact rk_nonneg z
      · exact le_rfl
  have e : s.indicator (a.layer z) = a.layer z := by
    ext t
    by_cases h : t ∈ s
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h, layer, part]
    rcases le_total t (-K) with ht | ht
    · have e : a.f t = ⊤ := top_unique (l.ge.trans (a.anti (EReal.coe_le_coe_iff.mpr ht)))
      rw [e, TensorPP.cyl_top, inf_top_eq, ite_eq_left (by linarith), sub_self]
    · have ht' : K < t := lt_of_not_ge (fun k => h ⟨ht, k⟩)
      have e : a.f t = ⊥ := bot_unique ((a.anti (EReal.coe_le_coe_iff.mpr ht'.le)).trans r.le)
      simp [e, (pos.trans ht').not_gt]
  rw [← e, integrable_indicator_iff measurableSet_Icc]
  exact (h₁.antitoneOn s |>.integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn s).integrableOn_isCompact isCompact_Icc)

private def rect (w u t : ℝ) : ℝ :=
  (if t < u then w else 0) - if t < 0 then w else 0

private theorem rect_integral (w u : ℝ) :
    Integrable (rect w u) ∧ ∫ t, rect w u t = u * w := by
  let b := min 0 u
  let g (v : ℝ) := (Ico b v).indicator fun _ => w
  have hi (v : ℝ) : Integrable (g v) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrable_const _)
  have e : rect w u = fun t => g u t - g 0 t := by
    ext t
    rcases le_or_gt b t with h | h
    · simp [rect, g, indicator, h]
    · simp [rect, g, h.not_ge, h.trans_le (min_le_left ..),
        h.trans_le (min_le_right ..)]
  have ev (v : ℝ) (hv : b ≤ v) : ∫ t, g v t = (v - b) * w := by
    unfold g
    rw [integral_indicator measurableSet_Ico,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hv)]
  rw [e, integral_sub (hi _) (hi _), ev u (min_le_right ..), ev 0 (min_le_left ..)]
  exact ⟨(hi _).sub (hi _), by ring⟩

private theorem pair_sub {p q : T.V.pred (A ⊗ₒ B)} (h : q ≤ p) (u : ℝ)
    (hp : p ≤ T.V.ten.cyl B (a.f u)) :
    u * (rk p - rk q) ≤ a.pair p - a.pair q := by
  obtain ⟨hi, e⟩ := rect_integral (rk p - rk q) u
  rw [← e, pair, pair, ← integral_sub (a.integrable p) (a.integrable q)]
  refine integral_mono hi ((a.integrable p).sub (a.integrable q)) (fun t => ?_)
  dsimp only [rect, layer, part]
  rw [sub_sub_sub_comm]
  apply sub_le_sub
  · split
    next ht =>
      have le := hp.trans (T.V.ten.cyl_mono _ (a.anti (EReal.coe_le_coe_iff.mpr ht.le)))
      rw [inf_eq_left.mpr le, inf_eq_left.mpr (h.trans le)]
    next => exact sub_nonneg.mpr (rk_mono (inf_le_inf_right _ h))
  · split
    · exact le_rfl
    · rw [sub_zero]

/-- A conditioned trial, with error ε allowed per unit graded rank. -/
structure Ticket (s : Slab) (ε : ℝ) where
  U : Run I ε
  cut {B : C} : T.V.pred (A ⊗ₒ B) → U.V.pred B
  mono {B : C} : Monotone (cut (B := B))
  old {B : C} (q : W.pred B) : cut (T.V.ten.lcyl A (T.e q)) = U.e q
  pre {B Z : C} (g : Mor Z B) (p : T.V.pred B) :
    cut (T.V.ten.lcyl A (T.V.pre g p)) ≤ U.V.pre g (cut (T.V.ten.lcyl A p))
  cyl {B : C} (Z : C) (p : T.V.pred B) :
    cut (T.V.ten.lcyl A (T.V.ten.cyl Z p)) = U.V.ten.cyl Z (cut (T.V.ten.lcyl A p))
  rank {B : C} (z : T.V.pred (A ⊗ₒ B)) :
    a.mass s * rk (cut z) = a.share z s
  pay {B : C} (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) (hz : T.price.Rational z) :
    U.D y (cut z) ≠ ⊥ ∧
    s.diff (a.reserve y z) - ε * a.share z s ≤ a.mass s * (U.D y (cut z)).toReal

private theorem short {u v : ℝ} (hu : a.Upper) (h : ↑u ≤ (v : EReal)) (hw : v ≤ u + ε)
    (hm : 0 < a.mass ⟨_, _, h⟩) : Nonempty (a.Ticket ⟨_, _, h⟩ ε) := by
  have lt : a.f v < a.f u :=
    lt_of_le_of_ne (a.anti h) (Ne.symm ((a.mass_zero_iff _).not.mp hm.ne'))
  let b : a.Band ε := {
    upper := hu
    c := ⟨_, _, lt⟩
    s := u
    t := v
    le := hw
    lo := a.degree.net_hn_ge v
    hi := a.degree.net_hn_ge u }
  refine ⟨{
    U := b.bin.run
    cut := b.bin.c.grade
    mono := fun h => b.bin.c.grade_mono h
    old := fun _ => rfl
    pre := b.bin.c.cast_pre_le
    cyl := b.bin.c.cast_cyl
    rank := b.bin.c.width_mul_rk_grade
    pay := ?_
  }⟩
  intro B y z hz
  obtain ⟨ok, k⟩ := b.pay y z hz
  refine ⟨ok, le_trans ?_ k⟩
  let p := a.part z u
  let q := a.part z v
  have le : q ≤ p := a.part_anti z h
  change ((a.up y p).toReal - a.pair p - ((a.up y q).toReal - a.pair q)) -
    ε * (rk p - rk q) ≤
    (a.up y p).toReal - (a.up y q).toReal - b.center * (rk p - rk q)
  linarith only [a.pair_sub le u inf_le_right,
    mul_le_mul_of_nonneg_right (b.le_t.trans hw) (sub_nonneg.mpr (rk_mono le))]

/-- Availability whenever the slope bin has positive mass. -/
def Covered (s : Slab) (ε : ℝ) : Prop :=
  0 < a.mass s → Nonempty (a.Ticket s ε)

theorem covered_narrow (hu : a.Upper) {s : Slab} (h : s.Narrow ε) :
    a.Covered s ε := by
  rcases s with ⟨l, r, le⟩
  obtain ⟨y, hl, hr⟩ := h
  change ↑y ≤ l at hl
  change r ≤ _ at hr
  have hne : l ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hl).ne'
  have hne' : r ≠ ⊤ := (hr.trans_lt (EReal.coe_lt_top _)).ne
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, ↑u = l :=
    ⟨_, EReal.coe_toReal ((le.trans_lt (lt_top_iff_ne_top.mpr hne')).ne) hne⟩
  obtain ⟨v, rfl⟩ : ∃ v : ℝ, ↑v = r :=
    ⟨_, EReal.coe_toReal hne' (((EReal.bot_lt_coe _).trans_le le).ne')⟩
  rw [EReal.coe_le_coe_iff] at hl hr
  exact a.short hu le (by linarith)

private def relabel {s t : Slab} (k : a.Ticket s ε)
    (hm : a.mass t = a.mass s) (hr : ∀ {B} (z : T.V.pred (A ⊗ₒ B)), a.share z t = a.share z s)
    (hd : ∀ {B} (y : S.sym B) z, t.diff (a.reserve y z) = s.diff (a.reserve y z)) :
    a.Ticket t ε :=
  { k with
    rank := fun z => by rw [hm, hr]; exact k.rank z
    pay := fun y z hz => by rw [hm, hr, hd]; exact k.pay y z hz }

theorem mass_concat (s t : Slab) (h) :
    a.mass (s.concat t h) = a.mass s + a.mass t := Slab.diff_concat ..

theorem share_concat (z : T.V.pred (A ⊗ₒ B)) (s t : Slab) (h) :
    a.share z (s.concat t h) = a.share z s + a.share z t := Slab.diff_concat ..

theorem covered_of_merge (hu : a.Upper) (hε : 0 < ε)
    (merge : ∀ (s t : Slab) (h : s.b = t.a), 0 < a.mass s → 0 < a.mass t →
      a.Ticket s ε → a.Ticket t ε → Nonempty (a.Ticket (s.concat t h) ε)) (s : Slab) :
    a.Covered s ε := by
  obtain ⟨K, k⟩ := a.outer
  induction s using Slab.induction_fine hε K with
  | small s h =>
    rcases h with h | h
    · exact a.covered_narrow hu h
    · intro hp; exact (hp.ne' (k s h)).elim
  | add s t h ih jh =>
    intro hp
    rw [a.mass_concat] at hp
    rcases (a.mass_nonneg s).eq_or_lt with hs | hs
    · rw [← hs, zero_add] at hp
      obtain ⟨j⟩ := jh hp
      refine ⟨a.relabel j ?_ (fun z => ?_) (fun y z => ?_)⟩
      · rw [mass_concat, ← hs, zero_add]
      · rw [share_concat, share_zero a hs.symm, zero_add]
      · rw [Slab.diff_concat, reserve_zero a hs.symm, zero_add]
    obtain ⟨i⟩ := ih hs
    rcases (a.mass_nonneg t).eq_or_lt with ht | ht
    · refine ⟨a.relabel i ?_ (fun z => ?_) (fun y z => ?_)⟩
      · rw [mass_concat, ← ht, add_zero]
      · rw [share_concat, share_zero a ht.symm, add_zero]
      · rw [Slab.diff_concat, reserve_zero a ht.symm, add_zero]
    obtain ⟨j⟩ := jh ht
    exact merge s t h hs ht i j

end Run.Pulse
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
