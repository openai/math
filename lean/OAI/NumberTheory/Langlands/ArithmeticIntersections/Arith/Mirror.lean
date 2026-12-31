module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profit
import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Comparing unrestricted and retained prices

For exact descent (Paper 1 cylinder descent + Paper 2 O7).
We compare a degree model to a larger "panel" of cuts.
It need not be literally a sublattice and restriction: rather, we
have a rank/degree-exact embedding into the larger panel. If profits
for every bonus tilt by old references are not increased, slope laws
and HN prefixes then translate exactly, and rational density on the
larger panel implies density downstairs. For this last claim it is
important that tilts by *all* downstairs cuts are allowed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped NNReal

variable {L M N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] [CompleteLattice N] [Ranked N] [CutOK N]

/-- Isometric, degree-exact embedding. -/
structure Panel (D : Degree L) (E : Degree M) where
  emb : RankHom L M
  scale : emb.scale = 1
  cost : ∀ x, E (emb x) = D x

namespace Panel

variable {D : Degree L} {E : Degree M} {F : Degree N}

def trans (P : Panel D E) (Q : Panel E F) : Panel D F where
  emb := Q.emb.comp P.emb
  scale := by rw [RankHom.comp_scale, Q.scale, P.scale, one_mul]
  cost x := by rw [RankHom.comp_apply, Q.cost, P.cost]

variable (P : Panel D E)

omit [CutOK L] [CutOK M] in
theorem rank (x : L) : rk (P.emb x) = rk x := by rw [P.emb.rk_apply, P.scale, one_mul]

omit [CutOK L] [CutOK M] in
theorem net (t : ℝ) (x : L) : E.net t (P.emb x) = D.net t x := by
  rw [Degree.net, Degree.net, P.cost, P.rank]

def tilt (J : CutTilt L) : Panel (D + J.degree) (E + (J.refMap P.emb).degree) where
  emb := P.emb
  scale := P.scale
  cost x := by
    have h := J.bonus_refMap_eq P.emb x (P.emb x)
      (fun z _ => by beta_reduce; rw [← map_inf, P.rank])
    simp only [Degree.add_apply, P.cost, CutTilt.degree_apply, h]

include P in
theorem profit_le : D.profit ≤ E.profit :=
  fun t => D.profit_le fun x => by rw [← P.net]; exact E.net_le_profit _ _

/-- No new tilted profit (even irrational references). -/
def Sharp : Prop := ∀ J : CutTilt L, (E + (J.refMap P.emb).degree).profit = (D + J.degree).profit

theorem sharp_of_retains (h : ∀ (J : CutTilt L) t,
    (E + (J.refMap P.emb).degree).hn.ge t ∈ Set.range P.emb) :
    P.Sharp := by
  intro J
  refine le_antisymm (fun t => EReal.coe_le_coe_iff.mp ?_) (P.tilt J).profit_le
  obtain ⟨x,hx⟩ := h J t
  rw [← Degree.net_hn_ge, ←hx]
  exact ((P.tilt J).net t x).le.trans (Degree.net_le_profit ..)

theorem sharp_of_surj (h : Function.Surjective P.emb) : P.Sharp :=
  P.sharp_of_retains (fun _ _ => h _)

variable {P}

theorem Sharp.trans {Q : Panel E F} (h : P.Sharp) (k : Q.Sharp) : (P.trans Q).Sharp := by
  intro J
  change (F + (J.refMap (Q.emb ∘ P.emb)).degree).profit = _
  rw [CutTilt.refMap_comp, k _, h _]

private theorem Sharp.map_hn (h : P.Sharp) (J : CutTilt L) :
    P.emb.mapScore (D + J.degree).hn = (E + (J.refMap P.emb).degree).hn :=
  P.emb.mapScore_hn_of_le P.scale (fun _ => ((P.tilt J).cost _).ge) (h J).le

theorem Sharp.ge (h : P.Sharp) (J : CutTilt L) (t : ℝ) :
    P.emb ((D + J.degree).hn.ge t) = (E + (J.refMap P.emb).degree).hn.ge t := by
  rw [← h.map_hn, RankHom.ge_mapScore]

theorem Sharp.law (h : P.Sharp) (J : CutTilt L) :
    (E + (J.refMap P.emb).degree).hn.law = (D + J.degree).hn.law := by
  rw [← h.map_hn, RankHom.law_mapScore, P.scale, ENNReal.ofReal_one, one_smul]

private theorem tilt_one (D : Degree L) (p x : L) (t : ℝ≥0) :
    (D + CutTilt.degree [(2*t,p)]).net t x =
      D x + ↑((t:ℝ) * rk p - t * rdist p x) := by
  rw [Degree.net, Degree.add_apply, CutTilt.degree_apply, sub_eq_add_neg,
      add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  rw [CutTilt.bonus_cons, CutTilt.bonus_nil, rdist, gap, gap, inf_comm p x]
  congr 2
  push_cast
  ring

/-- Retention via possibly-irrational tilts: penalize distance to
a prescribed old cut, competing upstairs with sufficiently close
rational cuts. -/
theorem Sharp.dense [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M]
    (h : P.Sharp) (hE : Dense {x | E x ≠ ⊥}) : Dense {x | D x ≠ ⊥} := by
  refine Metric.dense_iff.mpr (fun p ε hε => ?_)
  obtain ⟨z,hz,hd⟩ := hE.exists_dist_lt (P.emb p) hε
  rw [dist_eq_rdist] at hd
  obtain ⟨c,hc⟩ := D.bounded
  let a := (E z).toReal
  obtain ⟨b,hb⟩ := exists_gt (max 0 ((c-a) / (ε - rdist (P.emb p) z)))
  let t : ℝ≥0 := ⟨b,(lt_of_le_of_lt (le_max_left ..) hb).le⟩
  have ht : c - a < (t:ℝ) * (ε - rdist (P.emb p) z) :=
    (div_lt_iff₀ (sub_pos.mpr hd)).mp (lt_of_le_of_lt (le_max_right ..) hb)
  let J : CutTilt L := [(2*t,p)]
  let x := (D + J.degree).hn.ge t
  refine ⟨x, ?_, fun hbot => ?_⟩
  · have e : (D + J.degree).net t x = (D + J.degree).profit t :=
      Degree.net_hn_ge ..
    have s := (E + (J.refMap P.emb).degree).net_le_profit t z
    rw [h J, ←e, tilt_one] at s
    have s' := s.trans (add_le_add_left (hc x) _)
    change (E + CutTilt.degree [(2*t,P.emb p)]).net t z ≤ _ at s'
    have ea : (a:EReal) = E z := EReal.coe_toReal (E.ne_top _) hz
    rw [tilt_one, P.rank, ←ea, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at s'
    rw [Metric.mem_ball, dist_comm, dist_eq_rdist]
    by_contra! hdist
    linarith only [s', ht, mul_le_mul_of_nonneg_left hdist (show 0 ≤ (t:ℝ) from t.2)]
  · apply (D + J.degree).hn_ge_ne_bot t
    rw [Degree.add_apply, hbot, EReal.bot_add]

end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

/-!
## Two-panel criterion for full pricing

For cut/form descent. If a given wire pricing can be modeled, one pair
of symbols at a time (together with their product), in a larger system
with tilt convolution, and if there are no profit gains for the
individual factors (with reference bonuses), it is full.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open Elim MeasureTheory
open scoped Ac

/-- Internal input for the mirror lemmas: separate cylinder tilt
convolution, and special consequences for a neutral spectator. -/
class Input (R : Arith) [Coherent R] : Prop where
  law (A B : R.Bundle) (J : CutTilt A.Cut) (K : CutTilt B.Cut) :
    ((A.tensor B).degree + CutTilt.degree
      (J.refMap (tRight B.gen).sub ++ K.refMap (tLeft A.gen).sub)).hn.law =
    (A.degree + J.degree).hn.law ∗ (B.degree + K.degree).hn.law
  cost (A B : R.Bundle) (h : B.Neutral) (one : B.rank = 1) (x : A.Cut) :
    (A.tensor B).d ((tRight B.gen).sub x) = A.d x
  profit (A B : R.Bundle) (h : B.Neutral) (one : B.rank = 1) (J : CutTilt A.Cut) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree).profit =
    (A.degree + J.degree).profit

variable {C : Ac} [Tensor C] {S : Symbols C} {W : WireSys C} [W.Complete]
  (P : Pricing S W)

/-- Model on one pair of factors, preserving cylinders in the product. -/
structure Pair (R : Arith) [Coherent R] {X Y : C} (x : S.sym X) (y : S.sym Y) where
  A : R.Bundle
  B : R.Bundle
  left : Panel (P.degree x) A.degree
  right : Panel (P.degree y) B.degree
  prod : Panel (P.degree (S.tensor x y)) (A.tensor B).degree
  sharpL : left.Sharp
  sharpR : right.Sharp
  sqL (p) : prod.emb (W.ten.cyl Y p) = (tRight B.gen).sub (left.emb p)
  sqR (q) : prod.emb (W.ten.lcyl X q) = (tLeft A.gen).sub (right.emb q)

variable {P} {R : Arith} [Coherent R] {X Y : C} {x : S.sym X} {y : S.sym Y}
  (T : Pair P R x y)

include T in
theorem Pair.rect (p : W.pred X) (q : W.pred Y) :
    rk (W.ten.rect p q) = rk p * rk q := by
  rw [← T.prod.rank, TensorPP.rect, map_inf, T.sqL, T.sqR, Sb.rk_cyl_inf, T.left.rank, T.right.rank]

include T in
theorem Pair.dense [IsDense R] : Dense {p : W.pred X | P.Rational p} := by
  simp_rw [P.rational_iff x]
  apply T.sharpL.dense
  simp_rw [Bundle.degree_apply, Bundle.d_ne_bot]
  exact T.A.dense

variable [Input R]

include T in
theorem Pair.upper (J : CutTilt (W.pred X)) (K : CutTilt (W.pred Y)) :
    P.Upper x y J K := by
  intro t
  let H : CutTilt (W.pred (X ⊗ₒ Y)) :=
    J.refMap (W.ten.cyl Y) ++ K.refMap (W.ten.lcyl X)
  have ref : H.refMap T.prod.emb =
      (J.refMap T.left.emb).refMap (tRight T.B.gen).sub ++
      (K.refMap T.right.emb).refMap (tLeft T.A.gen).sub := by
    simp only [H, CutTilt.refMap_append, ← CutTilt.refMap_comp, Function.comp_def, T.sqL, T.sqR]
  refine le_trans ((T.prod.tilt H).profit_le t) ?_
  rw [Degree.profit_eq_callPayoff, ref, Input.law, T.sharpL.law, T.sharpR.law]

theorem full [IsDense R] (pairs : ∀ {X Y} (x : S.sym X) (y : S.sym Y), Nonempty (Pair P R x y)) :
    P.Full where
  independent := ⟨fun {X Y} => (pairs (S.base X) (S.base Y)).some.rect⟩
  denseRat X := (pairs (S.base X) (S.base X)).some.dense
  upper x y J K _ _ := (pairs x y).some.upper J K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

/-!
## Replica retention

Key reason for extremal slope prefixes as opposed to arbitrary
optimizers: prefixes agree along *both* sharp embeddings into the
double, hence remain in the equalizer sublattice. A double here
will be a wire with a second copy of the spectator.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
open scoped Ac

namespace Panel
variable {L M N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] [CompleteLattice N] [Ranked N] [CutOK N]
variable {D : Degree L} {E : Degree M} {F : Degree N}

theorem sharp_of_eq (P : Panel D E) {a b : Panel E F} (ha : a.Sharp) (hb : b.Sharp)
    (eqn : ∀ y, y ∈ Set.range P.emb ↔ a.emb y = b.emb y) :
    P.Sharp := by
  apply P.sharp_of_retains
  intro J t
  rw [eqn, ha.ge, hb.ge, ← CutTilt.refMap_comp, ← CutTilt.refMap_comp]
  have eqf : a.emb ∘ P.emb = b.emb ∘ P.emb :=
    funext fun x => (eqn _).mp ⟨x,rfl⟩
  rw [eqf]

end Panel

variable {R : Arith} [Coherent R]

def via {A B : R.Bundle} (e : IsoA A.gen B.gen) (h : A.form.reframe e = B.form) :
    Panel A.degree B.degree where
  emb := e.rankHom
  scale := rfl
  cost x := by
    change B.d (e.hom.push x) = A.d x
    rw [← A.d_form, ← B.d_form, ← h, Form.d_reframe_push]

theorem sharp_via {A B : R.Bundle} (e : IsoA A.gen B.gen) (h : A.form.reframe e = B.form) :
    (via e h).Sharp :=
  (via e h).sharp_of_surj e.sub.surjective

variable [Input R] {H : R.Bundle}

def pad (A : R.Bundle) (h : H.Neutral) (one : H.rank = 1) :
    Panel A.degree (A.tensor H).degree where
  emb := (Sb.pair A.gen H.gen).leftHom
  scale := by rw [IndepPair.leftHom_scale, Sb.rk_top]; exact one
  cost := Input.cost A H h one

theorem sharp_pad (A : R.Bundle) (h : H.Neutral) (one : H.rank = 1) :
    (pad A h one).Sharp :=
  Input.profit A H h one

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
