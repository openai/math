module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.UpgradeAPI
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import Mathlib.Tactic.Linarith

/-!
# Trials for price extension

We use a **one-sided** mixed condition
and a bound controlling variations around mixed edges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

/-- Contribution of the right factor to an edge.
`r`, `r'` are ranks in the left factor. -/
def Initial.share (I : Initial S W) (y : S.sym B) (q : W.pred B) (r r' : ℝ) : ℝ :=
  r * (I.P.degree y).total + (r' - r) * (I.P.degree y q).toReal

/-- Trial of tolerance ε (slope tolerance on the neutral labels).
We use approximate trials to construct exact trials (ε = 0). -/
structure Run (I : Initial S W) (ε : ℝ) where
  /-- Wire system. -/
  V : WireSys C
  complete : V.Complete
  /-- The old system embeds. -/
  e : W.Emb V
  /-- Against old cuts all discrepancies are zero. -/
  even {A : C} (p : W.pred A) : V.EvenCut (e p)
  /-- Degrees. -/
  D {A : C} : S.sym A → Degree (V.pred A)
  total {A : C} (x : S.sym A) : (D x).total = (I.P.degree x).total
  D_match {A B : C} {x : S.sym A} {y : S.sym B} {i : IsoA A B} (h : S.Match i x y)
      (p : V.pred A) : D y (V.map i.hom p) = D x p
  D_prod {A B : C} (x : S.sym A) (y : S.sym B) (p : V.pred A) (q : V.pred B) :
    D (S.sum x y) (V.prod p q) = D x p + D y q
  /-- One-sided grid rule: lower bound on mixed edges. -/
  mixed {A B : C} (x : S.sym A) (y : S.sym B) {p p' : V.pred A} {q : W.pred B}
      (h : p ≤ p') (hp : D x p ≠ ⊥) (hp' : D x p' ≠ ⊥) (hq : I.P.Rational q) :
    ↑((W.mass B - rk q) * (D x p).toReal + rk q * (D x p').toReal +
      I.share y q (rk p) (rk p')) ≤ D (S.tensor x y) (V.ten.edge p p' (e q))
  /-- Bound on variations in terms of distance to mixed edges (the
  variation is prescribed on the edge). -/
  variation {A B : C} (x : S.sym A) (y z : S.sym B) {p p' : V.pred A} {q : W.pred B}
      (h : p ≤ p') (hp : D x p ≠ ⊥) (hp' : D x p' ≠ ⊥) (hq : I.P.Rational q)
      (j : V.pred (A ⊗ₒ B)) :
    D (S.tensor x z) j ≤ D (S.tensor x y) j +
      ↑(I.share z q (rk p) (rk p') - I.share y q (rk p) (rk p') +
        I.K y z * dist j (V.ten.edge p p' (e q)))
  /-- ε tolerance: slopes on neutral labels in [-ε, ε]. -/
  narrow {A : C} {x : S.sym A} (hx : I.N x) (p : V.pred A) :
    D x p ≤ ↑(ε * rk p) ∧ D x p ≤ ↑(ε * (V.mass A - rk p))

attribute [instance] Run.complete

namespace Initial

variable (I)

theorem N_total {x : S.sym A} (hx : I.N x) : (I.P.degree x).total = 0 := by
  let := I.complete
  rw [Degree.total, (I.N_neutral hx).2]
  rfl

theorem rat_top : I.P.Rational (⊤ : W.pred A) := (I.P.degree _).top_ne_bot

theorem rat_bot : I.P.Rational (⊥ : W.pred A) := by
  simp [Pricing.Rational]

theorem share_same (x : S.sym A) (p : W.pred A) (r : ℝ) :
    I.share x p r r = r * (I.P.degree x).total := by
  rw [share, sub_self, zero_mul, add_zero]

theorem share_unit (x : S.sym A) (p : W.pred A) :
    I.share x p 0 1 = (I.P.degree x p).toReal := by
  rw [share, sub_zero, zero_mul, zero_add, one_mul]

/-- The old pricing gives an exact trial. -/
def start : Run I 0 where
  V := W
  complete := I.complete
  e := .id W
  even p := by let := I.independent; intro X q; exact W.rk_rect _ _
  D := I.P.degree
  total _ := rfl
  D_match := I.P.degree_match
  D_prod := I.P.degree_prod
  mixed x y _ _ _ h hp hp' hq :=
    (I.edge x y h ((I.P.rational_iff ..).mpr hp) ((I.P.rational_iff ..).mpr hp') hq).ge
  variation {A B} x y z p p' q h hp hp' hq j := by
    rw [WireSys.Emb.id_app]
    replace hp := (I.P.rational_iff ..).mpr hp
    replace hp' := (I.P.rational_iff ..).mpr hp'
    have he : I.P.Rational (W.ten.edge p p' q) := by
      rw [I.P.rational_iff (S.tensor x y), I.edge x y h hp hp' hq]
      exact EReal.coe_ne_bot _
    by_cases hj : I.P.degree (S.tensor x z) j = ⊥
    · exact hj.le.trans bot_le
    replace hj := (I.P.rational_iff ..).mpr hj
    rw [← EReal.coe_toReal ((I.P.degree (S.tensor x z)).ne_top j) (hj.ne_bot _),
      ← EReal.coe_toReal ((I.P.degree (S.tensor x y)).ne_top j) (hj.ne_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have k := I.lip x y z hj he
    rw [I.edge x z h hp hp' hq, I.edge x y h hp hp' hq, EReal.toReal_coe, EReal.toReal_coe] at k
    unfold share
    linarith only [k]
  narrow hx p := by
    let := I.complete
    simpa using (I.N_neutral hx).1 p

end Initial

namespace Run

variable (T : Run I ε)

theorem mass_eq (A : C) : T.V.mass A = W.mass A := (T.e.mass_eq A).symm

theorem ok_bot (x : S.sym A) : T.D x ⊥ ≠ ⊥ := by simp

local notation "o" => S.base (tUnit C)

theorem D_unit (x : S.sym A) (p : T.V.pred A) :
    T.D (S.tensor o x) (T.V.ten.lcyl (tUnit C) p) = T.D x p := by
  rw [TensorPP.lcyl, T.D_match (S.match_tBraid x o),
    ← T.D_match (S.match_tRUnit x), T.V.ten.cyl_unit]

theorem dist_lcyl_unit (p q : T.V.pred A) :
    dist (T.V.ten.lcyl (tUnit C) p) (T.V.ten.lcyl (tUnit C) q) = dist p q := by
  rw [TensorPP.lcyl, TensorPP.lcyl, T.V.dist_map_hom,
    ← T.V.dist_map_hom (tRUnit A), T.V.ten.cyl_unit, T.V.ten.cyl_unit]

theorem lower (x : S.sym A) (q : W.pred A) : I.P.degree x q ≤ T.D x (T.e q) := by
  by_cases h : I.P.degree x q = ⊥
  · exact h.le.trans bot_le
  have k := T.mixed o x bot_le (T.ok_bot _) (T.D o).top_ne_bot ((I.P.rational_iff ..).mpr h)
  rw [Degree.bot, EReal.toReal_zero, ← Degree.total, T.total, I.total_unit, mul_zero, mul_zero,
    zero_add, zero_add, rk_bot, T.V.rk_top, T.V.mass_unit, I.share_unit,
    EReal.coe_toReal (Degree.ne_top _ _) h, TensorPP.edge_bot_left, TensorPP.top_rect,
    T.D_unit] at k
  exact k

theorem variation_self (x y : S.sym A) {q : W.pred A} (hq : I.P.Rational q)
    (p : T.V.pred A) :
    T.D y p ≤ T.D x p + ↑((I.P.degree y q).toReal - (I.P.degree x q).toReal +
      I.K x y * dist p (T.e q)) := by
  have k := T.variation o x y bot_le (T.ok_bot _) (T.D o).top_ne_bot hq
    (T.V.ten.lcyl (tUnit C) p)
  rw [T.D_unit, T.D_unit, rk_bot, T.V.rk_top, T.V.mass_unit, I.share_unit, I.share_unit,
    TensorPP.edge_bot_left, TensorPP.top_rect, T.dist_lcyl_unit] at k
  exact k

theorem variation_bot (x y : S.sym A) (p : T.V.pred A) :
    T.D y p ≤ T.D x p + ↑(I.K x y * rk p) := by
  have k := T.variation_self x y I.rat_bot p
  rw [Degree.bot, Degree.bot, sub_self, zero_add, T.e.app_bot,
    dist_comm, dist_eq_rdist, rdist_of_le bot_le, rk_bot, sub_zero] at k
  exact k

theorem variation_top (x y : S.sym A) (p : T.V.pred A) :
    T.D y p ≤ T.D x p + ↑((T.D y).total - (T.D x).total + I.K x y * (T.V.mass A - rk p)) := by
  have k := T.variation_self x y I.rat_top p
  rw [T.e.app_top, dist_eq_rdist, rdist_of_le le_top] at k
  rw [T.total, T.total]
  exact k

theorem bounds {x : S.sym A} (hx : I.N x) (y : S.sym A) (p : T.V.pred A) :
    T.D y p ≤ ↑((ε + I.K x y) * rk p) ∧
      T.D y p ≤ ↑((T.D y).total + (ε + I.K x y) * (T.V.mass A - rk p)) := by
  constructor
  · refine (T.variation_bot x y p).trans ?_
    rw [add_mul, EReal.coe_add]
    exact add_le_add (T.narrow hx p).1 le_rfl
  · refine (T.variation_top x y p).trans ?_
    refine (add_le_add (T.narrow hx p).2 le_rfl).trans ?_
    rw [← EReal.coe_add, T.total x, I.N_total hx, EReal.coe_le_coe_iff]
    linarith

theorem cyl (x : S.sym A) (y : S.sym B) {p : T.V.pred A} (hp : T.D x p ≠ ⊥) :
    ↑((T.D x p).toReal * T.V.mass B + (T.D y).total * rk p) ≤
      T.D (S.tensor x y) (T.V.ten.cyl B p) := by
  have k := T.mixed x y le_rfl hp hp I.rat_top
  rw [TensorPP.edge_self, W.rk_top, sub_self, zero_mul, zero_add, I.share_same] at k
  rw [T.total, T.mass_eq, mul_comm _ (W.mass B), mul_comm _ (rk p)]
  exact k

/-- Pricing associated to a trial. -/
def price : Pricing S T.V where
  degree := T.D
  same_rat x y p h bad := by
    have k := T.variation_bot y x p
    rw [bad, EReal.bot_add] at k
    exact h (bot_unique k)
  degree_prod := T.D_prod
  degree_match := T.D_match
  le_cyl x y p hp := by
    have k := T.cyl x y hp
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal ((T.D x).ne_top _) hp,
      Degree.coe_total] at k
    exact k

theorem old_ne {p : W.pred A} (hp : I.P.Rational p) (x : S.sym A) : T.D x (T.e p) ≠ ⊥ :=
  ((bot_lt_iff_ne_bot.mpr (hp.ne_bot x)).trans_le (T.lower x p)).ne'

theorem old_rat {p : W.pred A} (hp : I.P.Rational p) : T.price.Rational (T.e p) :=
  T.old_ne hp _

theorem change (x y : S.sym A) {p : W.pred A} (hp : I.P.Rational p) :
    (T.D y (T.e p)).toReal - (T.D x (T.e p)).toReal =
      (I.P.degree y p).toReal - (I.P.degree x p).toReal := by
  have step (a b : S.sym A) :
      (T.D b (T.e p)).toReal ≤ (T.D a (T.e p)).toReal +
        ((I.P.degree b p).toReal - (I.P.degree a p).toReal) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal ((T.D a).ne_top _) (T.old_ne hp a),
      EReal.coe_toReal ((T.D b).ne_top _) (T.old_ne hp b)]
    simpa only [dist_self, mul_zero, add_zero] using T.variation_self a b hp (T.e p)
  linarith only [step x y, step y x]

theorem neutral (T : Run I 0) {x : S.sym A} (hx : I.N x) : (T.D x).Neutral := by
  constructor
  · intro p
    simpa only [zero_mul, EReal.coe_zero] using (T.narrow hx p).1
  · rw [← Degree.coe_total, T.total, I.N_total hx, EReal.coe_zero]

theorem improves (T : Run I 0) : Improves I T.price T.e where
  total := T.total
  lower := T.lower
  change := T.change
  neutral := T.neutral

end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
