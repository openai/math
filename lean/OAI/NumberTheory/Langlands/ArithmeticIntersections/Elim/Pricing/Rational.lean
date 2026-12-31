module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.WireSys.Sub
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Rational cuts form a subsystem

The key step for predicate closure is a shear: if p,q are rational,
so is the block cut p×q, and so its image by the shear associated to
an arrow. Their meet and join are again block cuts, whose components
must be rational too. This supplies direct and inverse images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

open scoped Ac

variable {C : Ac} [Tensor C] {S : Symbols C} {W : WireSys C} {A B : C}
variable (P : Pricing S W)

@[simp] theorem rational_top : P.Rational (⊤ : W.pred A) :=
  (P.degree (S.base A)).top_ne_bot

@[simp] theorem rational_bot : P.Rational (⊥ : W.pred A) :=
  (P.degree (S.base A)).bot_ne_bot

@[simp] theorem rational_prod (p : W.pred A) (q : W.pred B) :
    P.Rational (W.prod p q) ↔ P.Rational p ∧ P.Rational q := by
  rw [P.rational_iff (S.sum (S.base A) (S.base B)) (W.prod p q), P.degree_prod,
    EReal.add_ne_bot_iff]
  rfl

theorem rational_iso (e : IsoA A B) (p : W.pred A) :
    P.Rational (W.map e.hom p) ↔ P.Rational p := by
  rw [Rational, P.degree_match (S.match_base e)]
  rfl

theorem le_lcyl (x : S.sym A) (y : S.sym B) (q : W.pred B) (h : P.degree y q ≠ ⊥) :
    P.degree y q * ↑(W.mass A) + P.degree x ⊤ * ↑(rk q) ≤
      P.degree (S.tensor x y) (W.ten.lcyl A q) := by
  rw [TensorPP.lcyl, P.degree_match (S.match_tBraid y x)]
  exact P.le_cyl _ _ _ h

namespace Rational

variable {P} {p p' : W.pred A} {q : W.pred B}

theorem inf (hp : P.Rational p) (hp' : P.Rational p') :
    P.Rational (p ⊓ p') :=
  ((P.degree _).finite_sup_inf hp hp').2

theorem sup (hp : P.Rational p) (hp' : P.Rational p') :
    P.Rational (p ⊔ p') :=
  ((P.degree _).finite_sup_inf hp hp').1

theorem prod (hp : P.Rational p) (hq : P.Rational q) :
    P.Rational (W.prod p q) :=
  (P.rational_prod p q).2 ⟨hp, hq⟩

theorem map (hp : P.Rational p) (f : Mor A B) :
    P.Rational (W.map f p) := by
  have h := hp.prod P.rational_bot (B := B)
  have h' := h.sup ((P.rational_iso (bip.shear f) _).2 h)
  rw [W.toPP.prod_sup_shear, bot_sup_eq, P.rational_prod] at h'
  exact h'.2

theorem pre (hq : P.Rational q) (f : Mor A B) :
    P.Rational (W.pre f q) := by
  have h := (P.rational_top (A := A)).prod hq
  have h' := h.inf ((P.rational_iso (bip.shear f) _).2 h)
  rw [W.toPP.prod_inf_shear, top_inf_eq, P.rational_prod] at h'
  exact h'.1

theorem cyl (hp : P.Rational p) (B : C) :
    P.Rational (W.ten.cyl B p) := by
  let x := S.base A
  let y := S.base B
  rw [P.rational_iff (S.tensor x y), ← bot_lt_iff_ne_bot]
  refine lt_of_lt_of_le ?_ (P.le_cyl x y p hp)
  rw [← (P.degree x).coe_of_ne_bot hp, ← (P.degree y).coe_total,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.bot_lt_coe _

theorem lcyl (hq : P.Rational q) (A : C) :
    P.Rational (W.ten.lcyl A q) :=
  (hq.cyl A).map _

theorem rect (hp : P.Rational p) (hq : P.Rational q) :
    P.Rational (W.ten.rect p q) :=
  (hp.cyl B).inf (hq.lcyl A)

end Rational

/-- Subsystem of rational cuts. -/
def rational : W.Sub where
  mem := P.Rational
  top := P.rational_top
  bot := P.rational_bot
  inf := Rational.inf
  sup := Rational.sup
  map f _ hp := hp.map f
  pre f _ hp := hp.pre f
  cyl B _ _ hp := hp.cyl B

variable [W.Complete]

theorem rational_iff_tilt_ne_bot (x : S.sym A) (J : CutTilt (W.pred A)) (p : W.pred A) :
    P.Rational p ↔ P.tilt x J p ≠ ⊥ := by
  rw [tilt, Degree.add_apply, J.degree_apply, EReal.add_ne_bot_iff,
    and_iff_left (EReal.coe_ne_bot _)]
  exact P.rational_iff x p

theorem rational_hn_ge (x : S.sym A) (J : CutTilt (W.pred A)) (r : ℝ) :
    P.Rational ((P.tilt x J).hn.ge r) :=
  (P.rational_iff_tilt_ne_bot x J _).2 ((P.tilt x J).hn_ge_ne_bot r)

theorem rational_hn_gt (x : S.sym A) (J : CutTilt (W.pred A)) (r : ℝ) :
    P.Rational ((P.tilt x J).hn.gt r) :=
  (P.rational_iff_tilt_ne_bot x J _).2 ((P.tilt x J).hn_gt_ne_bot r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
