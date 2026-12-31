module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run
import OAI.NumberTheory.Langlands.WireSys.CornerProd
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import Mathlib.Tactic.Linarith

/-!
# Changing the left degree by an offer

We check the one-sided grid and variation inequalities remain true on
making a tilt and centering (by any scalar multiple of rank), including
on the product via cylinders. This is used to get the axioms for
conditioned (subquotient) trials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

namespace Run

/-- Offer on one wire: label, tilt and centering scalar. -/
structure Offer (T : Run I ε) (A : C) where
  label : S.sym A
  tilt : CutTilt (T.V.pred A)
  center : ℝ

namespace Offer

variable {T : Run I ε} (a : T.Offer A)

/-- Offer on the product with another symbol. -/
def proj (y : S.sym B) : T.Offer (A ⊗ₒ B) where
  label := S.tensor a.label y
  tilt := a.tilt.refMap (T.V.ten.cyl B)
  center := a.center

/-- Modified degree. -/
def D : Degree (T.V.pred A) := T.D a.label + a.tilt.degree + .flat (-a.center)

/-- Tilt bonus minus centering charge. -/
def extra (p : T.V.pred A) : ℝ := a.tilt.bonus p + -a.center * rk p

theorem D_eq (p : T.V.pred A) : a.D p = T.D a.label p + ↑(a.extra p) := by
  rw [D, Degree.add_apply, Degree.add_apply, Degree.flat_apply, CutTilt.degree_apply,
    add_assoc, extra, EReal.coe_add]

theorem ok (p : T.V.pred A) : a.D p ≠ ⊥ ↔ T.D a.label p ≠ ⊥ := by
  rw [D_eq, EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot _)]

theorem D_real {p : T.V.pred A} (hp : a.D p ≠ ⊥) :
    (a.D p).toReal = (T.D a.label p).toReal + a.extra p := by
  rw [D_eq, ← EReal.coe_toReal ((T.D a.label).ne_top p) ((a.ok _).mp hp),
    ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]

theorem D_proj (y : S.sym B) (p : T.V.pred (A ⊗ₒ B)) :
    (a.proj y).D p = T.D (S.tensor a.label y) p + ↑((a.proj y).extra p) :=
  (a.proj y).D_eq p

section Grid

variable {p p' : T.V.pred A} (h : p ≤ p') (q : W.pred B)

include h

/-- Intersection rank bound for a left-cylinder tilt. -/
theorem inf_edge_le (j : T.V.pred A) :
    (W.mass B - rk q) * rk (p ⊓ j) + rk q * rk (p' ⊓ j) ≤
      rk (T.V.ten.edge p p' (T.e q) ⊓ T.V.ten.cyl B j) := by
  have le : T.V.ten.edge (p ⊓ j) (p' ⊓ j) (T.e q) ≤
      T.V.ten.edge p p' (T.e q) ⊓ T.V.ten.cyl B j :=
    le_inf
      (sup_le_sup (T.V.ten.rect_mono inf_le_left le_rfl) (T.V.ten.cyl_mono B inf_le_left))
      (sup_le (inf_le_left.trans (T.V.ten.cyl_mono B inf_le_right))
        (T.V.ten.cyl_mono B inf_le_right))
  refine le_trans ?_ (rk_mono le)
  rw [(@Run.even _ _ _ _ _ _ T B q).rk_edge (inf_le_inf_right j h), T.e.rk_app, T.mass_eq]
  linarith

theorem bonus_edge (J : CutTilt (T.V.pred A)) :
    (W.mass B - rk q) * J.bonus p + rk q * J.bonus p' ≤
      (J.refMap (T.V.ten.cyl B)).bonus (T.V.ten.edge p p' (T.e q)) := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons]
    have le := mul_le_mul_of_nonneg_left (inf_edge_le h q j.2) (show 0 ≤ (j.1 : ℝ) from j.1.2)
    linarith only [le, ih]

theorem extra_edge (y : S.sym B) :
    (W.mass B - rk q) * a.extra p + rk q * a.extra p' ≤
      (a.proj y).extra (T.V.ten.edge p p' (T.e q)) := by
  simp only [extra, proj, (@Run.even _ _ _ _ _ _ T B q).rk_edge h, T.e.rk_app, T.mass_eq]
  linarith only [bonus_edge h q a.tilt]

end Grid

theorem mixed (y : S.sym B) {p p' : T.V.pred A} {q : W.pred B}
    (h : p ≤ p') (hp : a.D p ≠ ⊥) (hp' : a.D p' ≠ ⊥) (hq : I.P.Rational q) :
    ↑((W.mass B - rk q) * (a.D p).toReal + rk q * (a.D p').toReal +
      I.share y q (rk p) (rk p')) ≤ (a.proj y).D (T.V.ten.edge p p' (T.e q)) := by
  have k := T.mixed a.label y h ((a.ok _).mp hp) ((a.ok _).mp hp') hq
  rw [D_proj, a.D_real hp, a.D_real hp']
  refine le_trans ?_ (add_le_add k le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [a.extra_edge h q y]

theorem variation (y z : S.sym B) {p p' : T.V.pred A} {q : W.pred B}
    (h : p ≤ p') (hp : a.D p ≠ ⊥) (hp' : a.D p' ≠ ⊥) (hq : I.P.Rational q)
    (j : T.V.pred (A ⊗ₒ B)) :
    (a.proj z).D j ≤ (a.proj y).D j +
      ↑(I.share z q (rk p) (rk p') - I.share y q (rk p) (rk p') +
        I.K y z * dist j (T.V.ten.edge p p' (T.e q))) := by
  rw [D_proj, D_proj, add_right_comm (T.D (S.tensor a.label y) j)]
  exact add_le_add (T.variation _ _ _ h ((a.ok _).mp hp) ((a.ok _).mp hp') hq j) le_rfl

theorem cyl (y : S.sym B) {p : T.V.pred A} (hp : a.D p ≠ ⊥) :
    ↑(W.mass B * (a.D p).toReal + rk p * (I.P.degree y).total) ≤
      (a.proj y).D (T.V.ten.cyl B p) := by
  have k := a.mixed y le_rfl hp hp I.rat_top
  rwa [TensorPP.edge_self, W.rk_top, sub_self, zero_mul, zero_add, I.share_same] at k

theorem variation_cyl (y z : S.sym B) {p : T.V.pred A} (hp : a.D p ≠ ⊥) :
    (a.proj z).D (T.V.ten.cyl B p) ≤ (a.proj y).D (T.V.ten.cyl B p) +
      ↑(rk p * (I.P.degree z).total - rk p * (I.P.degree y).total) := by
  have k := a.variation y z le_rfl hp hp I.rat_top (T.V.ten.cyl B p)
  rwa [TensorPP.edge_self, dist_self, mul_zero, add_zero, I.share_same, I.share_same] at k

-- Transport

variable {C' : C}

private theorem bonus_iso (i : IsoA A B) (J : CutTilt (T.V.pred A)) (p : T.V.pred A) :
    (J.refMap (T.V.map i.hom)).bonus (T.V.map i.hom p) = J.bonus p := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons, ih,
      ← T.V.map_hom_inf, T.V.rk_map_hom]

theorem D_match (b : T.Offer B) (i : IsoA A B) (h : S.Match i a.label b.label)
    (hc : b.center = a.center) (ht : b.tilt = a.tilt.refMap (T.V.map i.hom))
    (p : T.V.pred A) :
    b.D (T.V.map i.hom p) = a.D p := by
  rw [D_eq, D_eq, T.D_match h, extra, extra, ht, bonus_iso, hc, T.V.rk_map_hom]

theorem proj_match {y : S.sym B} {z : S.sym C'} {i : IsoA B C'} (h : S.Match i y z)
    (p : T.V.pred (A ⊗ₒ B)) :
    (a.proj z).D (T.V.map (A ◁ₐ i.hom) p) = (a.proj y).D p := by
  refine (a.proj y).D_match (a.proj z) ((.refl A : IsoA A A).tensor i)
    (S.match_tensor (S.match_refl _) h) rfl ?_ _
  simp only [proj, ← CutTilt.refMap_comp]
  exact congrArg a.tilt.refMap (funext fun j => (T.V.ten.cyl_iso i j).symm)

theorem proj_tensor (y : S.sym B) (z : S.sym C') (p : T.V.pred ((A ⊗ₒ B) ⊗ₒ C')) :
    (a.proj (S.tensor y z)).D (T.V.map (tAssoc A B C').hom p) = ((a.proj y).proj z).D p := by
  refine D_match ((a.proj y).proj z) (a.proj (S.tensor y z)) _
    (S.match_tAssoc a.label y z) rfl ?_ p
  simp only [proj, ← CutTilt.refMap_comp]
  exact congrArg a.tilt.refMap (funext fun j => (T.V.ten.cyl_assoc j _ _).symm)

-- Direct sums

section Sum

variable (p : T.V.pred (A ⊗ₒ bip B C')) (q : T.V.pred (A ⊗ₒ B))
    (r : T.V.pred (A ⊗ₒ C'))
    (h : T.V.map ((tLeft A).bipIso B C').hom p = T.V.prod q r)

include h

private theorem rk_sum : rk p = rk q + rk r := by
  rw [← T.V.rk_map_hom ((tLeft A).bipIso B C'), h, T.V.rk_prod]

private theorem rk_inf_sum (j : T.V.pred A) :
    rk (p ⊓ T.V.ten.cyl _ j) = rk (q ⊓ T.V.ten.cyl _ j) + rk (r ⊓ T.V.ten.cyl _ j) := by
  apply rk_sum
  rw [T.V.map_hom_inf, h, T.V.cyl_bip, RawPP.prod, RawPP.prod, RawPP.prod,
    T.V.pre_inf, T.V.pre_inf]
  ac_rfl

private theorem bonus_sum (J : CutTilt (T.V.pred A)) :
    (J.refMap (T.V.ten.cyl _)).bonus p =
      (J.refMap (T.V.ten.cyl _)).bonus q + (J.refMap (T.V.ten.cyl _)).bonus r := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons, ih, rk_inf_sum p q r h, mul_add]
    ac_rfl

theorem proj_sum (y : S.sym B) (z : S.sym C') :
    (a.proj (S.sum y z)).D p = (a.proj y).D q + (a.proj z).D r := by
  have e : (a.proj (S.sum y z)).extra p = (a.proj y).extra q + (a.proj z).extra r := by
    simp only [extra, proj, rk_sum p q r h, bonus_sum p q r h, mul_add]
    ac_rfl
  rw [D_proj, D_proj, D_proj, e, ← T.D_match (S.match_bipIsoLeft a.label y z),
    h, T.D_prod, EReal.coe_add]
  ac_rfl

end Sum

end Offer
end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
