module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.DegreeReg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Generic cuts under strong extension

Degree and visibility are invariant, via regularization.
-/

/-!
## Maps are isometric on generic subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} {X : R.G} (m : Map R S)

theorem rank_g_sub (P : Sb X) : S.rank (m.g.sub P).obj = R.rank P.obj :=
  (S.rank_iso (m.exactG.leftExact.objComp_isIso P).iso.symm).trans (m.rank_eq _)

theorem rk_g_sub (P : Sb X) : Ranked.rk (m.g.sub P) = Ranked.rk P :=
  m.rank_g_sub P

theorem dist_g_sub (P Q : Sb X) :
    dist (m.g.sub P) (m.g.sub Q) = dist P Q := by
  change rdist _ _ = rdist _ _
  rw [rdist_eq, ← m.exactG.sub_sup, ← m.exactG.sub_inf, rk_g_sub, rk_g_sub, rdist_eq]

theorem isometry_g_sub : Isometry (m.g.sub (X := X)) :=
  Isometry.of_dist_eq m.dist_g_sub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

/-!
## Regularization as tilted transform
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R] (A : R.Bundle)

/-- The rank-Lipschitz regularization read off from a one-cut tilt. -/
theorem reg_eq_tiltSup (X : A.Cut) {t : ℝ} (ht : 0 ≤ t) :
    (A.degree.reg t X : EReal) =
    A.tiltSup [(⟨2*t, by positivity⟩, X)] t - (t * R.rank X.obj : ℝ) := by
  have gc : GaloisConnection (fun y : EReal => y - (t * R.rank X.obj : ℝ))
      (fun y => y + (t * R.rank X.obj : ℝ)) := fun _ _ =>
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  rw [Degree.coe_reg _ ht, tiltSup_eq_bonus, gc.l_iSup]
  refine iSup_congr fun Y => ?_
  rw [degree_apply, add_sub_assoc, ← EReal.coe_sub, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  rw [bonus_cons, bonus_nil]
  change -(t * ((Ranked.rk Y - Ranked.rk (Y ⊓ X)) + (Ranked.rk X - Ranked.rk (X ⊓ Y)))) =
    2*t * Ranked.rk (X ⊓ Y) + -(t * Ranked.rk Y) - t * Ranked.rk X
  rw [inf_comm Y]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

/-!
## Degree preserved on old cuts (`amb:oldcuts`)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong

open Filter
variable {R S : Arith} [Coherent R] [Coherent S] {m : Map R S} (h : m.Strong)
include h

theorem reg (A : R.Bundle) (X : A.Cut) {t : ℝ} (ht : 0 ≤ t) :
    (m.bundle A).degree.reg t (m.g.sub X) = A.degree.reg t X := by
  rw [← EReal.coe_eq_coe_iff, Bundle.reg_eq_tiltSup _ _ ht, Bundle.reg_eq_tiltSup _ _ ht,
    m.rank_g_sub, ← h]
  rfl

theorem d (A : R.Bundle) (X : A.Cut) :
    (m.bundle A).d (m.g.sub X) = A.d X := by
  refine tendsto_nhds_unique ((m.bundle A).degree.tendsto_reg (m.g.sub X))
    ((A.degree.tendsto_reg X).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.reg A X ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong

/-!
## Visibility under strong extensions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} [Coherent R] [Coherent S]

namespace Bundle

variable (A : R.Bundle)

/-- Visibility iff regularizations don't decay at a strictly negative slope. -/
theorem visible_iff_reg (X : A.Cut) :
    A.Visible X ↔
      ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, ∃ t, ∃ _ : 0 ≤ t, c - t * ε < A.degree.reg t X := by
  rw [Visible, visible, Metric.mem_closure_iff]
  constructor
  · intro h ε hε c
    obtain ⟨Y,hY,hd⟩ := h ε hε
    obtain ⟨b,_,hb⟩ := EReal.exists_between_coe_real
      (bot_lt_iff_ne_bot.mpr (d_ne_bot.mpr (show A.Rational Y from hY)))
    rw [dist_comm] at hd
    change rdist Y X < ε at hd
    obtain ⟨t,ht,ht'⟩ : ∃ t, 0 ≤ t ∧ c - b < t * (ε - rdist Y X) := by
      obtain ⟨t,h⟩ := exists_gt (max 0 ((c-b) / (ε - rdist Y X)))
      exact ⟨t,((le_max_left _ _).trans_lt h).le,
        (div_lt_iff₀ (sub_pos.mpr hd)).mp ((le_max_right _ _).trans_lt h)⟩
    refine ⟨t,ht,?_⟩
    have hh := EReal.coe_lt_coe_iff.mp (hb.trans_le (A.degree.le_reg_add ht X Y))
    linarith
  · intro h ε hε
    obtain ⟨c,hc⟩ := Coherent.bounded A
    obtain ⟨t,ht,h⟩ := h ε hε c
    rw [← not_le, A.degree.reg_le_iff ht] at h
    push Not at h
    obtain ⟨Y,hY⟩ := h
    refine ⟨Y,d_ne_bot.mp ((EReal.bot_lt_coe _).trans hY).ne',?_⟩
    rw [dist_comm]
    change rdist Y X < ε
    have hh := EReal.coe_lt_coe_iff.mp (hY.trans_le (hc Y))
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_left hn ht]

theorem reg_iso (B : R.Bundle) (e : IsoA A.obj B.obj) (X : A.Cut) {t : ℝ} (ht : 0 ≤ t) :
    B.degree.reg t ((A.mapIso B e).hom.push X) = A.degree.reg t X := by
  have hr : R.rank ((A.mapIso B e).hom.push X).obj = R.rank X.obj :=
    (len _).sb_push_monic (A.mapIso B e).hom_monic _
  rw [← EReal.coe_eq_coe_iff, reg_eq_tiltSup _ _ ht, reg_eq_tiltSup _ _ ht,
    hr, ← A.tiltSup_iso B e]
  rfl

theorem visible_iff_of_reg (X : A.Cut) (B : S.Bundle) (Y : B.Cut)
    (e : ∀ {t : ℝ}, 0 ≤ t → A.degree.reg t X = B.degree.reg t Y) :
    A.Visible X ↔ B.Visible Y := by
  rw [visible_iff_reg, visible_iff_reg]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => exists_congr fun ht => by rw [e ht]

theorem visible_iso (B : R.Bundle) (e : IsoA A.obj B.obj) (X : A.Cut) :
    B.Visible ((A.mapIso B e).hom.push X) ↔ A.Visible X :=
  visible_iff_of_reg _ _ _ _ (fun ht => A.reg_iso B e X ht)

end Bundle

theorem Map.Strong.visible_iff {m : Map R S} (h : m.Strong) (A : R.Bundle) (X : A.Cut) :
    (m.bundle A).Visible (m.g.sub X) ↔ A.Visible X :=
  Bundle.visible_iff_of_reg _ _ _ _ (fun ht => h.reg A X ht)

omit [Coherent S] in
/-- If the map identifies the coherent categories then its generic image
contains all visible cuts on old bundles. No strength needed. -/
theorem Map.lift_visible (m : Map R S) (same : m.c.IsEquiv) (A : R.Bundle)
    (Y : (m.bundle A).Cut) (h : (m.bundle A).Visible Y) :
    ∃ X, m.g.sub X = Y := by
  have closed := (m.isometry_g_sub (X := A.gen)).isClosedEmbedding.isClosed_range
  apply closure_minimal _ closed h
  rintro _ ⟨V,rfl⟩
  obtain ⟨U,rfl⟩ := same.sub_surjective V
  exact ⟨A.fiber U,(m.fiber_sub A U).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
