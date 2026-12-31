module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
import OAI.NumberTheory.Langlands.Wires.Up
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Scalars and change of width in cloud armor

* In a central cloud, the depth scalar on a wire comes from **passive**
  action (after centering as in `Cloud.bench`).
* For widths `0 < d ≤ e`, there is:
  * a fully faithful inclusion of hearts `broaden` from width d to e,
  * the reduction morphism `reduce` from the evaluation at e onto that at d
    (on each wire; natural for active arrows).
  In the central case the kernel is the range of depth scalar d,
  also the kernel of depth scalar (e−d).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open Depths
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}]

section Scalar

variable [A.Central] (e : {x : ℝ // 0 < x})

/-- Depth action on the heart. -/
def scalar (s : ℝ) :
    AT (AF.id ((A.armor.socket e).H.C)) (AF.id ((A.armor.socket e).H.C)) where
  app X := tau s (Aperture.incl X)
  natural f := (tau_nat s (Aperture.incl.map f)).symm

lemma scalar_nonpos {s : ℝ} (hs : s ≤ 0) (X) :
    (A.scalar e s).app X = aid _ :=
  tau_nonpos hs (Aperture.incl X)

lemma scalar_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    (A.scalar e (s+t)).app X = (A.scalar e s).app X ≫ₐ (A.scalar e t).app X :=
  tau_add hs ht (Aperture.incl X)

lemma scalar_kill (X) : (A.scalar e e).app X = 0 :=
  killed_iff_tau.mp (Win.killed (w := e) (C := A.C) X)

lemma scalar_wr_eval (s : ℝ) (X Y : A.armor.B.N) :
    (A.armor.eye e).active.wr ((A.scalar e s).app ((A.armor.eye e).eval X)) Y =
      (A.scalar e s).app ((A.armor.eye e).eval (X ⊗ₒ Y)) :=
  Central.wr' e s (A.R.stored.orig X) (A.R.stored.orig Y)

/-- Scalar as a passive arrow. -/
def tick (s : ℝ) (X : A.armor.B.N) : Mor X X :=
  A.R.stored.centerMk (A.W.scalar s _) fun {m n} _ =>
    (A.scalar_move s m _).trans (A.scalar_move s n _).symm

lemma eval_tick (s : ℝ) (X) :
    (A.armor.eye e).eval.map (A.tick s X) =
      (A.scalar e s).app ((A.armor.eye e).eval X) :=
  rfl

lemma tick_nonpos {s : ℝ} (hs : s ≤ 0) (X) : A.tick s X = aid _ :=
  A.R.stored.center_ext (A.W.scalar_nonpos hs _)

lemma tick_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    A.tick (s+t) X = A.tick s X ≫ₐ A.tick t X :=
  A.R.stored.center_ext (A.W.scalar_add hs ht _)

lemma tick_natural {X Y : A.armor.B.N} (s : ℝ) (f : Mor X Y) :
    A.tick s X ≫ₐ f = f ≫ₐ A.tick s Y :=
  A.R.stored.center_ext (A.W.scalar_seq s _)

lemma tick_active {X Y : A.armor.B.N} (s : ℝ) (f : A.armor.B.Arr X Y) :
    A.armor.B.F.map (A.tick s X) ≫ₐ f = f ≫ₐ A.armor.B.F.map (A.tick s Y) :=
  A.W.scalar_seq s _

lemma tick_wr (s : ℝ) (X Y : A.armor.B.N) :
    A.tick s X ▷ₐ Y = A.tick s (X ⊗ₒ Y) :=
  A.R.stored.center_ext ((A.R.stored.coeArrow_wr _ _).trans (A.scalar_wr s _ _))

end Scalar

variable {d e : {x : ℝ // 0 < x}} (h : d ≤ e)

/-- Inclusion from the d-aperture to the e-aperture. -/
def broaden : AF (A.armor.socket d).H.C (A.armor.socket e).H.C :=
  Win.widen (C := A.C) (show d.val ≤ e.val from h)

theorem broaden_incl : (A.broaden h).seq Aperture.incl = Aperture.incl := rfl
theorem broaden_exact : (A.broaden h).Exact := Win.widen_exact A.C h
theorem broaden_full : (A.broaden h).Full := Win.widen_full A.C h
theorem broaden_faithful : (A.broaden h).Faithful := Win.widen_faithful A.C h

theorem broaden_len (X) :
    ((e : ℝ) / d) * len _ (A.broaden h X) = len _ X := by
  change ((e : ℝ) / d) * (len _ (Aperture.incl X) / e) = len _ (Aperture.incl X) / d
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (show (e : ℝ) ≠ 0 from ne_of_gt e.property)]

/-- Reduction map for each wire. -/
def reduce (X : A.armor.B.N) :
    Mor ((A.armor.eye e).eval X) (A.broaden h ((A.armor.eye d).eval X)) :=
  A.W.down (show d.val ≤ e.val from h) (A.R.stored.orig X)

theorem reduce_incl (X : A.armor.B.N) :
    Aperture.incl.map (A.reduce h X) =
      A.W.down (show d.val ≤ e.val from h) (A.R.stored.orig X) :=
  rfl

theorem reduce_epic (X) : (A.reduce h X).Epic :=
  A.W.paneDown_epic (le_refl e.val) h (A.R.stored.orig X)

theorem reduce_natural {X Y : A.armor.B.N} (f : A.armor.B.Arr X Y) :
    (A.armor.eye e).map f ≫ₐ A.reduce h Y =
      A.reduce h X ≫ₐ (A.broaden h).map ((A.armor.eye d).map f) :=
  A.W.coeff_down (X := A.R.stored.orig X) (Y := A.R.stored.orig Y) f h

variable [A.Central]

theorem broaden_kill (X) : (A.scalar e d).app (A.broaden h X) = 0 :=
  killed_iff_tau.mp (Win.killed (w := d) (C := A.C) X)

theorem broaden_scalar (s : ℝ) (X) :
    (A.broaden h).map ((A.scalar d s).app X) = (A.scalar e s).app (A.broaden h X) :=
  rfl

theorem ker_reduce (X) :
    (A.reduce h X).ker = ((A.scalar e d).app ((A.armor.eye e).eval X)).range := by
  apply (Aperture.faithful A.C e).sub_injective
  rw [(Aperture.exact A.C e).sub_ker, (Aperture.exact A.C e).sub_range]
  exact (A.W.down_ker h (A.R.stored.orig X)).trans (tau_range _ _).symm

include h in
theorem ker_scalar (X) :
    ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval X)).ker =
      ((A.scalar e d).app ((A.armor.eye e).eval X)).range := by
  rw [← A.ker_reduce h]
  apply (Aperture.faithful A.C e).sub_injective
  rw [(Aperture.exact A.C e).sub_ker, (Aperture.exact A.C e).sub_ker]
  exact (A.W.ker_for_up h (A.R.stored.orig X)).symm

end OAI.NumberTheory.Langlands.Cloud
