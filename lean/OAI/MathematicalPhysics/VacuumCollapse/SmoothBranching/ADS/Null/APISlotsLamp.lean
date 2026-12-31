module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI

/-!
# Slot estimates in mixed norms

The raw fields in the critical estimates (ADS Xflat, Xray) need not
be continuous, but the frequency-filtered fields are. This file sets
up the norms we use for the latter fields, which include endpoint
`L²_t L^∞_x` and slice `L^∞_t L²_x`. We also give the interface for
the basic scaling / kernel bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra RM MeasureTheory
open scoped Matrix

section
variable {I : Type} [Fintype I] [Period]

/-- L² field with continuous representative. -/
structure Lit (x : CField I) : Prop where
  fits : Fits 1 x
  cont : Continuous (toFn x)

def brink (x : CField I) (t : ℝ) : ℝ := ⨆ q, ‖toFn x (t,q)‖

def edgeNorm (x : CField I) : ℝ := lpNorm (brink x) 2 timeVol

end

/-- Bounds on a continuous field for a given budget:

* `X` for L²,
* `S` for slices in L²,
* `E` for endpoint,
* `P` for pointwise.
-/
structure Mixed {I : Type} [Fintype I] [HPeriod] (b : Budget)
    (X S E P : Hy ℝ) (x : Hy (CField I)) : Prop where
  lit : Ev (Lit x)
  l2 : wnorm 1 x ≲[b] X
  slice (t : Hy ℝ) : wnorm 1 (atTime x t) ≲[b] S
  edge : edgeNorm x ≲[b] E
  point (y : Hy ESU) : ‖toFn x y‖ ≲[b] P

/-- Mixed-norm calculus properties of an operator at frequency scale
`p` with cost `A`. -/
structure Lamp {I J : Type} [Fintype I] [Fintype J] [HPeriod]
    (b : Budget) (A p : Hy ℝ) (O : Hy (COp I J)) : Prop where
  lit {x : Hy (CField I)} (hx : Ev (Fits 1 x)) :
    Ev (Lit (O x))
  of_l2 {x : Hy (CField I)} {X : Hy ℝ}
    (hx : Ev (Fits 1 x)) (h : wnorm 1 x ≲[b] X) :
    Mixed b (A * X) (p ^ (0.5 : ℝ) * A * X) (p ^ (1.5 : ℝ) * A * X) (p^2 * A * X) (O x)
  slice {x : Hy (CField I)} {S : Hy ℝ}
    (hx : Ev (Lit x)) (h : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[b] S)
    (t : Hy ℝ) : wnorm 1 (atTime (O x) t) ≲[b] A * S
  edge {x : Hy (CField I)} {E : Hy ℝ}
    (hx : Ev (Lit x)) (h : edgeNorm x ≲[b] E) :
    edgeNorm (O x) ≲[b] A * E
  point_of_slice {x : Hy (CField I)} {S : Hy ℝ}
    (hx : Ev (Lit x)) (h : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[b] S)
    (y : Hy ESU) : ‖toFn (O x) y‖ ≲[b] p ^ (1.5 : ℝ) * A * S
  point {x : Hy (CField I)} {P : Hy ℝ}
    (hx : Ev (Lit x)) (h : ∀ y : Hy ESU, ‖toFn x y‖ ≲[b] P)
    (y : Hy ESU) : ‖toFn (O x) y‖ ≲[b] A * P

class LampAPI : Prop where
  swift {I J : Type} [Fintype I] [Fintype J] [HPeriod]
    {b : Budget} {A p : Hy ℝ} {n : ℕ} {O : Hy (COp I J)}
    (h : Swift .cyl b A p n O) (hp : Ev (1 ≤ p)) (hn : 8 ≤ n) :
    Lamp b A p O

theorem Lamp.mixed {I J : Type} [Fintype I] [Fintype J] [HPeriod]
    {b : Budget} {A p X S E P : Hy ℝ} {O : Hy (COp I J)} {x : Hy (CField I)}
    (h : Lamp b A p O) (hx : Mixed b X S E P x) :
    Mixed b (A*X) (A*S) (A*E) (A*P) (O x) := by
  have hf : Ev (Fits 1 x) := hx.lit.mono fun h => h.fits
  exact ⟨h.lit hf, (h.of_l2 hf hx.l2).l2, h.slice hx.lit hx.slice,
    h.edge hx.lit hx.edge, h.point hx.lit hx.point⟩

/-! ### Basic properties -/

variable {I : Type} [Fintype I]

section
variable [Period] {x y : CField I}

namespace Lit

section
omit [Fintype I]

theorem zero : Lit (0 : CField I) :=
  ⟨.zero, by rw [map_zero]; exact continuous_const⟩

theorem add (hx : Lit x) (hy : Lit y) : Lit (x + y) :=
  ⟨hx.fits.add hy.fits, by rw [map_add]; exact hx.cont.add hy.cont⟩

theorem sub (hx : Lit x) (hy : Lit y) : Lit (x - y) :=
  ⟨hx.fits.sub hy.fits, by rw [map_sub]; exact hx.cont.sub hy.cont⟩

theorem smul (hx : Lit x) (c : ℂ) : Lit (c • x) :=
  ⟨hx.fits.smul c, by rw [map_smul]; exact hx.cont.const_smul c⟩

end

theorem rep [BaseAPI] (hx : Lit x) : CRep x (toFn x) := CRep.to_fn hx.fits

theorem slice [BaseAPI] [TimeAPI] (hx : Lit x) (t) :
    SRep (atTime x t) (fun q => toFn x (t,q)) :=
  hx.rep.slice hx.cont t

theorem slice_eq [BaseAPI] [TimeAPI] (hx : Lit x) (t) :
    stoFn (atTime x t) = fun q => toFn x (t,q) :=
  (hx.slice t).stoFn_eq (hx.cont.comp (continuous_const.prodMk continuous_id))

private def slices (hx : Lit x) : C(ℝ, C(S3, Arr I)) :=
  ContinuousMap.curry ⟨toFn x, hx.cont⟩

private theorem brink_eq (hx : Lit x) (t) :
    brink x t = ‖hx.slices t‖ :=
  (ContinuousMap.norm_eq_iSup_norm (hx.slices t)).symm

theorem brink_nonneg (hx : Lit x) (t) : 0 ≤ brink x t :=
  (hx.brink_eq t).symm ▸ norm_nonneg _

theorem le_brink (hx : Lit x) (t q) : ‖toFn x (t,q)‖ ≤ brink x t :=
  (hx.brink_eq t).symm ▸ (hx.slices t).norm_coe_le_norm q

theorem continuous_brink (hx : Lit x) : Continuous (brink x) := by
  rw [funext hx.brink_eq]; exact hx.slices.continuous.norm

theorem brink_lp [TimeAPI] (hx : Lit x) : MemLp (brink x) 2 timeVol :=
  memLp_timeVol hx.continuous_brink

theorem brink_add (hx : Lit x) (hy : Lit y) (t) :
    brink (x + y) t ≤ brink x t + brink y t := by
  refine ciSup_le fun q => ?_
  rw [map_add, Pi.add_apply]
  exact (norm_add_le ..).trans (add_le_add (hx.le_brink ..) (hy.le_brink ..))

theorem edge_add [TimeAPI] (hx : Lit x) (hy : Lit y) :
    edgeNorm (x + y) ≤ edgeNorm x + edgeNorm y := by
  refine le_trans ?_ (lpNorm_add_le hx.brink_lp one_le_two)
  refine lpNorm_mono_real (hx.brink_lp.add hy.brink_lp) fun t => ?_
  rw [Real.norm_of_nonneg ((hx.add hy).brink_nonneg t)]
  exact hx.brink_add hy t

theorem edge_smul (hx : Lit x) (c : ℂ) : edgeNorm (c • x) = ‖c‖ * edgeNorm x := by
  have hb : brink (c • x) = ‖c‖ • brink x := by
    funext t
    have hs : (hx.smul c).slices t = c • hx.slices t := ContinuousMap.ext fun q =>
      congrFun (map_smul toFn c x) (t,q)
    rw [Pi.smul_apply, hx.brink_eq, (hx.smul c).brink_eq, hs, norm_smul, smul_eq_mul]
  rw [edgeNorm, hb, lpNorm_const_smul, edgeNorm]
  simp

end Lit

theorem edgeNorm_nonneg (x : CField I) : 0 ≤ edgeNorm x := lpNorm_nonneg

end

namespace Mixed

variable [HPeriod] {b : Budget}
  {X S E P : Hy ℝ} {x y : Hy (CField I)}

theorem mono (h : Mixed b X S E P x)
    {X' S' E' P' : Hy ℝ} (hl : X ≲[b] X') (hs : S ≲[b] S') (he : E ≲[b] E') (hp : P ≲[b] P') :
    Mixed b X' S' E' P' x :=
  ⟨h.lit, h.l2.trans hl, fun t => (h.slice t).trans hs, h.edge.trans he,
   fun y => (h.point y).trans hp⟩

theorem budget (h : Mixed b X S E P x) {b' : Budget} (hb : b ≤ b') :
    Mixed b' X S E P x :=
  ⟨h.lit, h.l2.mono hb, fun t => (h.slice t).mono hb, h.edge.mono hb,
   fun y => (h.point y).mono hb⟩

theorem congr (h : Mixed b X S E P x) (hxy : Ev (x = y)) :
    Mixed b X S E P y where
  lit := by filter_upwards [hxy,h.lit] with _ e g; rwa [←e]
  l2 := .trans (.of_ev_eq (by filter_upwards [hxy] with _ e; rw [e])) h.l2
  slice t := .trans (.of_ev_eq (by filter_upwards [hxy] with _ e; rw [e])) (h.slice t)
  edge := .trans (.of_ev_eq (by filter_upwards [hxy] with _ e; rw [e])) h.edge
  point z := .trans (.of_ev_eq (by filter_upwards [hxy] with _ e; rw [e])) (h.point z)

theorem zero : Mixed (I := I) b X S E P 0 where
  lit := .of_forall .zero
  l2 := by simp only [wnorm_zero]; exact .zero
  slice _ := by simp only [map_zero, Pi.zero_apply, wnorm_zero]; exact .zero
  edge := by
    refine .trans (.of_ev_eq (.of_forall ?_)) .zero
    intro
    simpa only [zero_smul, norm_zero, zero_mul] using
      (Lit.zero (I := I)).edge_smul 0
  point _ := by simp only [map_zero, Pi.zero_apply, norm_zero]; exact .zero

variable [BaseAPI] [TimeAPI]

theorem add (hx : Mixed b X S E P x) (hy : Mixed b X S E P y) :
    Mixed b X S E P (x + y) where
  lit := by filter_upwards [hx.lit,hy.lit] with _ h g; exact h.add g
  l2 := by
    refine .trans (.of_le (.of_forall (wnorm_nonneg ..)) ?_) (hx.l2.add hy.l2)
    filter_upwards [hx.lit,hy.lit] with _ h g
    exact (h.fits.self.add g.fits.self).wnorm_le
  slice t := by
    refine .trans (.of_le (.of_forall (wnorm_nonneg ..)) ?_) ((hx.slice t).add (hy.slice t))
    filter_upwards [hx.lit,hy.lit] with _ h g
    rw [map_add]
    exact ((h.slice t).fits.self.add (g.slice t).fits.self).wnorm_le
  edge := by
    refine .trans (.of_le (.of_forall (edgeNorm_nonneg _)) ?_) (hx.edge.add hy.edge)
    filter_upwards [hx.lit,hy.lit] with _ h g
    exact h.edge_add g
  point z := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
      ((hx.point z).add (hy.point z))
    intro
    rw [map_add]
    exact norm_add_le ..

theorem smul (hx : Mixed b X S E P x) (c : Hy ℂ) :
    Mixed b (‖c‖*X) (‖c‖*S) (‖c‖*E) (‖c‖*P) (c • x) where
  lit := by filter_upwards [hx.lit] with _ h; exact h.smul _
  l2 := by
    refine .trans (.of_le (.of_forall (wnorm_nonneg ..)) ?_) (.mul (.refl _) hx.l2)
    filter_upwards [hx.lit] with _ h
    exact (h.fits.self.smul c).wnorm_le
  slice t := by
    refine .trans (.of_le (.of_forall (wnorm_nonneg ..)) ?_) (.mul (.refl _) (hx.slice t))
    filter_upwards [hx.lit] with _ h
    rw [map_smul]
    exact ((h.slice t).fits.self.smul c).wnorm_le
  edge := by
    refine .trans (.of_ev_eq ?_) (.mul (.refl _) hx.edge)
    filter_upwards [hx.lit] with _ h
    exact h.edge_smul c
  point z := by
    refine .trans (.of_ev_eq (.of_forall ?_)) (.mul (.refl _) (hx.point z))
    intro
    rw [map_smul]
    exact norm_smul c (toFn x z)

theorem neg (hx : Mixed b X S E P x) : Mixed b X S E P (-x) := by
  simpa only [norm_neg, norm_one, one_mul, neg_one_smul] using hx.smul (-1)

theorem sub (hx : Mixed b X S E P x) (hy : Mixed b X S E P y) :
    Mixed b X S E P (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end Mixed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
