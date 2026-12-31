module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak.PairMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairWeights
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra

/-!
# Venue for marked covariances

Besides clipping the markers to meet support requirements, we
introduce paints and tiers into the analysis. We abstract two
properties of a venue:

* rapid pairs in the paint have smooth diagonal;
* low fields (markers), if coherent, yield gains when commuting
  through a special (narrow) part of the paint. In a transfer
  calculus this means synchronizing the field between charts.

In addition to the standard example (both paints the standard
one; no coherence requirement), we show how the rules suffice
to pull markers through Lyapunov actions (`Floats`).

We then do diagonal calculations for marked pairs
(`Light`, `Gloss`; see `Chime.light`). Finally we give
the `CovBasisAPI` smooth-pair contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Micro Ultra Streak
open Freq (N)

/-- Paints and coherence predicate for use with markers. -/
structure Venue where
  narrow : Paint
  wide : Paint
  coherent : Hy (Arr (Λ 3)) → Prop
  narrowLaw : narrow.Law
  wideLaw : wide.Law
  mirror : wide.Mirror
  widen {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {A : Hy (FOp 3 I J)} :
    InkOp narrow sharp m A → InkOp wide sharp m A
  diag [QTAPI] [Freq] {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {T : Hy (FPair I J)} :
    Pearl wide m T → ∀ s : ℝ, OBall sharp (vsob s) (pairDiag N T) (N ^ m)
  pull [QTAPI] [Freq] {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {A : Hy (FOp 3 I J)} {b : Hy (Arr (Λ 3))} {C : Hy ℝ} (i : Tier) :
    InkOp narrow sharp m A → Thin (i.s+1) b C → coherent b →
    Acts i (strike A b) (N ^ (m-1) * C)

attribute [instance] Venue.narrowLaw Venue.wideLaw Venue.mirror

theorem Streak.Tier.sob (i : Tier) : SobProd 3 high i.s i.s := by
  cases i
  · exact .inl (by norm_num [Tier.s, high])
  · exact .self (by norm_num [high])

/-- Standard venue. -/
@[reducible] def Venue.std : Venue where
  narrow := .std
  wide := .std
  coherent _ := True
  narrowLaw := inferInstance
  wideLaw := inferInstance
  mirror := inferInstance
  widen h := h
  diag := by
    rintro _ _ _ _ _ _ m _ ⟨_, ha, ht⟩ s
    exact (of_fast ((fast_of_std m ha).congr ht) s).diag
  pull i ha hb _ := (hb.strike_std ha i.sob).acts

theorem InkOp.acts {p : Paint} [p.Law] [QTAPI] [Freq] {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {A : Hy (FOp 3 I J)} (h : InkOp p sharp m A) :
    Acts .strong A (N ^ m) :=
  acts_ord h.ord

namespace Streak
open scoped FilterAll

variable [Freq] {I J : Type} {𝓥 : Venue}
  {C D : Hy ℝ} {i : Tier} {m : ℝ}
  {b c : Hy (Arr (Λ 3))} {A : Hy (FOp 3 I J)} {T : Hy (FPair I J)}

/-! ## Stamps

These are markers with the output clipped. Allows using finite
arrays for paths in time; doesn't affect carrying estimates, even
when commuting.
-/

/-- Marker with output cutoff. -/
def stamp (n : ℝ) (b : Arr (Λ 3)) : FOp 3 I I :=
  lpLow (n ^ 2) ∘ₗ marker b

/-- Operator commutator. -/
def bracket (A B : FOp 3 I I) : FOp 3 I I :=
  A ∘ₗ B - B ∘ₗ A

theorem Acts.sub_trans {B W : Hy (FOp 3 I J)}
    (h : Acts i (A-B) C) (g : Acts i (B-W) C) : Acts i (A-W) C :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem Acts.symm {B : Hy (FOp 3 I J)}
    (h : Acts i (A-B) C) : Acts i (B-A) C :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem Weighs.sub_trans {U S : Hy (FPair I J)}
    (h : Weighs i (T-U) C) (g : Weighs i (U-S) C) : Weighs i (T-S) C :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem Weighs.symm {U : Hy (FPair I J)}
    (h : Weighs i (T-U) C) : Weighs i (U-T) C :=
  h.neg.congr (.of_forall (neg_sub ..))

section

variable [QTAPI] [Fintype I] [Fintype J]

theorem acts_one (ha : InkOp 𝓥.narrow sharp 1 A) : Acts .strong A N := by
  simpa only [Real.rpow_one] using ha.acts

namespace Thin

omit [QTAPI] in
theorem acts (i : Tier) (hb : Thin i.s b C) :
    Acts i (marker (I := I) b) C := hb.carries.acts

theorem act_stamp (i : Tier) (hb : Thin i.s b C) :
    Acts i (stamp (I := I) N b) C := by
  unfold stamp
  exact ((acts_ord standard_cut.ord).comp (hb.acts i) .left).trans (by fgrow [Freq.huge.pos])

theorem stamp_sub (i : Tier) (hb : Thin i.s b C) (d : ℝ) :
    Acts i (stamp (I := I) N b - marker b) (N ^ d * C) := by
  refine ((carries_cut _ _).acts.comp (hb.acts i) .left).congr (.of_forall ?_)
  intro
  rw [LinearMap.sub_comp, LinearMap.id_comp, stamp]

/-- Move a coherent marker through narrow paint to a stamp
on the input. -/
theorem pull_marker (i : Tier) (hb : Thin (i.s+1) b C)
    (hc : 𝓥.coherent b) (ha : InkOp 𝓥.narrow sharp m A) :
    Acts i (marker b ∘ₗ A - A ∘ₗ stamp N b) (N ^ (m-1) * C) := by
  have g := (hb.lower (le_add_of_nonneg_right zero_le_one)).stamp_sub (I := I) i (-1)
  have f := ha.acts.comp g .left
  simp only [LinearMap.comp_sub] at f
  exact ((f.trans (by fgrow [Freq.huge.pos])).sub_trans (𝓥.pull i ha hb hc)).symm

theorem commute_stamp (i : Tier) (hb : Thin (i.s+1) b C)
    (hc : 𝓥.coherent b) (ha : InkOp 𝓥.narrow sharp m A) :
    Acts i (A ∘ₗ stamp N b - stamp N b ∘ₗ A) (N ^ (m-1) * C) := by
  have g := (hb.lower (le_add_of_nonneg_right zero_le_one)).stamp_sub (I := J) i (-1)
  have f := g.comp ha.acts .right
  simp only [LinearMap.sub_comp] at f
  exact ((f.trans (by fgrow [Freq.huge.pos])).sub_trans (hb.pull_marker i hc ha)).symm

omit [QTAPI] [Fintype I] in
/-- Markers commute on matrix coefficients. -/
theorem marker_bracket {s t : ℝ} (hb : Thin s b C) (hc : Thin t c D) (X : Hy ℝ) :
    Carries s (bracket (marker (I := I) b) (marker c)) X := by
  refine ⟨(hb.reg.comp hc.reg).sub (hc.reg.comp hb.reg), fun d => ⟨0, Charge.zero.congr ?_⟩⟩
  filter_upwards [hb.fits 2, hc.fits 2] with _ hb hc
  funext ⟨i, j⟩
  rw [Pi.zero_apply, bracket, toPair_apply, mat, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, marker_comm hb hc (ball_unit ..).fits, sub_self, Pi.zero_apply]

/-- Stamps commute up to arbitrary gains. -/
theorem stamp_bracket (i : Tier) (hb : Thin i.s b C) (hc : Thin high c D) (d : ℝ) :
    Acts i (bracket (stamp (I := I) N b) (stamp N c)) (N ^ d * (C*D)) := by
  have hb' := hb.stamp_sub (I := I) i d
  have hc' := hc.stamp_sub (I := I) .strong d
  have c' := hc.act_stamp (I := I) .strong
  have f := hb'.comp c' .right
  have g := (hb.acts i).comp hc' .right
  have l := hc'.comp (hb.acts i) .left
  have r := c'.comp hb' .left
  simp only [LinearMap.comp_sub, LinearMap.sub_comp] at f g l r
  unfold bracket
  exact Acts.sub_trans (f.trans (by fgrow [])) (.sub_trans (g.trans (by fgrow []))
    (.sub_trans (hb.marker_bracket hc _).acts (.sub_trans (l.symm.trans (by fgrow []))
      (r.symm.trans (by fgrow [])))))

end Thin

end

/-! ## Crossing -/

/-- Strong pair allowing coherent markers to move between slots. -/
structure Chime (𝓥 : Venue) (T : Hy (FPair I I)) : Prop where
  weighs : Weighs .strong T 1
  cross {b : Hy (Arr (Λ 3))} {C : Hy ℝ} (i : Tier) (hb : Thin (i.s+1) b C)
      (hc : 𝓥.coherent b) :
    Weighs i (onFst (Port I) (marker b) T - onSnd (Port I) (marker b) T) (N⁻¹ * C)

variable {Z W : Hy (FPair I I)} {U V F : Hy (FOp 3 I I)}

theorem Polished.chime [Fintype I] (h : Polished Z) (𝓥 : Venue) : Chime 𝓥 Z where
  weighs := (of_fast h.fast _).weighs
  cross i hb _ := (h.cross hb i.sob).weighs

theorem Weighs.separate [Fintype I] {K L : Type} {A : Hy (FOp 3 I K)} {B : Hy (FOp 3 J L)}
    (h : Weighs i T C) (ha : Regular A) (hb : Regular B) :
    Ev (onFst (Port L) A (onSnd (Port I) B T) =
      onSnd (Port K) B (onFst (Port J) A T)) := by
  obtain ⟨d, ha⟩ := ha 0
  obtain ⟨e, hb⟩ := hb 0
  have hf := (h.pair d e).fits
  exact filter_all _i => (¡ha).onFst_onSnd ¡hb ¡hf

namespace Chime

theorem congr (hz : Chime 𝓥 Z) (he : Ev (Z = W)) : Chime 𝓥 W where
  weighs := hz.weighs.congr he
  cross i hb hc := (hz.cross i hb hc).congr (he.mono fun g => by rw [g])

theorem left (hz : Chime 𝓥 Z) (hu : Acts i U C) :
    Weighs i (onFst (Port I) U Z) C :=
  (hz.weighs.left hu .right).trans (by fgrow [])

theorem right (hz : Chime 𝓥 Z) (hu : Acts i U C) :
    Weighs i (onSnd (Port I) U Z) C :=
  (hz.weighs.right hu .right).trans (by fgrow [])

theorem swap (hz : Chime 𝓥 Z) : Chime 𝓥 (swapPair Z) where
  weighs := hz.weighs.swap
  cross i hb hc := (hz.cross i hb hc).symm.swap

variable [QTAPI] [Fintype I]

theorem first (hz : Chime 𝓥 Z) (hu : InkOp 𝓥.narrow sharp 0 U) :
    Chime 𝓥 (onFst (Port I) U Z) where
  weighs := (hz.left hu.acts).trans (by fgrow [Freq.huge.pos])
  cross i hb hc := by
    have f := hz.left (𝓥.pull i hu hb hc)
    have g := (hz.cross i hb hc).left hu.acts .left
    simp only [strike, map_sub, LinearMap.sub_apply, onFst_comp, LinearMap.comp_apply] at f
    simp only [map_sub] at g
    refine Weighs.sub_trans (f.symm.trans (by fgrow [Freq.huge.pos])) ?_
    refine (g.trans (by fgrow [Freq.huge.pos])).congr ?_
    filter_upwards [hz.weighs.separate hu.acts.reg hb.reg] with _ he
    rw [he]

theorem second (hz : Chime 𝓥 Z) (hu : InkOp 𝓥.narrow sharp 0 U) :
    Chime 𝓥 (onSnd (Port I) U Z) :=
  (hz.swap.first hu).swap

end Chime

/-! ## Lyapunov action on marked pairs -/

theorem Weighs.act {j k : Tier} (h : Weighs j Z D) (hu : Acts i U C) (g : Mix i j k) :
    Weighs k (lyap U Z) (C * D) := by
  simp only [lyap_apply]
  exact (h.left hu g).add (h.right hu g)

variable [Fintype I]

/-- Operators that can float through principal-order formulas. -/
structure Floats (𝓥 : Venue) (i : Tier) (U : Hy (FOp 3 I I)) (C : Hy ℝ) : Prop where
  lift : Acts i U C
  commute {F : Hy (FOp 3 I I)} (hF : InkOp 𝓥.narrow sharp 1 F) :
    Acts i (bracket F U) C
  cross {Z : Hy (FPair I I)} (hz : Chime 𝓥 Z) :
    Weighs i (onFst (Port I) U Z - onSnd (Port I) U Z) (N⁻¹ * C)

/-- A stamp can float, at cost measured by the field and
its first derivative. -/
theorem Thin.floats [QTAPI] (i : Tier) (hb : Thin (i.s+1) b C) (hc : 𝓥.coherent b) :
    Floats 𝓥 i (stamp (I := I) N b) C := by
  have h := hb.lower (le_add_of_nonneg_right zero_le_one)
  refine ⟨h.act_stamp i,
    fun hF => (hb.commute_stamp i hc hF).trans (by fgrow [Freq.huge.pos]),
    fun hz => ?_⟩
  have g := h.stamp_sub (I := I) i (-1)
  simp only [Real.rpow_neg_one] at g
  have f := hz.left g
  have k := hz.right g
  simp only [map_sub, LinearMap.sub_apply] at f k
  exact (f.sub_trans (hz.cross i hb hc)).sub_trans k.symm

/-- Move an operator applied to a pair's first slot through
a Lyapunov action. -/
theorem Chime.pass (hz : Chime 𝓥 Z)
    (hf : Regular F) (hu : Regular U)
    (h : Acts i (bracket F U) C) :
    Weighs i (lyap F (onFst (Port I) U Z) - onFst (Port I) U (lyap F Z)) C := by
  refine (hz.left h).congr ?_
  filter_upwards [hz.weighs.separate hu hf] with _ he
  rw [lyap_apply, lyap_apply, map_add, he, add_sub_add_right_eq_sub, bracket, map_sub,
    LinearMap.sub_apply, onFst_comp, onFst_comp]
  rfl

namespace Floats

section

variable [QTAPI]

theorem pass (h : Floats 𝓥 i U C) (hz : Chime 𝓥 Z) (hf : InkOp 𝓥.narrow sharp 1 F) :
    Weighs i (lyap F (onFst (Port I) U Z) - onFst (Port I) U (lyap F Z)) C :=
  hz.pass (acts_one hf).reg h.lift.reg (h.commute hf)

/-- Pull a floating operator out from inside a Lyapunov generator. -/
theorem pull (h : Floats 𝓥 i U C) (hz : Chime 𝓥 Z) (hf : InkOp 𝓥.narrow sharp 1 F) :
    Weighs i (lyap (F ∘ₗ U) Z - onFst (Port I) U (lyap F Z)) C := by
  refine Weighs.sub_trans ?_ (h.pass hz hf)
  have g := (h.cross hz).symm.right (acts_one hf) .left
  refine (g.trans (by fgrow [Freq.huge.pos])).congr (.of_forall ?_)
  intro
  rw [map_sub, lyap_apply, lyap_apply, onFst_comp, onSnd_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, add_sub_add_left_eq_sub]

end

section

variable (hu : Floats 𝓥 i U C) (hv : Floats 𝓥 i V C)
  (u : Acts .strong U D) (v : Acts .strong V D)
  (w : Acts i (bracket U V) (N⁻¹ * (C*D)))
include hu hv u v w

/-- Two floating operators; pay a product cost with one factor at
the high regularity (but we need not pay this on the commutators
or crossings). Requires an extra gain when commuting the two operators. -/
theorem product : Floats 𝓥 i (U ∘ₗ V) (C*D) where
  lift := hu.lift.comp v .right
  commute hf := by
    have a := (hu.commute hf).comp v .right
    have b := u.comp (hv.commute hf) .left
    simp only [bracket, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc] at a b ⊢
    exact a.sub_trans (b.trans (by fgrow []))
  cross hz := by
    have a := (hv.cross hz).left u .left
    have b := (hu.cross hz).right v .left
    have c := hz.right w
    simp only [bracket, map_sub, LinearMap.sub_apply,
      onFst_comp, onSnd_comp, LinearMap.comp_apply] at a b c ⊢
    refine (Weighs.sub_trans ?_ c.symm)
    -- U₁ V₁ Z → U₁ V₂ Z = V₂ U₁ Z → V₂ U₂ Z
    refine (Weighs.sub_trans ?_ (b.trans (by fgrow [])))
    refine (a.trans (by fgrow [])).congr ?_
    filter_upwards [hz.weighs.separate u.reg v.reg] with _ he
    rw [he]

theorem mixed [QTAPI] (hz : Chime 𝓥 Z) (hf : InkOp 𝓥.narrow sharp 1 F) :
    Weighs i (lyap (F ∘ₗ V) (onFst (Port I) U Z) -
      onFst (Port I) (U ∘ₗ V) (lyap F Z)) (C*D) := by
  refine Weighs.sub_trans ?_ ((hu.product hv u v w).pull hz hf)
  have f := acts_one hf
  have a := (hu.cross hz).right (f.comp v .left) .left
  have b := hz.weighs.act (f.comp w .left) .right
  simp only [bracket, LinearMap.comp_sub, map_sub, LinearMap.sub_apply] at b
  refine Weighs.sub_trans ?_ (b.symm.trans (by fgrow [Freq.huge.pos]))
  refine (a.trans (by fgrow [Freq.huge.pos])).congr (.of_forall ?_)
  intro
  rw [map_sub, lyap_apply, lyap_apply, ← LinearMap.comp_assoc, onFst_comp (F ∘ₗ V),
    onSnd_comp (F ∘ₗ V), LinearMap.comp_apply, LinearMap.comp_apply, add_sub_add_left_eq_sub]

end

end Floats

end Streak
end

/-!
# Diagonal of a marked pair

On the diagonal a scalar field on either slot acts by multiplication.
Work at fixed output frequency and group the double series two ways.
Use this with commutation on marked pairs to prove diagonal estimates
(`Light`).
-/

section
open Micro Ultra Streak
open Freq (N)

variable {I J : Type} {T : FPair I J}

theorem pair_summable [Finite I] [Finite J] (ht : Fits (pairSob 2 2) T) : Summable T := by
  apply ht.summable
  have hs : ((3 : ℕ) : ℝ) / 2 < 2 := by norm_num
  have g := (fits_one_vsob (I := I) hs).outer (fits_one_vsob (I := J) hs)
  have e : (vsob (I := I) 2)⁻¹.prod (vsob (I := J) 2)⁻¹ =
      (pairSob 2 2)⁻¹ := by
    ext
    simp only [Wt.inv_apply, pairSob, Wt.mul_apply, Wt.pull_apply, mul_inv]
  rw [e] at g
  have e₁ : (outer 1 1 : FPair I J) = 1 := by funext; simp only [outer_apply, Pi.one_apply, one_mul]
  rwa [e₁] at g

theorem PairBall.summable [Freq] [Finite I] [Finite J] {R : Hy ℝ → Hy ℝ → Prop}
    {T : Hy (FPair I J)} {C : Hy ℝ} (h : PairBall R T C) :
    Ev (Summable T) :=
  (h 2 2).fits.mono fun g => pair_summable g

theorem pairDiag_sum (ht : Summable T) (n : ℝ) (d : Λ 3) (i : I) (j : J) :
    HasSum (fun k => (↑(n^3)⁻¹ : ℂ) * T ((k,i),d-k,j)) (pairDiag n T (d,i,j)) := by
  rw [pairDiag_apply]
  have hs : Summable (fun k => T ((k,i),d-k,j)) :=
    ht.comp_injective fun _ _ e => congrArg (·.1.1) e
  rw [hsum_eq hs]
  exact hs.hasSum.mul_left _

theorem pairDiag_swap (ht : Summable T) (n : ℝ) (d : Λ 3) (j : J) (i : I) :
    pairDiag n (swapPair T) (d,j,i) = pairDiag n T (d,i,j) := by
  rw [pairDiag_apply, pairDiag_apply]
  have hs : Summable (fun k => T ((k,i),d-k,j)) :=
    ht.comp_injective fun _ _ e => congrArg (·.1.1) e
  rw [hsum_eq hs]
  congr 1
  apply hsum_eq_of_hasSum
  simpa only [swapPair_apply, Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel, Prod.swap]
    using (Equiv.subLeft d).hasSum_iff.mpr hs.hasSum

theorem pairDiag_marker_right (ht : Summable T) {b : Arr (Λ 3)} (hb : Summable b) (n : ℝ) :
    pairDiag n (onSnd (Port I) (marker b) T) = marker b (pairDiag n T) := by
  funext ⟨d, i, j⟩
  -- Fix total frequency d. Group by total input pair frequency p, or by first frequency k.
  let f (p k : Λ 3) := b (d-p) * T ((k,i),p-k,j)
  have hs : Summable (fun x : Λ 3 × Λ 3 => f x.1 x.2) :=
    (hb.norm.mul_norm ht.norm).of_norm.comp_injective
      (i := fun x : Λ 3 × Λ 3 => (d-x.1, (x.2,i), x.1-x.2,j)) fun _ _ e =>
      Prod.ext (sub_right_injective (congrArg Prod.fst e)) (congrArg (·.2.1.1) e)
  trans (↑(n^3)⁻¹ : ℂ) * ∑' x : Λ 3 × Λ 3, f x.1 x.2
  · rw [pairDiag_apply]
    congr 1
    refine hsum_eq_of_hasSum (((Equiv.prodComm _ _).hasSum_iff.mpr hs.hasSum).prod_fiberwise ?_)
    intro k
    have s : Summable (fun p => f p k) :=
      hs.comp_injective (i := fun p => (p,k)) (fun _ _ e => congrArg Prod.fst e)
    have g : onSnd (Port I) (marker b) T ((k,i), d-k,j) = ∑' p, f p k := by
      rw [onSnd_apply, marker, onFst_apply]
      refine produces_convOp _ _ _ _ ?_
      convert ((Equiv.addRight k).hasSum_iff.mpr s.hasSum) using 1
      funext p
      simp only [f, Function.comp_apply, show Equiv.addRight k p = p + k from rfl,
        add_sub_cancel_right]
      rw [add_comm p k, sub_add_eq_sub_sub]
    rw [g]
    exact s.hasSum
  · symm
    rw [marker, onFst_apply]
    refine produces_convOp _ _ _ _ ((hs.hasSum.mul_left _).prod_fiberwise ?_)
    intro p
    exact ((pairDiag_sum ht n p i j).mul_left (b (d-p))).congr_fun fun _ => mul_left_comm ..

theorem pairDiag_marker_left (ht : Summable T) {b : Arr (Λ 3)} (hb : Summable b)
    (hm : Summable (onFst (Port J) (marker b) T)) (n : ℝ) :
    pairDiag n (onFst (Port J) (marker b) T) = marker b (pairDiag n T) := by
  funext ⟨d, i, j⟩
  have hs : Summable (swapPair T) := ht.comp_injective Prod.swap_injective
  rw [← pairDiag_swap hm, swapPair_onFst, pairDiag_marker_right hs hb]
  simp only [marker, onFst_apply, pairDiag_swap ht]

/-! ## Light -/

namespace Streak

attribute [local instance] makePairBounds

variable [Freq] {X Y : Hy ℝ} {𝓥 : Venue}

/-- Rapid HS control together with a favorable diagonal estimate. -/
structure Lamp (T : Hy (FPair I J)) (X : Hy ℝ) : Prop where
  weighs : Weighs .weak T X
  diag (v : ℝ) (hv : 0 ≤ v) : OBall sharp (vsob (0.9+v)) (pairDiag N T) (N ^ v * X)

/-- A smooth background pair (unit cost) for cubic stress. -/
structure Gloss (𝓥 : Venue) (Z : Hy (FPair I I)) [Fintype I] : Prop where
  weighs : Weighs .strong Z 1
  diag {J K : Type} [Fintype J] [Fintype K] {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
    {a b : ℝ} (ha : InkOp 𝓥.wide sharp a A) (hb : InkOp 𝓥.wide sharp b B)
    (ra : Ev (RealOp A)) (rb : Ev (RealOp B)) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (crossOp A B Z)) (N ^ (a+b))

/-- Diagonal estimates after wide paints with one leg narrow. -/
structure Light (𝓥 : Venue) (Z : Hy (FPair I I)) (X : Hy ℝ) [Fintype I] : Prop where
  cross : ∀ {J K : Type} [Fintype J] [Fintype K] {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
    {a b : ℝ}, InkOp 𝓥.wide sharp a A → InkOp 𝓥.wide sharp b B →
    Ev (RealOp A) → Ev (RealOp B) →
    (InkOp 𝓥.narrow sharp a A ∨ InkOp 𝓥.narrow sharp b B) →
    Lamp (crossOp A B Z) (N ^ (a+b) * X)

namespace Lamp

variable {S T : Hy (FPair I J)}

theorem trans (h : Lamp S X) (g : X ≲[sharp] Y) : Lamp S Y :=
  ⟨h.weighs.trans g, fun v hv => (h.diag v hv).trans (.mul .rfl g)⟩

theorem congr (h : Lamp S X) (e : Ev (S = T)) : Lamp T X :=
  ⟨h.weighs.congr e, fun v hv => (h.diag v hv).congr (e.mono (congrArg _))⟩

theorem zero : Lamp (0 : Hy (FPair I J)) X :=
  ⟨.zero, fun _ _ => by simp only [map_zero]; exact RBall.zero⟩

theorem add (h : Lamp S X) (g : Lamp T X) : Lamp (S+T) X :=
  ⟨h.weighs.add g.weighs, fun v hv => by
    simp only [map_add]
    exact (h.diag v hv).add (g.diag v hv)⟩

theorem of_sub (h : Lamp S X) (g : Lamp (T-S) X) : Lamp T X :=
  (g.add h).congr (.of_forall (sub_add_cancel ..))

theorem dim (h : Weighs .weak T (N ^ (-0.9:ℝ) * X)) : Lamp T X where
  weighs := h.trans (by fgrow [Freq.huge.one_lt])
  diag v hv := (PairBoundsAPI.diag h (add_nonneg (by norm_num) hv)).trans
    (by fgrow [Freq.huge.pos])

theorem of_pearl [QTAPI] [Fintype I] [Fintype J] {m : ℝ}
    (h : Pearl 𝓥.wide m T) : Lamp T (N ^ m) where
  weighs := Weighs.down h.cost _
  diag v hv := by
    have p := Freq.huge.one_lt.mono (fun g => Real.one_le_rpow g.le hv)
    exact (𝓥.diag h _).trans (by fgrow [p])

end Lamp

namespace Light

variable [Fintype I] {Z W : Hy (FPair I I)}

theorem trans (h : Light 𝓥 Z X) (g : X ≲[sharp] Y) : Light 𝓥 Z Y :=
  ⟨fun ha hb ra rb n => (h.cross ha hb ra rb n).trans (.mul .rfl g)⟩

theorem congr (h : Light 𝓥 Z X) (e : Ev (Z = W)) : Light 𝓥 W X :=
  ⟨fun ha hb ra rb n => (h.cross ha hb ra rb n).congr (e.mono (congrArg _))⟩

theorem zero : Light 𝓥 (0 : Hy (FPair I I)) X :=
  ⟨fun _ _ _ _ _ => by simp only [map_zero]; exact .zero⟩

theorem add (h : Light 𝓥 Z X) (g : Light 𝓥 W X) : Light 𝓥 (Z+W) X :=
  ⟨fun ha hb ra rb n => by
    simp only [map_add]
    exact (h.cross ha hb ra rb n).add (g.cross ha hb ra rb n)⟩

theorem sum {ι : Type} {f : Hy (ι → FPair I I)} {r : Finset ι}
    (h : ∀ j ∈ r, Light 𝓥 (f j) X) :
    Light 𝓥 (∑ j ∈ r, f j) X := by
  classical
  induction r using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Light

variable [Fintype I] [Fintype J] {K : Type} [Fintype K]
  {Z : Hy (FPair I I)} {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {m a b : ℝ}
  [QTAPI]

private theorem cross_pearl (h : Pearl 𝓥.wide m Z)
    (ha : InkOp 𝓥.wide sharp a A) (hb : InkOp 𝓥.wide sharp b B) (rb : Ev (RealOp B)) :
    Pearl 𝓥.wide (a+b+m) (crossOp A B Z) := by
  simp only [crossOp_eq, LinearMap.comp_apply]
  exact ((h.right hb rb).left ha).cong_order (by abel)

theorem Light.of_pearl (h : Pearl 𝓥.wide m Z) : Light 𝓥 Z (N ^ m) :=
  ⟨fun ha hb _ rb _ =>
    (Lamp.of_pearl (cross_pearl h ha hb rb)).trans (by fgrow [Freq.huge.pos])⟩

private theorem cross_weighs {p : Paint} [p.Law] {i : Tier} (h : Weighs i Z X)
    (ha : InkOp p sharp a A) (hb : InkOp p sharp b B) :
    Weighs i (crossOp A B Z) (N ^ (a+b) * X) := by
  simp only [crossOp_eq, LinearMap.comp_apply]
  exact ((h.right hb.acts .left).left ha.acts .left).trans (by fgrow [Freq.huge.pos])

theorem Light.dim (h : Weighs .weak Z (N ^ (-0.9:ℝ) * X)) : Light 𝓥 Z X :=
  ⟨fun ha hb _ _ _ => .dim ((cross_weighs h ha hb).trans (by fgrow []))⟩

theorem Gloss.of_pearl (h : Pearl 𝓥.wide 0 Z) : Gloss 𝓥 Z where
  weighs := by simpa only [Real.rpow_zero] using! h.cost
  diag ha hb _ rb s := 𝓥.diag ((cross_pearl h ha hb rb).cong_order (add_zero _)) s

theorem Gloss.swap (hz : Gloss 𝓥 Z) : Gloss 𝓥 (swapPair Z) where
  weighs := hz.weighs.swap
  diag := by
    intro J K _ _ A B a b ha hb ra rb s
    have he : Ev (crossOp A B (swapPair Z) = swapPair (crossOp B A Z)) := by
      simp only [crossOp_eq, LinearMap.comp_apply, swapPair_onFst, swapPair_onSnd]
      exact hz.weighs.swap.separate ha.acts.reg hb.acts.reg
    have ht := (cross_weighs hz.weighs hb ha).pair.summable
    rw [add_comm a b]
    refine RBall.of_pr (w := sob s) ?_
    rintro ⟨i,j⟩
    refine ((hz.diag hb ha rb ra s).pr (j,i)).congr ?_
    filter_upwards [he, ht] with _ he ht
    funext d
    rw [he, pr_apply, pr_apply, pairDiag_swap ht]

/-! ## Touching the diagonal -/

variable {f : Hy (Arr (Λ 3))}

omit [QTAPI] [Fintype I] in
private theorem thin_diag (hf : Thin 1 f X) {u : Hy (FSeq 3 I)}
    (hu : ∀ s : ℝ, OBall sharp (vsob s) u Y) (v : ℝ) (hv : 0 ≤ v) :
    OBall sharp (vsob (0.9+v)) (marker f u) (N ^ v * (Y * X)) := by
  have hs : SobProd 3 (1+v) (2+v) (0.9+v) :=
    .inl (by push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have hm := (conv_bd hs (hf v hv)).onFst (fun [_] => (1 : Wt I))
  simp only [Wt.prod_one] at hm
  refine (hm.ap (hu _)).trans ?_
  have p : Ev (μ N ^ v ≤ N ^ v) := Freq.huge.one_lt.mono fun g =>
    Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans g.le) _)
      ((Real.rpow_le_rpow_of_exponent_le g.le (by norm_num : (0.9999 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)) hv
  fgrow [p, μpos]

omit [QTAPI] in
private theorem touch {T : Hy (FPair J K)} (h : Weighs .strong T Y)
    (hd : ∀ s : ℝ, OBall sharp (vsob s) (pairDiag N T) Y)
    (hf : Thin 1 f X) :
    Lamp (onFst (Port K) (marker f) T) (Y*X) ∧ Lamp (onSnd (Port J) (marker f) T) (Y*X) := by
  have g := hf.lower zero_le_one
  have l := h.left (g.acts .weak) .right
  have r := h.right (g.acts .weak) .right
  rw [show (X * Y : Hy ℝ) = (Y * X : Hy ℝ) from funext fun _ => mul_comm ..] at l r
  refine ⟨⟨l, fun v hv => (thin_diag hf hd v hv).congr ?_⟩,
    ⟨r, fun v hv => (thin_diag hf hd v hv).congr ?_⟩⟩
  · filter_upwards [h.pair.summable, hf.fits 2, l.pair.summable] with _ ht hf hm
    exact (pairDiag_marker_left ht (hf.summable_sob (by norm_num)) hm N).symm
  · filter_upwards [h.pair.summable, hf.fits 2] with _ ht hf
    exact (pairDiag_marker_right ht (hf.summable_sob (by norm_num)) N).symm

theorem Gloss.touch (h : Gloss 𝓥 Z) (hf : Thin 1 f X)
    (ha : InkOp 𝓥.wide sharp a A) (hb : InkOp 𝓥.wide sharp b B)
    (ra : Ev (RealOp A)) (rb : Ev (RealOp B)) :
    Lamp (crossOp (marker f ∘ₗ A) B Z) (N ^ (a+b) * X) ∧
    Lamp (crossOp A (marker f ∘ₗ B) Z) (N ^ (a+b) * X) := by
  obtain ⟨l, r⟩ := Streak.touch
    ((cross_weighs h.weighs ha hb).trans (by fgrow [])) (h.diag ha hb ra rb) hf
  simp only [crossOp_eq, onFst_comp, onSnd_comp, LinearMap.comp_apply] at *
  refine ⟨l, r.congr ?_⟩
  exact ((h.weighs.right hb.acts .left).separate ha.acts.reg hf.reg).mono Eq.symm

/-- Mark on first leg. Cross to the second leg if it is
the one with narrow paint; pull through the paint at good cost;
then touch the diagonal. -/
theorem Chime.light (hz : Chime 𝓥 Z) (hg : Gloss 𝓥 Z)
    (hf : Thin 1 f X) (hc : 𝓥.coherent f) :
    Light 𝓥 (onFst (Port I) (stamp N f) Z) X where
  cross := by
    intro J K _ _ A B a b ha hb ra rb n
    have h : Thin (Tier.weak.s+1) f X := by simpa only [Tier.s, zero_add] using hf
    have g := h.floats (I := I) .weak hc
    obtain ⟨l,r⟩ := hg.touch hf ha hb ra rb
    rcases n with na | nb
    · refine l.of_sub (.dim ?_)
      have x := (hz.weighs.right hb.acts .left).left (h.pull_marker .weak hc na).symm .right
      simp only [map_sub, LinearMap.sub_apply, onFst_comp, LinearMap.comp_apply] at x
      refine (x.trans (by fgrow [Freq.huge.one_lt])).congr ?_
      filter_upwards [hz.weighs.separate g.lift.reg hb.acts.reg] with _ e
      simp only [crossOp_eq, onFst_comp, LinearMap.comp_apply, e]
    · refine r.of_sub (.dim ?_)
      have x := (hz.weighs.right (h.pull_marker .weak hc nb).symm .right).left ha.acts .left
      have y := cross_weighs (g.cross hz) ha hb
      simp only [crossOp_eq, map_sub, LinearMap.sub_apply, onSnd_comp,
        LinearMap.comp_apply] at x y ⊢
      exact (y.trans (by fgrow [Freq.huge.one_lt])).sub_trans
        (x.trans (by fgrow [Freq.huge.one_lt]))

end Streak

end

/-!
# Intermediate smooth-pair contract for covariance transport

`PairSheet.Valid` says the slot presentation is appropriate for
marked-pair estimates in a venue. (The special low slot produces
coherent fields.) `BasisValid` says we have a supply of pairs:
smooth paths with cancellation to high accuracy against the smooth
operators in the base system.
-/

open Micro Ultra Streak Set

local notation "N" => Freq.N

section

variable [Freq] {I : Type} [Fintype I] {X Y : Indices}

structure PairSheet.Valid (𝓥 : Venue) (s : Hy (PairSheet I X Y)) : Prop where
  base : Coat 𝓥.narrow s.base
  L : SmoothSlot 𝓥.wide (-1) s.L
  U : SmoothSlot 𝓥.wide 0 s.U
  coh (t : Hy ℝ) (x : Hy (FSeq 3 I)) (j : X.L) :
    𝓥.coherent (pr j (s.L.inGal N t x))

theorem Good.sheet {s : Hy (Sys I X)} (h : Good s) :
    PairSheet.Valid .std s.sheet :=
  ⟨h.coat, h.L.weak, h.U₀.weak, fun _ _ _ => trivial⟩

variable (𝓥 : Venue)

/-- Basis coefficient. -/
structure BasisItem (w : Hy (PairPath I)) : Prop where
  path : Ev (PairCOne N (Icc 0 1) w)
  pearl {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) → Pearl 𝓥.wide 0 (w.1 t)
  pearl' {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) → Pearl 𝓥.wide 0 (w.2 t)
  chime {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) → Chime 𝓥 (w.1 t)

/-- Approximate transport at zero and two orders in frozen lower arguments. -/
structure BasisValid (s : Hy (Sys I X)) (q : Hy (Spectrum I))
    (c : Hy (CovBasis I X.L)) : Prop where
  base : BasisItem 𝓥 c.base
  lin (j : X.L) : BasisItem 𝓥 (c.lin j)
  quad (j k : X.L) : BasisItem 𝓥 (c.quad j k)
  close {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) →
    Pearl 𝓥.wide (-1) (c.base.1 t - target N (qsum q t))
  resid {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) →
    Pearl 𝓥.wide (-1) (c.base.resid (s.lin N t) t)
  first {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) → ∀ j : X.L,
    Pearl 𝓥.wide 0 (lyap (s.lin N t) ((c.lin j).1 t) +
      lyap (s.prefOne N t j) (c.base.1 t))
  second {t : Hy ℝ} : Ev (t ∈ Icc (0 : ℝ) 1) → ∀ j k : X.L,
    Pearl 𝓥.wide 0 (c.second s N t j k + c.second s N t k j)

end

class CovBasisAPI [Engine] [Spectral] : Prop where
  exists_basis [Freq] [Later] {I : Type} [Fintype I] {Y : Indices}
      {s : Hy (Sys I Y)} (hs : Good s) {q : Hy (Spectrum I)} (hq : Model s q) :
    ∃ (𝓥 : Venue) (X : Indices) (p : Hy (PairSheet I X Y)) (c : Hy (CovBasis I X.L)),
      @s = (fun [UIdx] => p.sys) ∧ PairSheet.Valid 𝓥 p ∧ BasisValid 𝓥 p.base q c

/-! ## Entrywise path rule -/

namespace Streak

variable {D : Set ℝ} {I J : Type}

/-- C¹ entry by entry. -/
structure Step (D : Set ℝ) (x x' : ℝ → Arr I) : Prop where
  deriv : PathDerivOn D x x'
  cont' : ContinuousOn x' D

namespace Step

variable {x x' : ℝ → Arr I}

private theorem sum_cont {A : ℝ → Op I J} {S : Set I}
    (hS : S.Finite)
    (hs : ∀ t ∈ D, Supported S (x t)) (hx : ContinuousOn x D)
    (ha : ∀ j i, ContinuousOn (fun t => mat (A t) j i) D) :
    ContinuousOn (fun t => A t (x t)) D := by
  let := hS.fintype
  refine continuousOn_pi.mpr fun j => ?_
  refine ContinuousOn.congr (continuousOn_finsetSum Finset.univ
    (fun (i : S) _ => (ha j i).mul (continuousOn_pi.mp hx i))) ?_
  exact fun t ht => apply_eq_sum (.inr (hs t ht)) _

theorem apply (h : Step D x x') {S : Set I} (hS : S.Finite)
    (hs : ∀ t ∈ D, Supported S (x t)) (hs' : ∀ t ∈ D, Supported S (x' t))
    {A B : ℝ → Op I J} (ha : EntryDerivOn D A B)
    (hb : ∀ j i, ContinuousOn (fun t => mat (B t) j i) D) :
    Step D (fun t => A t (x t)) (fun t => B t (x t) + A t (x' t)) where
  cont' := (sum_cont hS hs h.deriv.continuousOn hb).add (sum_cont hS hs' h.cont'
    fun j i t ht => (ha j i t ht).continuousWithinAt)
  deriv := by
    let := hS.fintype
    intro j t ht
    dsimp only
    rw [Pi.add_apply, apply_eq_sum (.inr (hs t ht)), apply_eq_sum (.inr (hs' t ht)),
      ← Finset.sum_add_distrib]
    exact (HasDerivWithinAt.fun_sum fun (i : S) _ => (ha j i t ht).fun_mul (h.deriv i t ht)).congr
      (fun v hv => apply_eq_sum (.inr (hs v hv)) _) (apply_eq_sum (.inr (hs t ht)) _)

end Step

end Streak

/-! ## Target before clipping -/

namespace CovCalc

variable {I J : Type}

lemma toPair_lp (A : FOp 3 J I) (p : ℝ) :
    toPair (A ∘ₗ lpLow p) = onSnd (Port I) (lpLow p) (toPair A) := by
  funext k
  rw [onSnd_apply, lpLow_apply, toPair_apply, toPair_apply, lpLow, mat_comp_diagOp, mul_comm]
  simp only [revFreq, freq_neg, lpLowSym_neg]

/-- The untruncated pair quantization. -/
abbrev raw [Fintype J] : MSym 3 J I →ₗ[ℂ] FPair I J := toPair ∘ₗ qt 0

lemma target_raw [Fintype J] (p : ℝ) (a : MSym 3 J I) :
    target p a =
      onFst (Port J) (lpLow (p^2)) (onSnd (Port I) (lpLow (p^2)) (raw a)) := by
  rw [target_def, toPair_comp, toPair_lp]
  rfl

end CovCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
