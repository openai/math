module

public import OAI.NumberTheory.BSD.C14.Detect.Quote
public import OAI.NumberTheory.BSD.C14.Rates
public import OAI.NumberTheory.BSD.C03.Slope.Joint
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C14.Detect.Rebate
import OAI.NumberTheory.BSD.C14.Box.PlaceLength
import OAI.NumberTheory.BSD.C14.Dual.PenaltyTensor
import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.BSD.C14.Dual.Slope
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {v : A.Place} {T x : ℝ}

/-- The speed flag: a cut exists paying leakage and fee at own-rank rate
less than `x`. -/
@[expose] public def Fast (v : A.Place) (T x : ℝ) (B : A.Bundle) (K : B.DCut) : Prop :=
  ∃ U, B.DGood U ∧ B.fee U + gap (v.dspec T B U) (v.dspec T B K) < x * len U

private abbrev pen (v : A.Place) (T : ℝ) (B : A.Bundle) (K : B.DCut) : A.Bundle :=
  v.penalty T B (v.dspec T B K)

variable {B C : A.Bundle} {K : B.DCut} {L : C.DCut}

public theorem Fast.returning (h : Fast v T (tol*T + tol*T) B K) (hT : 0 < T)
    (n : B.Neutral) {W : ℝ} (hw : 0 < W) :
    ∃ U, Returning v (T/W) W B K U := by
  obtain ⟨U,g,p⟩ := h
  rw [tol,cast_δ] at p
  have low : B.fee U + gap (v.dspec T B U) (v.dspec T B K) < 1e-300 * T * len U := by
    cash only [p,hT,DCut.len_nonneg U]
  have fee := n.fee_nonneg g
  have gap := gap_nonneg (v.dspec T B U) (v.dspec T B K)
  refine ⟨U, g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [DCut.len_bot, mul_zero] at low
    exact low.not_ge (add_nonneg fee gap)
  · rw [div_mul_cancel₀ _ hw.ne']
    exact (le_add_of_nonneg_right gap).trans low.le
  · rw [div_mul_cancel₀ _ hw.ne', ← mul_assoc]
    exact (le_add_of_nonneg_left fee).trans low.le

private lemma fast_iff (hv : v.n = 1) :
    Fast v T x B K ↔ ¬ (pen v T B K).SlopesGE x := by
  rw [AC.Bundle.slopesGE_iff_fee, not_forall]
  apply exists_congr
  intro U
  rw [Classical.not_imp, not_le, v.dgood_penalty]
  exact and_congr_right fun g => by rw [v.fee_penalty T B _ g, hv, one_mul]

private lemma free (hv : v.n = 1) (n : B.Neutral) (K : B.DCut) :
    (pen v T B K).SlopesGE 0 := by
  by_contra h
  obtain ⟨U,g,low⟩ := (fast_iff hv).mpr h
  rw [zero_mul] at low
  exact low.not_ge (add_nonneg (n.fee_nonneg g) (gap_nonneg ..))

private lemma floor (hv : v.n = 1) (K : B.DCut) (J : B.DCut) (g : B.DGood J) :
    x * len J ≤ B.fee J + gap (v.dspec T B J) (v.dspec T B K) + (pen v T B K).put x := by
  have h := ((v.dgood_penalty T B (v.dspec T B K) J).mpr g).le_put x
  rw [v.fee_penalty T B _ g, hv, one_mul] at h
  exact (sub_le_iff_le_add'.mp h)

private lemma through (v : A.Place) (T : ℝ) (f : C ⟶ᵦ B) (h : f.fiber.dmap K ≤ L) :
    (pen v T C L).Integral (pen v T B K) f.fiber :=
  (v.integral_penalty_iff T f ..).mpr (v.dmap_dspec_le T f h)

/-- Speed passes through jointly epic families. -/
public theorem Fast.joint (h : Fast v T x B K) (hv : v.n = 1) {ι : Type*}
    (f : ι → (C ⟶ᵦ B)) (epi : JointEpi fun i => (f i).fiber)
    (le : ∀ i, (f i).fiber.dmap K ≤ L) : Fast v T x C L :=
  (fast_iff hv).mpr fun slow => (fast_iff hv).mp h <|
    AC.Bundle.slopesGE_of_jointEpi (fun _ => slow) (fun i => through v T (f i) (le i)) epi

public theorem Fast.iso (h : Fast v T x B K) (hv : v.n = 1) (e : C ≅ᵦ B)
    (le : e.fiber.hom.dmap K ≤ L) : Fast v T x C L :=
  (fast_iff hv).mpr fun slow => (fast_iff hv).mp h <|
    (through v T e.hom le).slopesGE e.fiber.bijective.2 slow

/-- Tensor with a cheap packet. -/
public theorem Fast.tens [AC.BarePlace.EvalGap] (h : Fast v T x B K)
    {r : ℝ} (good : C.DGood L) (fee : C.fee L ≤ r * len L) (pos : 0 < len L) :
    Fast v T (x+r) (B ⊗ᵦ C) (K ⊗ᵈ L) := by
  obtain ⟨U,g,p⟩ := h
  refine ⟨_, g.tens good, ?_⟩
  rw [B.fee_tens C g good, v.dspec_tens, v.dspec_tens, DCut.len_tens,
    (v.stretch_dbox_dspec_right T B C L).gap_eq]
  cash only [mul_lt_mul_of_pos_right p pos, mul_le_mul_of_nonneg_left fee (DCut.len_nonneg U)]

variable [A.Ambient]

/-- Speed descends along neutral factors. -/
public theorem Fast.cancel (h : Fast v T x (B ⊗ᵦ C) (⊤ ⊗ᵈ L)) (hv : v.n = 1)
    (n : B.Neutral) : Fast v T x C L := by
  rw [fast_iff hv] at *
  have e : B ⊗ᵦ pen v T C L ≅ᵦ pen v T (B ⊗ᵦ C) (⊤ ⊗ᵈ L) := by
    rw [pen, pen, v.dspec_tens, v.dspec_top]
    exact (v.penaltyRight ..).symm
  exact fun slow => h (e.slopesGE_iff.mp (by simpa using n.slopesGE.tens slow))

/-- The roof yields speed. -/
public theorem Roof.peel {Z Y : A.Bundle} {K : (Z ⊗ᵦ Y).DCut} (R : Roof v T x Z Y K)
    (hv : v.n = 1) (hT : 0 < T) (hx : 0 < x) (hx' : x ≤ 1) (zn : Z.Neutral) (yn : Y.Neutral)
    (pz : 0 < Z.rank) (py : 0 < Y.rank) :
    Fast v T (x*T) (Z ⊗ᵦ Y) K := by
  let S := Z ⊗ᵦ Y
  let W := pen v T (Z ⊗ᵦ Y ⊗ᵦ R.D) R.H
  let Q := R.D.sub _ R.good.good
  let f := (Z.assoc Y R.D).hom ∘ᵦ (S.id ⊗ₕᵦ R.D.incl _ R.good.good)
  have e : pen v T S K ⊗ᵦ Q ≅ᵦ pen v T (S ⊗ᵦ Q) (K ⊗ᵈ ⊤) := by
    rw [pen, pen, v.dspec_tens, v.dspec_top]
    exact (v.penaltyLeft ..).symm
  have respects : f.fiber.dmap R.H ≤ K ⊗ᵈ (⊤ : Q.DCut) := by
    change (S.fiber.id ⊗ₕ (ofDual R.L).incl).dmap
      ((Z.fiber.assoc Y.fiber R.D.fiber).hom.dmap R.H) ≤ _
    rw [Hom.dmap_le_iff_le_dcomap, Hom.dcomap_tens_top, Hom.id_dcomap, Cut.dker_incl]
    exact R.support
  have inj : Function.Injective f.fiber :=
    (Z.fiber.assoc Y.fiber R.D.fiber).bijective.1.comp
      (Hom.id_tens_injective (ofDual R.L).incl_injective S.fiber.flat)
  have n := zn.tens (yn.tens R.neutral)
  rw [fast_iff hv]
  refine peel_test v hT hx hx' R.gain n ?_ (pen v T S K) W R.D ?_ rfl R.H
    (free hv n R.H) (floor hv R.H) R.neutral R.good R.fee R.large R.cheap
    ((through v T f respects).lift ∘ᵦ e.hom) (inj.comp e.fiber.bijective.1)
  · rw [Z.rank_tens, Y.rank_tens]
    exact mul_pos pz (mul_pos py R.pos)
  · exact (Z.assoc Y R.D).rank_eq.symm.trans (S.rank_tens _)

end OAI.NumberTheory.BSD.C14.Detect
