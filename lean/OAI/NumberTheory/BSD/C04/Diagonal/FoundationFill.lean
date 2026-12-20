module

public import OAI.NumberTheory.BSD.C04.Diagonal.Tools
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.Place.Loss
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.Central.Arith.Down
import OAI.NumberTheory.BSD.C03.Slope.HNBetween
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C08.Sections.Conv
import OAI.NumberTheory.BSD.C14.Box.PlaceLength
import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Category toolkit

Supplies `ToolKit`: rebate by the loss inequality; tensor prefixes by boxes
with fixed left side; and calls on dual cuts via interval slope laws.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

open AC

private lemma pairwise (S : ArithSys) {E : Geo} (C : Climate E) :
    Pairwise fun v w : C.Site => (v.place S).coprime (w.place S) := by
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  change (S.spot v).coprime (S.spot w)
  obtain rfl | hne := eq_or_ne p q
  · exact (S.splits C.F _).pairwise (fun e => h (by rw [e]))
  · refine ⟨fun s t {_} L => (S.spot v).shift_commute (S.spot w) s t L, fun Z hv hw => ?_⟩
    exact (S.coprime_place (Subtype.val_injective.ne hne)).disjoint Z
      ((S.branch v).each.isLocal hv) ((S.branch w).each.isLocal hw)

private lemma excess_loss {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B : A.Bundle)
    {x y : B.DCut} (gx : B.DGood x) (gy : B.DGood y) :
    v.n * excess v t B x y = v.altLoss t B.id (ofDual y) (ofDual x) := by
  rw [excess, v.altLoss_id t gy.good gx.good, v.dlen_sp t (gy.good.inf gx.good),
    DCut.gap_def, DCut.gap_def, gap_eq, gap_eq, Place.ofDual_dspec, Place.ofDual_dspec,
    Place.len_specL, Place.specL, Place.specL, v.spec_eq_sp t gy.good, v.spec_eq_sp t gx.good,
    ← map_inf (v.wrapR t B), BarePlace.len_wrapR, BarePlace.ord_len, mul_sub v.n,
    mul_sub v.n, mul_div_cancel₀ _ v.n_pos.ne']
  ring

private lemma collect (S : ArithSys) {E : Geo} (C : Climate E) (B : S.A.Bundle) {x y : B.DCut}
    (gx : B.DGood x) (gy : B.DGood y) {f : C.Site → ℝ} {r : ℝ}
    (hs : HasSum (fun v : C.Site => v.2.weight * f v) r)
    (he : ∀ v : C.Site, ∃ t, f v ≤ excess (v.place S) t B x y) :
    r + B.fee (x ⊓ y) + B.fee (x ⊔ y) ≤ B.fee x + B.fee y := by
  choose t ht using he
  have hr : r ≤ B.id.regret (ofDual y) (ofDual x) := by
    let V (v : C.Site) := (v.place S).toBarePlace
    apply le_trans _ (BarePlace.tsum_altLoss_le V t B.id gy.good gx.good (pairwise S C))
    refine hasSum_le (fun v => ?_) hs
      (BarePlace.summable_altLoss V t B.id gy.good gx.good (pairwise S C)).hasSum
    rw [← excess_loss (v.place S) _ B gx gy, ← S.n_spot]
    exact mul_le_mul_of_nonneg_left (ht v) (v.place S).n_pos.le
  rw [Bundle.Hom.regret_id, sup_comm, inf_comm] at hr
  simp only [Bundle.fee, ofDual_sup, ofDual_inf]
  cash only [hr]

private lemma image_call {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D) {y} (gy : D.DGood y)
    (t : ℝ) :
    B.qFee (f.fiber.dmap y) t ≤ D.qFee y t :=
  (f.fewerBetween (gy.good.comap f) le_top gy.good le_top (top_inf_eq _) le_top).call_le t

section
variable {A : AC} (B : A.Bundle) {x} (gx : B.DGood x)

private def law (X : B.DCut) := B.D.lawBetween (ofDual X) ⊤

include gx in
private lemma call_law : (law B x).call = B.qFee x :=
  B.closed_D.call_lawBetween gx.good le_top B.good_top

include gx in
private lemma mass_law : (law B x).mass = len x := by
  simp [law, B.closed_D.mass_lawBetween gx.good le_top B.good_top, DCut.len_def]

end

section
variable {A : AC} [A.Tensor] [A.Tilted] (B D : A.Bundle) {x y}
  (gx : B.DGood x) (gy : D.DGood y)
include gx gy

private lemma good_tensor : (B ⊗ᵦ D).DGood (x ⊗ᵈ y) :=
  ((B.tilted D).grid B.closed_D D.closed_D (B ⊗ᵦ D).closed_D).reg_cross gx.good gy.good

private lemma tensor_call (s t : ℝ) :
    (B ⊗ᵦ D).qFee (x ⊗ᵈ y) (s+t) ≤ len y * B.qFee x s + len x * D.qFee y t := by
  have hl : law (B ⊗ᵦ D) (x ⊗ᵈ y) = law B x * law D y :=
    ((B.tilted D).cellConv B.closed_D D.closed_D (B ⊗ᵦ D).closed_D).cross gx.good gy.good
  rw [← call_law _ (good_tensor _ _ gx gy), ← call_law _ gx, ← call_law _ gy, hl,
    ← mass_law _ gx, ← mass_law _ gy, mul_comm (law D y).mass]
  exact Law.call_mul_add_le ..

end

private lemma tensor_span {A : AC} [A.Tensor] [A.TorsionComplete] [BarePlace.EvalGap]
    (v : A.Place) {t s}
    (h : s ≤ t) (B D : A.Bundle)
    {ι : Type} [Finite ι]
    {x : B.DCut} {y : D.DCut} {u : ι → B.DCut} {w : ι → D.DCut}
    (l : ∀ i, v.dspec t B x ≤ v.dspec t B (u i))
    (r : v.dspec t D y ⊓ (v.shorterL h D.obj).drange ≤ ⨆ i, v.dspec t D (w i)) :
    v.dspec t (B ⊗ᵦ D) (x ⊗ᵈ y) ⊓ (v.shorterL h (B ⊗ᵦ D).obj).drange ≤
      ⨆ i, v.dspec t (B ⊗ᵦ D) (u i ⊗ᵈ w i) := by
  let := Fintype.ofFinite ι
  have hs := v.stretch_dbox_dspec_left t B D x
  refine le_trans (le_of_eq ?_) ((hs.mono r).trans ?_)
  · rw [← v.dmap_shorterL_dspec, ← v.dmap_shorterL_dspec, v.dspec_tens, v.dbox_dmap_shorter_right,
      v.dcomap_shorterL_dspec]
  · rw [← Finset.sup_univ_eq_iSup,
      Finset.apply_sup_eq_sup_comp _ hs.sup (v.dbox_bot_right ..), Finset.sup_univ_eq_iSup]
    refine iSup_mono fun i => ?_
    rw [v.dspec_tens]
    exact v.dbox_mono t B D (l i) le_rfl

public theorem foundations [BarePlace.EvalGap] : Foundations where
  tools S := {
    collect := collect S
    tensor_span := tensor_span
    good_tensor := good_tensor
    tensor_call := tensor_call
    image_call := image_call
  }

end OAI.NumberTheory.BSD.Diagonal
