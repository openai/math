module

public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Form.Slope
import OAI.NumberTheory.BSD.Cat.Form.PoleTensor
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN

/-!
# Stock calculus

* `Stock.trade_paid`: trade along a generic isomorphism whose pole cost is budgeted.
* `Stock.trade_tens`: reversible trade amplifying with neutral tensor factor.
* `Stock.Trade.fee_le`: fee bound also without spectator.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting.Stock
open ShaFiniteness Stage Obj AC OrderDual

variable {A : AC} [A.Tensor] {ι : Type} {S T : Stock A ι}

lemma tested_eq (S : Stock A ι) (t : Trial A ι) :
    S.tested t = ⨆ j, S.cut (t.σ j) ⊗ᵈ t.k j := rfl

lemma Sound.tested_good (s : S.Sound) (t : Trial A ι) :
    (S.obj ⊗ᵦ t.K).DGood (S.tested t) := by
  rw [tested_eq]
  exact Bundle.dgood_iSup _ (fun j => (s.good _).good.cross (t.good j).good)

lemma Sound.tested_rank_pos (s : S.Sound) (t : Trial A ι) :
    0 < (S.obj ⊗ᵦ t.K).rank := by
  rw [Bundle.rank_tens]
  exact mul_pos s.rank_pos t.rank_pos

lemma tested_dmap (t : Trial A ι) (e : T.obj.fiber ≅ₒ S.obj.fiber)
    (hc : ∀ i, e.hom.dmap (S.cut i) = T.cut i) :
    (e.hom ⊗ₕ t.K.fiber.id).dmap (S.tested t) = T.tested t := by
  rw [tested_eq, tested_eq, (e.hom ⊗ₕ t.K.fiber.id).dgc.l_iSup]
  refine iSup_congr fun _ => ?_
  rw [Hom.dmap_tens_epi e.surjective Function.surjective_id, Hom.id_dmap, hc]

/-- A per-rank pole budget gives an additive fee budget under all trials:
tensor the paid map with the spectator identity. Good inputs guarantee
real prices, and joins of tested packets transfer exactly since the map
is a generic isomorphism. -/
lemma trade_paid {b : ℝ} (e : T.obj.fiber ≅ₒ S.obj.fiber)
    (hc : ∀ i, e.hom.dmap (S.cut i) = T.cut i)
    (hp : T.obj.Paid S.obj e.hom (T.obj.rank * b)) (s : S.Sound) :
    S.Trade T 1 b := by
  have r : T.obj.rank = S.obj.rank := e.vol_eq
  refine ⟨s, ⟨r.symm ▸ s.rank_pos, fun i => ?_⟩, fun t => ?_⟩
  · rw [← hc]
    exact hp.rational.good_comap (s.good i).good
  · have r' : (T.obj ⊗ᵦ t.K).rank = (S.obj ⊗ᵦ t.K).rank := by
      rw [Bundle.rank_tens, Bundle.rank_tens, r]
    have hz := s.tested_rank_pos t
    rw [one_mul, rate, rate, r', div_le_iff₀ hz, add_mul,
      div_mul_cancel₀ _ hz.ne', ← r', Bundle.rank_tens,
      mul_comm b, mul_right_comm, ← tested_dmap t e hc]
    exact (hp.tens_id _).quot_le_comap (e.tens (.refl _)).surjective (s.tested_good t).good

variable {B D K : A.Bundle}

private lemma fee_cylinder {U : B.DCut} (hu : B.DGood U) (n : K.Neutral) :
    (B ⊗ᵦ K).fee (U ⊗ᵈ ⊤) = B.fee U * K.rank := by
  rw [Bundle.fee, DCut.ofDual_tens, ofDual_top, Cut.cross_bot, Bundle.mass_tens,
    Bundle.price_tens_top _ _ hu.good, (K.neutral_iff.mp n).1,
    mul_zero, mul_zero, add_zero, add_zero, Bundle.fee, sub_mul]

lemma Trade.fee_le {m b : ℝ} (h : S.Trade T m b) (i : ι) :
    T.fee i ≤ m * S.fee i + b := by
  let t : Trial A ι :=
    { τ := Unit
      σ := fun _ => i
      K := A.unit
      k := fun _ => ⊤
      rank_pos := by rw [Bundle.rank_unit]; exact zero_lt_one
      neutral := A.neutral_unit
      good := fun _ => A.unit.dgood_top }
  have hrate (R : Stock A ι) (s : R.Sound) : R.rate t = R.fee i := by
    have hh : R.tested t = R.cut i ⊗ᵈ ⊤ := by
      rw [tested_eq]
      change (⨆ _ : Unit, R.cut i ⊗ᵈ (⊤ : t.K.DCut)) = _
      exact iSup_const
    rw [rate, hh, Bundle.rank_tens, fee_cylinder (s.good i) t.neutral,
      mul_div_mul_right _ _ t.rank_pos.ne']
    rfl
  rw [← hrate S h.src, ← hrate T h.tgt]
  exact h.bound t

private lemma rate_cylinder (e : D ≅ᵦ B ⊗ᵦ K) {U : B.DCut} (hu : B.DGood U)
    (rk : 0 < K.rank) (n : K.Neutral) :
    D.fee (e.fiber.hom.dmap (U ⊗ᵈ ⊤)) / D.rank = B.fee U / B.rank := by
  rw [Bundle.fee, e.mass_eq, Hom.ofDual_dmap, e.price_comap]
  change (B ⊗ᵦ K).fee (U ⊗ᵈ ⊤) / _ = _
  rw [fee_cylinder hu n, e.rank_eq, Bundle.rank_tens, mul_div_mul_right _ _ rk.ne']

private lemma good_cylinder [A.Tilted] (e : D ≅ᵦ B ⊗ᵦ K) (U : B.DCut)
    (rk : 0 < K.rank) :
    D.DGood (e.fiber.hom.dmap (U ⊗ᵈ ⊤)) ↔ B.DGood U := by
  rw [Bundle.DGood, Hom.ofDual_dmap, e.good_comap, DCut.ofDual_tens,
    ofDual_top, Cut.cross_bot, B.good_tens_top_iff K rk]
  rfl

open scoped HeckeWeil.AR.DualLen in
private lemma iSup_cylinder {X Y : A.G.Obj} [Finite ι] (U : ι → X.DCut) :
    (⨆ i, U i) ⊗ᵈ (⊤ : Y.DCut) = ⨆ i, U i ⊗ᵈ ⊤ := by
  let := Fintype.ofFinite ι
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using!
    map_finset_sup (X.drect Y).left Finset.univ U

private def slide (e : D ≅ᵦ B ⊗ᵦ K) (Z : A.Bundle) :
    D ⊗ᵦ Z ≅ᵦ (B ⊗ᵦ Z) ⊗ᵦ K :=
  ((e.tens (.refl Z)).trans (B.assoc K Z)).trans
    (((Bundle.Iso.refl B).tens (K.braid Z)).trans (B.assoc Z K).symm)

private lemma dmap_slide (e : D ≅ᵦ B ⊗ᵦ K) (Z : A.Bundle)
    (U : B.DCut) (V : Z.DCut) (W : K.DCut) :
    (slide e Z).fiber.hom.dmap ((U ⊗ᵈ V) ⊗ᵈ W) = e.fiber.hom.dmap (U ⊗ᵈ W) ⊗ᵈ V := by
  -- dmap through the reassociations and swap.
  let a := B.fiber.assoc K.fiber Z.fiber
  let b := K.fiber.braid Z.fiber
  let c := B.fiber.assoc Z.fiber K.fiber
  change (e.fiber.hom ⊗ₕ (Iso.refl _).hom).dmap (a.hom.dmap
    (((Iso.refl _).hom ⊗ₕ b.hom).dmap (c.symm.hom.dmap ((U ⊗ᵈ V) ⊗ᵈ W)))) = _
  unfold a b c
  rw [dmap_assoc_symm_tens, Iso.dmap_tens, dmap_braid_tens,
    dmap_assoc_tens, Iso.dmap_tens]
  rfl

/-- Amplifying by a positive-rank neutral factor preserves fees under all
trials. To evaluate tested fees, slide the new factor behind the spectator:
trial cuts become cylinders. To infer soundness of the smaller stock from
that of the larger one, we rely on tilt for reflection of goodness. -/
lemma trade_tens [A.Tilted] (e : T.obj ≅ᵦ S.obj ⊗ᵦ K)
    (hc : ∀ i, e.fiber.hom.dmap (S.cut i ⊗ᵈ ⊤) = T.cut i)
    (rk : 0 < K.rank) (n : K.Neutral) (s : S.Sound ∨ T.Sound) :
    S.Trade T 1 0 ∧ T.Trade S 1 0 := by
  have rank : 0 < T.obj.rank ↔ 0 < S.obj.rank := by
    rw [e.rank_eq, Bundle.rank_tens, mul_pos_iff_of_pos_right rk]
  have good i : T.obj.DGood (T.cut i) ↔ S.obj.DGood (S.cut i) := by
    rw [← hc]
    exact good_cylinder e _ rk
  have s₁ : S.Sound := s.elim id fun h =>
    ⟨rank.mp h.rank_pos, fun i => (good i).mp (h.good i)⟩
  have s₂ : T.Sound :=
    ⟨rank.mpr s₁.rank_pos, fun i => (good i).mpr (s₁.good i)⟩
  have he t : T.rate t = S.rate t := by
    have q : (slide e t.K).fiber.hom.dmap (S.tested t ⊗ᵈ ⊤) = T.tested t := by
      rw [tested_eq, tested_eq, iSup_cylinder, (slide e t.K).fiber.hom.dgc.l_iSup]
      exact iSup_congr fun _ => by rw [dmap_slide, hc]
    rw [rate, ← q]
    exact rate_cylinder _ (s₁.tested_good t) rk n
  exact ⟨⟨s₁, s₂, fun t => by rw [he, one_mul, add_zero]⟩,
         ⟨s₂, s₁, fun t => by rw [he, one_mul, add_zero]⟩⟩

end OAI.NumberTheory.BSD.C13.Casting.Stock
