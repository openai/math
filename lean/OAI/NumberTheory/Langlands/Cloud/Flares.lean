module

public import OAI.NumberTheory.Langlands.Cloud.Widen
public import OAI.NumberTheory.Langlands.Cloud.CloudCompare

/-! Spree tint preserves cylindering. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud
open Depths
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {A : Cloud} {w : {x : ℝ // 0 < x}} {X Y : A.N}

lemma gap_spread (p q : Sb (A.W.aperture w X)) :
    gap (A.spread w X p) (A.spread w X q) = gap p q * w := by
  rw [gap,gap, ← map_inf, sub_mul, aperture_rk p, aperture_rk (p ⊓ q),
    div_mul_cancel₀ _ w.property.ne', div_mul_cancel₀ _ w.property.ne']
  rfl

lemma dist_spread (p q : Sb (A.W.aperture w X)) :
    dist (A.spread w X p) (A.spread w X q) = dist p q * w := by
  change gap _ _ + gap _ _ = (gap p q + gap q p) * _
  rw [gap_spread,gap_spread,add_mul]

variable [QLinear A.C]

lemma cyl_spread (p : Sb (A.W.aperture w X)) :
    A.spread w (X ⊗ₒ Y) ((A.armorPullback w).cyl Y p) =
      A.R.cyl Y (A.spread w X p) := by
  have e := (A.armorCompare w).cyl p Y
  erw [armorCompare_sb,armorCompare_sb] at e
  exact e

namespace Spree

omit [QLinear A.C] in
lemma tint_inc {B : Cloud} {F : AF A.N B.N}
    (s : A.Spree B F)
    (f : Mor X Y) {p q}
    (h : ((A.W.aperture w).map f).push p ≤ q) :
    ((B.W.aperture w).map (F.map f)).push (s.tintWash w X p) ≤ s.tintWash w Y q := by
  apply (B.spread w _).le_iff_le.mp
  rw [spread_push,spread_tintWash,spread_tintWash]
  have h' := (A.spread w Y).monotone h
  rw [spread_push] at h'
  exact s.inc f h'

variable {B : Cloud} [QLinear B.C] {F : TFun A.N B.N}
variable {s : A.Spree B F.toAF}

lemma tint_cyl (h : s.Whisk Y (F Y) (fun X => F.mul X Y))
    (p : Sb (A.W.aperture w X)) :
    s.tintWash w _ ((A.armorPullback w).cyl Y p) =
      ((B.armorPullback w).pull F).cyl Y (s.tintWash w _ p) := by
  apply (B.spread w (F (X ⊗ₒ Y))).injective
  erw [spread_tintWash, cyl_spread, h]
  change _ =
    B.spread w (F (X ⊗ₒ Y)) (((B.W.aperture w).map (F.mul X Y).hom).push
      ((B.armorPullback w).cyl (F Y) (s.tintWash w _ p)))
  erw [spread_push,cyl_spread,spread_tintWash]
  rfl

end Spree
end OAI.NumberTheory.Langlands.Cloud
