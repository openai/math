module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Squeeze
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AF.InRoll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Quoting a coupon

Globally this argument links two unlike widths: a sleeve per width,
with a metal sensor respectively reached via long and short sleeves.
Issue a quote directly at a common sensor by moving the ticket from
the narrow year's coupon heart into the wide year's **first**, and
then checking joint coverage, revenue scaling and the square by
assembly for the two coupons in the wide heart.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Cache TriCat Filter
open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  {H : Heart} [LengthComplete H.C]
  {d : Mint H} (g : d.Good 1) {R : Row M H.C} {r : Row M d.metal.C.Obj}

include g

/-- Single assembly tips. -/
lemma tip_price {K} {μ} (c : Assembly Ω K μ R.cash)
    (i : r ≅ R.map d.up) :
    Rich Ω d.metal r ∧ Joint d.metal r ∧ d.metal.price.Z r.tgt = (μ Ω : ℂ) := by
  refine ⟨⟨H, d.lift, 1, R, g, inferInstance, ⟨_,_,c⟩, ⟨i.symm⟩⟩, ?_, ?_⟩
  · let := g.metal.integral.iMeasured
    have s : d.lift.Scales 1 := ⟨g.exact, fun X =>
      (g.metal.integral.iMeasured_length (d.lift X)).trans (g.mass X), g.pos.le⟩
    have t := Pair.scale_assembly c s
    intro V h a b hab
    apply (cancel_epi (Row.tgtIso i).inv).mp
    let a' : Mor (d.lift R.tgt) ⟨V, h⟩ := Mor.heart (i.inv.tgt ≫ a)
    let b' : Mor (d.lift R.tgt) ⟨V, h⟩ := Mor.heart (i.inv.tgt ≫ b)
    have e : a' = b' := by
      apply t.ext
      intro z
      apply Mor.unheart_inj
      simp only [a', b']
      change (R.map d.up).cash z ≫ i.inv.tgt ≫ _ = (R.map d.up).cash z ≫ i.inv.tgt ≫ _
      rw [i.inv.comm_assoc, i.inv.comm_assoc, hab]
    have q := congrArg Mor.unheart e
    simp only [a', b'] at q
    exact q
  · rw [d.metal.price.Z_iso (Row.tgtIso i)]
    change d.metal.price.Z (d.lift R.tgt).1 = _
    rw [g.metal.integral.Z_iHeart, g.mass, c.attains, one_mul]

theorem quoted {H' : Heart} [LengthComplete H'.C] {T : Row M H'.C}
    {F : AF H'.C H.C} {σ} (hf : F.Scales σ)
    {t : Row M d.metal.C.Obj}
    {K K' μ} (c : Assembly Ω K μ R.cash) (c' : Assembly Ω K' μ T.cash)
    {k : Mor R.src (F T.src)} (x : ∀ z, k.push (K z) ≤ F.sub (K' z))
    {a} (sw : Switched d.up R (T.map F.inRoll) k r t a) :
    Quote d.metal Ω σ r t a := by
  obtain ⟨i,j,w⟩ := sw
  let U := T.map F.inRoll
  have u : Assembly Ω (fun z => F.sub (K' z)) (fun z => σ * μ z) U.cash :=
    Pair.scale_assembly c' hf
  obtain ⟨long,_,e⟩ := tip_price g c i
  obtain ⟨short,joint,e'⟩ := tip_price g u j
  refine ⟨long, short, joint, ?_, ?_⟩
  · let m : R ⟶ U := ⟨k, _, c.comm u x⟩
    refine ⟨i.hom ≫ Row.mapHom m d.up ≫ j.inv, ?_⟩
    change i.hom.src ≫ d.up.map k ≫ j.inv.src = a
    have eq : j.hom.src ≫ j.inv.src = 𝟙 _ := (Row.srcIso j).hom_inv_id
    rw [← Category.assoc, ← w, Category.assoc, eq, Category.comp_id]
  · rw [e', e, Complex.ofReal_mul, Complex.real_smul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
