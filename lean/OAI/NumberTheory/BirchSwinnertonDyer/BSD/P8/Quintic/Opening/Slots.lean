module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Case
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Pair

/-!
# The five slots in X and the induced pairing
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

local instance field : NumberField H := {}

abbrev O := AlgebraicClosure ℚ
def c : Fiber.Chart O := Fiber.exists_aligned.choose
lemma aligned : Fiber.Aligned c := Fiber.exists_aligned.choose_spec

abbrev b := Wheel.hub F1.toAV labeling c.emb
abbrev W := Wheel.res F1.toAV labeling c.emb
abbrev L := W.absolute

abbrev X5 := Fiber.X F1
abbrev A := Fiber.A F1
abbrev PA : Biext A.toGS A.toGS := L.PA PF
abbrev PX : Biext X5.toGS X5.toGS := W.PX PF
abbrev s : End A.toGS := L.sa
abbrev Λ : End A.toGS := 1 - s
abbrev minD : X5.Hom A := -L.d

open GS.NatHom

@[reassoc] lemma minD_i : minD ≫ L.i = 𝟙 _ - W.s := by
  rw [minD, Preadditive.neg_comp, L.d_i, pow_one, neg_sub]

lemma i_minD : L.i ≫ minD = Λ := by
  rw [minD, Preadditive.comp_neg, L.i_d, pow_one, neg_sub]
  rfl

local notation "η" => algebraMap ℚ H
local notation "j" => AlgHom.id ℚ H

abbrev pr := Fiber.coord F1 j
abbrev kp := Fiber.kcoord F1 j
abbrev chart := Fiber.kcoords F1 j
abbrev coords := Fiber.kcoords F1 c.emb

def split := F1.resBSplit (Fiber.pushout j)

def slot (i : Five) : F1.HomOver X5.toGS H :=
  GS.piι (fun _ : Five => F1.toGS.bc η) i ≫ split.inv

lemma to_pr (r) : split.hom ≫ GS.piπ _ r = pr r := rfl

lemma slot_pr (i r) : slot i ≫ pr r = if i = r then 𝟙 _ else 0 := by
  rw [slot, ← to_pr, Category.assoc, Iso.inv_hom_id_assoc]
  split_ifs with h
  · subst r; exact GS.piι_π_same ..
  · exact GS.piι_π_ne _ h

lemma total : ∑ i, pr i ≫ slot i = 𝟙 _ := by
  simp_rw [← to_pr, slot, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp_rw [← Category.assoc]
  rw [← Preadditive.sum_comp, GS.pi_total]; simp

private lemma across {Y Z : GS ℚ} :
    Function.Injective (fun u : Y.HomOver Z H => u.mapOver c.emb) := by
  have h (p : ℚ →+* O) (e : c.emb.toRingHom.comp η = p) :
      Function.Injective (fun u : Y.HomOver Z H => u.bcMap _ e) := by
    subst p
    exact GS.bc_injective_ff (ff_field _)
  exact h _ c.emb.comp_algebraMap

lemma pr_map (i) : (pr i).mapOver c.emb = W.proj i := by
  have aux (p : ℚ →+* O) (e : c.emb.toRingHom.comp η = p) :
      (pr i).bcMap _ e = F1.resBCoord p (Fiber.emb c.emb i).toRingHom (Subsingleton.elim ..) := by
    subst p
    exact F1.resBCoord_bc _ _
  exact aux _ c.emb.comp_algebraMap

lemma slot_map (i) : (slot i).mapOver c.emb = W.incl i := by
  refine W.proj_ext fun r => ?_
  rw [W.incl_proj, ←pr_map, ←comp_mapOver, slot_pr]
  split <;> simp

lemma s_pr (r) : W.s.baseChange H ≫ pr r = pr (r-1) := by
  apply across
  simp only [comp_mapOver, baseChange_mapOver, pr_map, W.s_proj]

lemma kp_def (r) : kp r = L.i.baseChange H ≫ pr r := rfl

lemma s_kp (r) : s.baseChange H ≫ kp r = kp (r-1) := by
  unfold s
  rw [kp_def, kp_def, ← Category.assoc, ← comp_baseChange, L.sa_i, comp_baseChange,
    Category.assoc, s_pr]

lemma shift_chart (x) (r) : chart (s.onPts H x) r = chart x (r-1) :=
  congrArg (fun f => f.onBase x) (s_kp r)

lemma shift_geom (x) (r) : coords (s.onPts O x) r = coords x (r-1) := by
  have e : L.sa.baseChange O ≫ L.i.baseChange O ≫ W.proj r =
      L.i.baseChange O ≫ W.proj (r-1) := by
    rw [←Category.assoc, ←comp_baseChange, L.sa_i, comp_baseChange, Category.assoc, W.s_proj]
  exact congrArg (fun f => f.onBase x) e

open Biext AV

lemma pr_adj (r) : (PX.bc η).IsAdjoint (PF.bc η) (pr r) (slot r) := by
  rw [isAdjoint_iff_dualOver]
  change slot r ≫ PX.linear.baseChange H = PF.linear.baseChange H ≫ _
  apply across
  simp only [comp_mapOver, baseChange_mapOver, slot_map, ← dualOver_mapOver, pr_map]
  exact W.incl_px PF r

def J (r : Five) : F1.HomOver A.toGS H := slot r ≫ minD.baseChange H

lemma kp_adj (r) : (PA.bc η).IsAdjoint (PF.bc η) (kp r) (-(J r)) := by
  rw [J, minD, neg_baseChange, Preadditive.comp_neg,neg_neg]
  exact ((L.pa_i PF).bc η).trans (pr_adj r)

lemma J_kp (i r) : J i ≫ kp r =
    (if i = r then 𝟙 _ else 0) - (if i = r-1 then 𝟙 _ else 0) := by
  rw [J, kp_def, Category.assoc, ← Category.assoc (minD.baseChange H),
      ← comp_baseChange, minD_i, sub_baseChange]
  erw [id_baseChange, Preadditive.sub_comp,
      Category.id_comp, s_pr, Preadditive.comp_sub, slot_pr, slot_pr]

lemma PA_dual : PA.IsDuality := L.pa_isDuality PF_seal.dual

/-! ## Shift polynomials -/

open Polynomial

abbrev ev := aeval (R := ℤ) s

lemma ev_X : ev X = s := aeval_X _

private def down : End A.toGS →+* End b.A where
  toFun f := f.spec
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

lemma spec_poly (p : ℤ[X]) : applyPoly b p = (ev p).spec := by
  let f := down.toIntAlgHom
  have : applyPoly b = f.comp ev :=
    Polynomial.algHom_ext (by rw [applyPoly,aeval_X, AlgHom.comp_apply,ev_X]; rfl)
  rw [this]; rfl

lemma spec_lam : lam b = Λ.spec := rfl

lemma s_pow5 : s^5 = 1 := L.sa_pow

lemma cyclo : ev fifth = 0 := by
  have h : (∑ k ∈ Finset.range 5, L.sa ^ k) = 0 := by
    rw [←cancel_mono L.i]
    erw [Preadditive.sum_comp]
    simp_rw [L.pow_i]
    erw [← Preadditive.comp_sum]
    erw [← W.aug_diag, L.i_tr_assoc, Limits.zero_comp,Limits.zero_comp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    pow_one, zero_add] at h
  rwa [fifth, map_add,map_add,map_add,map_add,map_one,map_pow,map_pow,map_pow,ev_X]

def u : ℤ[X] := X+X^4
abbrev U := ev u

lemma U_eq : U = s + s^4 := by rw [U,u,map_add,map_pow,ev_X]

lemma u_unit : ∃ p, u * (1+u) = 1 + fifth * p := by
  use 1 + (2+X^3)*(X-1)
  unfold fifth u
  ring

lemma U_unit : U * (1+U) = 1 := by
  obtain ⟨_,h⟩ := u_unit
  unfold U
  rw [← map_one ev, ←map_add, ← map_mul, h, map_add,map_mul,cyclo,zero_mul,add_zero]

lemma U_inv : (1+U) * U = 1 := by simpa [mul_add,add_mul] using U_unit

lemma unitRel : ∃ p q, 2 * (1-X) = fifth * p + theta * q := by
  obtain ⟨p,h⟩ := u_unit
  use -2 * (1-X)*p*(2+fifth*p), (1+u)^2
  change _ = _ + 2*(1-X)*u^2*_
  rw [mul_assoc (2*_),(show u^2 * _ = (u*(1+u))^2 from (mul_pow ..).symm),h]
  ring

lemma theta_eq : ev theta = 2 * Λ * U^2 := by
  rw [theta,map_mul,map_mul,map_ofNat,map_sub,map_one,ev_X,map_pow]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
