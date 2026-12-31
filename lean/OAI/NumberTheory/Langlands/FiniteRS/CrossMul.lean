module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossTriple
import OAI.NumberTheory.Langlands.BZ.WhMap
import OAI.NumberTheory.Langlands.MGL.CatMeasure

/-!
# Multiplicativity of crossings

From a product to a triple product with last block moved in front,
we compare direct and two-step standard intertwinings by
testing a nonzero scalar evaluation on an open-cell section.
Then compare actions on Whittaker functionals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open _root_.MeasureTheory BZ MGL Matrix
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b c d e k n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {σ : SmRep (MGL c K)}
  {ρ : SmRep (MGL d K)}

namespace Multiplicativity

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_comp {χ γ : SmRep (MGL a K)} (j : χ.Hom γ) (i : π.Hom χ) (L : wh ψ γ) :
    whPull ψ (j.comp i) L = whPull ψ i (whPull ψ j L) := rfl

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_id (L : wh ψ π) : whPull ψ (.id π) L = L := rfl

variable (hab : a+b=d) (hdc : d+c=n) (hbc : b+c=e) (hae : a+e=n)
         (hac : a+c=k) (hkb : k+b=n)


def short (i : ρ.Hom (lowerProdAt hab π τ)) (M : Operator hdc ρ σ) :=
  (lowerProdMap (rev hdc) (.id σ) i).comp M

def long [CrossingInput] (i : ρ.Hom (lowerProdAt hab π τ))
    (A : Operator hac π σ) (B : Operator hbc τ σ) :
    (lowerProdAt hdc ρ σ).Hom (lowerProdAt (rev hdc) σ (lowerProdAt hab π τ)) :=
  (lowerAssoc (rev hac) hkb hab (rev hdc) σ π τ).toHom.comp <|
    (lowerProdMap hkb A (.id τ)).comp <|
      (lowerAssoc hac hkb (rev hbc) hae π σ τ).symm.toHom.comp <|
        (lowerProdMap hae (.id π) B).comp <|
          (lowerAssoc hab hdc hbc hae π τ σ).toHom.comp (lowerProdMap hdc i (.id σ))

variable [CrossingInput] [MeasurableSpace K] [BorelSpace K]
  (i : ρ.Hom (lowerProdAt hab π τ))
  {A : Operator hac π σ} {B : Operator hbc τ σ} {M : Operator hdc ρ σ}
  (hc : ψ ≠ 1)
  (L : wh ψ π) (R : wh ψ τ) (S : wh ψ σ)

section
include hc

lemma pull_assoc :
    whPull ψ (lowerAssoc hab hdc hbc hae π τ σ).toHom (lam hae L (lam hbc R S)) =
      lam hdc (lam hab L R) S := by
  ext v
  exact inducedWh_assoc hc ψ.haar hab hdc hbc hae L R S v

lemma pull_symm :
    whPull ψ (lowerAssoc hab hdc hbc hae π τ σ).symm.toHom (lam hdc (lam hab L R) S) =
      lam hae L (lam hbc R S) := by

  rw [← pull_assoc hab hdc hbc hae hc]
  ext v
  rw [whPull_apply,whPull_apply,SmRep.Iso.coe_toHom,SmRep.Iso.coe_toHom,SmRep.Iso.apply_symm_apply]

lemma pull_short {z : ℂ} (m : Rescales _ ψ M z) :
    whPull ψ (short hab hdc i M) (lam (rev hdc) S (lam hab L R)) =
      z • lam hdc (whPull ψ i (lam hab L R)) S := by
  rw [short,wh_comp,whPull_inducedWh hc,wh_id,m]

lemma pull_long {x y : ℂ} (m : Rescales _ ψ A x) (j : Rescales _ ψ B y) :
    whPull ψ (long hab hdc hbc hae hac hkb i A B) (lam (rev hdc) S (lam hab L R)) =
      (x*y) • lam hdc (whPull ψ i (lam hab L R)) S := by
  rw [long,wh_comp,pull_assoc (hc:=hc),
    wh_comp,whPull_inducedWh hc,m,wh_id,inducedWh_smul_left hc,map_smul,
    wh_comp,pull_symm (hc:=hc),wh_comp,whPull_inducedWh hc,j,wh_id,
    inducedWh_smul_right hc,map_smul,smul_smul,
    wh_comp,pull_assoc (hc:=hc),whPull_inducedWh hc,wh_id]

end

lemma expand (ha : IsCrossMap _ ψ A) (hb : IsCrossMap _ ψ B) (g) (f) :
    ev (rev hdc) σ (lowerProdAt hab π τ) S.val (ev hab π τ L.val R.val 1) g
        (long hab hdc hbc hae hac hkb i A B f) =
      ∫ X, ∫ Y, ev hdc ρ σ ((ev hab π τ L.val R.val 1).comp i.toLinearMap) S.val
        (cross hdc (vcat hab X Y) * g) f ∂rect ψ ∂rect ψ := by

  simp only [long,SmRep.Hom.comp_apply,SmRep.Iso.coe_toHom]
  rw [ev_assoc,ha.step₁]
  apply integral_congr_ae
  filter_upwards with X
  rw [ev_assoc_symm,hb.step₂]
  apply integral_congr_ae
  filter_upwards with Y
  rw [ev_assoc,ev_map,lin_id,← mul_assoc,cross_vcat hab hdc]


lemma ev_exists (hne : whPull ψ i (lam hab L R) ≠ 0) (hψ : ψ ≠ 1) :
    ∃ x, ev hab π τ L.val R.val 1 (i x) ≠ 0 := by
  by_contra! h
  apply hne
  ext x
  change (lam hab L R).val (i x) = 0
  have e : inducedWhIntegrand hab L R (i x) = 0 := by
    ext X
    rw [inducedWhIntegrand,← ev_eq]
    have z := h (ρ.ρ (rad₂ _ _ hab X) x)
    rw [SmRep.Hom.comm,ev_ρ,one_mul] at z
    rw [z,mul_zero,Pi.zero_apply]
  rw [inducedWh_integral hψ]
  · simp [e]
  · rw [e]; exact HasCompactSupport.zero

omit [CrossingInput] in
lemma rect_integral {φ : Matrix (Fin d) (Fin c) K → ℂ} (hφ : Bump (rect ψ) φ) :
    ∫ X, ∫ Y, φ (vcat hab X Y) ∂rect ψ ∂rect ψ = 1 := by
  have mp : MeasurePreserving (vcatHomeo hab (Fin c) K)
      ((rect ψ).prod (rect ψ)) (rect ψ) := measurePreserving_vcat ..
  have h := hφ.lc.continuous.integrable_of_hasCompactSupport (μ := rect ψ) hφ.compact
  rw [← hφ.integral,← mp.integral_comp (vcatHomeo ..).measurableEmbedding φ]
  exact (integral_prod _ ((mp.integrable_comp h.1).mpr h)).symm


variable {hab hdc hbc hac L R S}

lemma compare
    (gp : Generic ψ ρ) (gs : Generic ψ σ) (irr : (lowerProdAt hdc ρ σ).Irred)
    (hl : IsBasis L) (hr : IsBasis R) (hs : IsBasis S) (hp : IsBasis (whPull ψ i (lam hab L R)))
    (hm : IsCrossMap _ ψ M) (ha : IsCrossMap _ ψ A) (hb : IsCrossMap _ ψ B) :
    short hab hdc i M = long hab hdc hbc hae hac hkb i A B := by
  obtain ⟨x,hx⟩ := ev_exists hab i L R hp.ne hp.char
  obtain ⟨y,hy⟩ : ∃ y, S.val y ≠ 0 := by
    by_contra! h; exact hs.ne (Subtype.ext (LinearMap.ext h))
  obtain ⟨φ,hφ⟩ := rect_bump ψ d c
  obtain ⟨f,_,hf⟩ := bump_section hdc hφ (x ⊗ₜ[ℂ] y)
  let ℓ := ev (rev hdc) σ (lowerProdAt hab π τ) S.val (ev hab π τ L.val R.val 1)
    (swap₂ _ _ hdc)
  let w := ev hab π τ L.val R.val 1 (i x) * S.val y
  have s : ℓ (short hab hdc i M f) = w := by
    rw [short,SmRep.Hom.comp_apply]
    unfold ℓ
    rw [ev_map,lin_id,ev_eq,hm.lower_test gp gs f φ hφ.integral _ hf,
      tensorEval_comm,tensorEval_tmul]
    rfl
  apply (hp.lam_basis hs hdc).hom_ext (hs.lam_basis (hl.lam_basis hr hab) _) irr _ _ f ℓ
  swap
  · rw [s]; exact mul_ne_zero hx hy

  rw [s]
  unfold ℓ
  rw [expand (ha := ha) (hb := hb)]
  have z : (∫ X, ∫ Y, φ (vcat hab X Y) ∂rect ψ ∂rect ψ) * w = w := by
    rw [rect_integral hab hφ,one_mul]
  refine z.symm.trans ?_
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with X
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with Y
  rw [cross, ← inv_swap₂ K hdc, inv_mul_cancel_right, ev_eq,hf,map_smul,tensorEval_tmul]
  rfl

end Multiplicativity

open Multiplicativity

variable [CrossingInput] [MeasurableSpace K] [BorelSpace K]

theorem Crossing.mul {hab : a+b=d} {hdc : d+c=n} {hbc : b+c=e} {hac : a+c=k}
    {x y z : ℂ}
    (hc : Crossing hdc ψ ρ σ z) (hl : Crossing hac ψ π σ x) (hr : Crossing hbc ψ τ σ y)
    {i : ρ.Hom (lowerProdAt hab π τ)} (hi : i ≠ 0) :
    z = x * y := by
  have hae : a+e=n := by omega
  have hkb : k+b=n := by omega
  obtain ⟨L,p⟩ := hl.left.basis
  obtain ⟨R,r⟩ := hr.left.basis
  obtain ⟨S,s⟩ := hc.right.basis
  obtain ⟨_,t⟩ := hc.left.basis
  have u : IsBasis (whPull ψ i (lam hab L R)) :=
    ⟨t.char,t.detect (p.lam_basis r hab) hc.left.irred hi,t.rank⟩
  obtain ⟨_,m,sm⟩ := hc.crosses
  obtain ⟨_,a,sa⟩ := hl.crosses
  obtain ⟨_,b,sb⟩ := hr.crosses
  have h := pull_short hab hdc i t.char L R S sm
  rw [compare hae hkb i hc.left hc.right hc.source p r s u m a b,
    pull_long (hc:=t.char) (m:=sa) (j:=sb)] at h
  exact smul_left_injective ℂ (u.lam_basis s hdc).ne h.symm

end OAI.NumberTheory.Langlands.FiniteRS
