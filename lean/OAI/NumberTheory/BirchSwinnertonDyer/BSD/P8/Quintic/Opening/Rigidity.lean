module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.KernelDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.NoCM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calc.ModImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Rigidity by height matrix
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

open P6.Three89 in
lemma noCM (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (f : F1.HomOver F1.toGS K) : ∃ m : ℤ, f = m • 𝟙 _ :=
  nonCM_of_one F1 (q := ⟨389,by decide +kernel⟩)
    (by rw [twist1.2, Calc.degreeE]; decide +kernel) K f

open GS.NatHom

/-- Lift to the five-slot matrix (using the difference projection).
Integral entries by non-CM; identify them from point lattice action. -/
lemma entry (f : End A.toGS) (i j) :
    J i ≫ f.baseChange H ≫ kp j = n (f.onPts H (day 0)) (j-i) • 𝟙 _ := by
  obtain ⟨m,e⟩ := noCM H (J i ≫ f.baseChange H ≫ kp j)
  have d := congrArg (fun t => t.onBase R5) e
  change chart (f.onPts H (day i)) j = m • R5 at d
  rw [n_val, ←cell_val,cell.injective.eq_iff, ←day_rot,onPts_mapPts,n_rot] at d
  exact d.symm ▸ e

private lemma total_ext (f : (X5.toGS.bc (algebraMap ℚ H)) ⟶ X5.toGS.bc (algebraMap ℚ H))
    (h : ∀ i j, slot i ≫ f ≫ pr j = 0) : f = 0 := by
  rw [←Category.id_comp f, ←Category.comp_id f, ←total,
    Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Category.assoc, ←Category.assoc f, ←Category.assoc (slot i),h,
    Limits.zero_comp, Limits.comp_zero]

lemma determined : Function.Injective (fun f : End A.toGS => f.onPts H (day 0)) := by
  suffices key : ∀ f : End A.toGS, f.onPts H (day 0) = 0 → f = 0 from fun f g e =>
    sub_eq_zero.mp (key (f-g) (by rw [run_sub,sub_eq_zero]; exact e))
  intro f e
  have h0 : minD ≫ f = 0 := by
    rw [←cancel_mono L.i, Limits.zero_comp]
    apply GS.bc_injective_ff (ff_field (algebraMap ℚ H))
    change ((minD ≫ f) ≫ L.i).baseChange H = (0 : X5.Hom X5).baseChange H
    rw [zero_baseChange]
    refine total_ext _ fun i j => ?_
    rw [comp_baseChange, comp_baseChange, Category.assoc, Category.assoc,
      ←Category.assoc, ←J, ←kp_def, entry,e,map_zero,Pi.zero_apply,zero_smul]
  rw [minD, Preadditive.neg_comp, neg_eq_zero] at h0
  erw [← cancel_epi L.d, Limits.comp_zero]
  exact h0

def shape (m t : ℤ) : End A.toGS := ((m:End A.toGS)+t*U)*Λ

private lemma n_shape (m t : ℤ) (i : Five) :
    n ((shape m t).onPts H (day 0)) i =
      m * n (Λ.onPts H (day 0)) i +
      t * (n (Λ.onPts H (day 0)) (i-1) + n (Λ.onPts H (day 0)) (i+1)) := by
  rw [shape,run_mul,run_add,run_cast,run_mul,run_cast,map_add,map_zsmul,map_zsmul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,n_U,smul_eq_mul,smul_eq_mul]

lemma polar_shape (f : End A.toGS) (hf : AV.IsPolarization (f ≫ PA.linear)) :
    ∃ m t : ℤ, f = shape m t := by
  let w := n (f.onPts H (day 0))
  have mirror (i) : w (i+1) = w (1-i) := by
    let := Places.canonical H
    have h := polar_symm f hf (day i) (day 0)
    rw [price_day,price_day,←day_rot i, onPts_mapPts, n_rot,zero_add,neg_inj] at h
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero (by norm_num) h_pos.ne') h
  use w 0 + 2 * w 3, w 3
  apply determined; apply n_inj; ext i
  rw [n_shape,n_Λ,n_Λ,n_Λ]
  simp only [n_day]
  have h₂ : w 2 = w 0 := mirror 1
  have h₃ : w 3 = w 4 := mirror 2
  have h₁ : w 0 + w 1 + w 2 + w 3 + w 4 = 0 := by
    have h : ∑ i, w i = 0 := sum_n _
    rw [←range_five] at h
    simpa [Finset.sum_range_succ] using h
  rcases (show ∀ j : Five, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide) i
    with rfl | rfl | rfl | rfl | rfl
  · change w 0 = (w 0 + 2*w 3)*(1) + w 3*(-2)
    linarith
  · change w 1 = (w 0 + 2*w 3)*(-2) + w 3*(2)
    linarith
  · change w 2 = (w 0 + 2*w 3)*(1) + w 3*(-2)
    linarith
  · change w 3 = (w 0 + 2*w 3)*(0) + w 3*(1)
    linarith
  · change w 4 = (w 0 + 2*w 3)*(0) + w 3*(1)
    linarith

lemma dimension : A.dim = 4 := by
  have hd : X5.dim = 5 :=
    (width F1.toAV labeling c.emb).trans (by rw [F1.dim_eq_one,mul_one])
  have h := L.tr_exact.fpqc.dim
  change X5.dim = A.dim + F1.dim at h
  rw [hd,F1.dim_eq_one] at h
  omega

/-! ## Degrees -/

abbrev geo := A.pts O

lemma deg_mul (f g : End A.toGS) (hg : up g) : deg (f*g) = deg f * deg g :=
  (chain g f hg).trans (mul_comm ..)

lemma deg_cast (z : ℤ) (hz : z ≠ 0) : deg (z : End A.toGS) = z.natAbs^8 := by
  have : NeZero z.natAbs := ⟨by omega⟩
  have e : ((z : End A.toGS).onPts O).ker = ntors (A.pts O) z.natAbs := by
    ext x
    change _ = 0 ↔ z.natAbs • x = 0
    rw [run_cast, ← natCast_zsmul]
    rcases show (z.natAbs:ℤ) = z ∨ (z.natAbs:ℤ) = -z by omega with h|h <;> rw [h]
    rw [neg_zsmul,neg_eq_zero]
  rw [deg,e]
  exact (A.card_ntors ..).trans (by rw [dimension])

lemma up_polar (f : End A.toGS) (hf : AV.IsPolarization (f ≫ PA.linear)) : up f := by
  have : IsIso PA.linear := (Biext.isDuality_iff ..).mp PA_dual
  apply rises
  simpa using hf.isIsogeny.comp (.of_isIso (inv PA.linear))

lemma kernel_lam :
    ∃ e : ntors (F1.pts O) 5 ≃ (Λ.onPts O).ker, ∀ y, (e y).val.val = L.Δ.onPts O y := by
  have mem (x : geo) : x ∈ (Λ.onPts O).ker ↔
      ∃ y, L.Δ.onPts O y = x.val := by
    rw [←i_minD]
    change -(L.d.onPts O x.val) = 0 ↔ _
    rw [neg_eq_zero]
    exact L.d_exact.fpqc.exact _ _
  have tr y : L.tr.onPts O (L.Δ.onPts O y) = (5:ℕ) • y := by
    change (L.Δ ≫ L.tr).onPts O y = _
    rw [L.Δ_tr,Nat.div_one]
    rfl
  let f (y : ntors (F1.pts O) 5) : (Λ.onPts O).ker :=
    ⟨⟨_,(tr _).trans y.2⟩,(mem _).mpr ⟨_,rfl⟩⟩
  have bi : Function.Bijective f := by
    refine ⟨fun y z e => Subtype.ext <| L.d_exact.fpqc.injective (algebraMap ℚ O)
      (congrArg (fun x => x.val.val) e), ?_⟩
    intro x
    obtain ⟨y,hy⟩ := (mem _).mp x.2
    have : (5:ℕ) • y = 0 := by
      rw [←tr, hy]
      exact x.val.2
    exact ⟨⟨y,this⟩, Subtype.ext (Subtype.ext hy)⟩
  exact ⟨Equiv.ofBijective f bi, fun _ => rfl⟩

lemma deg_lam : deg Λ = 25 := by
  refine (Nat.card_congr kernel_lam.choose).symm.trans ?_
  exact (F1.card_ntors ..).trans (by rw [F1.dim_eq_one]; rfl)

lemma nonzero_cast (z : ℤ) (h : up (z : End A.toGS)) : z ≠ 0 := by
  rintro rfl
  have ez (x : (Λ.onPts O).ker) : x = 0 := by
    obtain ⟨y,hy⟩ := h x
    rw [run_cast,zero_smul] at hy
    exact Subtype.ext hy.symm
  have : deg Λ = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (ez x).trans (ez y).symm⟩,⟨0⟩⟩
  rw [deg_lam] at this
  cases this

/-! ### Conjugating by the permutation -/

lemma coords_ext {x y} (e : ∀ i, coords x i = coords y i) : x = y :=
  Fiber.kcoords_injective F1 c.emb (funext e)

private lemma perm (r : Equiv.Perm Five) :
    ∃ f : geo ≃+ geo, ∀ x i, coords (f x) i = coords x (r i) := by
  have aux (p : Equiv.Perm Five) (x) : ∃ y, coords y = fun i => coords x (p i) :=
    (Fiber.kcoords_image ..).mpr ((Equiv.sum_comp p _).trans (Fiber.sum_kcoords ..))
  choose f hf using aux
  have h p x i := congrFun (hf p x) i
  exact ⟨{
    toFun := f r
    invFun := f r.symm
    left_inv x := coords_ext fun i => by rw [h,h,r.apply_symm_apply]
    right_inv x := coords_ext fun i => by rw [h,h,r.symm_apply_apply]
    map_add' x y := coords_ext fun i => by rw [h,map_add,map_add]; simp [h] }, h r⟩

lemma perm_U : ∃ f : geo ≃+ geo,
    ∀ x, f (U.onPts O x) = (-(1+U)).onPts O (f x) := by
  let r : Equiv.Perm Five := ⟨(3 * ·), (2 * ·), by decide, by decide⟩
  obtain ⟨f,h⟩ := perm r
  have hs x : f (s.onPts O x) = (s^2).onPts O (f x) :=
    coords_ext fun i => by
      rw [h,shift_geom,sq,run_mul,shift_geom,shift_geom,h]
      apply congrArg (coords x)
      exact (show ∀ i : Five, 3*i-1=3*(i-1-1) by decide) i
  have path (k : ℕ) (x) : f ((s^k).onPts O x) = ((s^2)^k).onPts O (f x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',pow_succ' (s^2),run_mul,run_mul,hs,ih]
  have flip : -(1+U) = s^2 + s^3 := by
    have e := cyclo
    simp only [fifth,map_add,map_pow,map_one,ev_X] at e
    rw [neg_eq_iff_add_eq_zero,U_eq]
    exact Eq.trans (by abel) e
  use f
  intro x
  rw [flip,U_eq,run_add,run_add,map_add,hs,path,←pow_mul,show 2*4=3+5 from rfl,
      pow_add,s_pow5,mul_one]

open Polynomial

def normU (m t : ℤ) := m^2-m*t-t^2

def twin (m t : ℤ) : End A.toGS := (m:End A.toGS)+t*(-(1+U))
def first (m t : ℤ) : End A.toGS := (m:End A.toGS)+t*U

lemma norm_mul (m t) : twin m t * first m t = (normU m t:End A.toGS) := by
  have hu : ev ((1+u)*u) = 1 := by rw [map_mul,map_add,map_one]; exact U_inv
  have poly : ((m:ℤ[X])+t*(-(1+u))) * (m+t*u)
      = (normU m t:ℤ[X]) - (t:ℤ[X])^2*((1+u)*u-1) := by
    unfold normU; push_cast; ring
  have h := congrArg ev poly
  rw [map_sub,map_mul,map_mul (ev) (_^_),map_sub,hu,map_one, sub_self,mul_zero,sub_zero] at h
  simp only [map_add,map_mul,map_neg,map_one,map_intCast] at h
  exact h

lemma conjugate {f g : End A.toGS} (e : geo ≃+ geo)
    (h : ∀ x, e (f.onPts O x) = g.onPts O (e x)) :
    deg f = deg g ∧ (up f → up g) := by
  refine ⟨Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => ?_)), ?_⟩
  · change f.onPts O x = 0 ↔ g.onPts O (e x) = 0
    rw [←h,←e.injective.eq_iff (a := f.onPts O x), map_zero]
  · rintro hf y
    obtain ⟨x,hx⟩ := hf (e.symm y)
    exact ⟨e x, by rw [←h,hx,e.apply_symm_apply]⟩

lemma degrees (hl : up Λ) (f : End A.toGS) (hf : AV.IsPolarization (f ≫ PA.linear)) :
    ∃ a : ℕ, 0 < a ∧ deg f = 25*a^4 := by
  obtain ⟨m,t,rfl⟩ := polar_shape f hf
  have ha : up (first m t) := by
    intro y
    obtain ⟨x,rfl⟩ := up_polar _ hf y
    exact ⟨Λ.onPts O x,rfl⟩
  obtain ⟨e,he⟩ := perm_U
  have ht x : e ((first m t).onPts O x) = (twin m t).onPts O (e x) := by
    rw [first,twin,run_add,run_mul,run_cast,run_cast,map_add,map_zsmul,map_zsmul,he,
        run_add,run_mul,run_cast,run_cast]
  obtain ⟨hd,hs⟩ := conjugate e ht
  have hn : normU m t ≠ 0 := nonzero_cast _ (by
    rw [←norm_mul]
    exact (hs ha).comp ha)
  have square := deg_mul (twin m t) _ ha
  rw [norm_mul,deg_cast _ hn,←hd, ← sq,show 8=4*2 from rfl,pow_mul] at square
  have power := pow_left_inj₀ (by positivity) (by positivity) (by decide) |>.mp square
  use (normU m t).natAbs
  refine ⟨by omega, ?_⟩
  change deg (first m t * Λ) = _
  rw [deg_mul _ _ hl,deg_lam,←power,mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
