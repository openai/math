module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Terrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Tassel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys.Silk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.Brocade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Cyclo

/-!
# Tropical constraint at multi-prime tiles

Integral expansions of the smoothing units when
the argument's order is not a prime power.
Apply the Gauss argument via the j-invariant.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray.Valleys

open Esis Polar Edge Modular.GF

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {D : ℕ}

section Root
variable [NeZero D]

private lemma root_smul (x : ZMod D) (n : ℕ) : root D (n • x) = root D x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,root_add,ih,pow_succ]

private lemma root_unit (x : ZMod D) : v (root D x) = 1 := by
  rw [← pow_left_inj₀ zero_le zero_le (NeZero.ne D), ← map_pow, ← root_smul,nsmul_eq_mul]
  simp


private lemma small {P : Tile D} (hP : P 0 = 0) (h : v (1 - root D (P 1)) < 1)
    {p : ℕ} (hp : 1 < p) (d : p ∣ addOrderOf P) :
    v p < 1 := by
  obtain ⟨m,e⟩ := d
  have ne : root D (P 1) ^ m ≠ 1 := by
    rw [← root_smul, ← root_zero D]
    apply (root_injective D).ne
    intro bad
    have hm : 0 < m := Nat.pos_of_mul_pos_left (e ▸ addOrderOf_pos P)
    apply not_le.mpr (show m < addOrderOf P by rw [e]; exact lt_mul_of_one_lt_left hm hp)
    apply Nat.le_of_dvd hm
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    ext i; fin_cases i
    · simp [hP]
    exact bad
  have hs (n : ℕ) : v (1 - root D (P 1) ^ n) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have sub_mul_eq_sub_mul_sub (a b : ℂ) : 1 - a*b = (1 - b) + (1 - a)*b := by ring
      rw [pow_succ, sub_mul_eq_sub_mul_sub]
      refine v.map_add_lt h ?_
      rwa [map_mul, root_unit, mul_one]
  have H : v (∑ i ∈ Finset.range p, (1 - (root D (P 1) ^ m)^i)) < 1 :=
    v.map_sum_lt one_ne_zero (fun _ _ => by rw [← pow_mul]; exact hs _)
  have z : addOrderOf P • P 1 = 0 := congrFun (addOrderOf_nsmul_eq_zero P) 1
  rw [Finset.sum_sub_distrib,geom_sum_eq ne,← pow_mul,mul_comm,← e,← root_smul,z] at H
  simpa using H

private lemma root_diff {P : Tile D} (hP : Color P) (h : P 0 = 0) :
    v (1 - root D (P 1)) = 1 := by
  apply le_antisymm (v.map_sub_le (map_one v).le (root_unit _).le)
  by_contra! k
  obtain ⟨p,q,hp,hq,ne,dp,dq⟩ := hP
  have cp : p.Coprime q := hp.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr ne)
  obtain ⟨a,b,e⟩ := cp.isCoprime
  have m (x : ℤ) {r : ℕ} (hr : 1 < r) (dr : r ∣ addOrderOf P) : v ((x:ℂ) * r) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (intCast_mem v.integer x))
      (small h k hr dr)
  have E : (a:ℂ)*p + (b:ℂ)*q = 1 := by exact_mod_cast e
  simpa [E] using v.map_add_lt (m a hp.one_lt dp) (m b hq.one_lt dq)

omit [NeZero D] in
private lemma color_order {P Q : Tile D} (h : Color P) (e : addOrderOf Q = addOrderOf P) :
    Color Q := by unfold Color; rwa [e]

private lemma chroma {n : ℕ} (h : n.Coprime D) {P : Tile D} (hP : Color P) :
    Color (n • P) := by
  have u := (h.of_dvd_right (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (tile_order P))).symm
  exact color_order hP (by rw [addOrderOf_nsmul,u.gcd_eq_one,Nat.div_one])


def shine (P : Tile D) (τ : UpperHalfPlane) : ℂ :=
  root D (P 1) * qp D τ ^ (P 0).val

private lemma shine_pow (P : Tile D) (τ) (n : ℕ) :
    shine P τ ^ n = root D ((n • P) 1) * qp D τ ^ ((P 0).val * n) := by
  rw [shine,mul_pow,Pi.smul_apply,root_smul,pow_mul]

private lemma horizontal (P : Tile D) (hP : Color P) {n : ℕ} (h : n.Coprime D)
    (d : (D:ℤ) ∣ (((P 0).val * n : ℕ):ℤ)) :
    v (1 - root D ((n • P) 1)) = 1 := by
  apply root_diff (chroma h hP)
  rw [Pi.smul_apply,nsmul_eq_mul,mul_comm]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d

end Root


open Y.Fleece Tinsel

variable [NeZero D]

lemma lucid {c : ℕ} (h : c.Coprime D) {P : Tile D} (hP : Color P) :
    Lustrous v D (fun z => tinsel c (qp D z ^ D) (shine P z)) := by
  have ff (n : ℕ) (hn : n.Coprime D) :
      Lustrous v D (fun z => fan (qp D z ^ D) (shine P z ^ n)) := by
    simp only [shine_pow]
    apply Bright.lustrous
    simpa only [zpow_natCast] using
      bright_fan (NeZero.pos D) (v := v) (root_unit _) (horizontal P hP hn)
  have a := ff 1 (by simp)
  simp only [pow_one] at a
  have b : Lustrous v D (shine P) := Lustrous.monomial (root_unit _) _
  have t : Lustrous v D (fun z => qp D z ^ D) := by
    simpa using Lustrous.monomial (D := D) (map_one v) D
  exact (((t.pow _).mul (a.pow _)).div ((b.pow _).neg.pow _)).div (ff c h)

omit [NeZero D] in
lemma exponential_loc (P : Tile D) (z) : Ell.Tate.v (Ell.loc P z) = shine P z := by
  simp only [Ell.Tate.v,rho,shine,root,Ell.loc,qp,Function.Periodic.qParam,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring


end BSD.P6.Spray.Valleys

/-! ## The tropical calculation -/

namespace BSD.P6.Tame.Trove
open Esis Garden Edge Polar Spray.Valleys Modular.GF Y.Fleece
open UpperHalfPlane Common

variable {D c : ℕ} [Tall D]
variable (hc : c.Coprime 6) (h : c.Coprime D)
variable {P : Tile D}

include hc h

private lemma theta_lustrous {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    (hp : Color P) (M : Label D) :
    Lustrous v D (fun z => thetaAt c z (spot M P)) := by
  suffices (fun z : ℍ => thetaAt c z (spot M P)) =
      (fun z : ℍ => tinsel c (qp D z ^ D) (shine (display M P) z)) from
    this ▸ lucid h (color_order hp ((display M).addOrderOf_eq _))
  funext z
  have w := thetaAt_tinsel z hc (Ell.loc (display M P) z) (by
    rw [Y.Wave.per_loc]
    exact bright h hp.ne_zero M)
  have eq : qp D z ^ D = Ell.Tate.q z := by
    rw [Ell.Tate.q,Ell.Tate.v,qp,Function.Periodic.qParam,← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (NeZero.ne _)]
    rfl
  rw [Y.Wave.per_loc,exponential_loc,← eq] at w
  exact w

open Esis.Y

private lemma packet (hp : Color P) :
    ∃ f : Shore D, ∀ M (z : ℍ),
      Shore.eval M z f = thetaAt c z (spot M P) := by
  let u := (Garden.unit c P).hom
  let a := (vine D 0).space.mkFunc
    (fun {S} _ {r} x => (show Sˣ from u.app r x).val)
    (by
      intro S T _ _ r s i w x
      rw [u.naturality i w]
      rfl)
  let r := algebraMap ℚ ℂ
  refine ⟨balcony D a, fun M z => ?_⟩
  rw [balcony_eval r M z.im_pos]
  unfold a
  rw [Sch.eval_mkFunc]
  exact unit_rootPt hc (bright_tile h hp.ne_zero) r M z.im_pos

open Plate
open scoped Analytic

private lemma cyclic (hp : Color P) (M : Label D) (z : ℍ)
    (V : ValuationSubring ℂ) {r} (hr : Radius V.valuation D (F.j.mer z) r) :
    ∃ a : ℤ, V.valuation (pointVal (Garden.unit c P) (rootPt here M z)) = r ^ a := by
  obtain ⟨f,hf⟩ := packet hc h hp
  have hu : IsUnit f := Shore.unit_of_eval (fun N τ hτ =>
    (hf N ⟨τ,hτ⟩).trans_ne (thetaAt_ne hc hτ (bright h hp.ne_zero N)))
  have hg : AllGold V.valuation f := by
    intro N
    refine (theta_lustrous hc h _ hp N).gold (NeZero.pos D) ?_
    filter_upwards [(Pond.hasQ (Shore.cast f) N).reads] with τ hτ
    rw [← hf, Shore.eval_coe]
    exact hτ
  obtain ⟨N,e⟩ := hg.specialize hu M z hr
  exact ⟨_,(congrArg _
    ((unit_rootPt hc (bright_tile h hp.ne_zero) here M z.im_pos).trans
      (hf M z).symm)).trans e⟩

public theorem arid_unit {Q : Tile D} (hp : Color P) (hq : Color Q) :
    Arid (Garden.unit c P) (Garden.unit c Q) := by
  refine arid_of_cyclic fun V x => ?_
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt here x
  obtain ⟨r,hr⟩ := exists_radius V.valuation D (F.j.mer ⟨z,hz⟩)
  obtain ⟨a,e⟩ := cyclic hc h hp M _ V hr
  obtain ⟨b,f⟩ := cyclic hc h hq M _ V hr
  exact ⟨_,hr.pos.ne',_,_,e,f⟩

end BSD.P6.Tame.Trove

end OAI.NumberTheory.BirchSwinnertonDyer
