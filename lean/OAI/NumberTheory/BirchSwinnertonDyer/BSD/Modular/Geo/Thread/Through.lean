module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Thread.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Cusp.Cusp

/-!
# Tate-normal parameters and cusp disks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Thread
open Common TCard Auto

variable {q : Nat.Primes} {U : Level}

section algebra
open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
variable (c : TCard)

private lemma cover_trans {t j : K} (hd : c.δ t ≠ 0)
    (e : c.δ t * j = c.c₄ t ^ 3) :
    Transcendental k t ↔ Transcendental k j := by
  constructor
  · intro h
    refine trans_iff.mpr fun b eq => ?_
    have ep : c.δ X * C b = c.c₄ X ^ 3 := by
      apply sub_eq_zero.mp
      apply transcendental_iff.mp h
      rw [map_sub,map_mul,map_pow,map_δ,map_c₄,aeval_X,aeval_C,← eq,e,sub_self]
    have h' := congrArg (aeval (0:k)) ep
    rw [map_mul,map_pow,map_δ,map_c₄,aeval_X,c.δ_zero,c.c₄_zero,zero_mul,one_pow] at h'
    exact zero_ne_one h'
  · intro h
    refine trans_iff.mpr fun a eq => trans_iff.mp h (c.c₄ a ^ 3 / c.δ a) ?_
    rw [map_div₀,map_pow,map_δ,map_c₄,← eq,← e,mul_div_cancel_left₀ _ hd]

private lemma tuft_project {c : TCard} (a : Tuft c U) : Projects a.T := by
  apply (E.projects_j U).change
  intro z
  by_contra h
  obtain ⟨m,hm,hz⟩ := exists_max_ideal_of_mem_nonunits h
  let := Ideal.Quotient.field m
  let f := Ideal.Quotient.mkₐ ℂ m
  have h₁ := (a.good.map f).ne_zero
  rw [map_δ] at h₁
  have h₂ := congrArg f a.relation
  rw [map_mul,map_δ,map_pow,map_c₄] at h₂
  apply trans_iff.mp ((cover_trans c h₁ h₂).mpr ((E.projects_j U).trans f)) z
  rw [← f.commutes, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

end algebra

private lemma away (q : Nat.Primes) : ∃ z : ℤ, (atPrime q).δ (z : kq q) ≠ 0 := by
  unfold atPrime δ
  by_cases h : q.val = 2
  · use 1
    rw [_root_.ite_eq_left h,_root_.ite_eq_right (by decide)]
    intro he
    have h1 : ((11:ℕ):kq q) = 0 := by
      push_cast at *
      linear_combination -he
    rw [CharP.cast_eq_zero_iff _ q.val,h] at h1
    omega
  · by_contra! h₁
    have a := h₁ 1
    have b := h₁ (-1)
    rw [_root_.ite_eq_right h,_root_.ite_eq_left (by decide)] at a b
    push_cast at a b
    apply one_ne_zero (α := kq q)
    linear_combination -7 * a - 8 * b

section reduction

variable {F : Type} [NormedField F] [IsUltrametricDist F]

private lemma red_delta (c : TCard) {x : F} {a} (h : Red x a) :
    Red (c.δ x) (c.δ a) := by
  refine h.induction ?_
  intro x
  rw [← map_δ]
  have he := c.map_δ (algebraMap (LocalInt F) F) x
  rw [show x.val = algebraMap (LocalInt F) F x from rfl, ← he]
  exact red_int _

private lemma red_c (c : TCard) {x : F} {a} (h : Red x a) :
    Red (c.c₄ x) (c.c₄ a) := by
  refine h.induction ?_
  intro x
  rw [← map_c₄]
  have he := c.map_c₄ (algebraMap (LocalInt F) F) x
  rw [show x.val = algebraMap (LocalInt F) F x from rfl, ← he]
  exact red_int _

variable (q) [NormedAlgebra (Cp q) F]

private lemma card_ne : ((atPrime q).r : Res F) ≠ 0 := by
  rw [← map_natCast (algebraMap (kq q) (Res F)), Ne, map_eq_zero]
  exact r_ne_zero q _

private lemma large_of_large {t j : F} (e : (atPrime q).δ t * j = (atPrime q).c₄ t ^ 3)
    (ht : 1 < ‖t‖) : 1 < ‖j‖ := by
  by_contra! h
  have nz : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ht)
  have y : Red t⁻¹ 0 := Red.lt_iff.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ht)
  have z := red_self h
  have num (n : ℕ) : Red (n:F) n := Red.natCast n
  have n16 : Red (16:F) 16 := num 16
  have n11 : Red (11:F) 11 := num 11
  have n12 : Red (12:F) 12 := num 12
  have n14 : Red (14:F) 14 := num 14
  unfold δ c₄ at e
  split at e
  · rename_i h4
    have g : 16 ≠ (0 : Res F) := by
      have hr := card_ne (F:=F) q
      rw [h4] at hr
      push_cast at hr
      convert pow_ne_zero 2 hr using 1
      ring
    have l := (y.mul (n16.add y)).mul z
    have r := (((n16.add (n16.mul y)).add (y.pow 2)).pow 3)
    have d := l.unique r (by field_simp; linear_combination e)
    simp at d
    exact pow_ne_zero 3 g d.symm
  · have l := ((y.pow 5).mul ((Red.one.sub (n11.mul y)).sub (y.pow 2))).mul z
    have r := ((((Red.one.sub (n12.mul y)).add (n14.mul (y.pow 2))).add
      (n12.mul (y.pow 3))).add (y.pow 4)).pow 3
    have d := l.unique r (by field_simp; linear_combination e)
    simp at d

private lemma large_of_cusp {t j : F} (e : (atPrime q).δ t * j = (atPrime q).c₄ t ^ 3)
    {a} (ht : Red t a) (hd : (atPrime q).δ a = 0) : 1 < ‖j‖ := by
  by_contra! h
  have er := ((red_delta _ ht).mul (red_self h)).unique ((red_c _ ht).pow 3) e
  rw [hd, zero_mul] at er
  exact pow_ne_zero _ ((atPrime q).c₄_ne (card_ne q) a hd) er.symm

open Polynomial in
/-- Reduction of one coordinate is transcendental iff that of the other is. -/
private lemma through_fresh {t j : F} (e : (atPrime q).δ t * j = (atPrime q).c₄ t ^ 3) :
    Fresh q t ↔ Fresh q j := by
  obtain nt|nt := lt_or_ge 1 ‖t‖
  · exact iff_of_false (fun h => h.norm.not_gt nt)
      (fun h => h.norm.not_gt (large_of_large q e nt))
  have x := red_self nt
  by_cases hd : (atPrime q).δ (red t) = 0
  · refine iff_of_false (fun h => ?_) (fun h => h.norm.not_gt (large_of_cusp q e x hd))
    have ez : (atPrime q).δ (X : (kq q)[X]) = 0 :=
      transcendental_iff.mp h.res _ (by rw [map_δ,aeval_X,hd])
    obtain ⟨z,hz⟩ := away q
    apply hz
    rw [← aeval_X (R := kq q) (z : kq q), ← map_δ, ez,map_zero]
  have d := red_delta (atPrime q) x
  have ne := d.ne hd
  have y := ((red_c (atPrime q) x).pow 3).div d hd
  rw [← e,mul_div_cancel_left₀ _ ne] at y
  rw [x.fresh_iff q,y.fresh_iff q]
  exact cover_trans _ hd (mul_div_cancel₀ _ hd)
end reduction

section disk
open Polynomial

private lemma int_inv {R K : Type} [CommRing R] [Nontrivial R] [Field K] [Algebra R K] {y : K}
    (p : R[X]) (h : IsUnit (p.coeff 0)) (e : aeval y p = 0) : IsIntegral R y⁻¹ := by
  obtain rfl | hn := eq_or_ne y 0
  · rw [inv_zero]
    exact isIntegral_zero
  have := invertibleOfNonzero hn
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h
  refine ⟨C b * p.reverse, monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [reverse_leadingCoeff,trailingCoeff_eq_coeff_zero h.ne_zero,hb]
  rw [← invOf_eq_inv, eval₂_mul,(eval₂_reverse_eq_zero_iff (algebraMap R K) _ _).mpr e,mul_zero]

/-- Pulling onto a cusp disk, `1/(t-z)` extends across the center for
some integer z with noncusp reduction. Use integral closure. -/
private lemma off_chart {t j : DiskFrac q} (e : (atPrime q).δ t * j = (atPrime q).c₄ t ^ 3)
    (hj : j ≠ 0) {g : DiskPos q} (h : DiskPos.center g = 0)
    (hg : algebraMap _ _ g = j⁻¹) :
    ∃ (z : ℤ) (v : DiskPos q), algebraMap _ _ v = (t - z)⁻¹ := by
  obtain ⟨z,hz⟩ := away q
  use z
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine int_inv ((atPrime q).δ (X + (z : (DiskPos q)[X])) -
    C g * (atPrime q).c₄ (X + (z : (DiskPos q)[X])) ^ 3) ?_ ?_
  · rw [coeff_zero_eq_aeval_zero,map_sub,map_δ,map_add,aeval_X,map_intCast,zero_add,
      map_mul,aeval_C,Algebra.algebraMap_self_apply, ← DiskPos.center_ne,
      map_sub,map_mul,h,zero_mul,sub_zero,map_δ,map_intCast]
    exact hz
  rw [map_sub,map_δ,map_add,aeval_X,map_intCast,sub_add_cancel,map_mul,aeval_C,hg,
    map_pow,map_c₄,map_add,aeval_X,map_intCast,sub_add_cancel,← e]
  field_simp
  simp

open Bad Shape.Point

private lemma read_disk (x : ProbeField q) hx tx (f : DiskPos q) :
    (onDisk x hx).readout f = DiskFrac.eval x hx tx (algebraMap _ (DiskFrac q) f) := by
  rw [onDisk_readout,IsScalarTower.algebraMap_apply _ (Disk q) (DiskFrac q), DiskFrac.eval_disk]

/-- Thus the relevant local coordinate for t is a parameter on the disk. -/
private lemma across {t : DiskFrac q} (fr : Fresh q t) {z : ℤ} {v : DiskPos q}
    (hv : algebraMap _ _ v = (t - z)⁻¹) (x : ProbeField q) hx tx {i : Spot q}
    (hn : Near i (DiskFrac.eval x hx tx t)) :
    Param (onDisk x hx) (i.coord (DiskFrac.eval x hx tx t)) := by
  suffices ∃ f : DiskPos q, algebraMap _ _ f = i.coord t by
    obtain ⟨f,hf⟩ := this
    refine Param.of hn.small f (by rw [read_disk _ _ tx,hf,Spot.map_coord])
      (fun _ => DiskPos.side_ne.mpr ?_)
    rw [← DiskFrac.norm_posDisk,hf]
    cases i with
    | none => rw [Spot.coord_none]; exact fr.inv.norm
    | some a =>
      rw [Spot.coord_some,sub_eq_add_neg,← map_neg]
      exact (fr.add _ (by rw [norm_neg]; exact (teich_red a).le)).norm
  have nt : t ≠ 0 := norm_pos_iff.mp (by rw [fr.norm]; exact one_pos)
  have nz : t - z ≠ 0 := by
    rw [sub_ne_zero, ← map_intCast (algebraMap (Cp q) (DiskFrac q))]
    exact trans_iff.mp fr.trans _
  have lift_inv {d : DiskPos q} (hd : IsUnit d) :
      ∃ u : DiskPos q, algebraMap _ (DiskFrac q) u = (algebraMap _ _ d)⁻¹ := by
    obtain ⟨u,rfl⟩ := hd
    exact ⟨↑(u⁻¹),map_units_inv _ _⟩
  by_cases h : DiskPos.center v ≠ 0
  · obtain ⟨u,hu⟩ := lift_inv (DiskPos.center_ne.mp h)
    have hf : algebraMap (DiskPos q) _ (u+z) = t := by
      rw [map_add,map_intCast,hu,hv,inv_inv,sub_add_cancel]
    obtain ⟨a,rfl⟩ := hn.finite (by
      rw [← hf, ← read_disk]
      exact ((onDisk x hx).red _).le)
    let b : ballCp q := ⟨_,(teich_red a).le⟩
    refine ⟨u + z - algebraMap _ _ b, ?_⟩
    rw [map_sub,hf,Spot.coord_some,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply _ (Cp q)]
    rfl
  · replace h := not_ne_iff.mp h
    have d : IsUnit (1+z*v) := DiskPos.center_ne.mp (by simp [h])
    obtain ⟨u,hu⟩ := lift_inv d
    have hf : algebraMap _ _ (v*u) = t⁻¹ := by
      rw [map_mul,hu,map_add,map_one,map_mul,map_intCast,hv]
      field_simp
      ring_nf
      exact mul_inv_cancel₀ nt
    have he : ‖(DiskFrac.eval x hx tx t)⁻¹‖ < 1 := by
      rw [← map_inv₀,← hf, ← read_disk,read_small]
      change DiskPos.center _ = 0
      rw [map_mul,h,zero_mul]
    rw [norm_inv, inv_lt_one₀] at he
    · rw [hn.infinity he,Spot.coord_none]
      exact ⟨_,hf⟩
    · exact norm_pos_iff.mpr ((_root_.map_ne_zero _).mpr nt)

private lemma tuft_equation {F : Type} [CommRing F] [Algebra ℂ F]
    (a : Tuft (atPrime q) U) (φ : E U →ₐ[ℂ] F) :
    (atPrime q).δ (φ a.T) * φ (E.j U) = (atPrime q).c₄ (φ a.T) ^ 3 := by
  rw [← map_δ,← map_mul,a.relation,map_pow,map_c₄]

private lemma cusp_disk (a : Tuft (atPrime q) U) (φ : E U →ₐ[ℂ] ProbeField q)
    (hj : 1 < ‖φ (E.j U)‖) {i} (hn : Near i (φ a.T)) :
    ∃ P : Shape.disk.Point, Fits P φ ∧ Param P (i.coord (φ a.T)) := by
  obtain ⟨ψ,fr,⟨g,h,hg⟩,⟨x,hx,tx,hφ⟩,rig⟩ := Cusp.model q φ hj
  obtain ⟨z,v,hv⟩ := off_chart (tuft_equation a ψ)
    (norm_pos_iff.mp (by rw [fr.norm]; exact one_pos)) h hg
  rw [hφ a.T] at hn ⊢
  refine ⟨_, ?_, across ((through_fresh q (tuft_equation a ψ)).mpr fr) hv x hx tx hn⟩
  intro f hf Q
  obtain ⟨y,hy,rfl⟩ : ∃ y hy, onDisk y hy = Q := ⟨_,_,Q.disk_eta⟩
  intro eq
  rw [onDisk_x]
  have he : f x = y := by
    rw [← onDisk_x x hx,← onDisk_x y hy]
    exact eq _
  have ty : Transcendental (Cp q) y := by
    refine trans_iff.mpr fun b h => trans_iff.mp tx b (f.injective ?_)
    rw [he,h,hf.cp,one_smul]
  have r (w : DiskPos q) := eq w
  simp only [read_disk _ _ tx, read_disk _ _ ty] at r
  have s (w : DiskFrac q) :
      f (DiskFrac.eval x hx tx w) = DiskFrac.eval y hy ty w := by
    obtain ⟨_,_,_,rfl⟩ := IsFractionRing.div_surjective (DiskPos q) w
    rw [map_div₀,map_div₀,map_div₀,r,r]
  simp only [hφ,s,he]
  exact ⟨rig y hy ty x hx tx, by rintro rfl; simp⟩

end disk

private theorem goodCoord {q : Nat.Primes} {U : Level}
    (a : Tuft (TCard.atPrime q) U) : Bad.GoodCoord q (E.j U) a.T := by
  refine ⟨tuft_project a, fun v => ?_, fun φ h => ?_, fun b hb φ h => ?_⟩
  · rw [Widget.gauss_pt, Widget.gauss_pt]
    exact through_fresh q (tuft_equation a v.pt)
  · exact cusp_disk a φ (large_of_large q (tuft_equation a φ) h) h
  · exact cusp_disk a φ (large_of_cusp q (tuft_equation a φ) (Bad.Near.some_iff.mp h)
      (by rw [← map_δ,hb,map_zero])) h

/-- All marked-family inputs for the bad-prime geometry, at every stage. -/
theorem inputs {q : Nat.Primes} (s : Stage q) : Nonempty (Bad.Inputs s) := by
  refine ⟨{
    t := coord s
    goodG := goodCoord _
    goodI := by rw [pull_coord]; exact goodCoord _
    goodF := by rw [pull_coord]; exact goodCoord _
    tower := tower s
    coord := (coord_tower s).symm
    galois := fun σ => tower_gal s _
    deck := tower_deck s
    center := ?_
  }⟩
  obtain ⟨z,h⟩ := tower_scale s
  exact ⟨⟨_,include_scalar_mem_center z⟩,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Thread
