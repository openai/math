module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauss

/-!
# The rational span
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire

open Common
open Nat (Primes)

open CategoryTheory Module
open scoped ComplexConjugate
variable {L : Submodule ℤ ℂ}

def hull (L : Submodule ℤ ℂ) := Submodule.span ℚ (L : Set ℂ)

structure Sounding (L : Submodule ℤ ℂ) : Prop where
  one : 1 ∈ L
  stable : ∀ {x}, x ∈ L → conj x ∈ L
  fg : L.FG
  rank : finrank ℚ (hull L) = 2
  imag : ∃ x ∈ hull L, x.im ≠ 0
  scale : ∃ c : ℂ, (∀ n : ℤ, c ≠ n) ∧ ∀ x ∈ L, c*x ∈ L

lemma mem_hull {x} (hx : x ∈ L) : x ∈ hull L := Submodule.subset_span hx

namespace Sounding
variable (s : Sounding L)
include s

lemma spread {y x : ℂ} (hy : y ∈ hull L) (hi : y.im ≠ 0) (hx : x ∈ hull L) :
    ∃ a b : ℚ, x = a + b*y := by
  have : FiniteDimensional ℚ (hull L) := .of_finrank_pos (by rw [s.rank]; decide)
  let P := Submodule.span ℚ ({1,y} : Set ℂ)
  have hP : P ≤ hull L :=
    Submodule.span_le.mpr (Set.insert_subset (mem_hull s.one) (Set.singleton_subset_iff.mpr hy))
  have := Submodule.finiteDimensional_of_le hP
  have h : ℚ ∙ (1:ℂ) < P := by
    refine lt_of_le_not_ge (Submodule.span_mono (by simp))
      fun e => ?_
    obtain ⟨a,hh⟩ := Submodule.mem_span_singleton.mp (e (Submodule.subset_span
      (show y ∈ ({1,y} : Set ℂ) by simp)))
    exact hi (by rw [← hh]; simp [Algebra.smul_def])
  have := Submodule.finrank_lt_finrank_of_lt h
  rw [finrank_span_singleton one_ne_zero] at this
  rw [← Submodule.eq_of_le_of_finrank_le hP (by rw [s.rank]; exact this)] at hx
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  exact ⟨a,b, by simp [Algebra.smul_def]⟩

lemma integer {x : ℂ} (hx : x ∈ hull L) (hz : IsIntegral ℤ x) (h : x.im = 0) :
    ∃ a : ℤ, x = a := by
  obtain ⟨y,hy,hi⟩ := s.imag
  obtain ⟨a,b,rfl⟩ := s.spread hy hi hx
  simp [hi] at h; subst b
  simp only [Rat.cast_zero,zero_mul,add_zero] at hz ⊢
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hz)
  exact ⟨n,by simp⟩

lemma ambient_scale :
    ∃ c ∈ hull L, c.im ≠ 0 ∧ IsIntegral ℤ c ∧ ∀ x ∈ L, c*x ∈ L := by
  have ne : L ≠ ⊥ := by
    have h := s.one
    rintro rfl
    simp at h
  obtain ⟨c,hc,m⟩ := s.scale
  have h := isIntegral_of_smul_mem_submodule L ne s.fg c m
  have e := mem_hull (mul_one c ▸ m _ s.one)
  refine ⟨c,e,fun he => ?_,h,m⟩
  obtain ⟨n,hn⟩ := s.integer e h he
  exact hc n hn

lemma conjugate {x} (hx : x ∈ hull L) : conj x ∈ hull L := by
  induction hx using Submodule.span_induction with
  | mem => exact mem_hull (s.stable ‹_›)
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul a x _ hi =>
    rw [map_rat_smul]
    exact Submodule.smul_mem _ _ hi

lemma mul {x y} (hx : x ∈ hull L) (hy : y ∈ hull L) : x*y ∈ hull L := by
  obtain ⟨c,hc,hi,_,m⟩ := s.ambient_scale
  have h : c*y ∈ hull L := by
    induction hy using Submodule.span_induction with
    | mem => exact mem_hull (m _ ‹_›)
    | zero => simp
    | add _ _ _ _ i j => rw [mul_add]; exact (hull L).add_mem i j
    | smul _ _ _ i => rw [mul_smul_comm]; exact (hull L).smul_mem _ i
  obtain ⟨a,b,rfl⟩ := s.spread hc hi hx
  convert (hull L).add_mem ((hull L).smul_mem a hy) ((hull L).smul_mem b h) using 1
  simp [Algebra.smul_def, add_mul, mul_assoc]

lemma trace {x} (hx : x ∈ hull L) (hz : IsIntegral ℤ x) :
    ∃ b : ℤ, x + conj x = b :=
  s.integer ((hull L).add_mem hx (s.conjugate hx)) (hz.add (hz.map Complex.conjAe)) (by simp)

lemma discr {x} (hx : x ∈ hull L) (hz : IsIntegral ℤ x) :
    ∃ n : ℕ, (2*x.im)^2 = n := by
  have h := (hull L).sub_mem hx (s.conjugate hx)
  have hi := hz.sub (hz.map Complex.conjAe)
  obtain ⟨a,e⟩ := s.integer ((hull L).neg_mem (s.mul h h)) (hi.mul hi).neg (by simp)
  have z : (2*x.im)^2 = a := by
    have := congrArg Complex.re e
    simpa [two_mul,sq] using this
  exact ⟨a.natAbs, by rw [Nat.cast_natAbs, Int.cast_abs, ← z, abs_of_nonneg (sq_nonneg _)]⟩

private lemma lowest :
    ∃ x ∈ hull L, IsIntegral ℤ x ∧ 0 < x.im ∧
      ∀ y ∈ hull L, IsIntegral ℤ y → 0 < y.im → x.im ≤ y.im := by
  classical
  obtain ⟨c,hc,hz,hi⟩ : ∃ c ∈ hull L, IsIntegral ℤ c ∧ 0 < c.im := by
    obtain ⟨c,hc,hi,hz,-⟩ := s.ambient_scale
    rcases hi.lt_or_gt with h|h
    · exact ⟨-c,(hull L).neg_mem hc,hz.neg,by simpa⟩
    · exact ⟨c,hc,hz,h⟩
  obtain ⟨n,e⟩ := s.discr hc hz
  have ex : ∃ n : ℕ, ∃ x ∈ hull L, IsIntegral ℤ x ∧ 0 < x.im ∧ (2*x.im)^2=n :=
    ⟨n,c,hc,hz,hi,e⟩
  obtain ⟨x,hx,z,i,p⟩ := Nat.find_spec ex
  refine ⟨x,hx,z,i,fun y hy z' i' => ?_⟩
  obtain ⟨m,hm⟩ := s.discr hy z'
  have := (Nat.cast_le (α:=ℝ)).mpr (Nat.find_min' ex (m:=m) ⟨y,hy,z',i',hm⟩)
  rw [← hm, ← p] at this; nlinarith

lemma int_mem (n : ℤ) : (n:ℂ) ∈ hull L := by simpa using zsmul_mem (mem_hull s.one) n

private lemma root :
    ∃ b : ℤ, (b=0 ∨ b=1) ∧
    ∃ x ∈ hull L, IsIntegral ℤ x ∧ 0 < x.im ∧ x + conj x = b ∧
      ∀ y ∈ hull L, IsIntegral ℤ y → 0 < y.im → x.im ≤ y.im := by
  obtain ⟨x,hx,hz,hi,h⟩ := s.lowest
  obtain ⟨t,e⟩ := s.trace hx hz
  refine ⟨t%2, by omega, x - (↑(t/2 : ℤ)), (hull L).sub_mem hx (s.int_mem _),
    hz.sub (isIntegral_intCast (R := ℤ) _), by simpa, ?_, by simpa⟩
  rw [map_sub, map_intCast]
  have : (↑(t%2 : ℤ) : ℂ) + 2*↑(t/2 : ℤ) = t := by exact_mod_cast Int.emod_add_mul_ediv t 2
  linear_combination e - this

private lemma basis {x : ℂ} (hx : x ∈ hull L) (hz : IsIntegral ℤ x) (hi : 0 < x.im)
    (h : ∀ y ∈ hull L, IsIntegral ℤ y → 0 < y.im → x.im ≤ y.im)
    {y} (hy : y ∈ hull L) (z : IsIntegral ℤ y) :
    ∃ a b : ℤ, y = a + b*x := by
  let b := ⌊y.im / x.im⌋
  have k := (hull L).sub_mem hy (s.mul (s.int_mem b) hx)
  have t := z.sub ((isIntegral_intCast (R := ℤ) b).mul hz)
  have lo : 0 ≤ (y-b*x).im := by simpa using Int.sub_floor_div_mul_nonneg y.im hi
  have lt : (y-b*x).im < x.im := by simpa using Int.sub_floor_div_mul_lt y.im hi
  have eq := lo.eq_or_lt.resolve_right (fun hp => lt.not_ge (h _ k t hp))
  obtain ⟨a,e⟩ := s.integer k t eq.symm
  exact ⟨a,b,sub_eq_iff_eq_add.mp e⟩

open IntermediateField

lemma rat (a : ℚ) : algebraMap ℚ ℂ a ∈ hull L := by
  simpa [Algebra.smul_def] using (hull L).smul_mem a (mem_hull s.one)

lemma in_hull {w z} (hw : qbarComplex w ∈ hull L) (hz : z ∈ ℚ⟮w⟯) :
    qbarComplex z ∈ hull L := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x e => rwa [show x=w from e]
  | add _ _ _ _ hx hy => rw [map_add]; exact (hull L).add_mem hx hy
  | algebraMap => rw [AlgHom.commutes]; exact s.rat _
  | mul _ _ _ _ hx hy => rw [map_mul]; exact s.mul hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    let B : Subalgebra ℚ ℂ :=
      { hull L with
        algebraMap_mem' := s.rat
        mul_mem' := s.mul }
    exact B.inv_mem_of_algebraic (x:=⟨_,hx⟩)
      (((Algebra.IsIntegral.isIntegral (R:=ℚ) x).map qbarComplex).isAlgebraic)

lemma deg {w} (hw : qbarComplex w ∈ hull L) (hi : (qbarComplex w).im ≠ 0) :
    finrank ℚ ℚ⟮w⟯ = 2 := by
  let F : ℚ⟮w⟯ →ₗ[ℚ] hull L := ((qbarComplex.comp ℚ⟮w⟯.val).toLinearMap).codRestrict
    _ (fun x => s.in_hull hw x.prop)
  have h : Function.Bijective F := by
    refine ⟨fun x y e => Subtype.ext (qbarComplex.injective (congrArg Subtype.val e)), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨a,b,rfl⟩ := s.spread hw hi hx
    refine ⟨⟨a + b*w, add_mem (ℚ⟮w⟯.algebraMap_mem _) (mul_mem (ℚ⟮w⟯.algebraMap_mem _)
      (mem_adjoin_simple_self _ _))⟩,Subtype.ext ?_⟩
    change qbarComplex _ = _
    simp
  exact (LinearEquiv.ofBijective F h).finrank_eq.trans s.rank

theorem plate : ∃ p : Plate, @gRoot p ∈ hull L := by
  obtain ⟨b,hb,x,hx,hz,hi,h,k⟩ := s.root
  obtain ⟨a,ha⟩ := s.integer
    ((hull L).neg_mem (s.mul hx (s.conjugate hx)))
    (hz.mul (hz.map Complex.conjAe)).neg (by simp; ring)
  obtain ⟨w,rfl⟩ := exists_qbarComplex_of_integral x hz.tower_top
  refine ⟨⟨w,a,b,hb,?_,hi,s.deg hx hi.ne',?_⟩,hx⟩
  · apply qbarComplex.injective
    change qbarComplex _ = qbarComplex _
    rw [map_pow,map_add,map_mul,map_intCast,map_intCast,←ha,←h]
    ring
  · intro y hy
    rw [← isIntegral_algHom_iff (qbarComplex.restrictScalars ℤ)
      (qbarComplex.restrictScalars ℤ).injective]
    change IsIntegral ℤ (qbarComplex y) ↔ _
    constructor
    · intro z
      obtain ⟨a',b',e⟩ := s.basis hx hz hi k (s.in_hull hx hy) z
      exact ⟨a',b',qbarComplex.injective (by rwa [map_add,map_mul,map_intCast,map_intCast])⟩
    · rintro ⟨u,v,rfl⟩
      rw [map_add,map_mul,map_intCast,map_intCast]
      exact (isIntegral_intCast (R := ℤ) _).add ((isIntegral_intCast (R := ℤ) _).mul hz)

end Sounding

lemma clear_one {x} (hx : x ∈ hull L) : ∃ d : ℕ, 0 < d ∧ d • x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem => exact ⟨1,by decide,by simpa⟩
  | zero => exact ⟨1,by decide,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,ha,u⟩ := i
    obtain ⟨b,hb,v⟩ := j
    refine ⟨a*b, Nat.mul_pos ha hb,?_⟩
    rw [smul_add,mul_comm,mul_smul,mul_comm,mul_smul]
    exact L.add_mem (nsmul_mem u _) (nsmul_mem v _)
  | smul a x _ i =>
    obtain ⟨b,hb,v⟩ := i
    refine ⟨a.den*b, Nat.mul_pos a.den_pos hb,?_⟩
    rw [mul_smul, smul_comm b, ←Nat.cast_smul_eq_nsmul ℚ, ←mul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    exact zsmul_mem v _

lemma clear_all {M : Submodule ℤ ℂ} (h : M.FG) (k : hull M ≤ hull L) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ M, d • x ∈ L := by
  classical
  obtain ⟨S,hS⟩ := h
  have (x) (hx : x ∈ S) := clear_one (k (mem_hull (L:=M) (x:=x)
    (hS ▸ Submodule.subset_span hx)))
  choose d hp hd using this
  refine ⟨∏ x : ↥S, d x x.prop, Finset.prod_pos (fun _ _ => hp _ _), fun x hx => ?_⟩
  rw [←hS] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h : d x hx ∣ ∏ y : ↥S, d y y.prop :=
      Finset.dvd_prod_of_mem (fun y : ↥S => d y y.prop) (Finset.mem_univ (⟨x,hx⟩ : ↥S))
    obtain ⟨n,hn⟩ := h
    rw [hn,mul_comm,mul_smul]
    exact nsmul_mem (hd _ _) _
  | zero => simp
  | add _ _ _ _ i j => rw [smul_add]; exact L.add_mem i j
  | smul _ _ _ i => rw [smul_comm]; exact L.smul_mem _ i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire
