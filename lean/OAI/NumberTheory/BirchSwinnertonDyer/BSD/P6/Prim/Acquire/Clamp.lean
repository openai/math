module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Hull

/-!
# Enlarging the period lattice by intersection of kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire

open Common
open Nat (Primes)

open CategoryTheory Module
open scoped ComplexConjugate
variable [Plate]

def integers := gArch.range.toAddSubgroup.toIntSubmodule

lemma mul_int {x y} (hx : x ∈ integers) (hy : y ∈ integers) : x*y ∈ integers :=
  gArch.range.mul_mem hx hy

lemma one_int : (1:ℂ) ∈ integers := gArch.range.one_mem

lemma conj_int {x} (hx : x ∈ integers) : conj x ∈ integers := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨_,gArch_star a⟩

lemma root_int : gRoot ∈ integers := ⟨gI,gArch_gI⟩

lemma fg_int : integers.FG := by
  change (LinearMap.range gArch.toAddMonoidHom.toIntLinearMap).FG
  apply Module.Finite.iff_fg.mp; infer_instance

variable {L : Submodule ℤ ℂ}

lemma Sounding.equal (s : Sounding L) (hr : gRoot ∈ hull L) :
    hull L = hull integers := by
  apply le_antisymm
  · intro z hz; obtain ⟨a,b,rfl⟩ := s.spread hr gRoot_im_pos.ne' hz
    have ha : (a:ℂ) ∈ hull integers := by
      simpa [Algebra.smul_def] using (hull integers).smul_mem a (mem_hull one_int)
    exact (hull integers).add_mem ha (by
      simpa [Algebra.smul_def] using (hull integers).smul_mem b (mem_hull root_int))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,rfl⟩
    rw [gArch_apply]
    exact (hull L).add_mem (s.int_mem _) (s.mul (s.int_mem _) hr)

lemma to_field {x} (hx : x ∈ hull integers) :
    ∃ z ∈ gField, qbarComplex z = x := by
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨a,rfl⟩ := hx; exact ⟨gEmbed a,gEmbed_mem _,rfl⟩
  | zero => exact ⟨0,gField.zero_mem,map_zero _⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,ha,rfl⟩ := i; obtain ⟨b,hb,rfl⟩ := j
    exact ⟨_,add_mem ha hb,map_add _ _ _⟩
  | smul r _ _ i =>
    obtain ⟨a,ha,rfl⟩ := i
    exact ⟨r • a,gField.smul_mem ha,map_rat_smul _ _ _⟩

lemma is_int {x} (hx : x ∈ hull integers) (hz : IsIntegral ℤ x) : x ∈ integers := by
  obtain ⟨z,hw,rfl⟩ := to_field hx
  obtain ⟨a,rfl⟩ := (gEmbed_order z hw).mp
    ((isIntegral_algHom_iff (qbarComplex.restrictScalars ℤ)
      (qbarComplex.restrictScalars ℤ).injective).mp hz)
  exact ⟨a,rfl⟩

def clamp (L : Submodule ℤ ℂ) : Submodule ℤ ℂ where
  carrier := {a | ∀ x ∈ integers, a*x ∈ L}
  zero_mem' := by simp
  add_mem' h k x hx := by rw [add_mul]; exact L.add_mem (h x hx) (k x hx)
  smul_mem' r _ h x hx := by rw [smul_mul_assoc]; exact L.smul_mem _ (h _ hx)

lemma test {a} (h : a ∈ clamp L) {x} (hx : x ∈ integers) : a*x ∈ L := h x hx

lemma clamp_le : clamp L ≤ L := fun _ h => by simpa using test h one_int

lemma clamp_fg (hf : L.FG) : (clamp L).FG := hf.of_le clamp_le

lemma times {a} (h : a ∈ clamp L) {x} (hx : x ∈ integers) : a*x ∈ clamp L :=
  fun _ hy => by rw [mul_assoc]; exact test h (mul_int hx hy)

lemma joint (hf : L.FG) (e : hull L = hull integers)
    {m : ℕ} (hm : 0 < m) (hy : (m:ℂ) ∈ clamp L)
    (z : ℂ) (hz : ∀ a ∈ clamp L, a*z ∈ L) : z ∈ integers := by
  have h : z ∈ hull integers := by
    rw [←e]
    simpa [Algebra.smul_def,hm.ne'] using
      (hull L).smul_mem ((m:ℚ)⁻¹) (mem_hull (hz _ hy))
  refine is_int h (isIntegral_of_smul_mem_submodule (clamp L) ?_ (clamp_fg hf) z ?_)
  · intro he
    simp [he,hm.ne'] at hy
  · intro a ha x hx
    change z*a*x ∈ L
    rw [mul_assoc,mul_comm]
    exact hz _ (times ha hx)

/-- Denominators and finitely many tests for the passage from L
to the over-lattice (1/d)*O. -/
structure Bezel (L : Submodule ℤ ℂ) where
  eq : hull L = hull integers
  d : ℕ
  dp : 0 < d
  lower : ∀ x ∈ L, d*x ∈ integers
  m : ℕ
  mp : 0 < m
  good : (m:ℂ) ∈ clamp L
  t : Finset ℂ
  span : Submodule.span ℤ (t : Set ℂ) = clamp L

lemma bezel (s : Sounding L) (hr : gRoot ∈ hull L) : Nonempty (Bezel L) := by
  have e := s.equal hr
  obtain ⟨d,dp,hd⟩ := clear_all s.fg e.le
  obtain ⟨m,mp,hm⟩ := clear_all fg_int e.ge
  obtain ⟨t,ht⟩ := clamp_fg s.fg
  exact ⟨e,d,dp, by simpa using hd, m, mp, show ∀ x ∈ integers, _ from by simpa using hm, t,ht⟩

lemma Bezel.mem (b : Bezel L) (i : b.t) : i.val ∈ clamp L :=
  b.span ▸ Submodule.subset_span i.prop

lemma Bezel.pass (b : Bezel L) (hf : L.FG)
    (z : ℂ) (hz : ∀ i : b.t, i.val * z ∈ L) : z ∈ integers := by
  refine joint hf b.eq b.mp b.good z fun a ha => ?_
  rw [← b.span] at ha
  induction ha using Submodule.span_induction with
  | mem _ ha => exact hz ⟨_,ha⟩
  | zero => simp
  | add _ _ _ _ i j => rw [add_mul]; exact L.add_mem i j
  | smul _ _ _ i => rw [smul_mul_assoc]; exact L.smul_mem _ i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire
