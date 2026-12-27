module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Chart
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Chart.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Finite patch criterion

A module exhibiting maximal growth up to depth N has support at every integral
point compatible with its filtration, to p-adic precision linear in N.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

open BSD.Common

private lemma relations {ι : Type*} [Fintype ι] [Finite L] (d : ι → QModZ.Dual L)
    (hd : ∀ x : L, (∀ i (r : R), d i (r • x) = 0) → x = 0)
    (I : Ideal R) (χ : QModZ.Dual L) (h : ∀ x ∈ kernelOf L I, χ x = 0) :
    ∃ a : ι → R, (∀ i, a i ∈ I) ∧ ∀ x, ∑ i, d i (a i • x) = χ x := by
  classical
  let f : (ι → I) →+ QModZ.Dual L :=
    { toFun := fun a =>
        { toFun := fun x => ∑ i, d i ((a i : R) • x)
          map_zero' := by simp
          map_add' := by intros; simp [Finset.sum_add_distrib] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_smul, Finset.sum_add_distrib] }
  have hr : χ ∈ f.range := by
    rw [QModZ.mem_range_iff]
    intro ψ hp
    obtain ⟨x,rfl⟩ := (QModZ.eval_bijective L).2 ψ
    refine h x fun s hs => hd _ fun i r => ?_
    let a : ι → I := Pi.single i ⟨r*s, I.mul_mem_left _ hs⟩
    have : ∑ j, d j ((a j : R) • x) = 0 := DFunLike.congr_fun hp a
    rw [Fintype.sum_eq_single i] at this
    · simpa [a,mul_smul]
    · intro j e; simp [a,e]
  obtain ⟨a,rfl⟩ := hr
  exact ⟨_,fun i => (a i).2,fun _ => rfl⟩

variable {S : Type*} [CommRing S] [Finite L]

private lemma determinant {ι : Type*} [Fintype ι]
    (d : ι → QModZ.Dual L) (hd : ∀ x : L, (∀ i (r : R), d i (r • x) = 0) → x = 0)
    (ev : R →+* S) (c : R)
    (h : ∀ x ∈ kernelOf L (RingHom.ker ev), c • x = 0) :
    ∃ f, ev f = ev c ^ Nat.card ι ∧ ∀ x : L, f • x = 0 := by
  classical
  let χ (i) : QModZ.Dual L :=
    { toFun := fun x => d i (c • x)
      map_zero' := by simp
      map_add' := by intros; simp }
  choose a ha eq using fun i => relations d hd (RingHom.ker ev) (χ i)
    (fun x hx => by simp [χ, h _ hx])
  change ∀ i j, ev (a i j) = 0 at ha
  let M := Matrix.diagonal (fun _ : ι => c) - Matrix.of a
  refine ⟨M.det, ?_, fun x => hd _ fun i r => ?_⟩
  · have e : ev.mapMatrix M = Matrix.diagonal (fun _ => ev c) := by
      ext i j
      by_cases h : i = j <;> simp [M, h, ha]
    simp [RingHom.map_det,e,Nat.card_eq_fintype_card]
  have k j y : ∑ t, d t (M j t • y) = 0 := by
    simp only [M, Matrix.sub_apply, Matrix.of_apply, sub_smul, map_sub,
      Finset.sum_sub_distrib, eq]
    rw [Fintype.sum_eq_single j]
    · simp [χ]
    · intro t ht; simp [Ne.symm ht]
  have e : ∑ t, d t ((M.adjugate * M) i t • (r • x)) = 0 := by
    simp only [Matrix.mul_apply, Finset.sum_smul, map_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm (M.adjugate i _), mul_smul, k, Finset.sum_const_zero]
  rw [Matrix.adjugate_mul, Fintype.sum_eq_single i] at e
  · rw [smul_comm]
    simpa using e
  · intro j hj; simp [Ne.symm hj]

lemma Weight.determinant (W : Weight R) {N : ℕ} (hw : ∀ x, x ∈ kernelOf L (W N))
    (ev : R →+* S) (c : R)
    (h : ∀ x ∈ kernelOf L (RingHom.ker ev), c • x = 0) :
    ∃ f, ev f = ev c ^ Nat.card (kernelOf L (W 1)) ∧ ∀ x : L, f • x = 0 := by
  let T := kernelOf L (W 1)
  let := Fintype.ofFinite (QModZ.Dual T)
  choose d hd using QModZ.dual_surjective _ T.subtype_injective
  rw [← QModZ.card_dual T]
  refine B.determinant d ?_ ev c h
  intro x hx
  by_contra ne
  have h0 : x ∉ kernelOf L (W 0) :=
    fun h => ne (by simpa using h 1 (W.mem_zero _))
  obtain ⟨n,_,p,q⟩ := Chart.transition (fun n => x ∈ kernelOf L (W n)) h0 (hw x)
  refine p (fun r hr => ?_)
  have hz : r • x ∈ T := fun s hs => by
    rw [← mul_smul, mul_comm]
    exact q _ (W.mul hr hs)
  have e : (⟨r • x,hz⟩ : T) = 0 := QModZ.eq_zero (fun i =>
    (DFunLike.congr_fun (hd i).symm _).trans (hx i r))
  exact congrArg Subtype.val e

def threshold (d c g b : ℕ) : ℕ :=
  b * (10 * (b+1)) * (21 * (c+1)) ^ d * g

/-- Finite patching criterion. The constants control:
* c: nilpotence depth vs stage depth
* g: lower support growth
* b: socle cardinality.

Conclusion is an eigenvector not killed by p^r, for a stage of depth
linear in r. -/
lemma Cover.force {W : Weight R} {p : Primes} {d c g b n r : ℕ}
    (C : Cover W d) (full : C.Full)
    (wu : ∀ x, x ∈ W 1 ∨ IsUnit x)
    (ev : R →+* ℤ_[p]) (he : ∀ i f, f ∈ W (10*i) → (p : ℤ_[p])^i ∣ ev f)
    (hnil : ∀ x, x ∈ kernelOf L (W (c*n)))
    (hgrow : (p : ℕ)^(n^(d+1)) ≤ Nat.card L ^ g)
    (hsoc : Nat.card (kernelOf L (W 1)) ≤ b)
    (hn : threshold d c g b * (r+1) < n) :
    ∃ x ∈ kernelOf L (RingHom.ker ev), (p : ℕ)^r • x ≠ 0 := by
  by_contra! h
  obtain ⟨f,e,ann⟩ := W.determinant hnil ev ((p : R)^r)
    (fun x hx => by simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using h x hx)
  rw [map_pow, map_natCast, ← pow_mul] at e
  have hn' : 0 < n := Nat.zero_le _ |>.trans_lt hn
  let M := 10 * ((r+1)*(b+1))
  have hf : f ∉ W M := by
    intro hf
    have := he _ _ hf
    rw [e, pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit] at this
    have := this.trans (Nat.mul_le_mul_left _ hsoc)
    rw [Nat.add_mul,Nat.mul_add] at this
    omega
  have hle := C.growth C.sound full wu hnil hf ann
  have hp := p.2.one_lt
  have hb : b ≤ (p : ℕ)^b := (Nat.lt_pow_self hp).le
  let t := 21 * ((c+1)*n)
  have bd : Nat.card L ≤ (p : ℕ) ^ (b * (M * t^d)) := by
    rw [pow_mul]
    refine hle.trans ((Nat.pow_le_pow_left (hsoc.trans hb) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ ?_)))
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_succ c))) _).trans (Nat.pow_le_pow_right (by positivity) C.dim_le)
  have := hgrow.trans (Nat.pow_le_pow_left bd _)
  rw [← pow_mul] at this
  apply this.not_gt
  apply Nat.pow_lt_pow_right hp
  calc
    _ = threshold d c g b * (r+1) * n^d := by
      unfold threshold M t
      rw [← mul_assoc 21, mul_pow (21*_)]
      ac_rfl
    _ < n ^ (d+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hn (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
