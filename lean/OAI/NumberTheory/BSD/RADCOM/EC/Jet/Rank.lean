module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Evaluation and jet interpolation

Linear maps on unary sections whose kernel is a simultaneous Van condition.
We identify the kernel with the sections of the residual line.
When divisor class of original line is known and the base is a field,
this gives injection / surjection / bijection according to degree
(and divisor class in the equal-degree case).

Applied to:

* jets of orders 0 up to rᵢ (exclusive) at each site i;
* one site;
* raw evaluations (all rᵢ = 1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Line
open Space Curve IsLocalRing Function Module

variable {E : Curve} {ι : Type*}

section Local

variable {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]

def jetSeq (L : Line (E.X A)) (P : E.Proj A) (r : ℕ) :
    L.sects →ₗ[A] (Fin r → A) :=
  (E.jetSeq P r).comp (L.sects.restrictScalars A).subtype

def jetSeqs (L : Line (E.X A)) (P : ι → E.Proj A) (r : ι → ℕ) :
    L.sects →ₗ[A] ((i : ι) → Fin (r i) → A) := LinearMap.pi fun i => L.jetSeq (P i) (r i)

variable (L : Line (E.X A))

@[simp] theorem jetSeq_apply (P : E.Proj A) (r : ℕ) (s : L.sects) (j : Fin r) :
    L.jetSeq P r s j = E.jet P j s.val := rfl

theorem jetSeq_eq_zero (P : E.Proj A) (r : ℕ) (s : L.sects) :
    L.jetSeq P r s = 0 ↔ E.Van P r s.val := van_iff_seq.symm

variable (P : ι → E.Proj A) (r : ι → ℕ)

@[simp] theorem jetSeqs_apply (s : L.sects) (i : ι) :
    L.jetSeqs P r s i = L.jetSeq (P i) (r i) s := rfl

theorem jetSeqs_eq_zero (s : L.sects) :
    L.jetSeqs P r s = 0 ↔ ∀ i, E.Van (P i) (r i) s.val := by
  rw [funext_iff]
  simp [jetSeq_eq_zero]

variable [JetDivision] [Fintype ι]

theorem ker_equiv_of_van (hinj : Injective fun i => (P i).map (residue A))
    {M : Type*} [AddCommGroup M] [Module A M] (f : L.sects →ₗ[A] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i) (r i) s.val) :
    Nonempty ((L - ∑ i, r i • E.thetaAt (P i)).sects ≃ₗ[A] LinearMap.ker f) := by
  let z := ∏ i, E.zAt (P i)^r i
  have hz : z ∈ (∑ i, r i • E.thetaAt (P i)).sects :=
    prod_mem _ _ fun _ _ => pow_mem (E.zAt_mem _) _
  have hm : (E.X A).Monic z := Monic.prod _ fun _ _ => (monic_zAt _).pow _
  let g : (L - ∑ i, r i • E.thetaAt (P i)).sects →ₗ[A] L.sects :=
    { toFun := fun t => ⟨z*t.val, by simpa using mul_mem hz t.property⟩
      map_add' := fun t u => Subtype.ext (mul_add z t.val u.val)
      map_smul' := fun a t => Subtype.ext (mul_smul_comm a z t.val) }
  have hg (t) : g t ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]
    intro i
    apply (van_iff_dvd (g t).property).mpr
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) t.val
  refine ⟨LinearEquiv.ofBijective (g.codRestrict _ hg) ⟨fun a b h => ?_, ?_⟩⟩
  · exact Subtype.ext (hm.cancel a.property b.property
      (congrArg Subtype.val (congrArg Subtype.val h)))
  · rintro ⟨s,hs⟩
    obtain ⟨t,ht,e⟩ := divide_many P hinj r Finset.univ s.property
      (fun i _ => (hf s).mp hs i)
    exact ⟨⟨t,ht⟩, Subtype.ext (Subtype.ext e.symm)⟩

end Local

namespace HasDiv

variable [CubeLaw] [Unary] [JetDivision]
  {F : Type} [Field F] [E.Smooth F] {L : Line (E.X F)} {d : ℤ} {a : E.Point F}
  [Fintype ι] (h : L.HasDiv d a) (P : ι → E.Point F) (hinj : Injective P) (r : ι → ℕ)

include h hinj

theorem finrank_ker_of_van {M : Type*} [AddCommGroup M] [Module F M] (f : L.sects →ₗ[F] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i).toProj (r i) s.val) :
    finrank F (LinearMap.ker f) = h0 (d - ↑(∑ i, r i)) (a - ∑ i, r i • P i) := by
  obtain ⟨e⟩ := ker_equiv_of_van L (fun i => (P i).toProj) r
    ((Proj.map_injective (residue F).injective).comp (Point.toProj_injective.comp hinj)) f hf
  have hp (i) : (E.thetaAt (P i).toProj).HasDiv 1 (P i) := translate_theta_neg (P i)
  rw [← e.finrank_eq]
  exact (h.sub (by simpa using sum (S := Finset.univ) (fun i _ => (hp i).nsmul (r i)))).finrank_sects

omit h hinj in
/-- The expected interpolation ranks. -/
structure Ranks (d : ℤ) (a : E.Point F) (len : ℕ) (sum : E.Point F)
    {S T : Type*} (f : S → T) : Prop where
  inj : d < len → Injective f
  surj : (len : ℤ) < d → Surjective f
  bij : d = len → sum ≠ a → Bijective f

private theorem ranks_linear {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (f : L.sects →ₗ[F] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i).toProj (r i) s.val)
    (hm : finrank F M = ∑ i, r i) :
    Ranks d a (∑ i, r i) (∑ i, r i • P i) f := by
  have := h.finite
  have eq := h.finrank_ker_of_van P hinj r f hf
  have rank := f.finrank_range_add_finrank_ker
  rw [h.finrank_sects] at rank
  constructor
  · intro hd
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, eq, h0,
      ite_eq_right (fun h => hd.ne (sub_eq_zero.mp h.1))]
    omega
  · intro hd
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [eq, h0, h0, ite_eq_right, ite_eq_right] at rank
    · omega
    · rintro ⟨h,_⟩; omega
    · rintro ⟨h,_⟩; omega
  · intro hd hsum
    rw [hd, h0, sub_self, ite_eq_right (fun h => hsum (sub_eq_zero.mp h.2).symm)] at eq
    have eq0 : finrank F (LinearMap.ker f) = 0 := eq
    constructor
    · exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp eq0)
    · rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      refine le_antisymm (Submodule.finrank_le _) ?_
      rw [eq0, add_zero] at rank
      rw [rank, h0]
      split
      · rename_i h; have := h.1; omega
      · omega

theorem jetSeqs_ranks :
    Ranks d a (∑ i, r i) (∑ i, r i • P i) (L.jetSeqs (fun i => (P i).toProj) r) :=
  h.ranks_linear P hinj r _ (jetSeqs_eq_zero _ _ _) (by rw [finrank_pi_fintype]; simp)

omit hinj in
theorem jetSeq_ranks (p : E.Point F) (n : ℕ) :
    Ranks d a n (n • p) (L.jetSeq p.toProj n) := by
  simpa using h.ranks_linear (fun _ : Unit => p) (injective_of_subsingleton _)
    (fun _ => n) (L.jetSeq p.toProj n) (fun s => by simp [jetSeq_eq_zero]) (by simp)

theorem eval_ranks :
    Ranks d a (Fintype.card ι) (∑ i, P i)
      (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) := by
  let f : L.sects →ₗ[F] (ι → F) := LinearMap.pi fun i =>
    (Fn.eval (X := E.X F) (R := LR.self F) (P i).toProj).toLinearMap.comp
      (L.sects.restrictScalars F).subtype
  have hf (s : L.sects) : f s = 0 ↔ ∀ i, E.Van (P i).toProj 1 s.val := by
    rw [funext_iff]
    exact forall_congr' fun i => (van_one_iff_eval (P i).toProj s.property).symm
  have H := h.ranks_linear P hinj (fun _ => 1) f hf (by simp)
  simp only [one_smul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at H
  exact H

theorem eval_injective (hd : d < Fintype.card ι) :
    Injective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).inj hd

theorem eval_surjective (hd : (Fintype.card ι : ℤ) < d) :
    Surjective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).surj hd

theorem eval_bijective (hd : d = Fintype.card ι) (hne : ∑ i, P i ≠ a) :
    Bijective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).bij hd hne

omit hinj in
theorem jetSeqs_injective (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : d < ↑(∑ i, r i)) : Injective (L.jetSeqs Q r) := by
  simpa using (h.jetSeqs_ranks ((E.project F).symm ∘ Q)
    ((E.project F).symm.injective.comp hQ) r).inj hd

omit hinj in
theorem jetSeqs_surjective (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : ↑(∑ i, r i) < d) : Surjective (L.jetSeqs Q r) := by
  simpa using (h.jetSeqs_ranks ((E.project F).symm ∘ Q)
    ((E.project F).symm.injective.comp hQ) r).surj hd

omit hinj in
theorem jetSeq_injective (q : E.Proj F) {n : ℕ} (hd : d < n) : Injective (L.jetSeq q n) := by
  simpa using (h.jetSeq_ranks ((E.project F).symm q) n).inj hd

omit hinj in
theorem jetSeq_surjective (q : E.Proj F) {n : ℕ} (hd : (n : ℤ) < d) :
    Surjective (L.jetSeq q n) := by
  simpa using (h.jetSeq_ranks ((E.project F).symm q) n).surj hd

omit hinj in
theorem eq_zero_of_van {q : E.Proj F} {n : ℕ} (hd : d < n)
    {s} (hs : s ∈ L.sects) (hv : E.Van q n s) : s = 0 := by
  have : (⟨s,hs⟩ : L.sects) = 0 := by
    apply h.jetSeq_injective q hd
    rw [map_zero, jetSeq_eq_zero]
    exact hv
  exact congrArg Subtype.val this

omit hinj in
theorem eq_zero_of_van_many (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : d < ↑(∑ i, r i))
    {s} (hs : s ∈ L.sects) (hv : ∀ i, E.Van (Q i) (r i) s) : s = 0 := by
  have : (⟨s,hs⟩ : L.sects) = 0 := by
    apply h.jetSeqs_injective Q hQ r hd
    rw [map_zero, jetSeqs_eq_zero]
    exact hv
  exact congrArg Subtype.val this

end HasDiv
end OAI.NumberTheory.BSD.RADCOM.AG.Line
