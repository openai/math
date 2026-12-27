module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkDivision.Division

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace MarkDivision

open Function

variable {Y J B : Type} [AddCommGroup Y] [AddCommGroup J] [AddCommGroup B]
variable {n : ℕ} {u : Y →+ J} {f : J →+ J} (hf : ∀ y, f (u y) = u y)

/-- Size of displacement cokernel via number of fixed elements. -/
lemma card_fixed [NeZero n] [IsAddTorsionFree Y] [Finite (ntors J n)]
    (h : Surjective (fun x : J => n • x)) :
    Nat.card (delta n f hf).ker =
      Nat.card (ntors J n ⧸ (delta n f hf).range) * Nat.card (Modn n Y) := by
  let d := delta n f hf
  have a := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d.ker
  rw [card n u h, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv] at a
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d.range,
    mul_comm _ (Nat.card d.range), mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos a.symm

variable (hn : Surjective (fun x : J => n • x))
    (lang : Surjective (fun x => f x - x))
    (i : B →+ J) (hi : Injective i)
    (fixed : ∀ x, f x = x ↔ x ∈ i.range)
    (v : Y →+ B) (hu : ∀ y, i (v y) = u y)

include hi fixed hu in
private lemma boundary_zero (x : B) (p : J) (hp : n • p = i x)
    (t : ntors J n) (ht : f p - p = t) :
    t ∈ (delta n f hf).range ↔ ∃ y z, x = n • z + v y := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨d,rfl⟩ := emit_onto w
    rw [delta_emit] at ht
    have e : f (p - d.pt) = p - d.pt := by
      rw [map_sub]
      rw [← sub_eq_zero, sub_sub_sub_comm,ht,sub_self]
    obtain ⟨z,hz⟩ := (fixed _).mp e
    exact ⟨d.y,z,hi (by rw [map_add,map_nsmul,hz,smul_sub,hp,d.bound,hu,sub_add_cancel])⟩
  · rintro ⟨y,z,rfl⟩
    have e : n • (p - i z) = u y := by
      rw [smul_sub,hp,map_add,map_nsmul,hu,add_sub_cancel_left]
    refine ⟨emit ⟨y,p - i z,e⟩,Subtype.ext ?_⟩
    rw [delta_emit,← ht]
    change f (p - i z) - (p - i z) = _
    rw [map_sub,(fixed _).mpr ⟨_,rfl⟩,sub_sub_sub_cancel_right]

include hn hi fixed hu lang

/-- If the fixed elements are B and both Lang and multiplication by n
are surjective on J, then Kummer presents the quotient of B modulo
n and the marks, as the displacement cokernel. -/
lemma boundary :
    ∃ k : B →+ ntors J n ⧸ (delta n f hf).range,
      Surjective k ∧
      (∀ x, k x = 0 ↔ ∃ y z, x = n • z + v y) ∧
      ∀ x p, n • p = i x → ∀ t : ntors J n, f p - p = t → k x = t := by
  choose P hP using fun x => hn (i x)
  change ∀ x, n • P x = i x at hP
  let T (x) : ntors J n := ⟨f (P x) - P x, ntors.mem_iff.mpr (by
    rw [smul_sub, ← map_nsmul,hP,(fixed _).mpr ⟨_,rfl⟩,sub_self])⟩
  let q := QuotientAddGroup.mk' (delta n f hf).range
  have formula x p (e : n • p = i x) (t : ntors J n) (a : f p - p = t) :
      q (T x) = q t := by
    let b : ntors J n := ⟨P x - p, ntors.mem_iff.mpr (by rw [smul_sub,hP,e,sub_self])⟩
    refine QuotientAddGroup.eq_iff_sub_mem.mpr ⟨incl n u b,Subtype.ext ?_⟩
    rw [delta_incl]
    change f (P x - p) - (P x - p) = f (P x) - P x - t
    rw [map_sub,sub_sub_sub_comm,a]

  let k := AddMonoidHom.mk' (fun x => q (T x)) (by
    intro x y
    rw [← map_add]
    apply formula (x+y) (P x + P y) (by rw [smul_add,hP,hP,map_add])
    rw [map_add,add_sub_add_comm]; rfl)
  refine ⟨k,?_,fun x => (QuotientAddGroup.eq_zero_iff (T x)).trans
    (boundary_zero hf i hi fixed v hu x _ (hP x) _ rfl),formula⟩
  intro z
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨p,hp⟩ := lang t
  change f p - p = _ at hp
  have : f (n • p) = n • p := by
    rw [map_nsmul, ← sub_eq_zero,← smul_sub,hp,ntors.smul_val]
  obtain ⟨x,e⟩ := (fixed _).mp this
  exact ⟨x,formula _ _ e.symm _ hp⟩

lemma delta_surjective_iff :
    Surjective (delta n f hf) ↔ ∀ x, ∃ y z, x = n • z + v y := by
  obtain ⟨k,s,zero,-⟩ := boundary hf hn lang i hi fixed v hu
  constructor
  · intro h x
    rw [← zero]
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk'_surjective _ (k x)
    exact ht.symm.trans ((QuotientAddGroup.eq_zero_iff t).mpr (h t))
  · intro h t
    obtain ⟨x,hx⟩ := s t
    exact (QuotientAddGroup.eq_zero_iff t).mp (hx.symm.trans ((zero x).mpr (h x)))

end MarkDivision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
