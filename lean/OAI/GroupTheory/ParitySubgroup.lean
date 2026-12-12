import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
Adjoining an element that normalizes a subgroup and squares into it gives at most one additional
coset. The resulting parity tests also apply to images under homomorphisms.
-/

/-! ## Parity subgroups for the image-of-O calculation -/

namespace OAI.GroupTheory

open Subgroup
open MulAut (conj)

variable {G H : Type*} [Group G] [Group H]

lemma ParitySubgroup.conj_of_commute {a b : G} (h : Commute a b) : conj a b = b := by
  rw [MulAut.conj_apply, h.eq, mul_inv_cancel_right]

lemma ParitySubgroup.commute_of_conj {a b : G} (h : conj a b = b) : Commute a b := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
  exact h

lemma ParitySubgroup.conj_comp_apply (a b x : G) : conj (a * b) x = conj a (conj b x) := by
  rw [map_mul, MulAut.mul_apply]

lemma ParitySubgroup.conj_inv_self_cancel (a b : G) : conj (a⁻¹) (conj a b) = b := by
  rw [← ParitySubgroup.conj_comp_apply, inv_mul_cancel, map_one, MulAut.one_apply]

lemma ParitySubgroup.conj_self_inv_cancel (a b : G) : conj a (conj (a⁻¹) b) = b := by
  rw [← ParitySubgroup.conj_comp_apply, mul_inv_cancel, map_one, MulAut.one_apply]

lemma ParitySubgroup.map_conj (f : H →* G) (t a : H) : f (conj t a) = conj (f t) (f a) := by simp

/-- `L ∪ L p`, for a `p` normalizing `L` whose square lies there. Only one direction of
normalizing is required (the other follows). -/
structure ParitySubgroup (G : Type*) [Group G] where
  evenPart : Subgroup G
  rep : G
  rep_sq : rep ^ 2 ∈ evenPart
  conj_rep_mem : ∀ a ∈ evenPart, conj rep a ∈ evenPart

namespace ParitySubgroup

variable (P : ParitySubgroup G) {x y : G}

def Odd (x : G) := ∃ a ∈ P.evenPart, x = a * P.rep

lemma odd_rep : P.Odd P.rep := ⟨1, P.evenPart.one_mem, by rw [one_mul]⟩

lemma odd_mul_mem (hx : P.Odd x) (hy : P.Odd y) : x * y ∈ P.evenPart := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [show a * P.rep * (b * P.rep) = a * conj P.rep b * P.rep ^ 2 by
    rw [MulAut.conj_apply]; group]
  exact P.evenPart.mul_mem (P.evenPart.mul_mem ha (P.conj_rep_mem b hb)) P.rep_sq

lemma odd_sq_mem (hx : P.Odd x) : x ^ 2 ∈ P.evenPart := by
  rw [pow_two]
  exact P.odd_mul_mem hx hx

lemma odd_mul_even (hx : P.Odd x) (hy : y ∈ P.evenPart) : P.Odd (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a * conj P.rep y, P.evenPart.mul_mem ha (P.conj_rep_mem y hy), by
    rw [MulAut.conj_apply]; group⟩

lemma even_mul_odd (hx : x ∈ P.evenPart) (hy : P.Odd y) : P.Odd (x * y) := by
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨x * b, P.evenPart.mul_mem hx hb, by group⟩

lemma odd_inv (hx : P.Odd x) : P.Odd x⁻¹ := by
  rw [show x⁻¹ = (x ^ 2)⁻¹ * x by group]
  exact P.even_mul_odd (P.evenPart.inv_mem (P.odd_sq_mem hx)) hx

def whole : Subgroup G where
  carrier := {x | x ∈ P.evenPart ∨ P.Odd x}
  one_mem' := Or.inl P.evenPart.one_mem
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (P.evenPart.mul_mem hx hy)
    · exact Or.inr (P.even_mul_odd hx hy)
    · exact Or.inr (P.odd_mul_even hx hy)
    · exact Or.inl (P.odd_mul_mem hx hy)
  inv_mem' := by
    rintro x (hx | hx)
    · exact Or.inl (P.evenPart.inv_mem hx)
    · exact Or.inr (P.odd_inv hx)

lemma mem_whole : x ∈ P.whole ↔ x ∈ P.evenPart ∨ P.Odd x := Iff.rfl

lemma evenPart_le : P.evenPart ≤ P.whole := fun _ hx ↦ Or.inl hx

lemma rep_mem : P.rep ∈ P.whole := Or.inr P.odd_rep

lemma sq_mem (hx : x ∈ P.whole) : x ^ 2 ∈ P.evenPart := by
  cases P.mem_whole.mp hx with
  | inl hx => exact P.evenPart.pow_mem hx _
  | inr hx => exact P.odd_sq_mem hx

lemma conj_mem (hx : x ∈ P.whole) (hy : y ∈ P.evenPart) : conj x y ∈ P.evenPart := by
  rw [MulAut.conj_apply]
  cases P.mem_whole.mp hx with
  | inl hx => exact P.evenPart.mul_mem (P.evenPart.mul_mem hx hy) (P.evenPart.inv_mem hx)
  | inr hx => exact P.odd_mul_mem (P.odd_mul_even hx hy) (P.odd_inv hx)

lemma conj_odd (hx : x ∈ P.whole) (hy : P.Odd y) : P.Odd (conj x y) := by
  rw [MulAut.conj_apply]
  cases P.mem_whole.mp hx with
  | inl hx => exact P.odd_mul_even (P.even_mul_odd hx hy) (P.evenPart.inv_mem hx)
  | inr hx => exact P.even_mul_odd (P.odd_mul_mem hx hy) (P.odd_inv hx)

open scoped IsMulCommutative in
lemma even_commute [IsMulCommutative P.evenPart] (hx : x ∈ P.evenPart) (hy : y ∈ P.evenPart) :
    Commute x y := setLike_mul_comm hx hy

lemma conj_odd_eq [IsMulCommutative P.evenPart] (hx : P.Odd x) (hy : y ∈ P.evenPart) :
    conj x y = conj P.rep y := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [conj_comp_apply]
  exact conj_of_commute (P.even_commute ha (P.conj_rep_mem y hy))

lemma odd_sq_commute [IsMulCommutative P.evenPart] (hx : P.Odd x) (hy : y ∈ P.whole) :
    Commute (x ^ 2) y := by
  cases P.mem_whole.mp hy with
  | inl hy => exact P.even_commute (P.odd_sq_mem hx) hy
  | inr hy =>
    apply Commute.symm
    apply commute_of_conj
    rw [P.conj_odd_eq hy (P.odd_sq_mem hx), ← P.conj_odd_eq hx (P.odd_sq_mem hx)]
    exact conj_of_commute ((Commute.refl x).pow_right _)

lemma inv_mul_mem_of_ab (f : H →* G) (h : f.range ≤ P.whole)
    {a b : H} (hab : Abelianization.of a = Abelianization.of b) :
    (f a)⁻¹ * f b ∈ P.evenPart := by
  let L := P.evenPart.comap f
  have : L.Normal := ⟨fun c hc g ↦ (show f (g * c * g⁻¹) ∈ P.evenPart by
    change conj g c ∈ L
    show f (conj g c) ∈ P.evenPart
    rw [map_conj]
    exact P.conj_mem (h ⟨_, rfl⟩) hc)⟩

  let π := QuotientGroup.mk' L
  have hinv (u : H ⧸ L) : u = u⁻¹ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L u
    have hf : x ^ 2 ∈ L := by
      show f (x ^ 2) ∈ P.evenPart
      rw [map_pow]
      exact P.sq_mem (h ⟨x, rfl⟩)
    have : π x ^ 2 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hf
    change π x = _
    rw [eq_inv_iff_mul_eq_one]
    simpa [π, pow_two] using this
  let : CommGroup (H ⧸ L) :=
    { (inferInstance : Group (H ⧸ L)) with
      mul_comm := fun u v ↦ by
        calc
          u * v = (u * v)⁻¹ := hinv _
          _ = v⁻¹ * u⁻¹ := mul_inv_rev u v
          _ = v * u := by rw [← hinv u, ← hinv v] }
  have hπab : π a = π b := by
    simpa using congrArg (Abelianization.lift π) hab
  rw [← map_inv, ← map_mul]
  change a⁻¹ * b ∈ L
  apply (QuotientGroup.eq_one_iff _).mp
  change π (a⁻¹ * b) = _
  rw [map_mul, map_inv, hπab, inv_mul_cancel]

lemma mem_of_ab (f : H →* G) (h : f.range ≤ P.whole)
    {a b : H} (hab : Abelianization.of a = Abelianization.of b) (ha : f a ∈ P.evenPart) :
    f b ∈ P.evenPart := by
  simpa using P.evenPart.mul_mem ha (P.inv_mul_mem_of_ab f h hab)

lemma odd_of_ab (f : H →* G) (h : f.range ≤ P.whole) {a b : H}
    (hab : Abelianization.of a = Abelianization.of b) (ha : P.Odd (f a)) :
    P.Odd (f b) := by
  simpa using P.odd_mul_even ha (P.inv_mul_mem_of_ab f h hab)

end ParitySubgroup

end OAI.GroupTheory
