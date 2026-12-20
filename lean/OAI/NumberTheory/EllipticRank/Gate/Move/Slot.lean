module
public import OAI.NumberTheory.EllipticRank.Gems.Shape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems
open scoped Classical
variable {g : Grid} {a b : Shape g} (f : a.Hom b)

def basis (a : Shape g) (x : a.slot) : a.Sig :=
  a.coord.symm fun z => if x = z then 1 else 0

lemma basis_same {r : g.𝕜} {x : a.slot} (h : r (a.cell x) = 1) :
    r • basis a x = basis a x := by
  apply a.coord.injective
  funext y
  rw [a.coord_smul, basis, AddEquiv.apply_symm_apply]
  obtain rfl|e := eq_or_ne x y <;> simp [*]

lemma basis_expand (s : a.Sig) :
    (∑ᶠ x, (a.coord s x).val • basis a x) = s := by
  let := Fintype.ofFinite a.slot
  apply a.coord.injective
  funext y
  rw [finsum_eq_sum_of_fintype]
  simp only [map_sum,Finset.sum_apply,map_nsmul,Pi.smul_apply]
  simp [basis,nsmul_eq_mul]

def cf (z : b.slot) (x : a.slot) := b.coord (f (basis a x)) z

lemma cf_zero {z x} (h : a.cell x ≠ b.cell z) : cf f z x = 0 := by
  let r : g.𝕜 := fun c => if c = b.cell z then 0 else 1
  rw [cf, ← basis_same (r := r) (by simp [r,h]), map_smul, b.coord_smul]
  simp [r]

lemma cf_sum (s : a.Sig) (z) :
    b.coord (f s) z = ∑ᶠ x, cf f z x * a.coord s x := by
  let := Fintype.ofFinite a.slot
  conv_lhs => rw [← basis_expand s]
  simp only [finsum_eq_sum_of_fintype,map_sum,Finset.sum_apply,map_nsmul,Pi.smul_apply]
  simp [cf,nsmul_eq_mul,mul_comm]

abbrev Fiber (a : Shape g) (c : g.C) := {x : a.slot // a.cell x = c}

lemma cf_fiber (s : a.Sig) (z) :
    b.coord (f s) z = ∑ᶠ x : Fiber a (b.cell z), cf f z x * a.coord s x := by
  let := Fintype.ofFinite a.slot
  rw [cf_sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective _ Subtype.val_injective
  · intro x hx
    rw [cf_zero f (fun h => hx ⟨⟨x,h⟩,rfl⟩), zero_mul]
  · exact fun _ => rfl
