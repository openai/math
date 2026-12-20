module
public import OAI.NumberTheory.BSD.AG.Stage.Defs
public import OAI.NumberTheory.BSD.AG.End.Isogeny
import OAI.NumberTheory.BSD.AG.End.FLFMapMore

/-!
# Finite locally free maps between ordinary stages

Steps between levels, and multiplication. Application of
`Curve.IsogenyAPI` coordinatewise.
-/

public section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)
set_option autoImplicit false

variable [Curve.IsogenyAPI] {E : Geo} {A : Type} [CommRing A] [Smooth E A] {J : Scope}

theorem flf_diagonal {f : Hom (stage E A false J) (stage E A false J)}
    (n : Axis → ℤ) (hn : ∀ i ∈ J, n i ≠ 0)
    (h : ∀ {R : LR} (p : stage E A false J R), f p = (p.1, fun i => n i.val • p.2 i)) :
    f.FLF (∏ i ∈ J, (n i).natAbs ^ 2) := by
  let g (i : ↥J) := n i.val • Hom.id (Curve (i.val.color.geo E))
  have hf : f = (Hom.id _).prod (Hom.pi fun i => (g i).comp (Hom.proj _ i)) :=
    Hom.ext _ _ h
  rw [hf, ← Finset.prod_attach]
  apply Hom.FLF.pi_endo
  intro i
  have := Smooth.color E A i.val.color
  exact Curve.flf_mul (Curve.good_spec (i.val.color.geo E) A) _ (hn _ i.property)

variable (E A J)

theorem flf_mul (n : ℤ) (hn : n ≠ 0) :
    (mul E A false J n).FLF ((n.natAbs ^ 2) ^ J.card) := by
  rw [← Finset.prod_const]
  exact flf_diagonal (fun _ => n) (fun _ _ => hn) (fun _ => rfl)

theorem flf_mul_nat (n : ℕ) (hn : n ≠ 0) :
    (mul E A false J n).FLF ((n ^ 2) ^ J.card) := by
  simpa using flf_mul E A J n (by exact_mod_cast hn)

theorem flf_step (d : ℕ+) :
    (step E A J d).FLF (((d : ℕ) ^ 2) ^ (J.filter fun i => i.div).card) := by
  let n (i : Axis) := if i.div then (d : ℕ) else 1
  have he (i : Axis) : (if i.div then (d : ℕ) ^ 2 else 1) = (n i : ℤ).natAbs ^ 2 := by
    unfold n
    split <;> simp
  rw [← Finset.prod_const, Finset.prod_filter]
  simp only [he]
  refine flf_diagonal (fun i => (n i : ℤ)) ?_ ?_
  · intro i _
    exact_mod_cast show n i ≠ 0 by unfold n; split; exact d.ne_zero; exact one_ne_zero
  · intro R p
    refine Prod.ext rfl (funext fun i => ?_)
    change n i.val • power.get E false J i.val p.2 = (_ : ℤ) • _
    rw [power.get_apply _ i.property, natCast_zsmul]

end OAI.NumberTheory.BSD.AG.stage
