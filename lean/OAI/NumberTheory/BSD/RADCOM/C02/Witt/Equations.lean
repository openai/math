module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Coordinates
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Dual

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length
open scoped TensorProduct

variable {p : Nat.Primes} {D : Type} [AddCommGroup D] {a : ℝ} {k : ℕ}

namespace Cyclic

variable (c : Cyclic p D)

/-- Lift a rectangle-valued form to a row of the same precision. -/
lemma lift_row (ha : Attain p a) (hk : ∀ i, c.k i ≤ k)
    (f : Amb p D →ₗ[Ainf p] Cell p k a) :
    ∃ r : Row p D, r.k = k ∧ r.ker a = LinearMap.ker f := by
  choose s hs using fun i => cell_lift_p ha (hk i) (y := f (c.gen i))
    (by rw [← map_smul, kill_gen, map_zero])
  let t (i : Fin c.d) := (p.val : Ainf p) ^ (k - c.k i) * s i
  let r : Row p D :=
    { k := k
      val := fun x => ∑ i, (c.row i).val x * t i
      add := by
        intro x y
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum (fun i _ => ?_)
        have hd : (p.val : Ainf p) ^ c.k i * (p.val : Ainf p) ^ (k - c.k i) =
            (p.val : Ainf p) ^ k := by rw [← pow_add, Nat.add_sub_of_le (hk i)]
        rw [← add_mul, ← sub_mul, ← hd]
        exact mul_dvd_mul ((c.row i).add x y) (dvd_mul_right _ _) }

  have hval (x : D) : cell p k a (r.val x) = f ((1 : Ainf p) ⊗ₜ[ℤ] x) := by
    change cell p k a (∑ i, (c.row i).val x * t i) = _
    rw [map_sum, ← c.sum_gen, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [cell_mul, map_smul, ← hs]
  refine ⟨r,rfl,?_⟩
  ext z
  obtain ⟨ι,inst,w,x,rfl⟩ := amb_sum z
  rw [r.mem_ker_sum, LinearMap.mem_ker]
  have hread : cell p k a (∑ i, w i * r.val (x i)) = f (∑ i, w i ⊗ₜ[ℤ] x i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [cell_mul, hval, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← hread, cell_eq_zero]

lemma equations (hk : ∀ i, c.k i ≤ k + 1)
    (L : Lat p D) (hL : Tight L ⊤)
    (ha : Attain p a) (hb : shift ⊤ a ≤ L) :
    ∃ rs : List (Row p D), (∀ r ∈ rs, r.k = k + 1) ∧ (Rows.uniform rs a).ker = L := by
  have bd : BoundCell L k a :=
    { attain := ha
      depth := fun _ => hb (smul_mem_shift trivial)
      digit := fun x => by rw [c.kill_amb hk x]; exact L.zero_mem }
  obtain ⟨fs,hfs⟩ := bd.equations hL
  choose r hr he using c.lift_row ha hk
  refine ⟨fs.map r, ?_, ?_⟩
  · intro s hs
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hs
    exact hr f
  · ext z
    rw [Rows.mem_uniform]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, he,
      LinearMap.mem_ker]
    exact hfs z

end Cyclic

lemma equations [Finite D] (hD : Primary p D)
    (L : Lat p D) (hL : Tight L ⊤)
    (ha : Attain p a) (hb : shift ⊤ a ≤ L) :
    ∃ rs : List (Row p D), (Rows.uniform rs a).ker = L := by
  obtain ⟨c⟩ := hD.exists_cyclic
  have hk : ∀ i, c.k i ≤ Finset.univ.sup c.k + 1 :=
    fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨rs,_,h⟩ := c.equations hk L hL ha hb
  exact ⟨rs,h⟩

end OAI.NumberTheory.BSD.RADCOM.Witt
