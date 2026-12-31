module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Quotients
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! Coherent bases for truncated coefficients. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

namespace Glass

variable (p : ℕ) (S : Type) [CommRing S] (n : ℕ)

abbrev Z (p n : ℕ) := ZMod (p ^ (n+1))


instance : Module (Z p n) (Glass p S n) :=
  AddCommGroup.zmodModule (killed p S n)

/-- Compatible coordinates. -/
structure Palette where
  I : Type
  b (n : ℕ) : Module.Basis I (Z p n) (Glass p S n)
  down (n : ℕ) (i : I) : step p S n (b (n+1) i) = b n i

section create

variable {p S} {I : Type} (b : Module.Basis I (Z p 0) (Glass p S 0))
  (v : I → S) (hv : ∀ i, mk p S 0 (v i) = b i)
include hv

private lemma indep (r : IsRegular (p : S)) :
    LinearIndependent (Z p n) (fun i => mk p S n (v i)) := by
  classical
  rw [linearIndependent_iff']
  intro s f h
  have modp (g : I → ℤ) (d : (p : S) ∣ ∑ i ∈ s, g i • v i) :
      ∀ i ∈ s, (p : ℤ) ∣ g i := by
    have : ∑ i ∈ s, (g i : Z p 0) • b i = 0 := by
      simp_rw [Int.cast_smul_eq_zsmul, ← hv, ← map_zsmul, ← map_sum, mk_zero]
      rwa [pow_one]
    intro i hi
    have := linearIndependent_iff'.mp b.linearIndependent s (fun i => (g i : Z p 0)) this i hi
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one] at this
  have pow (k : ℕ) (g : I → ℤ) (d : (p : S)^k ∣ ∑ i ∈ s, g i • v i) :
      ∀ i ∈ s, (p : ℤ)^k ∣ g i := by
    induction k generalizing g with
    | zero => simp
    | succ k ih =>
      rw [pow_succ'] at d ⊢
      choose! g' hg using modp g ((dvd_mul_right ..).trans d)
      have d' : (p : S)^k ∣ ∑ i ∈ s, g' i • v i := by
        obtain ⟨x,hx⟩ := d
        refine ⟨x,r.left ?_⟩
        dsimp only
        rw [← mul_assoc, ← hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by simp [hg i hi, mul_assoc]
      intro i hi
      rw [hg i hi]
      exact mul_dvd_mul_left _ (ih g' d' i hi)
  choose g hg using fun i => ZMod.intCast_surjective (f i)
  simp_rw [← hg, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum, mk_zero] at h
  intro i hi
  rw [← hg, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact pow _ _ h i hi

private lemma span :
    (⊤ : Submodule (Z p n) (Glass p S n)) ≤
      Submodule.span (Z p n) (Set.range fun i => mk p S n (v i)) := by
  let M := Submodule.span (Z p n) (Set.range fun i => mk p S n (v i))
  have base (x : Glass p S 0) : ∃ y, mk p S 0 y = x ∧ mk p S n y ∈ M := by
    induction b.mem_span x using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨v i,hv i, Submodule.subset_span ⟨i,rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a+b, map_add .., by rw [map_add]; exact M.add_mem ha hb⟩
    | smul k _ _ hx =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨n,rfl⟩ := ZMod.intCast_surjective k
      exact ⟨n • a, by rw [map_zsmul, Int.cast_smul_eq_zsmul],
        by rw [map_zsmul]; exact zsmul_mem ha n⟩
  have all (x : S) (k : ℕ) :
      ∃ y, (p : S)^k ∣ x - y ∧ mk p S n y ∈ M := by
    induction k generalizing x with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨a,e,ha⟩ := base (mk p S 0 x)
      rw [eq_comm, mk_eq, pow_one] at e
      obtain ⟨x',e⟩ := e
      obtain ⟨b,d,hb⟩ := ih x'
      refine ⟨a + p • b, ?_, by rw [map_add, map_nsmul]; exact M.add_mem ha (M.nsmul_mem hb p)⟩
      rw [← sub_sub, e, nsmul_eq_mul, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ d
  intro x _
  obtain ⟨x,rfl⟩ := surj p S n x
  obtain ⟨y,d,hy⟩ := all x (n+1)
  rwa [(mk_eq ..).mpr d]

end create

lemma palette [Fact p.Prime] (r : IsRegular (p : S)) : Nonempty (Palette p S) := by
  let : Fact (p ^ (0+1)).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  let b := Module.Free.chooseBasis (Z p 0) (Glass p S 0)
  choose v hv using fun i => surj p S 0 (b i)
  exact ⟨⟨_, fun n => Module.Basis.mk (indep n b v hv r) (span n b v hv), by
    intros; rw [Module.Basis.mk_apply, Module.Basis.mk_apply, step_mk]⟩⟩

namespace Palette

variable {p S} (c : Palette p S)

/-- Additive coordinate projections. -/
def pr (i : c.I) (n : ℕ) : Glass p S n →+ Z p n :=
  ((c.b n).coord i).toAddMonoidHom

lemma ext {n} {x y : Glass p S n} (h : ∀ i, c.pr i n x = c.pr i n y) : x = y :=
  (c.b n).repr.injective (Finsupp.ext h)

lemma pr_step (i : c.I) (q : Z p (n+1) →+* Z p n) (x) :
    c.pr i n (step p S n x) = q (c.pr i (n+1) x) := by
  classical
  induction (c.b (n+1)).mem_span x using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [c.down]
    change (c.b n).repr _ i = q ((c.b _).repr _ i)
    rw [Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
    split <;> simp
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul a _ _ hx =>
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    rw [Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hx]

lemma realize (f : c.I → Z p n) (h : (Function.support f).Finite) :
    ∃ x, ∀ i, c.pr i n x = f i := by
  obtain ⟨x,e⟩ := (c.b n).repr.surjective (Finsupp.ofSupportFinite f h)
  exact ⟨x,Finsupp.ext_iff.mp e⟩

end Palette
end Glass
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
