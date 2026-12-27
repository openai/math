module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.AbGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.HolPlane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential

/-!
# Holomorphic period columns and maps on lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common CategoryTheory

namespace Ell

variable {K : Type} [Field K] (E : EC K) (b : K →+* Qbar)

/-- Holomorphic period column with a lattice reading it out. -/
structure Tine where
  hol : HolPlane (page E.toAV b)
  row : (E.bc (arch b)).lattice →+ Dual ℚ (Space E.toAV b)
  sep : ∀ x, (∀ y, row y x = 0) → x = 0
  lin : (E.bc (arch b)).Lie ≃ₗ[ℂ] ℂ
  v : ℂ ⊗[ℚ] Space E.toAV b
  ne : v ≠ 0
  d : v ∈ (page E.toAV b).D
  f : v ∈ (page E.toAV b).F 1
  per y : BC.row (row y) v = lin y

variable {E b}

namespace Tine

theorem span_hol (t : Tine E b) :
    ℂ ∙ t.v = (page E.toAV b).F 1 :=
  t.hol.span_hol t.f t.ne

/-- The reading row determines the lattice element. -/
theorem row_injective (t : Tine E b) :
    Function.Injective t.row := by
  intro x y h
  exact Subtype.ext (t.lin.injective ((t.per x).symm.trans (by rw [h,t.per])))

theorem span_row (t : Tine E b) :
    Submodule.span ℚ (Set.range t.row) = ⊤ := by
  have := (page E.toAV b).finite
  have z : (Submodule.span ℚ (Set.range t.row)).dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x hx
    exact t.sep x fun y => (Submodule.mem_dualCoannihilator x).mp hx _
      (Submodule.subset_span (Set.mem_range_self y))
  refine Subspace.dualCoannihilator_dualAnnihilator_eq.symm.trans ?_
  rw [z]
  simp

/-- Every rational row comes from the lattice up to denominators. -/
theorem row_clear (t : Tine E b) (e : Dual ℚ (Space E.toAV b)) :
    ∃ n : ℕ, 0 < n ∧ n • e ∈ t.row.range := by
  have he : e ∈ Submodule.span ℚ (Set.range t.row) := by rw [t.span_row]; trivial
  induction he using Submodule.span_induction with
  | mem e he => exact ⟨1,by decide,by rw [one_smul]; exact he⟩
  | zero => exact ⟨1,by decide,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨m,hm,em⟩ := h
    obtain ⟨n,hn,en⟩ := k
    refine ⟨m*n,mul_pos hm hn,?_⟩
    rw [smul_add]
    apply AddSubgroup.add_mem
    · rw [mul_comm,mul_smul]
      exact AddSubgroup.nsmul_mem _ em _
    · rw [mul_smul]
      exact AddSubgroup.nsmul_mem _ en _
  | smul a e _ h =>
    obtain ⟨m,hm,em⟩ := h
    refine ⟨a.den*m,mul_pos a.den_pos hm,?_⟩
    rw [mul_smul,smul_comm m,←smul_assoc,nsmul_eq_mul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ em _

/-- Uniform denominator on finitely generated groups. -/
theorem row_uniform {L : Type} [AddCommGroup L] [Module.Finite ℤ L]
    (t : Tine E b) (r : L →+ Dual ℚ (Space E.toAV b)) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, n • r y ∈ t.row.range := by
  classical
  choose d hd hr using (fun y => t.row_clear (r y))
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ) (M := L)
  let n := ∏ y ∈ s, d y
  refine ⟨n, Finset.prod_pos fun y _ => hd y,fun y => ?_⟩
  have hy : y ∈ Submodule.span ℤ (s : Set L) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,hk⟩ : d y ∣ n := Finset.dvd_prod_of_mem d hy
    rw [hk,mul_comm,mul_smul]
    exact AddSubgroup.nsmul_mem _ (hr y) k
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add,smul_add]; exact AddSubgroup.add_mem _ ha hb
  | smul i y _ h =>
    rw [map_zsmul,smul_comm]; exact AddSubgroup.zsmul_mem _ h i

variable {F : EC K}

theorem lattice_map (s : Tine E b) (t : Tine F b)
    [Module.Finite ℤ (E.bc (arch b)).lattice]
    (a : Space F.toAV b →ₗ[ℚ] Space E.toAV b)
    (ha : ∀ x ∈ (page F.toAV b).F 1, a.baseChange ℂ x ∈ (page E.toAV b).F 1) :
    ∃ (n : ℕ) (l : (E.bc (arch b)).Lie →ₗ[ℂ] (F.bc (arch b)).Lie), 0 < n ∧
      ∀ y : (E.bc (arch b)).lattice,
        ∃ z : (F.bc (arch b)).lattice, l y = z.val ∧ t.row z = s.row y ∘ₗ (n • a) := by
  have h := ha _ t.f
  rw [←s.span_hol] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨n,hn,he⟩ := t.row_uniform (a.dualMap.toAddMonoidHom.comp s.row)
  refine ⟨n, t.lin.symm.toLinearMap ∘ₗ ((n • c) • s.lin.toLinearMap), hn, fun y => ?_⟩
  obtain ⟨z,hz⟩ := he y
  have heq : t.row z = s.row y ∘ₗ (n • a) := by
    rw [hz]
    ext x
    exact (map_nsmul (s.row y) n (a x)).symm
  refine ⟨z, t.lin.injective ?_,heq⟩
  rw [←t.per,heq,BC.row_comp]
  rw [←Nat.cast_smul_eq_nsmul ℚ n a,LinearMap.baseChange_smul,LinearMap.smul_apply,
    Nat.cast_smul_eq_nsmul,←hc,map_nsmul,map_smul,s.per]
  simp [mul_assoc]

end Tine

end Ell

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
