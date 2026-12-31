module

public import OAI.NumberTheory.Langlands.ED.Model.Parallelogram
import OAI.NumberTheory.Langlands.ED.Model.Double.EvenPower
import OAI.NumberTheory.Langlands.AG.Sections
import OAI.NumberTheory.Langlands.AG.QC.Sec.SecLinear

/-! # Dimensions of sections -/

namespace OAI.NumberTheory.Langlands.ED.Model
open _root_.CategoryTheory AG QC Line

open Module

lemma even_facts (N : Line C) (m : ℤ) (h : N.cls = m • L.cls) :
    Module.Finite K0 N.sheaf.Sec ∧
    finrank K0 N.sheaf.Sec = (m+1).toNat + (m-1).toNat ∧
    (0 ≤ m → ∃ s : N.sheaf.Sec, s.eval (origin BaseAlg) ≠ 0) := by
  obtain ⟨e⟩ := (cls_eq_iff N (L.pow m)).mp (by rw [h, cls_pow])
  let f := (Sec.equivOfIso e).trans (Double.equiv m).symm
  have hp n : Module.Finite K0 (Double.OnP n) := ProjSpace.finite_sec ..
  have hh n : finrank K0 (Double.OnP n) = (n+1).toNat :=
    ProjSpace.finrank_sec_two _ _ (by simp) _
  refine ⟨Module.Finite.of_injective f.toLinearMap f.injective, ?_, fun hm => ?_⟩
  · rw [f.finrank_eq, finrank_prod, hh, hh, show m-2+1=m-1 by omega]
  · lift m to ℕ using hm
    obtain ⟨d, hx, _⟩ := rep_origin (A := BaseAlg)
    let s := (L.powSec xs m).map e.inv
    have g : s.map e.hom = _ := (Sec.map_comp ..).symm
    rw [e.inv_hom_id, Sec.map_id] at g
    have ne : (d.pow m).coeff ((L.powSec xs m).eval (origin BaseAlg)) ≠ 0 := by
      rw [Frame.coeff_powSec, hx, one_pow]; exact one_ne_zero
    refine ⟨s, fun hs => ne ?_⟩
    rw [← g, Sec.eval_map, hs, Hom.app_zero, Frame.coeff_zero]

lemma odd_facts (r : Root) (N : Line C) (m : ℤ) (h : N.cls = (2*m-1) • r.M.cls) :
    Module.Finite K0 N.sheaf.Sec ∧ finrank K0 N.sheaf.Sec ≤ (2*m-1).toNat := by
  obtain ⟨hf, hd, hs⟩ := even_facts (r.M.mul N) m (by
    rw [cls_mul, h, r.cls, smul_add, sub_smul, one_smul, two_mul, add_smul]; abel)
  let f : N.sheaf.Sec →ₗ[K0] (r.M.mul N).sheaf.Sec := Sec.tensorBilin _ _ r.s
  have hi : Function.Injective f := N.injective_tensor_right r.s reduced r.dense
  have hf' := Module.Finite.of_injective f hi
  refine ⟨hf', ?_⟩
  by_contra he
  have le := LinearMap.finrank_le_finrank_of_injective hi
  obtain ⟨s, ne⟩ := hs (by omega)
  obtain ⟨t, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by omega)).mp hi s
  apply ne
  change (r.s.tensor t).eval _ = 0
  rw [Sec.eval_tensor, (r.zero _).mpr rfl, TensorProduct.zero_tmul]

public lemma Root.degree (r : Root) (n : ℤ) :
    Module.Finite K0 (r.M.pow n).sheaf.Sec ∧
    (n ≠ 0 → finrank K0 (r.M.pow n).sheaf.Sec ≤ n.toNat) := by
  let m := (n+1)/2
  rcases show n = 2*m ∨ n = 2*m-1 by omega with h|h
  · obtain ⟨hf, hd, _⟩ := even_facts (r.M.pow n) m
      (by rw [cls_pow, r.cls, smul_add, ← add_smul, ← two_mul, ← h])
    exact ⟨hf, fun hn => by omega⟩
  obtain ⟨hf, hd⟩ := odd_facts r (r.M.pow n) m (by rw [cls_pow, ← h])
  exact ⟨hf, fun _ => by omega⟩

public lemma nontorsion (m : ℤ) (h : m • L.cls = 0) : m = 0 := by
  have e : (Line.one C).cls = 0 := rfl
  have h₀ := (even_facts (Line.one C) 0 (by rw [zero_smul, e])).2.1
  have h₁ := (even_facts (Line.one C) m (by rw [h, e])).2.1
  omega

public lemma constants (s : (QC.unit C).Sec) : ∃ a : K0, a • (1 : (QC.unit C).Sec) = s := by
  have d : finrank K0 (QC.unit C).Sec = 1 :=
    (even_facts (Line.one C) 0 (by rw [zero_smul]; rfl)).2.1
  have ne : (1 : (QC.unit C).Sec) ≠ 0 := fun he =>
    one_ne_zero (α := K0) (congrArg (·.eval (origin BaseAlg)) he)
  rw [← Submodule.mem_span_singleton, (finrank_eq_one_iff_of_nonzero _ ne).mp d]
  trivial

end OAI.NumberTheory.Langlands.ED.Model
