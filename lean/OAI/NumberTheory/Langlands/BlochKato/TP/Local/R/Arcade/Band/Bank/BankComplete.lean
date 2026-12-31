module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Adic completeness of the test ring

It suffices that each object is killed by some power of the ideal.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade.Band.Bank

open AdicCompletion

private lemma maps {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {I : Ideal R} {x y : M} (f : M →ₗ[R] N)
    (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) : f x ≡ f y [SMOD I • (⊤ : Submodule R N)] := by
  refine (h.map f).mono ?_
  rw [Submodule.map_smul'']
  exact smul_mono_right _ le_top

private lemma retract {R : Type} [CommRing R] {I : Ideal R} (h : I.FG)
    (f : AdicCompletion I R →ₗ[R] R) (hf : Function.LeftInverse f (of I R)) :
    IsAdicComplete I R where
  toIsHausdorff := of_injective_iff.mp hf.injective
  prec' x hx := by
    have hc : IsAdicComplete I (AdicCompletion I R) := AdicCompletion.isAdicComplete h
    obtain ⟨y,hy⟩ := hc.prec (f := fun n => of I R (x n)) (fun he => maps _ (hx he))
    exact ⟨f y,fun n => by rw [← hf (x n)]; exact maps f (hy n)⟩

variable {D : Arcade} {P : D.Band}

private def Same {I : Ideal P.Bank} (b : P.Bank) (x : AdicCompletion I P.Bank) (n : ℕ) : Prop :=
  eval I _ n (of I _ b) = eval I _ n x

variable {I : Ideal P.Bank}

private lemma exists_same (x : AdicCompletion I P.Bank) (n) : ∃ b, Same b x n := by
  unfold Same
  simp only [eval_of]
  exact Submodule.Quotient.mk_surjective _ _

private lemma Same.down {x : AdicCompletion I P.Bank} {b n m} (h : Same b x n) (hm : m ≤ n) :
    Same b x m := by
  simp only [Same,eval_apply] at h ⊢
  rw [← transitionMap_comp_eval_apply _ _ hm, h, transitionMap_comp_eval_apply]

private lemma Same.diff {x : AdicCompletion I P.Bank} {a b n} (ha : Same a x n)
    (hb : Same b x n) : a - b ∈ I^n := by
  simp only [Same,eval_of] at ha hb
  have h : a - b ∈ I^n • (⊤ : Ideal P.Bank) :=
    SModEq.sub_mem.mp (ha.trans hb.symm)
  simpa [smul_eq_mul] using h

public lemma complete (h : I.FG) (hkill : ∀ i, ∃ n : ℕ, ∀ b ∈ I^n, ∀ x, b.act i x = 0) :
    IsAdicComplete I P.Bank := by
  choose n hk using hkill
  have hex (x : AdicCompletion I P.Bank) :
      ∃ c : P.Bank, ∀ i b, Same b x (n i) → ∀ z, c.act i z = b.act i z := by
    choose b hb using fun i => exists_same x (n i)
    have same i a (ha : Same a x (n i)) (z) : (b i).act i z = a.act i z := by
      rw [← sub_eq_zero, ← sub_act]
      exact hk i _ ((hb i).diff ha) z
    refine ⟨P.create (fun i => (b i).act i) ?_
      (fun _ h i => (b i).central h i) (fun i => (b i).fixed i), by erw [create_act]; exact same⟩
    intro i j _ he z
    obtain ⟨a,ha⟩ := exists_same x (max (n i) (n j))
    rw [same i _ (ha.down (le_max_left ..)), same j _ (ha.down (le_max_right ..)),
      a.natural he]
  choose f hf using hex
  refine retract h ⟨⟨f,?_⟩,?_⟩ fun a => ext (fun i => hf _ i _ rfl)
  · intro x y
    ext i z
    obtain ⟨a,ha⟩ := exists_same x (n i)
    obtain ⟨b,hb⟩ := exists_same y (n i)
    rw [hf (x+y) i (a+b), add_act, add_act, hf _ i _ ha, hf _ i _ hb]
    unfold Same at *
    rw [map_add, map_add, map_add, ha, hb]
  · intro r x
    change f (r • x) = r • f x
    ext i z
    obtain ⟨a,ha⟩ := exists_same x (n i)
    rw [hf (r • x) i (r • a)]
    · rw [smul_eq_mul, smul_eq_mul, mul_act, mul_act, hf _ i _ ha]
    · unfold Same at *
      rw [map_smul,map_smul,map_smul,ha]

private def ann (P : D.Band) (i : D.I) : Ideal P.Bank where
  carrier := {b | ∀ x, b.act i x = 0}
  zero_mem' := zero_act i
  add_mem' ha hb x := by rw [add_act,ha x,hb x,add_zero]
  smul_mem' a b hb x := by rw [smul_eq_mul,mul_act,hb x,_root_.map_zero]

public lemma complete_pair {a b : P.Bank}
    (ha : ∀ i, ∃ n : ℕ, ∀ x, (a^n).act i x = 0)
    (hb : ∀ i, ∃ n : ℕ, ∀ x, (b^n).act i x = 0) :
    IsAdicComplete (Ideal.span {a,b}) P.Bank := by
  have h : (Ideal.span {a,b}).FG := Submodule.fg_span ((Set.finite_singleton b).insert a)
  refine complete h fun i => ?_
  have hle : Ideal.span {a,b} ≤ (ann P i).radical :=
    Ideal.span_le.mpr (Set.insert_subset (Ideal.mem_radical_iff.mpr (ha i))
      (Set.singleton_subset_iff.mpr (Ideal.mem_radical_iff.mpr (hb i))))
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle h
  exact ⟨n,fun _ hc => hn hc⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade.Band.Bank
