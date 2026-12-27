module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Linked
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Rose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.MapOps
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Head kernel and surjectivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Function

namespace Sing

variable {X : Type} [TopologicalSpace X] {d : ℕ} (x : X) (h : 1 ≤ d)
section
variable [PathConnectedSpace X]
variable [Module.Finite ℚ ((Betti X ℚ).slice 1)]


lemma head_surjective : Surjective (head x h) := by
  let e := Module.evalEquiv ℚ ((Betti X ℚ).slice 1)
  apply LinearMap.dualMap_injective_iff.mp
  intro u v eq
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  refine congrArg e (Subtype.ext (evalLoop_ext x u.2 v.2 ?_))
  intro p
  rw [← head_cls x h, ← head_cls x h]
  exact DFunLike.congr_fun eq (cls ℚ d p)

lemma aug_head_surjective : Surjective (aug.prod (head x h)) := by
  rintro ⟨a,b⟩
  obtain ⟨p,rfl⟩ := head_surjective x h b
  refine ⟨p + (a - aug p) • 1, Prod.ext ?_ ?_⟩
  · change aug _ = a
    rw [map_add, map_smul, ← cls_refl, aug_cls, smul_eq_mul, mul_one]
    abel
  · change head x h _ = _
    rw [map_add, map_smul, head_one, smul_zero, add_zero]

end

open Bar


lemma back [PathConnectedSpace X] (p : P ℚ d x x)
    (hp : aug p = 0) (ep : head x h p = 0) : p ∈ length 2 := by
  rw [mem_length_succ h]
  apply (Module.Free.chooseBasis ℚ _).eval_injective
  rw [map_zero]
  refine LinearMap.ext fun f => ?_
  change f (trunc h p) = 0
  have mul (g t : PathQ x x) :
      f (cls ℚ 1 (g.trans t)) - f 1 =
        (f (cls ℚ 1 g) - f 1) + (f (cls ℚ 1 t) - f 1) := by
    have e := order_zero.mp ((order_succ 0).mp ((order_succ 1).mp (order_cls ℚ 1 (b:=x)) g) t) (.refl x)
    simp only [Path.Homotopic.Quotient.trans_refl, cls_refl] at e
    apply_fun f at e
    simp only [map_sub, map_zero] at e
    rw [← sub_eq_zero.mp e]
    abel
  let v : Loop x →* Multiplicative ℚ :=
    ⟨⟨fun g => .ofAdd (f (cls ℚ 1 g.arc) - f 1), congrArg Multiplicative.ofAdd (by simp [cls_refl])⟩,
      fun g t => congrArg Multiplicative.ofAdd (mul ..)⟩
  obtain ⟨u,hu,e⟩ := exists_loopChar v
  have e' : note x h u = f.comp (trunc h) - (f 1) • aug := by
    ext g
    obtain ⟨g,rfl⟩ := Loop.arc.surjective g
    simp [note_cls]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e g)
  have j : note x h u p = 0 := by
    change head x h p ⟨u,hu⟩ = _
    rw [ep]; rfl
  simpa [e', hp] using j

end Sing

namespace QP

open Sing
open scoped Common.Analytic
variable {k : Type} [Field k] (X : QP k) [X.Linked] (c : k →+* ℂ)
    {d : ℕ} (x : X.pt c) (h : 1 ≤ d)

theorem impl_exact_head :
    Function.Surjective (aug.prod (head x h)) ∧
      ∀ p, aug p = 0 → (head x h p = 0 ↔ p ∈ length 2) := by
  have := X.connected c
  have := (X.finiteType_pt c).finite_self ℚ
  have : Module.Finite ℚ ((Betti (X.pt c) ℚ).slice 1) :=
    inferInstanceAs (Module.Finite ℚ ((Betti (X.pt c) ℚ).sliceSubmodule ℚ 1))
  exact ⟨aug_head_surjective x h, fun p hp => ⟨back x h p hp,head_length x h p⟩⟩

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
