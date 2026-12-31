module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Associate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-! # Compose a zoom with a tangent shift -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Scale
open scoped TargetRingTC
namespace TanShift

lemma zoom_big_card (E : Point) :
    Cardinal.mk E.M ≤ Cardinal.mk (ℚ × E.M) :=
  Cardinal.mk_le_of_injective (f := fun x => ((0:ℚ),x)) (fun _ _ => congrArg Prod.snd)

lemma zoom_small_card (E : Point) :
    Cardinal.mk (ℚ × E.M) ≤ size E := by
  refine Cardinal.mk_le_of_injective (f := fun x : ℚ × E.M =>
    ({{{x}}} : Set (Set (Set _)))) ?_
  intro x y
  simp

variable {E : Point} (T : TanShift E) (U : Zoom T.target)

/-- Zoom after tangent shift, as a zoom. `T.zoom U`:
* target is `U.target`;
* `Ω` is `U.Ω × T.Ω`; idx is `U.idx ∘ Prod.fst`;
* object on a family X is isomorphic to `U.Obj (fun n => T.copy (X n))`.
-/
@[instance_reducible]
def zoom : Zoom E :=
  T.composed U _ (Eventually.of_forall fun _ => zoom_big_card T.target)
    (Eventually.of_forall fun _ => zoom_small_card E)

theorem eventually_zoom {P : (T.zoom U).Ω → Prop} :
    (∀ᶠ p in (T.zoom U).env, P p) ↔ ∀ᶠ ω in U.env, ∀ᶠ σ in T.env, P (ω,σ) := Iff.rfl

variable (I : ℕ → Type) [∀ n, Finite (I n)]
variable (X : ℕ → Type) [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]

def assoc : (T.zoom U).Obj X ≃ₗ[U.target.R] U.Obj (fun n => T.copy (X n)) :=
  T.unwrap U _ _ _ X

theorem rep_assoc (x) (ω : U.Ω) (σ : T.Ω) :
    (T.zoom U).rep x (ω,σ) = T.rep (U.rep (T.assoc U X x) ω) σ := rfl

def assocPi : (T.zoom U).Obj (fun n => I n → X n)
    ≃ₗ[U.target.R] U.Obj (fun n => I n → T.copy (X n)) :=
  (T.assoc U _).trans (T.bundleFan U X I)

variable {I X}

theorem rep_assocPi (x : (T.zoom U).Obj (fun n => I n → X n)) :
    ∀ᶠ ω in U.env, ∀ᶠ σ in T.env, ∀ i : I (U.idx ω),
      (T.zoom U).rep x (ω,σ) i =
        T.rep (U.rep (T.assocPi U I X x) ω i) σ :=
  T.rep_composedPi U _ _ _ X I x

theorem assocPi_apply (x : (T.zoom U).Obj (fun n => I n → X n)) :
    T.assocPi U I X x = U.lin (fun n =>
      (T.copyPi (I n) (fun _ => X n)).toLinearMap) (T.assoc U _ x) := rfl

theorem assoc_lin {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
    (f : ∀ n, X n →ₗ[E.R] Y n) (x : (T.zoom U).Obj X) :
    T.assoc U Y ((T.zoom U).lin f x) =
      U.lin (fun n => T.extend (f n)) (T.assoc U X x) := by
  apply U.ext
  filter_upwards [U.rep_lin (fun n => T.extend (f n)) (T.assoc U X x),
    (T.eventually_zoom U).mp ((T.zoom U).rep_lin f x)] with ω a b
  rw [a, eq_comm,T.extend_eq_iff]
  exact b.mono fun _ => Eq.symm

lemma extend_zsmul (Z : Type) [AddCommGroup Z] [Module E.R Z] (z : ℤ) (x : T.copy Z) :
    T.extend (z • LinearMap.id) x = z • x := by
  rw [extend_eq_iff]
  change ∀ᶠ σ in T.env, z • T.rep x σ = T.rep (z • x) σ
  induction z using Int.induction_on with
  | zero =>
    filter_upwards [T.rep_zero (X := fun _ => Z)] with _ e
    simpa using e.symm
  | succ z ih =>
    filter_upwards [T.rep_add ((z:ℤ) • x) x,ih] with σ a b
    rw [add_smul,b,one_smul,add_zsmul,one_smul,a]
  | pred z ih =>
    filter_upwards [T.rep_sub (-(z:ℤ) • x) x,ih] with σ a b
    rw [sub_smul,b,one_smul,sub_smul,one_smul,a]

theorem assoc_hz (z : HZ) (x : (T.zoom U).Obj X) :
    T.assoc U X ((T.zoom U).hz X z x) =
      U.hz (fun n => T.copy (X n)) z (T.assoc U X x) := by
  rw [← z.cls_rep,(T.zoom U).hz_cls,U.hz_cls,assoc_lin]
  rw [show (fun n => T.extend (z.rep n • (LinearMap.id : X n →ₗ[E.R] X n))) =
    (fun n => z.rep n • LinearMap.id) from funext fun _ =>
      LinearMap.ext (T.extend_zsmul _ _)]

theorem assocPi_hz (z : HZ) (x : (T.zoom U).Obj (fun n => I n → X n)) :
    T.assocPi U I X ((T.zoom U).hz (fun n => I n → X n) z x) =
      U.hz (fun n => I n → T.copy (X n)) z (T.assocPi U I X x) := by
  rw [assocPi_apply,assoc_hz, U.lin_hz, ← assocPi_apply]

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
