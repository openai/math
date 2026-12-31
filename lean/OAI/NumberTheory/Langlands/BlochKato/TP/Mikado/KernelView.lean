module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Count
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Descends

/-!
# Descent for thin towers is functorial

By `Descends.exists_descent` and `Descends.unique`, given `Optic`, the
relation is the graph of a total function on all Homs between rational
modules presented by thin towers. The function preserves identity and
composition, and thus isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower Function
open scoped ENNReal

namespace Descends

variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  {P : Point.Transfer (fun _ => E) U α μ} {k : Ω → ℕ}
  {X Y Z : Tower E.R} {p : ℕ}

local notation "R" => E.R
local notation "R'" => P.target.R
local notation "T" => scan P k

lemma identity : Descends P k (LinearMap.id : X.L p →ₗ[R] X.L p) LinearMap.id := by
  refine ⟨0,LinearMap.id,fun x => ?_, fun x => ?_⟩ <;> simp

lemma comp {f : Y.L p →ₗ[R] Z.L p} {g : T Y →ₗ[R'] T Z}
    (df : Descends P k f g) {f' : X.L p →ₗ[R] Y.L p}
    {g' : T X →ₗ[R'] T Y} (df' : Descends P k f' g') :
    Descends P k (f ∘ₗ f') (g ∘ₗ g') := by
  obtain ⟨a,F,lF,pF⟩ := df
  obtain ⟨b,F',lF',pF'⟩ := df'
  refine ⟨a+b,F ∘ₗ F',fun x => ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply,lF,lF',map_nsmul, ←mul_smul, pow_add]; rfl
  · have h := pF (P.lin (fun _ => F') x)
    rw [← LinearMap.comp_apply, ← lin_comp,
        ← LinearMap.comp_apply (P.lin fun i => Y.π (k i)), ← lin_comp,
        pF', map_nsmul, ←mul_smul, ←pow_add] at h
    exact h

lemma equiv [Fact p.Prime] (d : Optic p P k) (hx : X.Thin p) (hy : Y.Thin p)
    (e : X.L p ≃ₗ[R] Y.L p) :
    ∃ g : T X ≃ₗ[R'] T Y, Descends P k e.toLinearMap g.toLinearMap := by
  obtain ⟨g,hg⟩ := exists_descent d hx hy e.toLinearMap
  obtain ⟨j,hj⟩ := exists_descent d hy hx e.symm.toLinearMap
  have c₁ := hg.comp hj
  have c₂ := hj.comp hg
  simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
    LinearEquiv.self_trans_symm] at c₁ c₂
  exact ⟨LinearEquiv.ofLinearMap g j (c₁.unique d hy hy identity) (c₂.unique d hx hx identity),hg⟩

end Descends

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

/-!
## The incidence kernel maps isomorphically onto the test

The `Counted` property given a Mill (hence PP test) and zoom:
there is a local incidence kernel K (with observation choices as in
`Count`, at rational .L) such that

* K admits presentation by a thin tower;
* its projection is an iso to test in zoom, canonically computed in
  **any** such presentation.

No claim about whether K commutes with zoom to give an incidence
kernel *there*. No claim about a category-independent meaning.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open FIN Tower
open scoped ENNReal

variable {P : Point} {p : ℕ}
  {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (T : Point.Transfer (fun _ => P) U α μ) (k : Ω → ℕ)

structure MapsIso {A : Type} [AddCommGroup A] [Module P.R A]
    {Y : Tower P.R} (f : A →ₗ[P.R] Y.L p)
    (H : Submodule T.target.R (scan T k Y)) : Prop where
  thin : Y.Thin p
  presents : ∃ X : Tower P.R, X.Thin p ∧ Nonempty (X.L p ≃ₗ[P.R] A)
  iso {X : Tower P.R} (hx : X.Thin p) (e : X.L p ≃ₗ[P.R] A) :
    ∃ g : scan T k X ≃ₗ[T.target.R] H, Descends T k
      (f ∘ₗ e.toLinearMap) (H.subtype ∘ₗ g.toLinearMap)

variable {V E : Type} [Finite V] [Finite E] {x y : E → V}

def Counted (p : ℕ) (M : Mill P.R x y) (H : Submodule T.target.R (scan T k (pi M.T))) : Prop :=
  ∃ (h : M.Ready p) (s : Shade h.hilT), s.Local ∧ MapsIso T k s.project H

variable {T k}

lemma Counts.counted [Fact p.Prime] (d : Optic p T k)
    {M : Mill P.R x y} {h : M.Ready p}
    {H : Submodule T.target.R (scan T k (pi M.T))}
    {X : Tower P.R} {f : X.L p →ₗ[P.R] (pi M.T).L p} {m}
    (c : Counts h f m) (hx : X.Thin p)
    {g : scan T k X ≃ₗ[T.target.R] H} (hg : Descends T k f (H.subtype ∘ₗ g.toLinearMap)) :
    Counted T k p M H := by
  obtain ⟨s,u,w,rfl,-⟩ := c
  refine ⟨h,s,u,h.valid.T,⟨X,hx,⟨w⟩⟩,?_⟩
  intro Y hy e
  obtain ⟨j,hj⟩ := Descends.equiv d hy hx (e.trans w.symm)
  have eq : s.project ∘ₗ e.toLinearMap =
      (s.project ∘ₗ w.toLinearMap) ∘ₗ (e.trans w.symm).toLinearMap :=
    LinearMap.ext fun a => congrArg s.project (w.apply_symm_apply (e a)).symm
  exact ⟨j.trans g, eq.symm ▸ hg.comp hj⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
