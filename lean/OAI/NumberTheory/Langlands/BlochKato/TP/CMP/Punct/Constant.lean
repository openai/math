module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Strat.Virtual

/-!
# Constant-space transfer and virtual image lemmas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Return
variable {E : Point} {I : Type} {u : Ultrafilter I} {κ : I → Cardinal.{0}}
  (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
  {X : Type} [AddCommGroup X] [Module E.R X] {Y : Type} [AddCommGroup Y] [Module E.R Y]
  {Z : Type} [AddCommGroup Z] [Module E.R Z]

abbrev shadow (p : Submodule E.R X) := T.submodule (fun _ => p)

variable {p q : Submodule E.R X}

theorem shadow_mono : Monotone (shadow (X := X) T) :=
  fun _ _ h => T.submodule_mono (.of_forall fun _ => h)

@[simp] theorem shadow_bot : shadow (X := X) T ⊥ = ⊥ := T.submodule_bot
theorem shadow_sup (p q : Submodule E.R X) :
    shadow T (p ⊔ q) = shadow T p ⊔ shadow T q :=
  T.submodule_sup ..

theorem shadow_range (f : X →ₗ[E.R] Y) :
    shadow T f.range = (map T f).range := T.submodule_range _

theorem shadow_inc (p : Submodule E.R X) :
    shadow T p = (map T p.subtype).range := by
  rw [← shadow_range, Submodule.range_subtype]

theorem shadow_comap (q : Submodule E.R Y) (f : X →ₗ[E.R] Y) :
    shadow T (q.comap f) = (shadow T q).comap (map T f) :=
  T.submodule_comap ..

theorem shadow_imp {q : Submodule E.R X} {r : Submodule E.R Z}
    {f : Y →ₗ[E.R] X} {g : Y →ₗ[E.R] Z} (h : ∀ y, f y ∈ q → g y ∈ r)
    {y} (hy : map T f y ∈ shadow T q) :
    map T g y ∈ shadow T r := by
  have v := shadow_mono T (show q.comap f ≤ r.comap g from fun _ => h _)
  rw [shadow_comap, shadow_comap] at v
  exact v hy

theorem shadow_solid (full : T.Full (fun _ => X)) (p : Submodule E.R X) :
    Solid (shadow T p) :=
  full.stone.submodule (full.compact (.of_forall fun _ => E.stable_submodule _))

namespace Strat

variable (F : Strat E X) (f : Y →ₗ[E.R] X)

theorem pool_le_emit (full : T.Full (fun _ => X)) {a}
    (h : ∀ b, F.tail a ≤ f.range ⊔ F.tail b) :
    F.pool T a ≤ (F.emit T f).range := by
  have : Loc T.target (Obj T X) := Loc.of_stone full.stone
  have g : F.strata T a ≤ shadow T f.range ⊔ F.deep T := by
    rw [deep, sup_iInf_of_solid (shadow_solid T full f.range).shut _
      (fun b => (F.solid_strata T full b).shut)
      ⟨0, F.solid_strata T full 0⟩ (F.strata_anti T).directed_ge]
    refine le_iInf fun b => ?_
    have v := shadow_mono T (h b)
    rw [shadow_sup] at v
    exact v
  rw [shadow_range] at g
  rw [emit, LinearMap.range_comp]
  refine (Submodule.map_mono (f := F.front T) g).trans ?_
  rw [Submodule.map_sup]
  simp [front]

theorem emit_zero (y) :
    F.emit T f y = 0 ↔ ∀ a, map T f y ∈ shadow T (F.tail a) :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)

end Strat
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
