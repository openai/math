module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Delta
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Adapt
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Scale

/-!
# Global choice of adapted packets

Make finitely many choices of basis so that at each place there is
at least one adapted choice. In fact, outside a finite set of places
every choice works. Then use weak approximation to arrange dominance
(up to scaling) for at least one of the adapted choices at each place.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Module Filter

variable {B : Base} {X : SFT B.X} [IsIntegral X.X] [Smooth X.π]
variable {W : Type} [AddCommGroup W] [Module B.K W] {n : ℕ}

theorem global_adapt
    [IsIntegral (X.power n).X]
    (f : W →ₗ[B.K] Fr X) (inj : Function.Injective f) (b₀ : Basis (Fin n) B.K W)
    (z : B.V → X.X) (hz : ∀ v, X.π (z v) = v.x) (tz : ∀ v, FibTop X.π (z v)) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I)
      (b : I → Basis (Fin n) B.K W) (c : I → B.K),
      (∀ i, c i ≠ 0) ∧
      ∀ v, ∃ i, Adapted (z v) (f ∘ b i) ∧
        ∀ j, j ≠ i → ∀ k l, c j / c i * (b j).repr (b i l) k ∈ Set.range v.incl := by
  have ev (a : Basis (Fin n) B.K W) : ∀ᶠ v in cofinite, Adapted (z v) (f ∘ a) := by
    filter_upwards [eventually_adapted _ (a.linearIndependent.map' f
      (LinearMap.ker_eq_bot.mpr inj))] with v h
    exact h _ (hz v) (tz v)
  choose bs h using fun v => exists_adapted f inj b₀ (tz v) (hz v)
  let E := {v | ¬ Adapted (z v) (f ∘ b₀)}
  have : Finite E := eventually_cofinite.mp (ev b₀)
  let b (i : Option E) := i.elim b₀ (fun v => bs v.val)
  let C (i j) (p : Fin n × Fin n) := (b j).repr (b i p.2) p.1
  have cover (v) : ∃ i, Adapted (z v) (f ∘ b i) := by
    by_cases hv : v ∈ E
    · exact ⟨some ⟨v,hv⟩,h v⟩
    · exact ⟨none,not_not.mp hv⟩
  obtain ⟨c,n',q⟩ := scales C _ cover ((eventually_all.mpr (fun _ => ev _)).and
    (eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr
      fun _ => eventually_incl _))
  refine ⟨_,inferInstance,inferInstance,b,c,n',fun v => ?_⟩
  obtain ⟨i,a,d⟩ := q v
  exact ⟨i,a,fun j h k l => d j h (k,l)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
