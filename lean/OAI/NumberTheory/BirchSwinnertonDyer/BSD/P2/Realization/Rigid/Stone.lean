module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Label
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
## Relative Stone-Weierstrass

A closed real subalgebra of continuous functions contains every continuous
function constant on its fibers. Deduce a totality principle for readable bits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open Probe Stone

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem relative_approx (A : Subalgebra ℝ C(X,ℝ)) (f : C(X,ℝ))
    (hf : ∀ u v, (∀ g ∈ A, g u = g v) → f u = f v) :
    f ∈ closure (A : Set C(X,ℝ)) := by
  let m (u : X) (g : A) := g.val u
  have cm : Continuous m := continuous_pi fun g => g.val.continuous
  let p : C(X,Set.range m) := ⟨Set.rangeFactorization m,cm.subtype_mk _⟩
  have : CompactSpace (Set.range m) := isCompact_iff_compactSpace.mp (isCompact_range cm)
  have hp : Topology.IsQuotientMap p :=
    p.continuous.isClosedMap.isQuotientMap p.continuous Set.rangeFactorization_surjective
  have hfac : Function.FactorsThrough f p := fun u v e => hf u v fun g hg =>
    congrArg (fun k => (k.val ⟨g,hg⟩ : ℝ)) e
  let B := A.comap (ContinuousMap.compRightAlgHom ℝ ℝ p)
  have hs : B.SeparatesPoints := by
    intro u v h
    obtain ⟨g,hg⟩ := Function.ne_iff.mp (mt Subtype.ext h)
    exact ⟨_, ⟨⟨fun k => k.val g,(continuous_apply g).comp continuous_subtype_val⟩,g.property,rfl⟩,hg⟩
  have he := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    B hs (hp.lift f hfac)
  rw [←hp.lift_comp f hfac]
  have hh : Set.MapsTo (fun g => ContinuousMap.comp g p)
      (B : Set C(Set.range m,ℝ)) (A : Set C(X,ℝ)) := by exact fun _ h => h
  exact hh.closure (by fun_prop) he

end

variable {P : Probe.{0}} {B : P.Stone} {S : B.Privacy} {U : P.C}

theorem RRead_total {T : B.RL U → Prop} (tc : IsClosed {x | T x})
    (ta : ∀ x y, T x → T y → T (x+y)) (ts : ∀ x (c : ℝ), T x → T (c • x))
    (tb : ∀ x, S.read x → (∀ u, x u = 0 ∨ x u = 1) → T (B.toRL x))
    {x} (hx : S.RRead x) : T x := by
  let s : Set (B.RL U) := {z | ∃ y, S.read y ∧ (∀ u, y u = 0 ∨ y u = 1) ∧ B.toRL y = z}
  have h1 : 1 ∈ s := ⟨1,fun _ _ _ => rfl, fun _ => .inr rfl, by ext; simp⟩
  have hm : Submodule.span ℝ s * Submodule.span ℝ s ≤ Submodule.span ℝ s := by
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨a,ha,ba,rfl⟩,_,⟨b,hb,bb,rfl⟩,rfl⟩
    exact ⟨a*b,fun u v h => congrArg₂ (· * ·) (ha u v h) (hb u v h),
      fun u => by rcases ba u with h|h <;> simp [h,bb u], by ext; simp⟩
  let A := (Submodule.span ℝ s).toSubalgebra (Submodule.subset_span h1)
    (fun _ _ h k => hm (Submodule.mul_mem_mul h k))
  have hA : A.carrier ⊆ {x | T x} := by
    intro y hy
    change y ∈ Submodule.span ℝ s at hy
    change T y
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨z,r,b,rfl⟩ := hy; exact tb z r b
    | zero => simpa using tb 0 (fun _ _ _ => rfl) (fun _ => .inl rfl)
    | add _ _ _ _ h k => exact ta _ _ h k
    | smul _ _ _ h => exact ts _ _ h
  refine closure_minimal hA tc (relative_approx A x fun u v h => hx u v fun y hy => ?_)
  let i : Bool → ℤ := fun b => if b then 1 else 0
  have hs : B.toRL (y.map i) ∈ s :=
    ⟨_,fun u v e => congrArg i (e y hy), fun _ => by simp [i],rfl⟩
  have e := h _ (Submodule.subset_span hs)
  cases hu : y u <;> cases hv : y v <;> simp [hu,hv,i] at e ⊢

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
