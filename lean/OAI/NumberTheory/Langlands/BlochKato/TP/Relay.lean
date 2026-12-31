module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word.Reletter
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Transfer of equations along script towers

At each n, some letters active, some word equations. Fixed script charges.
Transfer solution to new ring; equations also transferred for *varying*
letters whose charges are controlled along a single direction. This latter
strength is convenient for marker multiplier laws at all real amounts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Spec Filter Topology

structure Relay (T R U : Type*) where
  act : (ℕ → T) → R
  admitted : (ℕ → T) → Prop
  ok : R → U → Prop

namespace Relay
variable {T R U : Type*} (p : Relay T R U)
variable [CommRing R] [AddCommGroup U] [Module ℝ U]

def fixed (t : T) : R := p.act (fun _ => t)

structure Valid (warm : ℕ → T → Prop) (charge : T → U)
    (equations : ℕ → Word T → Prop) : Prop where
  mul {x y : R} {u v : U} :
    p.ok x u → p.ok y v → p.ok (x*y) (u+v)
  cost {t : ℕ → T} {s : ℕ → ℝ} {r : ℝ} {u : U} :
    Tendsto s atTop (𝓝 r) →
    (∀ᶠ n in atTop, warm n (t n) ∧ charge (t n) = s n • u) →
    p.admitted t ∧ p.ok (p.act t) (r • u)
  eq (q : Word (ℕ → T)) :
    (∀ t ∈ q.vars, p.admitted t) →
    (∀ᶠ n in atTop, equations n (q.reletter (· n))) →
    q.eval p.act = 0

namespace Valid

variable {p}
  {warm : ℕ → T → Prop} {charge : T → U} {equations : ℕ → Word T → Prop}
  (hp : p.Valid warm charge equations)

include hp

theorem constant {t : ℕ → T} {u : U}
    (ht : ∀ᶠ n in atTop, warm n (t n) ∧ charge (t n) = u) :
    p.admitted t ∧ p.ok (p.act t) u := by
  simpa only [one_smul] using hp.cost (t := t) (u := u)
    (tendsto_const_nhds (x := 1)) (by simpa only [one_smul] using ht)

theorem fixed_cost {t : T} (ht : ∀ᶠ n in atTop, warm n t) :
    p.ok (p.fixed t) (charge t) :=
  (hp.constant (t := fun _ => t) (ht.mono fun _ h => ⟨h,rfl⟩)).2

theorem fixed_eq (q : Word T) (hw : ∀ t ∈ q.vars, ∀ᶠ n in atTop, warm n t)
    (he : ∀ᶠ n in atTop, equations n q) :
    q.eval p.fixed = 0 := by
  let f : T → ℕ → T := fun t _ => t
  change q.eval (p.act ∘ f) = 0
  rw [← Word.eval_reletter]
  apply hp.eq
  · rw [Word.vars_reletter]
    intro t ht
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
    exact (hp.constant ((hw t' ht').mono fun _ h => ⟨h,rfl⟩)).1
  · simpa only [Word.reletter_comp, show ∀ n, (· n) ∘ f = id from fun _ => rfl,
      Word.reletter_id] using he

end Valid
end Relay
end OAI.NumberTheory.Langlands.BlochKato.TP
