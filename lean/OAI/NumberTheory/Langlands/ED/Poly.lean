module

public import OAI.NumberTheory.Langlands.ED.EulerDefs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Elementary polynomial functions

`Poly` on a complex vector space, generated from linear forms. Substitution,
continuity in finite dimensions, conjugation, and univariate conversion
(`pathPoly`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Polynomial

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

/-- Polynomial against linear forms. -/
def PolyMap (f : E → F) : Prop :=
  ∀ l : F →ₗ[ℂ] ℂ, Poly fun x => l (f x)

namespace Poly

theorem zero : Poly (0 : E → ℂ) := .const 0

theorem id : Poly (fun z => z) := .linear LinearMap.id

variable {f g : E → ℂ}

theorem cmul (h : Poly f) (c : ℂ) : Poly (fun x => c * f x) := .mul (.const c) h

theorem neg (h : Poly f) : Poly (fun x => -f x) := by simpa using h.cmul (-1)

theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div_const (h : Poly f) (c : ℂ) : Poly (fun x => f x / c) := by
  simp only [div_eq_mul_inv]; exact h.mul (.const _)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E → ℂ}
    (h : ∀ i ∈ s, Poly (f i)) :
    Poly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem comp (hf : Poly f) {φ : F → E} (h : PolyMap φ) : Poly (fun x => f (φ x)) := by
  induction hf with
  | const => exact .const _
  | linear l => exact h l
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q

theorem map (hf : Poly f) : PolyMap f := by
  intro l
  convert hf.cmul (l 1) using 1
  funext x
  simpa [mul_comm] using l.map_smul (f x) (1 : ℂ)

theorem continuous [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [T2Space E] [FiniteDimensional ℂ E]
    (hf : Poly f) : Continuous f := by
  induction hf with
  | const => exact continuous_const
  | linear l => exact l.continuous_of_finiteDimensional
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q

theorem starComp [StarAddMonoid E] [StarModule ℂ E] (hf : Poly f) :
    Poly (fun x => star (f (star x))) := by
  induction hf with
  | const => exact .const _
  | linear l =>
    exact .linear {
      toFun x := star (l (star x))
      map_add' := by intros; simp
      map_smul' := by intros; simp
    }
  | add _ _ p q => simpa using p.add q
  | mul _ _ p q => simpa using p.mul q

end Poly

namespace PolyMap

variable {f g : E → F}

theorem const (c : F) : PolyMap (fun _ : E => c) := fun _ => .const _

theorem linear (l : E →ₗ[ℂ] F) : PolyMap l := fun a => .linear (a.comp l)

theorem id : PolyMap (fun x : E => x) := .linear LinearMap.id

theorem comp (hf : PolyMap f) {φ : G → E} (h : PolyMap φ) :
    PolyMap (fun x => f (φ x)) := fun l => (hf l).comp h

theorem add (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun x => f x + g x) :=
  fun l => by simpa using (hf l).add (hg l)

theorem sub (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun x => f x - g x) :=
  fun l => by simpa using (hf l).sub (hg l)

theorem smul {a : E → ℂ} (ha : Poly a) (hf : PolyMap f) :
    PolyMap (fun x => a x • f x) := fun l => by simpa using ha.mul (hf l)

end PolyMap

theorem Poly.line {f : E → ℂ} (hf : Poly f) (x v : E) :
    Poly (fun z : ℂ => f (x + z • v)) :=
  hf.comp (.add (.const _) (.smul .id (.const _)))

theorem Poly.translate {f : E → ℂ} (hf : Poly f) (v : E) :
    Poly (fun x => f (x + v)) :=
  hf.comp (.add .id (.const _))

open Classical in
/-- Univariate polynomial representing a function, when possible. -/
def pathPoly (f : ℂ → ℂ) : ℂ[X] :=
  if h : ∃ p : ℂ[X], ∀ z, p.eval z = f z then h.choose else 0

theorem pathPoly_eq {f : ℂ → ℂ} {p : ℂ[X]} (hp : ∀ z, p.eval z = f z) :
    pathPoly f = p := by
  have h : ∃ q : ℂ[X], ∀ z, q.eval z = f z := ⟨p,hp⟩
  rw [pathPoly, dite_eq_left h]
  exact Polynomial.funext fun z => (h.choose_spec z).trans (hp z).symm

namespace Poly

variable {f g : ℂ → ℂ}

theorem path (hf : Poly f) (z : ℂ) : (pathPoly f).eval z = f z := by
  have h : ∃ p : ℂ[X], ∀ z, p.eval z = f z := by
    induction hf with
    | const a => exact ⟨C a, by simp⟩
    | linear l =>
      exact ⟨X * C (l 1), fun w => by simp⟩
    | add _ _ p q =>
      exact ⟨p.choose + q.choose, by simp [p.choose_spec, q.choose_spec]⟩
    | mul _ _ p q =>
      exact ⟨p.choose * q.choose, by simp [p.choose_spec, q.choose_spec]⟩
  rw [pathPoly_eq h.choose_spec]
  exact h.choose_spec z

theorem path_add (hf : Poly f) (hg : Poly g) :
    pathPoly (fun z => f z + g z) = pathPoly f + pathPoly g :=
  pathPoly_eq (by simp [hf.path, hg.path])

theorem path_mul (hf : Poly f) (hg : Poly g) :
    pathPoly (fun z => f z * g z) = pathPoly f * pathPoly g :=
  pathPoly_eq (by simp [hf.path, hg.path])

theorem ext_path (hf : Poly f) (hg : Poly g)
    (h : {z | f z = g z}.Infinite) : f = g := by
  have p : pathPoly f = pathPoly g := by
    apply Polynomial.eq_of_infinite_eval_eq
    simp only [hf.path, hg.path]
    exact h
  funext z
  rw [← hf.path, ← hg.path, p]

open Filter in
theorem ext_nat (hf : Poly f) (hg : Poly g)
    (h : ∀ᶠ n : ℕ in atTop, f n = g n) : f = g := by
  apply hf.ext_path hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ((Set.Ici_infinite N).image (Nat.cast_injective (R := ℂ)).injOn).mono (by
    rintro _ ⟨n,hn,rfl⟩; exact hN n hn)

theorem ext_real (hf : Poly f) (hg : Poly g)
    (h : ∀ t : ℝ, f t = g t) : f = g :=
  hf.ext_nat hg (Filter.Eventually.of_forall fun n => by simpa using h n)

end Poly
end OAI.NumberTheory.Langlands.ED
