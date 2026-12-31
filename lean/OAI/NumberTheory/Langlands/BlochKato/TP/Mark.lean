module

public import OAI.NumberTheory.Langlands.ED.Torsion

/-!
# Unary wall mark

A rationally graded action of elliptic section coordinates. Also multilinear
evaluation on separated functions of several variables (used for γ on split widths).
This is a low-level shared definition for TP/Edges.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open ED ED.Torsion

structure Mark (R : Type) [CommRing R] [Algebra K0 R] where
  eval : ℚ → ((P → K0) →ₗ[K0] R)

namespace Mark

variable {R : Type} [CommRing R] [Algebra K0 R]

structure Regular [Division] [TorsionData] (x : Mark R) : Prop where
  one : x.eval 0 1 = 1
  mul : ∀ {d e : ℚ} {f g}, f ∈ unary d → g ∈ unary e →
    x.eval (d + e) (f * g) = x.eval d f * x.eval e g

def zero (R : Type) [CommRing R] [Algebra K0 R] : Mark R where
  eval _ := (Algebra.linearMap K0 R).comp (LinearMap.proj 0)

variable (x y z : Mark R) (q r s : ℚ)

theorem exists_extend : ∃ g : (P → R) →ₗ[K0] R,
    ∀ (f : P → K0) (a : R), g (fun i => f i • a) = x.eval q f * a := by
  classical
  let I := Module.Free.ChooseBasisIndex K0 R
  let b : Module.Basis I K0 R := Module.Free.chooseBasis ..
  let m : (P → R) →ₗ[K0] I → R :=
    LinearMap.pi fun i => x.eval q ∘ₗ LinearMap.pi (fun p => b.coord i ∘ₗ LinearMap.proj p)
  let e : (I →₀ R) →ₗ[K0] I → R := Finsupp.lcoeFun
  obtain ⟨g,h⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  refine ⟨(Finsupp.linearCombination R b).restrictScalars K0 ∘ₗ g ∘ₗ m, fun f a => ?_⟩
  suffices (Finsupp.linearCombination R b).restrictScalars K0 ∘ₗ g ∘ₗ m ∘ₗ
      (LinearMap.pi fun p => f p • LinearMap.id) =
      LinearMap.mulLeft K0 (x.eval q f) from DFunLike.congr_fun this a
  apply b.ext
  intro i
  have h' : m (fun p => f p • b i) = e (Finsupp.single i (x.eval q f)) := by
    ext j
    change x.eval q (fun p => b.coord j (f p • b i)) = Finsupp.single i (x.eval q f) j
    by_cases i = j <;> simp_all [Module.Basis.coord_apply]
    exact map_zero (x.eval q)
  change Finsupp.linearCombination R b (g (m (fun p => f p • b i))) = _ * _
  rw [h', ← LinearMap.comp_apply (f := g), h]
  simp


def front {V : Type} [AddCommGroup V] [Module K0 V]
    (a : V →ₗ[K0] R) : (P → V) →ₗ[K0] R :=
  (x.exists_extend q).choose ∘ₗ LinearMap.pi (fun p => a ∘ₗ LinearMap.proj p)

theorem front_apply {V : Type} [AddCommGroup V] [Module K0 V]
    (a : V →ₗ[K0] R) (f : P → K0) (g : V) :
    x.front q a (fun p => f p • g) = x.eval q f * a g := by
  change (x.exists_extend q).choose (fun p => a (f p • g)) = _
  simp only [map_smul]
  exact (x.exists_extend q).choose_spec ..

def double : (P → P → K0) →ₗ[K0] R := x.front q (y.eval r)
def triple : (P → P → P → K0) →ₗ[K0] R := x.front q (y.double z r s)

theorem double_apply (f g : P → K0) :
    x.double y q r (fun p t => f p * g t) = x.eval q f * y.eval r g :=
  front_apply ..

theorem triple_apply (f g h : P → K0) :
    x.triple y z q r s (fun p t u => f p * (g t * h u)) =
      x.eval q f * (y.eval r g * z.eval s h) := by
  rw [← double_apply]
  exact front_apply ..

theorem regular_zero [Division] [TorsionData] : (zero R).Regular where
  one := map_one (algebraMap K0 R)
  mul _ _ := map_mul (algebraMap K0 R) _ _

end Mark
