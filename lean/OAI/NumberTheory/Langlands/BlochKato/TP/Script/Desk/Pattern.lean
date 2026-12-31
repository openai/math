module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Evaluator
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Constructing evaluations from graded modules

Work in the product of point functions and actors. Suppose we have,
at each mark, a family of listed modules graded by rational width,
covering the unary space in widths of bounded denominator. Thus
an actor determined by such a function. The extension to all
functions is for convenience; the actor is always charged.
Products are still listed, hence trilinear identities transfer.
Injectivity for even a single section per lens width will imply
that the lens evaluation columns are jointly injective.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

def look (v : V) : Func →ₗ[K0] ((V →ₗ[Torsion.P] Torsion.P) → K0) where
  toFun f x := f (x v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Pattern (D : Desk b) (i : α) (h : V → ℝ) (n : ℕ)
    (v : V) (M : ℚ → Submodule K0 D.Double) : Prop where
  cloth (d) : D.Cloth i ((d : ℚ) * h v) (M d)
  one : 1 ∈ M 0
  mul (d e) : M d * M e ≤ M (d + e)
  gen {d : ℚ} (hd : d.den ≤ n) {f} : f ∈ Torsion.unary d → ∃ r, (look v f, r) ∈ M d
  origin : v = 0 → ∀ d, 1 ≤ M d
  inj (l : Lens V) (hl : l.Valid) :
    ∃ f ∈ Torsion.unary l.width, ∃ r, (look v f, r) ∈ M l.width ∧ D.Inj r

namespace Pattern

variable {i : α} {v : V}

private structure Projection (M : Submodule K0 D.Double)
    (v : V) (A : Func →ₗ[K0] D.R) : Prop where
  has (f) : ∃ x, (x, A f) ∈ M
  take {f r} : (look v f, r) ∈ M → A f = r

private theorem projection {M} (hm : D.Reflects i M) (v) :
    ∃ A, Projection M v A := by
  obtain ⟨g, hg⟩ := ((LinearMap.fst ..).comp M.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun {a b} e => Subtype.ext (hm.ext a.property b.property e)))
  refine ⟨LinearMap.snd .. ∘ₗ M.subtype ∘ₗ g ∘ₗ look v,
    fun f => ⟨_, (g (look v f)).property⟩, fun {f r} h =>
      congrArg (fun z : M => z.val.2) (LinearMap.congr_fun hg ⟨_, h⟩)⟩

omit [Division] [TorsionData] in
theorem look_origin (f : Func) :
    look (0 : V) f = fun _ => f 0 :=
  funext fun x => congrArg f (map_zero x)

theorem origin_pair (f : Func) :
    (look (0 : V) f, algebraMap K0 D.R (f 0)) ∈ (1 : Submodule K0 D.Double) :=
  Submodule.mem_one.mpr ⟨f 0, by rw [look_origin]; rfl⟩

variable [Measured C] {h : V → ℝ} (hb : b.Valid h)

/-- Extending the lens by a single row (and dropping previous extras)
does not change the pencil. -/
private def extended (l : Lens V) (f : Func) : Lens V :=
  { l with n := 1, extra := fun _ => f }

omit [AddCommGroup V] [Module Torsion.P V] in
private theorem pencil (l : Lens V) (f : Func) (j) :
    (extended l f).theta (.inl j) = l.theta (.inl j) := by
  cases j <;> rfl

include hb

private theorem joint {A : V → ℚ → Func →ₗ[K0] D.R}
    (ho : ∀ l : Lens V, l.Valid → D.OnLine i l (fun t => A l.v l.width (l.theta t)))
    {l : Lens V} (hl : l.Valid)
    {f} (hf : f ∈ Torsion.unary l.width) (hi : D.Inj (A l.v l.width f)) :
    Grid.Joint (D.act ∘ fun t => A l.v l.width (l.theta t)) := by
  intro x y e
  have hv : (extended l f).Valid := by
    rintro (j|k)
    · rw [pencil]; exact hl _
    · exact hf
  have eq := column_ext hb hv (ho _ hv x) (ho _ hv y) (fun j => by
    simp only [pencil]; exact e (.inl j))
  exact hi (congrFun eq (.inr (0 : Fin 1)))

theorem evaluator {n} (hn : 0 < n)
    (hp : ∀ v, ∃ M, D.Pattern i h n v M) :
    Nonempty (D.Evaluator i h n) := by
  choose M hp using hp
  have reflect v d := ((hp v).cloth d).listed.reflects hb
  choose A ha using fun v d => projection (reflect v d) v
  let z (v) (d) (f) := (look v f, A v d f)
  have graph {d : ℚ} {f} (v) (hd : d.den ≤ n) (hf : f ∈ Torsion.unary d) :
      z v d f ∈ M v d :=
    let ⟨_, hm⟩ := (hp v).gen hd hf
    by simpa [z, (ha v d).take hm]
  have hs v d f : D.Shift (axial i (strip ((d : ℚ) * h v))) (A v d f) :=
    let ⟨_, hm⟩ := (ha v d).has f
    (((hp v).cloth d).paid hm).1
  refine ⟨A, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v d f
    obtain ⟨_, hm⟩ := (ha v d).has f
    exact (((hp v).cloth d).paid hm).2
  · exact fun d f => (ha 0 d).take ((hp 0).origin rfl d (origin_pair f))
  · exact fun v => (ha v 0).take (hp v).one
  · intro v d e hd he f g hf hg
    exact (ha v _).take ((hp v).mul d e
      (Submodule.mul_mem_mul (graph v hd hf) (graph v he hg)))
  · intro ι _ v w d e f hd he hf g h k hg hh hk hm
    have hr := ((((hp v).cloth d).mul ((hp w).cloth e)).mul
      ((hp (v+w)).cloth f)).listed.reflects hb
    have : (∑ j, z v d (g j) * z w e (h j) * z (v+w) f (k j)).2 = 0 := by
      refine hr.vanish (Submodule.sum_mem _ fun j _ =>
        Submodule.mul_mem_mul (Submodule.mul_mem_mul (graph v hd (hg j)) (graph w he (hh j)))
          (graph _ hf (hk j))) (funext fun x => ?_)
      rw [Prod.fst_sum, Finset.sum_apply]
      change ∑ j, g j (x v) * h j (x w) * k j (x (v+w)) = 0
      rw [map_add, hm]
    rwa [Prod.snd_sum] at this
  · have ho (l : Lens V) (hl : l.Valid) :
        D.OnLine i l (fun t => A l.v l.width (l.theta t)) := by
      have den : l.width.den ≤ n := by unfold Lens.width; split <;> exact hn
      exact (reflect _ _).hit hl _ (fun t => graph l.v den (hl t)) (fun _ _ _ => mul_comm ..)
    intro l hl
    obtain ⟨_, hf, _, hm, hi⟩ := (hp l.v).inj l hl
    exact opens hb hl (fun _ => hs _ _ _) (ho _ hl)
      (joint hb ho hl hf (((ha _ _).take hm).symm ▸ hi))

end Pattern
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
