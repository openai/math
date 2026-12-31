module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeAlgebra

/-!
# Two auxiliary constructions on sectors

* Smooth extension from the region below the lower barrier. This preserves
  the time envelope and commutes with linear operations on the target.
* Borel-type summation of a series of pure fields in increasing weights.
  This preserves e.g. time-periodicity with twist.

Both constructions are ordinary functions, not choices that depend on
an external family; in particular they specialize well to ordinary inputs.
We only require existence and choose once for all.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Extension -/

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Linear spatial extension operators. -/
structure LowerOp where
  spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Set (V 3) → (V 3 → E) →ₗ[ℝ] (V 3 → E)

def LowerOp.act (op : LowerOp) (D : Set (V 3)) (f : V 4 → E) (x : V 4) : E :=
  op.spatial D (f ∘ tx (x 0)) (sp x)

instance : Nonempty LowerOp := ⟨⟨fun _ => 0⟩⟩

structure LowerOp.Good (op : LowerOp) : Prop where
  agrees {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (D : Set (V 3)) (f : V 3 → E) :
      EqOn (op.spatial D f) f D
  natural {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (D : Set (V 3)) (f : V 3 → E) (g : V 3 → F) (L : E →L[ℝ] F) :
      EqOn (L ∘ f) g D → L ∘ op.spatial D f = op.spatial D g
  smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {f : Hy (V 4 → E)} :
      WValid S → Ev (ContinuousOn A S.time) → WSmooth B S.lower A f →
      WSmooth B {x | x 0 ∈ S.time} A (op.act S.lowerSpace f)

class LowerAPI : Prop where
  exists_op : ∃ op : LowerOp, op.Good

@[no_expose] def LowerOp.chosen : LowerOp := Classical.epsilon LowerOp.Good

lemma LowerOp.good_chosen [LowerAPI] : LowerOp.chosen.Good :=
  Classical.epsilon_spec LowerAPI.exists_op

namespace Sector

variable (S : Sector)

/-- Extension from below the lower barrier. -/
@[no_expose] def extend (f : V 4 → E) : V 4 → E :=
  LowerOp.chosen.act S.lowerSpace f

lemma extend_def (f : V 4 → E) : S.extend f = LowerOp.chosen.act S.lowerSpace f := by
  unfold extend
  exact Eq.refl _

lemma extend_tx (f : V 4 → E) (t : ℝ) (y : V 3) :
    S.extend f (tx t y) = LowerOp.chosen.spatial S.lowerSpace (f ∘ tx t) y := by
  simp only [extend_def, LowerOp.act, tx_zero, sp_tx]

lemma extend_add (f g : V 4 → E) : S.extend (f + g) = S.extend f + S.extend g := by
  funext x
  simp only [Pi.add_apply, extend_def, LowerOp.act]
  rw [← Pi.add_apply, ← map_add]
  rfl

lemma extend_congr_sector {S' : Sector} (h : S.lowerSpace = S'.lowerSpace)
    (f : V 4 → E) : S.extend f = S'.extend f := by
  rw [extend_def, extend_def, h]

variable [LowerAPI]

lemma extend_eq (f : V 4 → E) {x : V 4} (hx : sp x ∈ S.lowerSpace) :
    S.extend f x = f x := by
  rw [extend_def, LowerOp.act, LowerOp.good_chosen.agrees _ _ hx,
    Function.comp_apply, tx_sp]

lemma extend_eqOn (f : V 4 → E) : EqOn (S.extend f) f S.lower :=
  fun _ hx => S.extend_eq f hx.2

lemma extend_slice {t u : ℝ} {f : V 4 → E} {g : V 4 → F} (L : E →L[ℝ] F)
    (h : ∀ y ∈ S.lowerSpace, L (f (tx t y)) = g (tx u y)) (y : V 3) :
    L (S.extend f (tx t y)) = S.extend g (tx u y) := by
  rw [extend_tx, extend_tx]
  exact congrFun (LowerOp.good_chosen.natural _ (f ∘ tx t) (g ∘ tx u) L
    (fun y hy => h y hy)) y

end Sector

variable [LowerAPI] {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {f : Hy (V 4 → E)}

lemma WSmooth.extend (hf : WSmooth B S.lower A f) (hs : WValid S)
    (hA : Ev (ContinuousOn A S.time)) :
    WSmooth B {x | x 0 ∈ S.time} A (S.extend f) :=
  LowerOp.good_chosen.smooth hs hA hf

lemma WSmooth.extend_domain (hf : WSmooth B S.lower A f) (hs : WValid S)
    (hA : Ev (ContinuousOn A S.time)) :
    WSmooth B S.domain A (S.extend f) :=
  (hf.extend hs hA).restrict (.of_forall fun h => h.1)

end

/-! ## Borel lemma

Here `u` is a sequence of **partial sums** indexed from zero; its initial
term need not have any regularity. The hypothesis is only on the increments.
-/

structure BorelOp (E : Type) where
  sum : Sector → (ℝ → ℝ) → ℝ → ℝ → (ℕ → V 4 → E) → V 4 → E

instance {E : Type} : Nonempty (BorelOp E) := ⟨⟨fun _ _ _ _ u => u 0⟩⟩

structure BorelOp.Good (op : BorelOp E) : Prop where
  slice (S A b δ u) (y : V 3) : ∃ n : ℕ, ∃ c : ℕ → ℝ, ∀ t : ℝ,
    op.sum S A b δ u (tx t y) = u 0 (tx t y) +
      ∑ i ∈ Finset.range n, c i • (u (i+1) (tx t y) - u i (tx t y))
  asymptotic {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b δ : Hy ℝ}
      {u : Hy (ℕ → V 4 → E)} :
    WValid S → b ≲ 1 → δ ≐ 1 → Ev (0 < δ) →
    (∀ n : ℕ, WPure B S A (b + n * δ) (u (n+1) - u n)) →
    ∀ n : ℕ, WPure B S A (b + n * δ) (op.sum S A b δ u - u n)

class BorelAPI : Prop where
  exists_op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ op : BorelOp E, op.Good

@[no_expose] def BorelOp.chosen (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BorelOp E :=
  Classical.epsilon BorelOp.Good

lemma BorelOp.good_chosen [BorelAPI] : (BorelOp.chosen E).Good :=
  Classical.epsilon_spec (BorelAPI.exists_op E)

namespace Sector

/-- Borel summation on a sector. -/
@[no_expose] def borel (S : Sector) (A : ℝ → ℝ) (b δ : ℝ) (u : ℕ → V 4 → E) :
    V 4 → E :=
  (BorelOp.chosen E).sum S A b δ u

variable [BorelAPI]

lemma borel_slice (S : Sector) (A : ℝ → ℝ) (b δ : ℝ) (u : ℕ → V 4 → E) (y : V 3) :
    ∃ n : ℕ, ∃ c : ℕ → ℝ, ∀ t : ℝ,
    S.borel A b δ u (tx t y) = u 0 (tx t y) +
      ∑ i ∈ Finset.range n, c i • (u (i+1) (tx t y) - u i (tx t y)) :=
  BorelOp.good_chosen.slice S A b δ u y

lemma borel_map (S : Sector) (A : ℝ → ℝ) (b δ : ℝ) {u : ℕ → V 4 → E}
    {y : V 3} {t t' : ℝ} (L : E →L[ℝ] E)
    (h : ∀ n : ℕ, L (u n (tx t y)) = u n (tx t' y)) :
    L (S.borel A b δ u (tx t y)) = S.borel A b δ u (tx t' y) := by
  obtain ⟨_, _, he⟩ := S.borel_slice A b δ u y
  rw [he, he, map_add, map_sum]
  simp only [map_smul, map_sub, h]

end Sector

lemma WValid.borel [BorelAPI] {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)}
    {b δ : Hy ℝ} {u : Hy (ℕ → V 4 → E)}
    (hs : WValid S) (hb : b ≲ 1) (hδ : δ ≐ 1) (hδpos : Ev (0 < δ))
    (hu : ∀ n : ℕ, WPure B S A (b + n * δ) (u (n+1) - u n)) (n : ℕ) :
    WPure B S A (b + n * δ) (S.borel A b δ u - u n) :=
  BorelOp.good_chosen.asymptotic hs hb hδ hδpos hu n

lemma Sector.Valid.borel [BorelAPI] {S : Sector} {A : ℝ → ℝ} {b δ : ℝ}
    {u : ℕ → V 4 → E}
    (hs : S.Valid) (hδ : 0 < δ)
    (hu : ∀ n : ℕ, WPure.Std S A (b + n * δ) (u (n+1) - u n)) (n : ℕ) :
    WPure.Std S A (b + n * δ) (S.borel A b δ u - u n) :=
  hs.wvalid.borel (.const b)
    ⟨.const δ, .of_big (Asymptotics.isBigO_const_const _ hδ.ne' _)⟩
    (.of_forall hδ) hu n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
