module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Restoring masks and probes on a four-site array

Routing restriction for §12.1. Given an array at A, L, M, T, send masks from L to A
and M to T; at M insert a probe and send its row to T; at T apply an arbitrary
decoder depending on that mask.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical

/-- Four single-site legs. -/
abbrev quad {S : Type} (A L M T : S) (α X Y δ : Type) : Layout S (α × X × Y × δ) :=
  (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))

/-!
* `X, Y`: transport column, row
* `B, V`: packet input, output indices
* `α, δ`: minus, plus masks
* `I, J`: label, probe tag
* `d, H`: probe column, row
* `m, l`: mask maps
* `U`: source array, e.g., the stacked tails before restoring anything
* `P`: probe (or difference or zero) selected at M
* `D`: decoder including final postcomposition
-/

variable {F : Type} [CommSemiring F]
  {I J X Y α δ B V H d : Type} [Fintype V] [Fintype H]
  (m : X → α) (l : Y → δ)
  (U : B × X × (I × Y) × V → F)
  (P : I → J → Matrix H d F)
  (D : δ → Matrix (B × H) (V × H) F)

/-- Routed array. -/
def route : ((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
  fun (((a, x, (i, j, y, k), e), r), p, q) =>
    if a = m x ∧ e = l y then
      (D e * ((of fun v p => U (p, x, (i, y), v)) ⊗ₖ P i j)) (q, r) (p, k)
    else 0

variable {S : Type} (A L M T : S)

/-- Routing uses three additional wires. -/
lemma route_res [Finite B] [Finite X] [Finite I] [Finite Y] [Finite α] [Finite δ] :
    ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
      (.wire M T δ)).prod (.wire M T H)).Res
      (tmul (tmul (tmul U (wire α F)) (wire δ F)) (wire H F))
      (((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
        (.wire A T B))
      (route m l U P D) := by
  -- Add contraction indices (v, t) at T and u at M; the row wire identifies t = u.
  let Aux := ((((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
    (.wire A T B)).prod ((Layout.atom T (V × H)).prod (.atom M H)))
  let pull : ((((α × X × (I × J × Y × d) × δ) × H) × B × B) × (V × H) × H) → _ :=
    fun ((((a, x, (i, _, y, _), e), _), p, _), (v, t), u) =>
      ((((p, x, (i, y), v), (a, m x)), (l y, e)), (u, t))
  have hpull : Aux.Local
      ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
        (.wire M T δ)).prod (.wire M T H)) pull := by
    rintro s _ _ ⟨⟨⟨⟨ha, hx, hy, he⟩, _⟩, hp, _⟩, hvt, hu⟩
    exact ⟨⟨⟨⟨hp, hx, fun h => congrArg (fun z => (z.1, z.2.2.1)) (hy h),
        fun h => congrArg (fun z : V × H => z.1) (hvt h)⟩, ha, fun h => congrArg m (hx h)⟩,
      fun h => congrArg (fun z => l z.2.2.1) (hy h), he⟩,
      hu, fun h => congrArg (fun z : V × H => z.2) (hvt h)⟩
  have decode : Aux.At T
      (fun z => D z.1.1.1.2.2.2 (z.1.2.2, z.1.1.2) z.2.1) := by
    rintro _ _ ⟨⟨⟨⟨_, _, _, he⟩, hr⟩, _, hq⟩, hvt, _⟩
    dsimp only
    rw [he rfl, hr rfl, hq rfl, hvt rfl]
  have probe : Aux.At M
      (fun z => let w := z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2 w.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨_, _, hy, _⟩, _⟩, _⟩, _, hu⟩
    dsimp only
    rw [hy rfl, hu rfl]
  -- Pull source and wires along pull, multiply by decoder and probe entries,
  -- contract (v, t), u. It remains to check the resulting array formula.
  refine Eq.mp (congrArg _ ?_)
    (Layout.res_pull_contract _ hpull (decode.pure.mul probe.pure))
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  rw [Fintype.sum_prod_type]
  simp only [pull, tmul_apply, wire, route]
  by_cases ha : a = m x
  · by_cases he : l y = e
    · rw [ite_eq_left ⟨ha, he.symm⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _)
        (by intro u _ hne; rw [ite_eq_right hne, mul_zero, zero_mul])]
      rw [ite_eq_left ha, ite_eq_left he, ite_eq_left rfl, mul_one, mul_one, mul_one]
      exact mul_left_comm _ _ _
    · simp [he, Ne.symm he]
  · simp [ha]

end OAI.NumberTheory.ABC.Cost.Restore
