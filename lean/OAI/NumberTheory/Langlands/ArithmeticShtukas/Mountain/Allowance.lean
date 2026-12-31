module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.Price.Display
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complex wages and their allowances

Linearity, charge and bound on the eligible weights; outside no guarantees.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory LatticeModifications.Sweep UpperHalfPlane

variable {C : TriCat.{0}}
variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V]

/-- Complex wage with budget `c`. Typically `K` a subspace. -/
structure Stipend (P : Price C) (K : Set V) (c : ℝ) (x : V → C → ℂ) : Prop where
  charge {w} : w ∈ K → IsCharge (x w)
  bound {w} : w ∈ K → ∀ v, ‖x w v‖ ≤ c * ‖w‖ * P.mass v
  plus {u w} : u ∈ K → w ∈ K → u+w ∈ K → ∀ v, x (u+w) v = x u v + x w v
  scalar {w} (z : ℂ) : w ∈ K → z • w ∈ K → ∀ v, x (z • w) v = z * x w v

abbrev Allowance (X : Dial) (K : Set V) (c : ℝ) (x : V → X.C.Obj → ℂ) : Prop :=
  Stipend (X.price I) K c x

namespace Stipend

variable {P : Price C} {c : ℝ} {x : V → C → ℂ}

section

variable {K : Set V}

lemma cong {y : V → C → ℂ} (h : Stipend P K c x) (e : K.EqOn y x) :
    Stipend P K c y where
  charge hw := e hw ▸ h.charge hw
  bound hw := by rw [e hw]; exact h.bound hw
  plus hu hw both := by rw [e both, e hu, e hw]; exact h.plus hu hw both
  scalar z hw both := by rw [e both, e hw]; exact h.scalar z hw both

lemma mono {d : ℝ} (h : Stipend P K c x) (le : c ≤ d) : Stipend P K d x :=
  { h with bound := fun hw v => (h.bound hw v).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (norm_nonneg _)) (P.mass_nonneg _) }

lemma pull {D : TriCat.{0}} {Q : Price D} {F : D ⥤ C}
    (h : Stipend P K c x) (d : Q.Display P F) :
    Stipend Q K c (fun w => x w ∘ F.obj) where
  charge hw _ _ _ e := by
    obtain ⟨_, _, t⟩ := e
    exact h.charge hw ⟨_, _, d.exact t⟩
  bound hw v := by rw [←d.mass]; exact h.bound hw _
  plus hu hw both v := h.plus hu hw both _
  scalar z hw both v := h.scalar z hw both _

lemma real {w} (h : Stipend P K c x) (hw : w ∈ K) :
    IsCharge (fun v => (x w v).re) :=
  fun _ _ _ e => congrArg Complex.re (h.charge hw e)

lemma bound_real {w} (h : Stipend P K c x) (hw : w ∈ K) (v) :
    |(x w v).re| ≤ c * ‖w‖ * P.mass v :=
  (Complex.abs_re_le_norm _).trans (h.bound hw v)

end

variable {K : Submodule ℂ V}

lemma add {u w} (h : Stipend P K c x) (hu : u ∈ K) (hw : w ∈ K) (v) :
    x (u+w) v = x u v + x w v :=
  h.plus hu hw (K.add_mem hu hw) _

lemma smul {w} (h : Stipend P K c x) (hw : w ∈ K) (z : ℂ) (v) :
    x (z • w) v = z * x w v :=
  h.scalar z hw (K.smul_mem z hw) _

lemma sub {u w} (h : Stipend P K c x) (hu : u ∈ K) (hw : w ∈ K) (v) :
    x (u-w) v = x u v - x w v := by
  rw [eq_sub_iff_add_eq, ←h.add (K.sub_mem hu hw) hw, sub_add_cancel]

lemma continuous (h : Stipend P K c x) (v) : ContinuousOn (fun w => x w v) K := by
  apply LipschitzOnWith.continuousOn (K := (c * P.mass v).toNNReal)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu w hw
  rw [dist_eq_norm, ← h.sub hu hw, dist_eq_norm]
  apply (h.bound (K.sub_mem hu hw) v).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)

lemma extend (h : Stipend P K c x) (v) :
    ∃ l : V →ₗ[ℂ] ℂ, Set.EqOn (x · v) l K := by
  let f : K →ₗ[ℂ] ℂ :=
    { toFun := fun w => x w v
      map_add' := fun u w => h.add u.property w.property _
      map_smul' := fun z w => h.smul w.property z _ }
  obtain ⟨l, hl⟩ := f.exists_extend
  exact ⟨l, fun w hw => LinearMap.congr_fun hl.symm ⟨w,hw⟩⟩

variable {W : Type} [SeminormedAddCommGroup W] [NormedSpace ℂ W]

lemma via {K : Set V} {L : Set W} (h : Stipend P K c x)
    (g : W →ₗ[ℂ] V) (norm : ∀ w ∈ L, ‖g w‖ = ‖w‖)
    (maps : Set.MapsTo g L K) :
    Stipend P L c (x ∘ g) where
  charge hw := h.charge (maps hw)
  bound hw v := (h.bound (maps hw) v).trans (by rw [norm _ hw])
  plus hu hw both v := by
    simp only [Function.comp_apply, map_add]
    exact h.plus (maps hu) (maps hw) (by rw [←map_add]; exact maps both) _
  scalar z hw both v := by
    simp only [Function.comp_apply, map_smul]
    exact h.scalar z (maps hw) (by rw [←map_smul]; exact maps both) _

end Stipend

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
