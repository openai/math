module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diagram
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LinearAlgebra.Langlands.LinearLimit

/-!
# Central time section

Version of Paper 2 `fc:lev:section-prop` needed to construct the straight
tower: a central section somewhere in the diagram of all skew transitions.

Each finite subsystem has such central one-parameter groups: project pure
time from any common refinement. To pass to a global solution we use a
linear limit. In a Lie group one can take arbitrary such limits of
one-parameter groups, compatibly with group homomorphisms: just use the
linear limit in the finite-dimensional Lie algebra.

No claim here on prescribing one component of the section.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LinearAlgebra.Langlands

open Filter
local notation "Line" => Multiplicative ℝ

section

open LieAlg

variable {ι : Type*} (l : Filter ι)
    {G H : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    [Group H] [TopologicalSpace H] [IsMatrixLie H]

private def line (x : LieAlg G) : Line →ₜ* G where
  toFun t := exp (t.toAdd • x)
  map_one' := by simp
  map_mul' _ _ := exp_add_smul ..
  continuous_toFun := continuous_exp.comp
    ((show Continuous (fun t : Line => t.toAdd) from continuous_id).smul continuous_const)

private theorem line_injective : Function.Injective (line (G := G)) :=
  fun _ _ e => eq_of_exp_smul (fun t => DFunLike.congr_fun e (.ofAdd t))

private theorem line_natural (f : G →ₜ* H) (x : LieAlg G) :
    f.comp (line x) = line (LieAlg.map f x) := by
  apply DFunLike.ext
  intro t
  show f (exp (t.toAdd • x)) = exp (t.toAdd • LieAlg.map f x)
  rw [← exp_map, map_smul]

private def vel (g : Line →ₜ* G) : LieAlg G :=
  (exists_exp_smul g).choose

private theorem line_vel (g : Line →ₜ* G) : line (vel g) = g :=
  DFunLike.ext _ _ fun t => ((exists_exp_smul g).choose_spec t.toAdd).symm

private def lim (g : ι → (Line →ₜ* G)) : Line →ₜ* G :=
  line (linGermLim ℝ l fun i => vel (g i))

private theorem lim_const [l.NeBot] (g : Line →ₜ* G) :
    lim l (fun _ => g) = g := by
  rw [lim, linGermLim_const, line_vel]

private theorem map_lim (f : G →ₜ* H) (g : ι → (Line →ₜ* G))
    (h : ι → (Line →ₜ* H)) (e : ∀ᶠ i in l, f.comp (g i) = h i) :
    f.comp (lim l g) = lim l h := by
  rw [lim, line_natural, lim]
  apply congrArg
  refine (map_linGermLim _ _ (LieAlg.map f).toLinearMap _).trans
    (linGermLim_congr _ _ ?_)
  filter_upwards [e] with i hi
  apply line_injective
  change line (LieAlg.map f _) = line (vel (h i))
  rw [← line_natural, line_vel, line_vel, hi]

private theorem central_lim (g : ι → (Line →ₜ* G))
    (h : ∀ᶠ i in l, ∀ t z, Commute (g i t) z) (t) (z) :
    Commute (lim l g t) z := by
  let f : G →ₜ* G :=
    ⟨(MulAut.conj z).toMonoidHom,
      show Continuous (fun x => z * x * z⁻¹) from
        (continuous_const.mul continuous_id).mul continuous_const⟩
  have e : f.comp (lim l g) = lim l g := by
    apply map_lim
    filter_upwards [h] with i hi
    apply DFunLike.ext
    intro u
    show z * g i u * z⁻¹ = g i u
    rw [← (hi u z).eq]
    simp
  apply Commute.symm
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e t)

end

open ArithmeticIntersections LevelObject

variable {R : Arith} {P : PrimePlaces R}

open Classical in
private def candidate (i j : LevelObject P) : Line →ₜ* i.Z :=
  if h : i ≤ j then (arrow h).comp (.inl _ _) else .inl _ _

public theorem centralSectionAPI : CentralSectionAPI where
  exists_section P := by
    refine ⟨⟨fun i => lim atTop (candidate i), ?_, ?_, ?_⟩⟩
    · intro i t
      have e : (.comp (.fst ..) (lim atTop (candidate i)) : Line →ₜ* Line) = .id _ := by
        refine (map_lim _ _ _ (fun _ => .id _) ?_).trans (lim_const ..)
        filter_upwards [eventually_ge_atTop i] with j hij
        rw [candidate, dite_eq_left hij]
        exact DFunLike.ext _ _ fun t => (time_arrow hij).fst (t,1)
      exact DFunLike.congr_fun e t
    · intro i
      apply central_lim
      filter_upwards [eventually_ge_atTop i] with j hij
      rw [candidate, dite_eq_left hij]
      intro t z
      obtain ⟨⟨u, g⟩, rfl⟩ := arrow_surjective hij z
      have h : Commute ((t,1) : j.Z) (u,g) := Prod.ext (mul_comm t u) (by simp)
      exact h.map (arrow hij)
    · intro i j hij t
      refine DFunLike.congr_fun (map_lim _ _ _ _ ?_) t
      filter_upwards [eventually_ge_atTop j] with k hjk
      rw [candidate, candidate, dite_eq_left hjk, dite_eq_left (hij.trans hjk), arrow_trans hij hjk]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve
