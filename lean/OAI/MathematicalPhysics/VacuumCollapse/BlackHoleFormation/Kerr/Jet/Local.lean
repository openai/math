module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus

/-!
# Locality

Two fields agreeing near a point have equal derivatives there. We apply
this especially at hyperpoints: `Around x f g` is agreement on some
internal neighborhood of `x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching
open Filter
open scoped Topology

variable {z : Zone} {E : Type} {ι : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f f' f'' : Jet z E}

section
variable [UIdx] {x : z.Loc}

lemma eq_jac_local (h : f.run =ᶠ[𝓝 x] f'.run) : f.jac x = f'.jac x := by
  refine Zone.fderiv_unique x ((f.cd x).continuousAt_fderiv (by simp))
    ((f'.cd x).continuousAt_fderiv (by simp)) ?_
  rw [← map_nhds_subtype_val]
  apply eventually_map.mpr
  filter_upwards [h] with y he
  exact (f.rep_val y).trans (he.trans (f'.rep_val y).symm)

lemma local_jac (h : f.run =ᶠ[𝓝 x] f'.run) : f.jac.run =ᶠ[𝓝 x] f'.jac.run :=
  (eventually_eventually_nhds.mpr h).mono fun _ => eq_jac_local

lemma local_D (h : f.run =ᶠ[𝓝 x] f'.run) (X : Jet z (V 4)) :
    (D X f).run =ᶠ[𝓝 x] (D X f').run :=
  (local_jac h).mono fun y hy => DFunLike.congr_fun hy (X y)

lemma local_Ds (h : f.run =ᶠ[𝓝 x] f'.run) (Z : ι → Jet z (V 4)) (l : List ι) :
    (Ds Z l f).run =ᶠ[𝓝 x] (Ds Z l f').run := by
  induction l with
  | nil => exact h
  | cons i l ih => exact local_D ih (Z i)
end

/-- Agreement near the hyperpoint `x`. -/
def Around (x : ∀ [UIdx], z.Loc) (f g : Jet z E) : Prop :=
  Ev (∀ᶠ y in 𝓝 x, f y = g y)

variable {x : ∀ [UIdx], z.Loc}

namespace Around

lemma of_global (h : Ev (∀ y, f y = f' y)) : Around x f f' :=
  h.mono Eventually.of_forall

lemma val (h : Around x f f') : Ev (f x = f' x) :=
  h.mono Eventually.self_of_nhds

@[refl] lemma refl (f : Jet z E) : Around x f f :=
  of_global (Eventually.of_forall fun _ _ => rfl)

@[symm] lemma symm (h : Around x f f') : Around x f' f :=
  h.mono fun hi => hi.mono fun _ => Eq.symm

lemma trans (h : Around x f f') (k : Around x f' f'') : Around x f f'' := by
  filter_upwards [h, k] with i hi ki
  filter_upwards [hi, ki] with y hy ky using hy.trans ky

instance : Trans (Around (E := E) x) (Around x) (Around x) := ⟨trans⟩

lemma jac (h : Around x f f') : Around x f.jac f'.jac :=
  h.mono local_jac

lemma D (h : Around x f f') (X : Jet z (V 4)) : Around x (D X f) (D X f') :=
  h.mono fun hi => local_D hi X

lemma Ds (h : Around x f f') (Z : ι → Jet z (V 4)) (l : List ι) :
    Around x (Ds Z l f) (Ds Z l f') :=
  h.mono fun hi => local_Ds hi Z l

lemma P (h : Around x f f') (j : Fin 4) : Around x (P j f) (P j f') :=
  h.D (cart z j)

lemma Ps (h : Around x f f') (l : List (Fin 4)) : Around x (Ps l f) (Ps l f') :=
  h.Ds (cart z) l

lemma sub {g g' : Jet z E} (h : Around x f f') (k : Around x g g') :
    Around x (f - g) (f' - g') := by
  filter_upwards [h, k] with i hi ki
  filter_upwards [hi, ki] with y hy ky using congrArg₂ (· - ·) hy ky

end Around

lemma Cap.congr {Z : ι → Jet z (V 4)} {k : ℕ} {b : Bool} {s : Hy ℝ}
    (h : Cap Z x k b f s) (he : Around x f f') :
    Cap Z x k b f' s := by
  intro l hl
  refine Rel.pre (.of_ev_eq ?_) (h l hl)
  exact (he.symm.Ds Z l).val.mono (congrArg norm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
