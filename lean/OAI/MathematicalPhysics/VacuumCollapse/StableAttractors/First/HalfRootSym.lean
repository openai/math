module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfAir -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Subpower bounds for the polarization and pole

For the specs, proved in `Root`. In addition to qualitative
smoothness, we need all-order jet bounds at soft frequencies.
Normalize the frequency so bank compactness gives the bound,
then use homogeneity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Dominance Est

/-- Install locally as an instance for matrix partials. -/
@[expose, instance_reducible]
public def Root.matAxes {d e : ℕ} : Axes (Mat d e) (Fin d × Fin e) where
  vec i j k := if (j, k) = i then 1 else 0
  coord i := (ContinuousLinearMap.proj i.2 : X e →L[ℝ] ℝ).comp (.proj i.1)
  ext h := funext fun j => funext fun k => h (j, k)
  self _ := ite_eq_left (Prod.eta ..)
  ne h := ite_eq_right h

variable [Run]
attribute [local instance] Run.curr

open Root Filter Metric Gauge

variable {g : ℋ (Mat 4)} {ξ : ℋ (X 4)} {u : ℋ (Mat 4)}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A vector of magnitude exponent zero can be rescaled at subpower cost
into a safe region away from zero. -/
public lemma Root.normalize_mag {x : ℋ E} (hx : N.Mag 0 x) :
    ∃ a : ℋ ℝ, N.Mag 0 a ∧ N.g.Safe {y : E | y ≠ 0} (a • x) := /-impl-/ by
  have h : N.g.Safe (sphere 0 1) (‖x‖⁻¹ • x) := by
    apply Safe.of_compact (isCompact_sphere ..)
    evt [hx.2.ne_zero] with hx
    simp [norm_smul, hx]
  exact ⟨_, by simpa only [neg_zero] using hx.norm.inv,
    h.mono (fun _ hy => ne_of_mem_sphere hy one_ne_zero)⟩

-- begin internal

open scoped Accelerate

lemma normalize_bd {x : ℋ E} (hx : N.Bd 0 x) :
    ∃ a : ℋ ℝ, N.Mag 0 a ∧ N.g.Safe Set.univ (a • x) := by
  have h : N.Mag 0 (x, (1 : ℝ)) := by dominance only [hx]
  obtain ⟨a, ha, hs⟩ := normalize_mag h
  exact ⟨a, ha, hs.map continuousOn_fst (Set.mapsTo_univ _ _)⟩

lemma safe_char (hg : InBank g) (hξ : N.g.Safe {y : X 4 | y ≠ 0} ξ)
    (hn : Ev (q g ξ = 0)) :
    N.g.Safe {t | Root.Char t.1 t.2} (g, ξ) := by
  have sx : Ev ((g, ξ) ∈ closure (Function.uncurry q ⁻¹' {0})) :=
    hn.mono fun hn => subset_closure hn
  apply ((hg.safe.prod hξ).closed isClosed_closure sx).mono
  rintro t ⟨⟨ht, hne⟩, h⟩
  change Temporal t.1 at ht
  refine ⟨ht, hne, ?_⟩
  have hc : ContinuousAt (Function.uncurry q) t :=
    (q_c (k := ⊤) contDiffAt_fst contDiffAt_snd ht.lorentz.det).continuousAt
  change Function.uncurry q t ∈ ({0} : Set ℝ)
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (f := Function.uncurry q) (mem_closure_iff_frequently.mp h) hc

-- end internal

end

variable {ι : Type} [Fintype ι] [Axes (Mat 4) ι]

/-- All-order symbol bounds at frequencies of magnitude exponent zero. -/
public theorem InBank.sym_res (hg : InBank g) (hξ : N.Mag 0 ξ) (hu : N.Bd 0 u) :
    N.g.Sym ⊤ (fun t : Mat 4 × X 4 × Mat 4 => res t.1 t.2.1 t.2.2) (g, ξ, u) 1 1 := /-impl-/
    open scoped Accelerate in by
  obtain ⟨a, ha, sa⟩ := normalize_mag hξ
  obtain ⟨b, hb, sb⟩ := normalize_bd hu
  have h : Fresh (g, ξ, u) (fun y => y) :=
    Fresh.id (by dominance only [hg.safe.dom, hξ, hu])
  have z : Fresh (g, ξ, u) (fun y => (y.1, a • y.2.1, b • y.2.2)) := by
    est <;> dominance only [ha, hb]
  have hz := z.smooth (g := fun y => res y.1 y.2.1 y.2.2)
    (fun _ h => res_spec.smooth _ h.1 h.2.1) (hg.safe.prod (sa.prod sb))
  have hi : N.g.Dom b⁻¹ 1 := by dominance only [hb]
  refine ((Fresh.const hi).smul hz).repl ?_
  evt [ha.2.ne_zero, hb.2.ne_zero] with ha hb
  funext y
  rw [res_spec.homo _ _ ha, res_spec.smul, inv_smul_smul₀ hb]

/-- All-order symbol bounds on the cone at such frequencies. -/
public theorem InBank.sym_pol (hg : InBank g) (hx : Ev (Root.Char g ξ)) (hξ : N.Mag 0 ξ) :
    N.g.Sym ⊤ (Function.uncurry pol) (g, ξ) 1 1 := /-impl-/
    open scoped Accelerate in by
  obtain ⟨a, ha, sa⟩ := normalize_mag hξ
  have sc := safe_char hg sa (hx.mono fun h => by rw [q_smul, h.null, mul_zero])
  have h : Fresh (g, ξ) (fun y => y) :=
    Fresh.id (by dominance only [hg.safe.dom, hξ])
  have z : Fresh (g, ξ) (fun y => (y.1, a • y.2)) := by
    est
    dominance only [ha]
  have hz := z.smooth (g := Function.uncurry pol)
    (fun _ h => polar_spec.smooth h.temp h.tail_ne) sc
  apply Air.repl hz
  evt [ha.2.ne_zero] with ha
  exact funext fun y => polar_spec.homo _ _ ha

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
