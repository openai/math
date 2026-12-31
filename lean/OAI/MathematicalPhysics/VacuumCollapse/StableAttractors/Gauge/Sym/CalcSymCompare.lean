module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide

/-!
# Symbolic comparison through smooth functions

`diff_post` is the parallel lemma for differences. Here use an integral (mean-value)
argument; no need for a finite axis set on the symbol source,
and smoothness only needed through order `k+1`, but the target
space should be complete.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

set_option autoImplicit false

public section
noncomputable section

open scoped EO

open Set Filter Topology

variable {P : Gauge} {ι E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {k : ℕ∞} {m : Mask ι} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
  {f g : ℋ (E → F)}

/-- If two size-one symbols differ by a symbol of size `s` and both values
are safe, post-composition by a fixed smooth map preserves the comparison. -/
theorem compare_smooth
    (h : P.Sym k (fun y => f y - g y) x c s m)
    (hf : P.Sym k f x c 1 m) (hg : P.Sym k g x c 1 m)
    {S : Set F} (ho : IsOpen S) {φ : F → H} (hr : COn (k+1) φ S)
    (hs : P.Safe S (f x)) (hs' : P.Safe S (g x)) :
    P.Sym k (fun y => φ (f y) - φ (g y)) x c s m := by
  by_cases hbig : P.Dom (1 : ℋ ℝ) s
  · have hk : COn k φ S := hr.lower (by enat_omega)
    exact ((hf.smooth hk hs).sub (hg.smooth hk hs')).mono hbig
  -- Tiny s: the whole segment is good. Apply smooth composition
  -- to the slope map on the open set indexing such segments.
  let U : Set (F × F) := {p | ∀ t ∈ uIcc (0 : ℝ) 1, p.1 + t • p.2 ∈ S}
  have ou : IsOpen U := by
    have hc : Continuous (fun z : (F × F) × ℝ => z.1.1 + z.2 • z.1.2) := by fun_prop
    exact isOpen_iff_mem_nhds.mpr fun p hp =>
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
        (ho.preimage hc).mem_nhds (hp t ht)
  have safe : P.Safe U (g x, f x - g x) := by
    refine Safe.perturb (hs'.map (f := fun z => (z, 0)) (by fun_prop) ?_) ou ?_
    · intro z hz t _
      simpa using hz
    · intro he
      apply hbig
      refine he.trans ?_
      simpa [Prod.dist_eq] using h.val.norm
  have hu : COn k (slopeMap φ) U := by
    intro z hz
    exact contDiffAt_slopeMap fun t ht => hr _ (hz t ht)
  have hh := ((hg.prodMk (hf.sub hg)).smooth hu safe).eval h
  refine Sym.congr (by simpa only [one_mul] using hh) ?_
  evt [hf.uc.continuous, hg.uc.continuous, safe.mem] with h₁ h₂ he
  filter_upwards [(h₂.prodMk_nhds (h₁.sub h₂)).eventually (ou.mem_nhds he)] with y hy
  rw [slopeMap_apply, add_sub_cancel]
  exact fun t ht => (hr _ (hy t ht)).lower (by enat_omega)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym
