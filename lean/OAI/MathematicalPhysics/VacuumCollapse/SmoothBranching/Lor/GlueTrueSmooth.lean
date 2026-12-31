module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# True local smoothness

A metric is truly smooth if it is smooth in some chart (on an open
neighborhood). In particular, failure of smoothness in one's current
atlas need not mean true singularity.

Also here an API to Whitney-type theorems making a single chart witness
true smoothness over the entire smoothable locus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology ContDiff

variable {M N : Mfd 4}

/-- Smoothable near x. -/
def TrueSmooth (g : Lor M) (x : M) : Prop :=
  ∃ e : OpenPartialHomeomorph M (V 4),
    x ∈ e.source ∧ IsChart M 2 e ∧ (g.inChart e).Regular ∞ e.target

theorem isOpen_trueSmooth (g : Lor M) : IsOpen {x | g.TrueSmooth x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨e, hx, he⟩
  exact mem_of_superset (e.open_source.mem_nhds hx) fun _ hy => ⟨e, hy, he⟩

variable {g : Lor M} {x : M} {k : ℕ∞ω} {U : Set M}

theorem TrueSmooth.reverse (h : g.TrueSmooth x) : g.reverse.TrueSmooth x := by
  obtain ⟨e, hx, he, hs⟩ := h
  exact ⟨e, hx, he, by rw [inChart_reverse]; exact hs.reverse⟩

theorem reverse_trueSmooth : g.reverse.TrueSmooth x ↔ g.TrueSmooth x :=
  ⟨fun h => by simpa only [reverse_reverse] using h.reverse, TrueSmooth.reverse⟩

theorem Regular.trueSmooth (hg : g.Regular ∞ U) (hx : x ∈ U) : g.TrueSmooth x := by
  have he := isChart_restrOpen x hg.isOpen hg.reg
  refine ⟨_, ?_, he.of_le (by decide), hg.inChart he inter_subset_right⟩
  exact ⟨M.mem x, hx⟩

variable {h : Lor N} {W : Set N} {f : M → N}

theorem LocalIso.trueSmooth (hf : g.LocalIso h k U W f) (hk : 1 ≤ k)
    (hx : x ∈ U) (hs : h.TrueSmooth (f x)) : g.TrueSmooth x := by
  obtain ⟨e, he, hc, hs⟩ := hs
  have ho := hf.continuousOn.isOpen_inter_preimage hf.isOpen e.open_source
  have hcomp := (h.isoEmb_chart (k := 1) hc).toLocalIso.comp
    (((hf.of_le hk).restrict ho inter_subset_left).maps (fun _ ha => ha.2))
  obtain ⟨S, hxS, -, hi⟩ := hcomp.exists_isoEmb ⟨hx, he⟩
  have : Nonempty M := ⟨x⟩
  let e' := hi.toOpenPartialHomeomorph
  have hi' : g.LocalIso (h.inChart e) 1 e'.source e.target e' := hi.toLocalIso
  have sub : e'.target ⊆ e.target := by
    intro y hy
    rw [← e'.right_inv hy]
    exact hi'.mapsTo (e'.map_target hy)
  exact ⟨e', hxS, ⟨hi'.cd, hi'.symm.cd⟩, (hs.mono e'.open_target sub).congr
    (fun y hy => hi'.symm.cone y hy)⟩

theorem LocalIso.trueSmooth_iff (hf : g.LocalIso h k U W f) (hk : 1 ≤ k)
    (hx : x ∈ U) : h.TrueSmooth (f x) ↔ g.TrueSmooth x := by
  refine ⟨hf.trueSmooth hk hx, fun hs => ?_⟩
  obtain ⟨S, hxS, -, hi⟩ := hf.exists_isoEmb hx
  have : Nonempty M := ⟨x⟩
  apply hi.invFunOn.toLocalIso.trueSmooth hk ⟨x, hxS, rfl⟩
  rwa [hi.injOn.leftInvOn_invFunOn hxS]

/-- Whitney-type atlas results for smoothability. -/
class WhitneyAPI : Prop where
  /-- If truly smooth throughout, may as well replace with genuine smooth model. -/
  smooth_model {M : Mfd 4} {g : Lor M} {k : ℕ∞ω} (hg : g.Vacuum k univ)
      (hk : 2 ≤ k) (hk' : k ≤ ∞) (hs : ∀ x, g.TrueSmooth x) :
    ∃ (N : Mfd 4) (h : Lor N) (f : M → N),
      h.Vacuum ∞ univ ∧ g.IsoEmb h k univ univ f ∧ Function.Surjective f
  /-- Single chart realizing smoothness wherever possible. -/
  exists_chart_smooth {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} {k : ℕ∞ω}
      (hg : g.Regular k U) (hk : 2 ≤ k) (hk' : k ≤ ∞) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph M (V 4),
      x ∈ e.source ∧ e.source ⊆ U ∧ IsChart M (k+1) e ∧
      (g.inChart e).Regular k e.target ∧
      (g.inChart e).Regular ∞ {z ∈ e.target | g.TrueSmooth (e.symm z)}

namespace Vacuum
export WhitneyAPI (smooth_model)
end Vacuum

namespace Regular
export WhitneyAPI (exists_chart_smooth)
end Regular

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
