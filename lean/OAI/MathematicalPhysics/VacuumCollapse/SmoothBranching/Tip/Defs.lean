module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Continuous obstruction: interface

Cf. exclusion-of-tip lemma (and Gd2). We use a single tip end for both
emitters: the filter from the I chamber disk as slice time tends to infinity.
Even after isometric embedding into a spacetime with continuous metric, no
sequence going out through this end has an accumulation point there.

* `Singular`: statement about the spacetime and the two emitters.
* `Engine`: slightly stronger assertion in the chamber, to be proved
  directly from local station tests. Passes to the full spacetime by
  restriction.
* `Ready`: contract for obtaining the latter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff

variable {N : Mfd 4}

/-- Even in a continuous spacetime, after any `C¹` isometric embedding,
the filter has no accumulation point.

Embeddings are between **time-oriented** spacetimes and respect the
time orientation; if needed one may reverse the target orientation.
`M` and `U` can be open in larger ambient manifolds. -/
def Escapes (g : Lor N) (M : Set N) (l : Filter N) : Prop :=
  ∀ {X : Mfd 4} {h : Lor X} {U : Set X} {f : N → X},
    g.IsoEmb h 0 M U f → IsOpen U → h.GoodOn U →
    ∀ x ∈ U, Disjoint (map f l) (𝓝 x)

/-- Chamber approach in I coordinates: stay on the closed disk
(including the rim) with slice time going to infinity. -/
def endI : Filter (V 4) :=
  comap (fun p => p 0) atTop ⊓ 𝓟 World.iCoords

def approach (e : OpenPartialHomeomorph N (V 4)) : Filter N :=
  map e.symm endI

/-- With spacelike shrinking slices: in the given coordinates even the
full spacetime metric matrix tends uniformly to zero. -/
def Contracting (gi : V 4 → Mat 4 4) : Prop :=
  (∀ p ∈ World.iCoords, Sliced (gi p)) ∧ Tendsto gi endI (𝓝 0)

/-- Both emitters go out through a common tip, given by a smoothly
embedded cylinder `[0,∞) × closed ball`; this end escapes even in
any continuous extension of the physical spacetime. -/
def Singular (g : Lor N) (M : Set N) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ e : OpenPartialHomeomorph N (V 4),
    IsChart N ∞ e ∧ World.iCoords ⊆ e.target ∧
    MapsTo e.symm World.iCoords M ∧
    Contracting (g.inChart e).mat ∧
    Escapes g M (approach e) ∧
    ∀ b, Tendsto (fun t => (γ b t).base) (𝓝[<] 0) (approach e)

/-- Obstruction in the chamber chart. -/
def Obstruction (gi : V 4 → Mat 4 4) : Prop :=
  ∀ ⦃M⦄, M ∈ endI → Escapes (Lor.ofSlice gi) M endI

def Engine (gi : V 4 → Mat 4 4) : Prop :=
  Contracting gi ∧ Obstruction gi

class Ready [Chambers] : Prop where
  ready : ∀ᶠ n in atTop, Engine (Chambers.gi n)

variable {g : Lor N} {M : Set N} {l : Filter N}

theorem Escapes.scale (h : Escapes g M l) {r : ℝ} (hr : 0 < r) :
    Escapes (g.scale r) M l := by
  intro X G U f hf ho hg
  have hf' := hf.scale r⁻¹
  rw [Lor.scale_scale, inv_mul_cancel₀ hr.ne', Lor.scale_one] at hf'
  exact h hf' ho (hg.scale (inv_pos.mpr hr))

theorem Contracting.scale {gi} (h : Contracting gi) {r : ℝ} (hr : 0 < r) :
    Contracting (r • gi) :=
  ⟨fun p hp => (h.1 p hp).smul hr, by
    have h' := h.2.const_smul r
    rw [smul_zero] at h'
    exact h'⟩

theorem Singular.scale {γ} (h : Singular g M γ) {r : ℝ} (hr : 0 < r) :
    Singular (g.scale r) M γ := by
  obtain ⟨e, he, het, hem, hc, hes, hγ⟩ := h
  refine ⟨e, he, het, hem, ?_, hes.scale hr, hγ⟩
  rw [Lor.inChart_scale]
  exact hc.scale hr

theorem iCoords_endI : World.iCoords ∈ endI :=
  mem_of_superset (mem_inf_of_right (mem_principal_self _)) Subset.rfl

open World

variable {w : Workspace}

theorem approach_of_tip (hw : w.Frame) {p} {a : Filter ℝ} (hp : w.Tip p a) :
    Tendsto p a (approach w.ic) := by
  have he : Tendsto (w.ic ∘ p) a endI :=
    tendsto_inf.mpr
      ⟨tendsto_comap_iff.mpr hp.2, tendsto_principal.mpr (hp.1.mono (fun _ h => hw.ibox.mapsTo h))⟩
  have he' : Tendsto (w.ic.symm ∘ (w.ic ∘ p)) a (approach w.ic) :=
    tendsto_map.comp he
  exact he'.congr' (hp.1.mono (fun _ h => hw.ibox.left_inv h))

variable {gi : V 4 → Mat 4 4}

theorem Engine.contracting (h : Engine gi) : Contracting gi := h.1

theorem Engine.contracting_inChart (h : Engine gi)
    (hm : BoxMatchGerm w.g w.ic iCoords gi) :
    Contracting (w.g.inChart w.ic).mat := by
  have e : EqOn (w.g.inChart w.ic).mat gi iCoords := fun p hp =>
    congrArg Cone.g (hm p hp).self_of_nhds
  exact ⟨fun p hp => by rw [e hp]; exact h.1.1 p hp, h.1.2.congr' (e.symm.eventuallyEq_of_mem iCoords_endI)⟩

theorem Engine.escapes (h : Engine gi) (hw : w.Frame)
    (hm : BoxMatchGerm w.g w.ic iCoords gi)
    {M : Set w.N} (ho : IsOpen M) (hi : w.I ⊆ M) :
    Escapes w.g M (approach w.ic) := by
  let S := w.ic.target ∩ w.ic.symm ⁻¹' M ∩
    interior {p | (w.g.inChart w.ic).cone p = (Lor.ofSlice gi).cone p}
  have hs : S ∈ endI := mem_of_superset iCoords_endI (fun p hp =>
    ⟨⟨hw.ibox.target hp, hi (hw.ibox.mapsTo_symm hp)⟩, mem_interior_iff_mem_nhds.mpr (hm p hp)⟩)
  have he : (w.g.inChart w.ic).IsoEmb w.g 0 S M w.ic.symm :=
    (w.g.isoEmb_chart_symm₁ (hw.ibox.chart.of_le (by decide))).mono
      ((w.ic.symm.isOpen_inter_preimage ho).inter isOpen_interior)
      (fun _ hp => hp.1.1) (fun _ hp => hp.1.2)
  have he' : (Lor.ofSlice gi).IsoEmb w.g 0 S M w.ic.symm :=
    he.congr_cone (fun _ hp => by have e := interior_subset hp.2; exact Eq.symm e) (fun _ _ => rfl)
  intro X G U f hf hU hg x hx
  rw [approach, map_map]
  exact h.2 hs (hf.comp he') hU hg x hx

theorem Engine.singular (h : Engine gi) (hw : w.Frame)
    (hm : BoxMatchGerm w.g w.ic iCoords gi)
    {M : Set w.N} (ho : IsOpen M) (hi : w.I ⊆ M)
    {γ : Bool → ℝ → Tangent w.N}
    (he : ∀ b, w.Tip (fun t => (γ b t).base) (𝓝[<] 0)) :
    Singular w.g M γ :=
  ⟨w.ic, hw.ibox.chart, hw.ibox.target, hw.ibox.mapsTo_symm.mono_right hi,
    h.contracting_inChart hm, h.escapes hw hm ho hi, fun b => approach_of_tip hw (he b)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip
