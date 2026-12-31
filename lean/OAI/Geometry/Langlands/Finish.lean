module

public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

/-! Emetric completion -/

@[expose] public section
noncomputable section

open UniformSpace Filter Topology
open scoped ENNReal Uniformity
namespace OAI.Geometry.Langlands

/-- The completion, equipped with an edistance. -/
def Finish (X : Type*) [EMetricSpace X] := Completion X

namespace Finish

variable {X Y Z : Type*} [EMetricSpace X] [EMetricSpace Y]

instance : UniformSpace (Finish X) := inferInstanceAs (UniformSpace (Completion X))
instance : CompleteSpace (Finish X) := inferInstanceAs (CompleteSpace (Completion X))
instance : T2Space (Finish X) := inferInstanceAs (T2Space (Completion X))

def mk (x : X) : Finish X := (x : Completion X)

@[elab_as_elim]
theorem ind {p : Finish X → Prop} (x : Finish X) (cl : IsClosed {x | p x}) (mk : ∀ x, p (mk x)) :
    p x := Completion.induction_on x cl mk

@[elab_as_elim]
theorem ind₂ {p : Finish X → Finish Y → Prop} (x : Finish X) (y : Finish Y)
    (cl : IsClosed {x : Finish X × Finish Y | p x.1 x.2}) (mk : ∀ x y, p (mk x) (mk y)) :
    p x y := Completion.induction_on₂ x y cl mk

@[elab_as_elim]
theorem ind₃ [EMetricSpace Z] {p : Finish X → Finish Y → Finish Z → Prop}
    (x : Finish X) (y : Finish Y) (z : Finish Z)
    (cl : IsClosed {x : Finish X × Finish Y × Finish Z | p x.1 x.2.1 x.2.2}) (mk : ∀ x y z, p (mk x) (mk y) (mk z)) :
    p x y z := Completion.induction_on₃ x y z cl mk

local instance : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1

private theorem uniform_edist : UniformContinuous₂ (edist : X → X → ℝ≥0∞) := by
  intro s hs
  let bad : Set (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) :=
    {p | p.2.1 ≤ p.1 + p.2.2 + p.1 ∧ p.2.2 ≤ p.1 + p.2.1 + p.1 ∧ p.2 ∉ interior s}
  have closed : IsClosed bad := by
    unfold bad
    rw [Set.ofPred_and, Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isOpen_interior.isClosed_compl.preimage continuous_snd))
  have hzero : 0 ∉ Prod.fst '' bad := by
    rintro ⟨⟨δ, a, b⟩, ⟨ha, hb, hs'⟩, (rfl : δ = 0)⟩
    simp at ha hb
    obtain rfl := ha.antisymm hb
    exact hs' (refl_mem_uniformity (interior_mem_uniformity hs))
  obtain ⟨δ,hδ,h⟩ := ENNReal.nhds_zero_basis.mem_iff.mp
    ((closed.isCompact.image continuous_fst).isClosed.isOpen_compl.mem_nhds hzero)
  rw [mem_map]
  refine mem_uniformity_edist.mpr ⟨δ,hδ, ?_⟩
  intro a b hab
  change (edist a.1 a.2, edist b.1 b.2) ∈ s
  refine interior_subset (by_contra fun hn ↦ h hab
    ⟨⟨_, _, _⟩, ⟨?_,?_,hn⟩, rfl⟩)
  · refine (edist_triangle4 a.1 b.1 b.2 a.2).trans ?_
    exact add_le_add (add_le_add le_sup_left le_rfl)
      ((edist_comm _ _).le.trans le_sup_right)
  · refine (edist_triangle4 b.1 a.1 a.2 b.2).trans ?_
    exact add_le_add (add_le_add ((edist_comm _ _).le.trans le_sup_left) le_rfl) le_sup_right

instance : EDist (Finish X) := ⟨Completion.extension₂ edist⟩

@[simp] theorem edist_mk (x y : X) : edist (mk x) (mk y) = edist x y :=
  Completion.extension₂_coe_coe uniform_edist x y

@[local fun_prop] private theorem cont {Z : Type*} [TopologicalSpace Z] {f g : Z → Finish X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ edist (f x) (g x)) :=
  (Completion.uniformContinuous_extension₂ (edist : X → X → _)).continuous.comp (hf.prodMk hg)

private theorem uni :
    𝓤 (Finish X) = ⨅ ε > 0, 𝓟 {p | edist p.1 p.2 < ε} := by
  have eq : Filter.comap (fun p : X × X ↦ (mk p.1, mk p.2)) (𝓤 (Finish X)) = 𝓤 X :=
    Completion.comap_coe_eq_uniformity X
  apply le_antisymm
  · refine le_iInf₂ fun ε hε ↦ le_principal_iff.mpr ?_
    obtain ⟨δ,hδ,h⟩ := exists_between hε
    have : {p | edist p.1 p.2 < δ} ∈ 𝓤 X := mem_uniformity_edist.mpr ⟨δ,hδ,fun _ ↦ ‹_›⟩
    rw [← eq] at this
    obtain ⟨s,hs,hss⟩ := this
    refine mem_of_superset (interior_mem_uniformity hs) ?_
    rintro ⟨x,y⟩ hxy
    have : edist x y ≤ δ ∨ (x,y) ∉ interior s := by
      clear hxy
      refine ind₂ x y ?_ ?_
      · rw [Set.ofPred_or]
        exact (isClosed_le (by fun_prop) continuous_const).union isOpen_interior.isClosed_compl
      · intro a b
        rw [edist_mk]
        exact or_iff_not_imp_right.mpr (fun hab ↦
          le_of_lt (@hss (a,b) ((show (_,_) ∈ s from interior_subset (not_not.mp hab)))))
    exact (this.resolve_right (not_not.mpr hxy)).trans_lt h
  · intro s hs
    obtain ⟨t,ht,hc,hts⟩ := mem_uniformity_isClosed hs
    have : {p | (mk p.1, mk p.2) ∈ t} ∈ 𝓤 X := by rw [← eq]; exact ⟨t,ht,le_rfl⟩
    obtain ⟨ε,hε,H⟩ := mem_uniformity_edist.mp this
    refine mem_iInf_of_mem ε (mem_iInf_of_mem hε (mem_principal.mpr ?_))
    rintro ⟨x,y⟩ (hxy : edist x y < ε)
    have : ε ≤ edist x y ∨ (x,y) ∈ t := by
      clear hxy
      refine ind₂ x y ?_ ?_
      · rw [Set.ofPred_or]
        exact (isClosed_le continuous_const (by fun_prop)).union hc
      · intro a b
        rw [edist_mk]
        exact or_iff_not_imp_left.mpr (fun h ↦ H (not_le.mp h))
    exact hts (this.resolve_left hxy.not_ge)

instance : EMetricSpace (Finish X) :=
  @EMetricSpace.ofT0PseudoEMetricSpace _ {
    edist_self x := by
      refine ind x (isClosed_eq (by fun_prop) continuous_const) ?_
      simp
    edist_comm x y := by
      refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      simpa using (edist_comm (α := X))
    edist_triangle x y z := by
      refine ind₃ x y z (isClosed_le (by fun_prop) (by fun_prop)) ?_
      simpa using (edist_triangle (α := X))
    toUniformSpace := inferInstance
    uniformity_edist := by exact uni } _

theorem isometry_mk : Isometry (mk : X → Finish X) := edist_mk

theorem denseRange_mk : DenseRange (mk : X → Finish X) := Completion.denseRange_coe

def extend [UniformSpace Z] (f : X → Z) : Finish X → Z :=
  Completion.extension f

theorem extend_uniform [UniformSpace Z] [CompleteSpace Z] (f : X → Z) :
    UniformContinuous (extend f) := Completion.uniformContinuous_extension

theorem extend_mk [UniformSpace Z] [T0Space Z] {f : X → Z} (hf : UniformContinuous f) (x : X) :
    extend f (mk x) = f x := Completion.extension_coe hf x

def extend₂ [UniformSpace Z] (f : X → Y → Z) : Finish X → Finish Y → Z :=
  Completion.extension₂ f

theorem extend₂_uniform [UniformSpace Z] [CompleteSpace Z] (f : X → Y → Z) :
    UniformContinuous₂ (extend₂ f) := Completion.uniformContinuous_extension₂ f

theorem extend₂_mk [UniformSpace Z] [T0Space Z] {f : X → Y → Z} (hf : UniformContinuous₂ f)
    (x : X) (y : Y) : extend₂ f (mk x) (mk y) = f x y := Completion.extension₂_coe_coe hf x y

def map (f : X → Y) := extend (fun x ↦ mk (f x))

theorem map_mk {f : X → Y} (hf : UniformContinuous f) (x : X) :
    map f (mk x) = mk (f x) := extend_mk (isometry_mk.uniformContinuous.comp hf) x

def map₂ [EMetricSpace Z] (f : X → Y → Z) := extend₂ (fun x y ↦ mk (f x y))

theorem map₂_mk [EMetricSpace Z] {f : X → Y → Z} (hf : UniformContinuous₂ f) (x : X) (y : Y) :
    map₂ f (mk x) (mk y) = mk (f x y) :=
  extend₂_mk (f := fun x y ↦ mk (f x y)) (isometry_mk.uniformContinuous.comp hf) x y

@[fun_prop] theorem continuous_map (f : X → Y) : Continuous (map f) :=
  (extend_uniform _).continuous

@[fun_prop] theorem continuous_map₂ [EMetricSpace Z] (f : X → Y → Z) {W : Type*}
    [TopologicalSpace W] {g : W → Finish X} {h : W → Finish Y} (hg : Continuous g)
    (hh : Continuous h) : Continuous (fun x ↦ map₂ f (g x) (h x)) :=
  (extend₂_uniform (fun x y ↦ mk (f x y))).continuous.comp (hg.prodMk hh)

end Finish
end OAI.Geometry.Langlands
