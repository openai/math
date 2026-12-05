module

public import OAI.DifferentialTopology.SmoothOn

/-! Construction and compatibility of local smooth retractions. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type} [TopologicalSpace X]

/-- Partial solution in the assembly of retractions. -/
structure RetractionGerm (p : X → E) (r : E → X) (x : X) : Prop where
 retractsNear : r ∘ p=ᶠ[𝓝 x] id
 smoothProjection : SmoothAt (p ∘ r) (p x)

namespace RetractionGerm
variable {p : X → E} {r s : E → X} {x : X}

lemma retractsAt (h : RetractionGerm p r x) : r (p x) = x := h.retractsNear.eq_of_nhds
lemma tendsto_retract (h : RetractionGerm p r x) (d : IsEmbedding p) : Tendsto r (𝓝 (p x)) (𝓝 x) := by
 have c := d.tendsto_nhds_iff.mpr h.smoothProjection.continuousAt.tendsto
 rwa[h.retractsAt] at c
lemma near (h:RetractionGerm p r x)(c:Continuous p):∀ᶠz in 𝓝 x, RetractionGerm p r z:=by
 filter_upwards[eventually_eventually_nhds.mpr h.retractsNear, c.continuousAt.eventually h.smoothProjection.eventually]
 using fun _ a b => ⟨a, b⟩
lemma congrNear (h:RetractionGerm p r x)(c:Continuous p)(e:s=ᶠ[𝓝 (p x)]r):RetractionGerm p s x:=by
 use (e.comp_tendsto c.continuousAt.tendsto).trans h.retractsNear
 exact h.smoothProjection.congrOfEqOnNhd (e.fun_comp _)

open Classical in
def update (p : X → E) (r s : E → X) (b : E → ℝ) (v : E) : X :=
 if b v = 0 then r v else s (interpolateWith b (p ∘ r) id v)

lemma adjust {b : E → ℝ}
    (d : IsEmbedding p) (q : RetractionGerm p r x) (n : SmoothCutoff b)
    (m : p x ∈ tsupport b → RetractionGerm p s x) : RetractionGerm p (update p r s b) x := by
 by_cases a : p x ∈ tsupport b
 · specialize m a
   let u := interpolateWith b (p ∘ r) id
   have h : SmoothAt u (p x) := n.interpolateWith_off_smoothAt q.smoothProjection id (fun _ =>.id _)
   have z: u∘p=ᶠ[𝓝 x]p:=
     q.retractsNear.mono fun _ e => by dsimp only [comp_apply, id_eq] at e; simp [u, interpolateWith, e]
   have S : RetractionGerm p (s ∘ u) x := by
     constructor
     · exact (z.fun_comp s).trans m.retractsNear
     · exact h.thenComp (z.eq_of_nhds.symm ▸ m.smoothProjection)
   apply S.congrNear d.continuous
   filter_upwards[(q.tendsto_retract d).eventually m.retractsNear] with v t
   by_cases i : b v = 0
   · simpa [update, u, i, interpolateWith] using t.symm
   exact ite_eq_right i
 apply q.congrNear d.continuous
 filter_upwards[(isClosed_tsupport _).compl_mem_nhds a] with v t using ite_eq_left (image_eq_zero_of_notMem_tsupport t)

lemma exists_retraction [CompactSpace X] [Nonempty X] (d : IsEmbedding p)
    (a :∀ x,∃ s, RetractionGerm p s x) : ∃ s,∀ x, RetractionGerm p s x := by
 choose s c using a
 have t:∀x:X, ∃b:E→ℝ,SmoothCutoff b ∧ (∀ᶠz in 𝓝 (p x), b z=1) ∧
       ∀ y, p y ∈ tsupport b → RetractionGerm p (s x) y := by
   intro x
   have o : IsOpen {y|RetractionGerm p (s x) y} :=
      isOpen_iff_mem_nhds.mpr fun _ b => (show RetractionGerm _ _ _ from b).near d.continuous
   obtain ⟨V, v, h⟩ := d.isInducing.isOpen_iff.mp o
   have P : p x ∈ V := show x ∈ p ⁻¹' V by rw[h]; exact c x
   obtain ⟨b, n, r, j⟩ := exists_smooth_cutoff (isCompact_singleton (x := p x)) (by
       rintro _ rfl; exact v.eventually_mem P)
   rw[nhdsSet_singleton] at r
   exact ⟨b, n, r, fun y t => show y ∈ {y|RetractionGerm p (s x) y} from h ▸ show y ∈ p ⁻¹' V from j _ t⟩
 choose b B r j using t
 have g(x):x∈{y|∀ᶠu in 𝓝 (p y), b x u=1}:=r x
 let A (x:X):={y|∀ᶠu in 𝓝 (p y),b x u=1}
 have l (x y) (w : y ∈ A x) : RetractionGerm p (s x) y :=
   j _ _ (subset_closure (show p y ∈ support (b x) from
      by rw[mem_support, (show b x (p y)=1 from (show ∀ᶠu in 𝓝 (p y), b x u=1 from w).self_of_nhds)]; simp))
 suffices h :∀ T : Finset X, ∃ f,∀ x ∈ T,∀ y ∈ A x, RetractionGerm p f y by
   obtain ⟨I, n⟩ := isCompact_univ.elim_finite_subcover A
     (fun x => isOpen_iff_mem_nhds.mpr <| fun y w =>
         d.continuous.continuousAt.eventually
             (eventually_eventually_nhds.mpr (show ∀ᶠu in _,_ from w)))
     (fun x _ => mem_iUnion.mpr ⟨x, g x⟩)
   obtain ⟨f, w⟩ := h I
   exact ⟨f, fun y => by obtain ⟨x, t, d⟩ := mem_iUnion₂.mp (n (mem_univ y)); exact w _ t _ d⟩
 classical
 intro T; induction T using Finset.induction with
 | empty => exact ⟨fun _ => Classical.arbitrary X, by simp⟩
 | @insert x T _ H =>
    obtain ⟨f, h⟩ := H
    use update p f (s x) (b x)
    intro z t y i
    rcases Finset.mem_insert.mp t with rfl|m
    · refine (l z y i).congrNear d.continuous ?_
      filter_upwards[show ∀ᶠu in 𝓝 (p y), b z u=1 from i] with u e
      simp [update, e, interpolateWith]
    exact adjust d (h z m y i) (B x) (j x _)
end RetractionGerm

structure SmoothChart (X : Type) [TopologicalSpace X] where
 targetSpace : Type
 [targetTopology : TopologicalSpace targetSpace]
 [targetRetract : @SmoothRetract targetSpace targetTopology]
 chart : @OpenPartialHomeomorph X targetSpace _ targetTopology

attribute [instance] SmoothChart.targetTopology SmoothChart.targetRetract

namespace SmoothChart

variable (a b : SmoothChart X)

abbrev domain : Set X := a.chart.source
abbrev chartMap : X → a.targetSpace := a.chart
abbrev inverseChart : a.targetSpace → X := a.chart.symm

def Compatible :=∀ x ∈ a.domain ∩ b.domain, SmoothAt (b.chartMap ∘ a.inverseChart) (a.chartMap x)

def IsSmooth [SmoothRetract X] :=∀ x ∈ a.domain, InverseGerms a.chartMap a.inverseChart x

lemma compatible_self (a : SmoothChart X) : Compatible a a :=
 fun _ m => (SmoothAt.id _).congrOfEqOnNhd (a.chart.symm.eventually_left_inverse (a.chart.map_source m.1))

lemma Compatible.inverseGerms {a b : SmoothChart X}
    (h : Compatible a b) (k : Compatible b a)
    {x : X} (m : x ∈ a.domain ∩ b.domain) :
    InverseGerms (b.chartMap ∘ a.inverseChart) (a.chartMap ∘ b.inverseChart) (a.chartMap x) := by
 let d := a.chart.symm.trans b.chart

 have e : a.inverseChart (a.chartMap x) = x := a.chart.left_inv m.1
 have u : a.chartMap x ∈ d.source := ⟨a.chart.map_source m.1, show a.inverseChart (a.chartMap x) ∈ b.domain by rw[e]; exact m.2⟩
 exact ⟨⟨h x m, by rw[comp_apply, e]; exact k _ ⟨m.2, m.1⟩, d.eventually_left_inverse u⟩,
      d.symm.eventually_left_inverse (d.map_source u)⟩

/-- The embedding specifications before imposing a SmoothRetract on X. -/
structure ImmersionChart (p : X → E) (a : SmoothChart X) (x : X) : Prop where
 smoothInChart : SmoothAt (p ∘ a.inverseChart) (a.chartMap x)
 hasLocalInverse : ∃q:E→a.targetSpace, SmoothAt q (p x) ∧ q∘p=ᶠ[𝓝 x] a.chartMap

lemma ImmersionChart.exists_retractionGerm {a : SmoothChart X} {p : X → E} {x : X}
    (m : x ∈ a.domain)
    (h : ImmersionChart p a x) : ∃ g, RetractionGerm p g x := by
 obtain ⟨q, d, t⟩ := h.hasLocalInverse
 refine ⟨a.inverseChart ∘ q, (t.fun_comp _).trans (a.chart.eventually_left_inverse m), d.thenComp (g := p ∘ a.inverseChart) ?_⟩
 rw[show q (p x) = a.chartMap x from t.eq_of_nhds]
 exact h.smoothInChart

/-- Realize given embedding. -/
theorem exists_retract_of_compatible_embedding [CompactSpace X] (A : Set (SmoothChart X))
    (h :∀ x : X,∃ a ∈ A, x ∈ a.domain)
    {p : X → E}
    (d : IsEmbedding p)
    (u :∀ a ∈ A,∀ x ∈ a.domain, ImmersionChart p a x) :
    ∃ _g : SmoothRetract X, ∀ a ∈ A, IsSmooth a := by
 choose r s using fun _h : Nonempty X => RetractionGerm.exists_retraction d fun x =>
    let ⟨a, k, w⟩ := h x
    (u a k x w).exists_retractionGerm w
 let G : SmoothRetract X := {
    Ambient := E
    embed := p
    retract := fun [_] => r ‹_›
    retract_embed := fun x => (s ⟨x⟩ x).retractsAt
    isEmbedding := d
    smoothProjection := fun x => smoothAt_iff.1 (s ⟨x⟩ x).smoothProjection }
 refine ⟨G, fun a k x j =>?_⟩
 let := G
 obtain ⟨q, f, l⟩ := (u a k x j).hasLocalInverse
 exact ⟨⟨SmoothAt.congrOfEqOnNhd ((SmoothAt.smooth_embed x).thenComp f) l.symm, SmoothAt.of_embed (u a k x j).smoothInChart,
     a.chart.eventually_left_inverse j⟩,
     a.chart.symm.eventually_left_inverse (a.chart.map_source j)⟩

end SmoothChart
end DifferentialTopology

end

end

end OAI
