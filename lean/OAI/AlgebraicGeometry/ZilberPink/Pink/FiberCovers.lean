module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
public import OAI.AlgebraicGeometry.ZilberPink.AG.HolDim

/-!
# Holomorphic covers for seat fibers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology AG Analytic Module

attribute [local instance 100] LieRing.ofAssociativeRing

def Dress (E : Type) [TopologicalSpace E] [Plots E]
    {X : Type} [TopologicalSpace X] [Plots X] (S : Set X) :=
  ∀ x ∈ S, ∃ (U : Set E) (f : E → X), IsOpen U ∧
    (∀ z ∈ U, HolAt f z) ∧ InjOn f U ∧ MapsTo f U S ∧
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ f '' U

lemma Dress.dim {E : Type} [normE : NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedSpace ℝ E] [Plots E] [IsHolModel E]
    {X : Type} [TopologicalSpace X] [Plots X] [SecondCountableTopology X]
    {Y : Type} [Var Y] {A : Set Y} {p : X → Y}
    {ι : Type} [Countable ι] {S : ι → Set X}
    (h : ∀ i, Dress E (S i)) (k : ZK A) (n : A.Nonempty)
    (a : ∀ x, HolAt p x) (b : ∀ y, (p ⁻¹' {y}).Countable)
    (e : A = ⋃ i, p '' S i) :
    dimZ A = finrank ℂ E := by
  choose U f o r inj m v using fun (i) (x : S i) => h i x.val x.property
  have g (i) (x : S i) : ∀ᶠ y in 𝓝 x, y.val ∈ f i x '' (U i x) := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (v i x)]
    exact fun y hy => hy y.property
  choose t c q using fun i => countable_cover_nhds (g i)
  have hc (i) := (c i).to_subtype
  refine dimZ_hol_cover k n (fun j : Σ i, t i => U j.1 j.2.val) (fun j => p ∘ f j.1 j.2.val)
    (fun _ => o ..) (fun _ _ hz => (a _).comp (r _ _ _ hz)) ?_ ?_
  · rintro ⟨i,x⟩ y
    exact MapsTo.countable_of_injOn (fun _ hz => hz.2)
      ((inj i x.val).mono (fun _ hz => hz.1)) (b y)
  rw [e]
  refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion_subset ?_)
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,z,hz,h⟩ := mem_iUnion₂.mp ((q i).ge (mem_univ (⟨y,hy⟩ : S i)))
    exact mem_iUnion.mpr ⟨⟨i,x,hx⟩,z,hz,congrArg p h⟩
  · rintro ⟨i,x⟩ _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨i,_,m i x.val hz,rfl⟩

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

namespace PointedDomain
variable {m n : PointedDomain}

lemma act_injective {g : m.P} (h : g ∈ m.moves) : Function.Injective (m.act g) :=
  MulAction.injective (⟨g,h⟩ : m.moves)

/-- Dress criterion via a single translated chart. -/
lemma dress {x : m.dom} (v : ComplexChart x) (L : Submodule ℂ (black x))
    {S : Set m.dom}
    (e : ∀ g ∈ m.moves, m.act g x ∈ S →
      ∀ᶠ p in 𝓝 0, m.act g (v.chart p) ∈ S ↔ p ∈ L) :
    Dress L S := by
  intro z hz
  obtain ⟨g,w,rfl⟩ := warm_transitive x z
  have h := m.warm_moves w
  obtain ⟨U,s,o,a⟩ := mem_nhds_iff.mp ((v.chart.open_source.eventually_mem v.valid).and (e g h hz))
  refine ⟨Subtype.val ⁻¹' U, fun p => m.act g (v.chart p.val),
    o.preimage continuous_subtype_val, fun p hp =>
      (m.hol_act ..).comp ((v.chart.regAt (s hp).1).comp regAt_subtype_val),
    fun _ hp _ hq r => Subtype.ext (v.chart.injOn (s hp).1 (s hq).1 (act_injective h r)),
    fun p hp => (s hp).2.mpr p.property,?_⟩
  have := m.continuous_act
  have l : Filter.map (m.act g) (𝓝 x) = 𝓝 (m.act g x) :=
    (Homeomorph.smul (⟨g,h⟩ : m.moves)).map_nhds_eq x
  rw [← l, ← v.nhds,eventually_map,eventually_map]
  filter_upwards [o.eventually_mem a] with p hp q
  exact ⟨⟨p,(s hp).2.mp q⟩,hp,rfl⟩

lemma Hom.dress (f : m.Hom n) (x : m.dom) {U : Set m.dom} (o : IsOpen U)
    (y : n.dom) :
    Dress (LinearMap.ker (f.ray x)) (U ∩ f.onDom ⁻¹' {y}) := by
  obtain ⟨v⟩ := face_exists x
  apply PointedDomain.dress v
  rintro g h ⟨u,rfl⟩
  filter_upwards [f.fiber v, ((m.hol_act ..).continuousAt.tendsto.comp v.tendsto).eventually
    (o.eventually_mem u)] with p e hp
  rw [Function.comp_apply] at hp
  rw [mem_inter_iff, and_iff_right hp, mem_preimage, mem_singleton_iff,
    f.act h, f.act h, (act_injective (f.moves h)).eq_iff]
  exact e
