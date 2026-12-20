module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.ConnectedComponents.Connected
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.RatComp

/-!
# Relative neutral locus

Given a pointed separated finite-type smooth scheme with fibers connected
outside finitely many closed points of the base, keep the connected
components in each fiber meeting the section. This gives an open with
geometrically connected fibers, receiving all pointed maps from schemes
with connected fibers.
-/

@[expose] public noncomputable section

open CategoryTheory hiding IsConnected IsPreconnected
open _root_.AlgebraicGeometry Topology

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X : SFT S}

def neutral (e : base S ⟶ X) : Set X.X :=
  {x | x ∈ connectedComponentIn (X.π ⁻¹' {X.π x}) (e.hom (X.π x))}

def NearlyConnected (X : SFT S) : Prop :=
  ∃ s : Set S, s.Finite ∧ (∀ z ∈ s, IsClosed {z}) ∧
    ∀ z ∉ s, IsPreconnected (X.π ⁻¹' {z})

private lemma at_base (e : base S ⟶ X) (z : S) :
    X.π (e.hom z) = z :=
  congrArg (fun f : (base S).X ⟶ S => f z) e.over

lemma section_neutral (e : base S ⟶ X) (z : S) : e.hom z ∈ neutral e := by
  simp only [neutral, Set.mem_ofPred_eq]
  rw [at_base]
  exact mem_connectedComponentIn (at_base e z)


section
open ConnectedComponents TopologicalSpace

variable {A : Type*} [TopologicalSpace A] [NoetherianSpace A]

private theorem component_open (x : A) : IsOpen (connectedComponent x) := by
  have := OAI.AlgebraicGeometry.FunctionFieldBSD.Components.discrete_cc A
  rw [← connectedComponents_preimage_singleton]
  exact (isOpen_discrete _).preimage continuous_coe

private lemma closed_diff {F : Set A} (h : IsClosed F) {x} (hx : x ∈ F) :
    IsClosed (F \ connectedComponentIn F x) := by
  have hc := h.isClosedEmbedding_subtypeVal.isClosedMap _
    (component_open (⟨x, hx⟩ : F)).isClosed_compl
  rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective,
    Subtype.range_coe] at hc
  rwa [connectedComponentIn_eq_image hx]

end

theorem neutral_over (e : base S ⟶ X) (z : S) :
    neutral e ∩ X.π ⁻¹' {z} = connectedComponentIn (X.π ⁻¹' {z}) (e.hom z) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨hx, rfl⟩; exact hx, fun hx => by
    have eq : X.π x = z := connectedComponentIn_subset (X.π ⁻¹' {z}) _ hx
    subst z
    exact ⟨hx,rfl⟩⟩

lemma neutral_all (e : base S ⟶ X) {z : S} (h : IsPreconnected (X.π ⁻¹' {z})) :
    X.π ⁻¹' {z} ⊆ neutral e := by
  rw [← Set.inter_eq_right, neutral_over]
  exact h.connectedComponentIn (at_base e z)

theorem neutral_open [IsNoetherian S] (h : X.NearlyConnected) (e : base S ⟶ X) :
    IsOpen (neutral e) := by
  obtain ⟨s, hs, hc, he⟩ := h
  rw [← isClosed_compl_iff]
  have eq : (neutral e)ᶜ = ⋃ z ∈ s, X.π ⁻¹' {z} \ neutral e := by
    ext x
    simp
    exact fun hx => not_not.mp fun hz => hx (neutral_all e (he _ hz) rfl)
  rw [eq]
  refine hs.isClosed_biUnion (fun z hz => ?_)
  have diff (A B : Set X.X) : A \ B = A \ (B ∩ A) := by ext; simp
  rw [diff, neutral_over]
  exact closed_diff ((hc z hz).preimage X.π.continuous) (at_base e z)

lemma maps_neutral (e : base S ⟶ X)
    {T : Scheme.{0}} {Y : SFT T} [GeometricallyConnected Y.π]
    (e' : base T ⟶ Y)
    (j : T ⟶ S) (g : Y.X ⟶ X.X) (over : g ≫ X.π = Y.π ≫ j)
    (pres : e'.hom ≫ g = j ≫ e.hom) :
    Set.range g ⊆ neutral e := by
  have o y : X.π (g y) = j (Y.π y) :=
    congrArg (fun k : Y.X ⟶ S => k y) over
  rintro _ ⟨y,rfl⟩
  simp only [neutral, Set.mem_ofPred_eq, o]
  apply ((Y.π.isConnected_preimage_singleton (Y.π y)).isPreconnected.image g
    g.continuous.continuousOn).subset_connectedComponentIn _ _ ⟨y,rfl,rfl⟩
  · exact ⟨_, at_base e' _, congrArg (fun k : (base T).X ⟶ X.X => k (Y.π y)) pres⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (o z).trans (congrArg j hz)

lemma range_neutral (e : base S ⟶ X)
    {Y : SFT S} [GeometricallyConnected Y.π] (e' : base S ⟶ Y)
    (g : Y ⟶ X) (pres : e' ≫ g = e) :
    Set.range g.hom ⊆ neutral e :=
  maps_neutral e e' (𝟙 _) _ (by simp) ((congrArg Hom.hom pres).trans (Category.id_comp _).symm)

theorem exists_neutral [Smooth X.π] [IsNoetherian S] (e : base S ⟶ X) (h : X.NearlyConnected) :
    ∃ (Y : SFT S) (i : Y ⟶ X) (z : base S ⟶ Y), IsOpenImmersion i.hom ∧
      Set.range i.hom = neutral e ∧ z ≫ i = e ∧ Smooth Y.π ∧ GeometricallyConnected Y.π := by
  let U : X.X.Opens := ⟨_,neutral_open h e⟩
  let Y := X.openSub U
  let i : Y ⟶ X := X.openImm U
  have : IsOpenImmersion i.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have r : Set.range i.hom = neutral e := U.range_ι
  obtain ⟨z,hz⟩ := Hom.exists_lift_open (j := i) e (r ▸ by rintro _ ⟨_,rfl⟩; exact section_neutral ..)
  have sm : Smooth Y.π := i.smooth_π
  refine ⟨Y,i,z,inferInstance,r,hz,sm,
    Scheme.Hom.geom_conn_of_fibers _ z.hom z.over (fun y => ⟨⟨_,at_base z y⟩,?_⟩)⟩
  rw [← i.hom.isOpenEmbedding.isInducing.isPreconnected_image, ← i.over]
  change IsPreconnected (i.hom '' (i.hom ⁻¹' (X.π ⁻¹' {y})))
  rw [Set.image_preimage_eq_inter_range, r, Set.inter_comm, neutral_over]
  exact isPreconnected_connectedComponentIn

end AlgebraicGeometry.SFT
