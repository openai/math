module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealApproximation
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Zariski density even locally around a real point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G : QGrp} {S : Subgroup G}

lemma mist_persist (c : IsPreconnected (SetLike.coe S)) {Z : Set G} (z : ZClosed Z)
    (x : S) (p : ∀ᶠ y in 𝓝 x, y.val ∈ Z) :
    SetLike.coe S ⊆ Z := by
  let D := {A : Set G // ZClosed A ∧ A ⊆ Z ∧ (∀ᶠ y in 𝓝 x, y.val ∈ A)}
  have : Nonempty D := ⟨Z,z,subset_rfl,p⟩
  obtain ⟨⟨A,a,l,n⟩,m⟩ := exists_minimal_zClosed (fun d : D => d.property.1)
  have inv : ∀ᶠ g in 𝓝 (1 : S), MapsTo (fun b => g.val * b) A A := by
    have t : Tendsto (fun g => g * x) (𝓝 1) (𝓝 x) := by
      simpa using (continuous_mul_const x).tendsto 1
    filter_upwards [t.eventually (eventually_eventually_nhds.mpr n)] with g ng
    let f (b : G) := g.val * b
    have h : ∀ᶠ y in 𝓝 x, y.val ∈ A ∩ f ⁻¹' A :=
      n.and (((continuous_const_mul g).tendsto x).eventually ng)
    have mn := m ⟨_,a.inter (a.preimage (regular_const.mul regular_id)),
      inter_subset_left.trans l,h⟩ inter_subset_left
    exact fun b hb => (mn hb).2
  have cl : IsClopen ((fun y : S => y.val) ⁻¹' A) := by
    refine ⟨a.isClosed_euclidean.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
    have t : Tendsto (fun b => b * y⁻¹) (𝓝 y) (𝓝 1) := by
      simpa using (continuous_mul_const y⁻¹).tendsto y
    filter_upwards [t.eventually inv] with b hb
    have : ((b * y⁻¹)*y).val ∈ A := hb hy
    rwa [inv_mul_cancel_right] at this
  have : PreconnectedSpace S := Subtype.preconnectedSpace c
  intro b hb
  have hx : x ∈ (fun y : S => y.val) ⁻¹' A := n.self_of_nhds
  have h : (⟨b,hb⟩ : S) ∈ connectedComponent x := by simp
  exact l (cl.connectedComponent_subset hx h)

lemma freq_rat (hc : G.Conn) {x : G} (hx : x ∈ warm (G.pts ℝ))
    {U : Set G} (hu : ZOpen U) (hn : U.Nonempty) :
    ∃ᶠ y in 𝓝 x, y ∈ G.pts ℚ ∧ y ∈ U := by
  intro h
  let S := warm (G.pts ℝ)
  have h' : SetLike.coe S ⊆ Uᶜ := by
    apply mist_persist (connected_warm _).isPreconnected hu.compl ⟨x,hx⟩
    filter_upwards [(continuous_subtype_val.tendsto (⟨x,hx⟩ : S)).eventually
      (eventually_eventually_nhds.mpr h)] with y hy
    intro yu
    exact (mem_closure_iff_frequently.mp (G.mist_warm y.property))
      ((hy.and (hu.isOpen_euclidean.eventually_mem yu)).mono fun _ p q => p.1 ⟨q,p.2⟩)
  have d : zClosure (SetLike.coe S) = univ := G.steam_clear.heated.dense hc G.span_clear
  have l := zClosure_minimal h' hu.compl
  rw [d] at l
  obtain ⟨y,hy⟩ := hn
  exact l (mem_univ y) hy
