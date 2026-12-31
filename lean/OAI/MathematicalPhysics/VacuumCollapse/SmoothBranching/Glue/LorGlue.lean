module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRestrict

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false
open Set Function TopologicalSpace
open scoped ContDiff Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-- Glue time-oriented metrics along an atlas of isometries. -/
public theorem lor {U : Type} [TopologicalSpace U] [SecondCountableTopology U] [T2Space U]
    {I : Type*} {M : I → Mfd 4} {k : ℕ∞ω} (G : Glue U (k + 1) M) (g : ∀ i, Lor (M i))
    (compat : ∀ i j,
      let d := (G.e i).trans (G.e j).symm
      (g i).IsoEmb (g j) k d.source d.target d) :
    ∃ h : Lor G.mfd,
      ∀ i, (g i).IsoEmb h k (G.e i).source (G.e i).target (G.e i) := by
  let t i := (G.e i).target
  let f i := (G.e i).symm
  let p i := (g i).pullback G.mfd (f i)
  have hp i : (p i).LocalIso (g i) k (t i) (G.e i).source (f i) := by
    refine Lor.localIso_pullback (f i).open_source (f i).mapsTo (G.cdOn_symm i) ?_
    intro x hx
    apply Matrix.det_ne_zero_of_left_inverse (B := jac (M i) G.mfd (G.e i) (f i x))
    have eq : G.e i ∘ f i =ᶠ[𝓝 x] id :=
      ((f i).open_source.eventually_mem hx).mono fun _ => (f i).left_inv
    rw [← jac_comp _ ((G.cdAt i ((f i).map_source hx)).of_le G.one_le)
      ((G.cdAt_symm i hx).of_le G.one_le), jac_congr eq, jac_id]
  have agree i j : EqOn (p j).cone (p i).cone (t i ∩ t j) := by
    let d := (G.e i).trans (f j)
    have mo : MapsTo (f i) (t i ∩ t j) d.source :=
      fun _ hx => ⟨(f i).map_source hx.1, show _ ∈ t j from ((f i).left_inv hx.1).symm ▸ hx.2⟩
    have eq : EqOn (f j) (d ∘ f i) (t i ∩ t j) :=
      fun _ hx => congrArg (f j) ((f i).left_inv hx.1).symm
    have hi := (hp i).mono ((hp i).isOpen.inter (hp j).isOpen) inter_subset_left mo
    have hj := ((compat i j).toLocalIso.comp hi).congr eq
    exact fun _ hx => hj.cone _ hx
  refine ⟨⟨fun x => (p (G.idx x)).cone x⟩, fun i => ?_⟩
  refine Lor.LocalIso.symm (M := G.mfd) (N := M i) (e := f i)
    ((hp i).congr_cone ?_ (fun _ _ => rfl))
  exact fun x hx => agree i (G.idx x) ⟨hx, (G.cover x).choose_spec⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
