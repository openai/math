module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.LorGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology

/-!
# Combining a pair of tabs

Lift a topological gluing when transition is by a `Copy`.
Also a shortcut for gluing open pieces when the transition has
relatively closed graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {X Y : Tab} {k : ℕ∞ω}

namespace Tab

variable {p : OpenPartialHomeomorph X.N Y.N}

public lemma Copy.subset (hp : X.Copy Y k p) {q : OpenPartialHomeomorph X.N Y.N}
    (sub : ∀ ⦃x⦄, x ∈ q.source → x ∈ p.source ∧ q x = p x) : X.Copy Y k q := by
  have iso := (hp.iso.restrict q.open_source (fun _ hx => (sub hx).1)).congr
    (fun _ hx => (sub hx).2)
  exact ⟨iso.maps (fun _ hx => q.map_source hx), fun x hx =>
    (congrArg _ (sub hx).2).trans (hp.omega x (sub hx).1)⟩

/-- Atlas and fields on the result of gluing a pair of tabs. -/
public lemma combine {T : Type} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    {f : OpenPartialHomeomorph X.N T} {j : OpenPartialHomeomorph Y.N T}
    (rx : Reg X.N (k+1)) (ry : Reg Y.N (k+1))
    (hp : X.Copy Y k (f.trans j.symm)) (cover : ∀ z, z ∈ f.target ∨ z ∈ j.target) :
    ∃ (M : Bool → Mfd 4) (G : Glue T (k+1) M), ∃ g Ω,
      X.Copy ⟨G.mfd, g, Ω⟩ k f ∧ Y.Copy ⟨G.mfd, g, Ω⟩ k j := by
  let A : Bool → Tab := Bool.rec X Y
  let e : ∀ i, OpenPartialHomeomorph (A i).N T := Bool.rec f j
  have all (z) : ∃ i, z ∈ (e i).target :=
    (cover z).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

  have self (X : Tab) (f : OpenPartialHomeomorph X.N T) (rx : Reg X.N (k+1)) :
      X.Copy X k (f.trans f.symm) :=
    (copy_refl rx).subset (fun _ hx => ⟨trivial, f.left_inv hx.1⟩)
  have cp : ∀ i j, (A i).Copy (A j) k ((e i).trans (e j).symm) :=
    Bool.rec (Bool.rec (self _ _ rx) hp) (Bool.rec hp.symm (self _ _ ry))
  let G : Glue T (k+1) (fun i => (A i).N) :=
    ⟨e, all, le_add_self, fun i j => (cp i j).iso.cd⟩
  obtain ⟨g, hg⟩ := G.lor (fun i => (A i).h) (fun i j => (cp i j).iso)
  choose idx hi using fun z => all z
  let Ω : T → ℝ := fun z => (A (idx z)).Ω ((e (idx z)).symm z)
  have copy (i) : (A i).Copy ⟨G.mfd, g, Ω⟩ k (e i) :=
    ⟨hg i, fun x hx => (cp i _).omega x ⟨hx, hi (e i x)⟩⟩
  exact ⟨_, G, g, Ω, copy false, copy true⟩

end Tab

/-- Glue open sets in two Tabs, via a `Copy` whose graph is relatively closed
in their product (no assumption on behavior outside that product). -/
public lemma glue_pair (rX : Reg X.N (k+1)) (rY : Reg Y.N (k+1))
    {U : Set X.N} {V : Set Y.N} (hu : IsOpen U) (hv : IsOpen V)
    (nu : U.Nonempty) (nv : V.Nonempty)
    {e : OpenPartialHomeomorph X.N Y.N} (he : X.Copy Y k e)
    (closed : ∀ x ∈ U, ∀ y ∈ V, ¬(x ∈ e.source ∧ e x = y) →
      ∀ᶠ z in 𝓝 (x, y), ¬(z.1 ∈ e.source ∧ e z.1 = z.2)) :
    ∃ (Z : Tab) (a : OpenPartialHomeomorph X.N Z.N) (b : OpenPartialHomeomorph Y.N Z.N),
      Reg Z.N (k+1) ∧ X.Copy Z k a ∧ Y.Copy Z k b ∧
      a.source = U ∧ b.source = V ∧
      (∀ x ∈ U, ∀ y ∈ V, a x = b y ↔ x ∈ e.source ∧ e x = y) ∧
      ∀ p, p ∈ a.target ∨ p ∈ b.target := by
  obtain ⟨T, _, sc, t2, a, b, au, bv, h, cover, -⟩ :=
    realize_collar (e := e) hu hv nu nv Subset.rfl
      (fun _ h => by rw [e.open_source.interior_eq]; exact h.1.2)
      closed

  have cp : X.Copy Y k (a.trans b.symm) := by
    apply he.subset
    intro x hx
    have hg := (h x (au ▸ hx.1) _ (bv ▸ b.map_target hx.2)).mp (b.right_inv hx.2).symm
    exact ⟨hg.1, hg.2.symm⟩
  obtain ⟨_, G, g, Ω, left, right⟩ := Tab.combine rX rY cp cover
  exact ⟨⟨G.mfd, g, Ω⟩, a, b, G.reg, left, right, au, bv, h, cover⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
