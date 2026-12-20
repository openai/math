module
public import OAI.NumberTheory.BSD.AG.Rel.Rational
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import Mathlib.Topology.Irreducible

/-!
# Irreducibility from rational density

We give a simple argument for irreducibility of a product with dense
rational points.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

variable {K : Type} [Field K] [Over K X] [Over K Y]
local notation "𝕜" => LR.of K

namespace IsProd

variable {P : Space} [Over K P] {f : Hom P X} {g : Hom P Y}

/-- Slice a product at a rational point of `X`. This slice covers all
points projecting to that particular rational point. -/
private theorem slice (e : IsProd K f g) {x : Point X} (hr : x ∈ rational K X) :
    ∃ h : Hom Y P, g.comp h = Hom.id Y ∧
      ∀ p, f.point p = x → h.point (g.point p) = p := by
  obtain ⟨x,hx,rfl⟩ := mem_rational.mp hr
  have hx' : (base K X).comp (test x) = Hom.id _ := by
    apply test_ext (R := 𝕜)
    rw [Hom.comp_apply,test_id,hx]
    rfl
  obtain ⟨h,hf,hg⟩ := e.cart.exists_lift ((test x).comp (base K Y)) (Hom.id Y)
    (by rw [← Hom.comp_assoc,hx',Hom.id_comp,Hom.comp_id])
  refine ⟨h,hg,?_⟩
  rintro ⟨R,p⟩ hpx
  obtain ⟨rfl,hpx⟩ := Point.mk.inj hpx
  have he : f p = x := eq_of_heq hpx
  change (⟨_,h (g p)⟩ : Point P) = _
  apply congrArg (Point.mk 𝕜)
  apply e.cart.point_ext
  · rw [← Hom.comp_apply,hf,Hom.comp_apply,← e.cart.comm_apply,he,hx,test_id]
  · exact Hom.congr_app hg (g p)

private theorem image_interior (e : IsProd K f g) (hd : Dense (rational K P))
    {U : Set (Point P)} (hU : IsOpen U) (hu : U.Nonempty) :
    (interior (g.point '' U)).Nonempty := by
  obtain ⟨p,hp,hr⟩ := hd.inter_open_nonempty U hU hu
  obtain ⟨h,hg,hp'⟩ := e.slice (e.left.mem_rational.mpr hr)
  have hsub : h.point ⁻¹' U ⊆ g.point '' U := fun y hy =>
    ⟨h.point y, hy, by rw [← Hom.point_comp,hg,Hom.point_id]⟩
  exact ⟨g.point p, interior_maximal hsub (hU.preimage h.continuous_point) (by
    rwa [Set.mem_preimage,hp' p rfl])⟩

theorem preirreducibleSpace [PreirreducibleSpace (Point X)]
    [PreirreducibleSpace (Point Y)]
    (e : IsProd K f g) (hd : Dense (rational K P)) :
    PreirreducibleSpace (Point P) := by
  constructor
  intro U V hU hV
  rw [Set.univ_inter,Set.univ_inter,Set.univ_inter]
  intro hu hv
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter isOpen_interior isOpen_interior
    (e.symm.image_interior hd hU hu) (e.symm.image_interior hd hV hv)
  obtain ⟨p,-,rfl⟩ := interior_subset hx.1
  obtain ⟨q,⟨hUq,hVq⟩,hr⟩ := hd.inter_open_nonempty
    (f.point ⁻¹' (interior (f.point '' U) ∩ interior (f.point '' V)))
    ((isOpen_interior.inter isOpen_interior).preimage f.continuous_point) ⟨p,hx⟩
  obtain ⟨h,-,hh⟩ := e.slice (e.left.mem_rational.mpr hr)
  obtain ⟨u,hu,eu⟩ := interior_subset hUq
  obtain ⟨v,hv,ev⟩ := interior_subset hVq
  obtain ⟨y,hy⟩ := nonempty_preirreducible_inter
    (hU.preimage h.continuous_point) (hV.preimage h.continuous_point)
    ⟨g.point u, by rwa [Set.mem_preimage,hh u eu]⟩
    ⟨g.point v, by rwa [Set.mem_preimage,hh v ev]⟩
  exact ⟨_,hy⟩

theorem irreducible_of_dense [IrreducibleSpace (Point X)] [IrreducibleSpace (Point Y)]
    (e : IsProd K f g) (hd : Dense (rational K P)) (hx : Dense (rational K X)) :
    IrreducibleSpace (Point P) := by
  have := e.preirreducibleSpace hd
  obtain ⟨_,hx⟩ := hx.nonempty
  obtain ⟨h,-⟩ := e.slice hx
  exact ⟨⟨h.point (Classical.ofNonempty)⟩⟩

end IsProd

theorem irreducible_of_terminal (h : (base K X).IsIso) : IrreducibleSpace (Point X) := by
  have : IrreducibleSpace (Point (Spec K)) := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    rw [← (DetectZero.spec_rational K).dense.closure_eq]
    exact isIrreducible_singleton.closure
  exact h.isIso_inv.surjective_point.irreducibleSpace h.inv.continuous_point

end OAI.NumberTheory.BSD.AG
