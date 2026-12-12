module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Countable
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

/-!
# The standard component quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Analytic AG Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Space
variable {D : Datum} {K : D.Level} (s : Space D K) (a : D.P.af)

lemma hol_proj (x) : HolAt (s.proj a) x :=
  ((Var.hol_points_symm _).comp (s.hol a x)).congr
    (.of_forall fun _ => (points s).symm_apply_apply _)

lemma component (x) : connectedComponent (s.proj a x) = s.proj a '' connectedComponent x := by
  have h := s.open_proj a _ (D.component_open x)
  have c : IsClosed (s.proj a '' connectedComponent x) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨⟨b,z⟩,rfl⟩ := s.quotient.surjective y
    refine ⟨_,?_,s.open_proj b _ (D.component_open z),z,mem_connectedComponent,rfl⟩
    rintro _ ⟨w,hw,rfl⟩ ⟨u,hu,e⟩
    obtain ⟨g,rfl,t⟩ := (s.proj_eq w u b a).mp e.symm
    exact hy ⟨_,by
      rw [connectedComponent_eq hu]
      exact (Datum.continuous_smul _).mapsTo_connectedComponent w
        (by rw [← connectedComponent_eq hw]; exact mem_connectedComponent),
      ((s.proj_eq ..).mpr ⟨g,rfl,t⟩).symm⟩
  exact subset_antisymm (IsClopen.connectedComponent_subset ⟨c,h⟩ ⟨x,mem_connectedComponent,rfl⟩)
    ((PointedDomain.continuous_proj s a).image_connectedComponent_subset x)

end Space

namespace PointedDomain
variable (m : PointedDomain) (s : System) (K : m.Level)

lemma zi : ZI (univ : Set (m.Base s K)) := by
  rw [← imm_val.zi_image_iff,image_univ,Subtype.range_val]
  exact zi_connectedComponent_of_domain (fun x => ((s.S m.D K).normal x).1) _

lemma proj_hol (x) : HolAt (m.proj s K) x :=
  regAt_subtype.mpr ((Space.hol_proj _ _ _).comp regAt_subtype_val)

lemma proj_surj : Function.Surjective (m.proj s K) := by
  rintro ⟨y,hy⟩
  rw [Space.component] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨⟨x,hx⟩,rfl⟩

lemma proj_quotient : IsOpenQuotientMap (m.proj s K) where
  surjective := m.proj_surj s K
  continuous := continuous_iff_continuousAt.mpr fun x => (m.proj_hol s K x).continuousAt
  isOpenMap U h := by
    rw [← Subtype.val_injective.preimage_image (m.proj s K '' U),image_image]
    exact (((s.S m.D K).open_proj 1).comp m.component_emb.isOpenMap U h).preimage continuous_subtype_val

lemma proj_fiber (x y) :
    m.proj s K x = m.proj s K y ↔ ∃ g ∈ m.Gamma K, m.act g x = y := by
  rw [proj,proj,Subtype.mk.injEq,Space.proj_eq]
  simp only [inv_one,one_mul,mul_one,mem_Gamma]
  constructor
  · rintro ⟨g,e,h⟩
    have gm : g.val ∈ m.moves := (m.moves_iff (m.D.rationalLift g) x).mpr (e.symm ▸ y.property)
    exact ⟨_,⟨gm,g.property,h⟩,Subtype.ext ((act_val gm x).trans e)⟩
  · rintro ⟨g,⟨gm,r,h⟩,rfl⟩
    exact ⟨⟨g,r⟩,(act_val gm x).symm,h⟩

open scoped PointedDomain in
lemma proj_deck (x y) :
    m.proj s K x = m.proj s K y ↔ ∃ g : m.deck K, g • x = y := by
  rw [proj_fiber]
  constructor
  · rintro ⟨g,h,e⟩
    exact ⟨⟨⟨g,m.Gamma_moves K h⟩,h⟩,e⟩
  · rintro ⟨g,e⟩
    exact ⟨g.val.val,g.property,e⟩
