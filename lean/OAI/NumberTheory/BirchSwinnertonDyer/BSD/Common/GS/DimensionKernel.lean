module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PointRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ReducedComponent

/-!
# Dimensions of kernels and fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

namespace GS

variable {G H J : GS K}

abbrev Based (x : G.pts Ω) (E : IntermediateField K Ω) : Prop :=
  Sch.Based (X := G.space) x E

lemma based_iff (x : G.pts Ω) (E : IntermediateField K Ω) :
    Based x E ↔ x ∈ (G.mapPts E.val).range := Iff.rfl

lemma Based.add {x y : G.pts Ω} {E : IntermediateField K Ω}
    (hx : Based x E) (hy : Based y E) : Based (x + y) E :=
  (G.mapPts E.val).range.add_mem hx hy

lemma Based.sub {x y : G.pts Ω} {E : IntermediateField K Ω}
    (hx : Based x E) (hy : Based y E) : Based (x - y) E :=
  (G.mapPts E.val).range.sub_mem hx hy

lemma Based.image {x : G.pts Ω} {E : IntermediateField K Ω}
    (hx : Based x E) (u : G ⟶ H) : Based (u.onPts Ω x) E :=
  Sch.Based.image hx u.space

lemma capacity (G : GS K) [G.FiniteType] : Sch.Capacity G.space G.dim :=
  have := G.field_nonempty
  G.space.capacity


/-- Short exact on geometric points. -/
structure GeometricExact (i : G ⟶ H) (p : H ⟶ J) : Prop where
  out (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    Function.Injective (i.onPts L) ∧ Function.Exact (i.onPts L) (p.onPts L) ∧
      Function.Surjective (p.onPts L)


variable {i : G ⟶ H} {p : H ⟶ J}

namespace GeometricExact

variable (h : GeometricExact i p)
include h

section

variable [IsAlgClosed Ω]

lemma zero (x : G.pts Ω) : p.onPts Ω (i.onPts Ω x) = 0 :=
  ((h.out Ω).2.1 _).mpr ⟨_,rfl⟩

lemma reflect_based (x : G.pts Ω) {E : IntermediateField K Ω} [IsAlgClosed E]
    (hx : Based (i.onPts Ω x) E) : Based x E := by
  rw [based_iff] at hx ⊢
  obtain ⟨y,hy⟩ := hx
  have hj : Function.Injective (J.mapPts E.val) := J.space.map_injective_ff (ff_field _) _
  have hi : J.mapPts E.val (p.onPts E y) = p.onPts Ω (H.mapPts E.val y) :=
    (p.naturality _ _ _).symm
  obtain ⟨z,hz⟩ := ((h.out E).2.1 y).mp (hj (by rw [hi, hy, h.zero, map_zero]))
  refine ⟨z, (h.out Ω).1 ?_⟩
  exact (i.naturality _ _ _).trans ((congrArg (H.mapPts E.val) hz).trans hy)

lemma lift [J.FiniteType] (z : J.pts Ω) :
    ∃ y : H.pts Ω, p.onPts Ω y = z ∧
      ∀ E : IntermediateField K Ω, IsAlgClosed E → Based z E → Based y E := by
  obtain ⟨E,_,he⟩ := J.capacity.acl z
  obtain ⟨x,hx⟩ := (he E ‹_›).mpr le_rfl
  obtain ⟨y,rfl⟩ := (h.out E).2.2 x
  refine ⟨H.mapPts E.val y, (p.naturality _ _ _).trans hx, ?_⟩

  intro F hF hz
  exact Sch.Based.mono ⟨y,rfl⟩ ((he F hF).mp hz)

lemma pair (x : G.pts Ω) (z : J.pts Ω) (y : H.pts Ω) (hy : p.onPts Ω y = z)
    (hb : ∀ E : IntermediateField K Ω, IsAlgClosed E → Based z E → Based y E) :
    Sch.Capacity.Pair (X := G.space) (Y := J.space) (Z := H.space) (i.onPts Ω x + y) x z := by
  intro E hE
  change Based _ _ ↔ Based x _ ∧ Based z _
  constructor
  · intro he
    have hz := he.image p
    rw [map_add, h.zero, zero_add, hy] at hz
    have hx := he.sub (hb E hE hz)
    rw [add_sub_cancel_right] at hx
    exact ⟨h.reflect_based x hx,hz⟩
  · rintro ⟨hx,hz⟩
    exact (hx.image i).add (hb E hE hz)

end


lemma dim [G.FiniteType] [H.FiniteType] [J.FiniteType] : H.dim = G.dim + J.dim := by
  refine H.capacity.unique (G.capacity.add J.capacity ?_)
  intro Ω _ _ _
  constructor
  · intro y
    change H.pts Ω at y
    obtain ⟨y',hy',hb⟩ := h.lift (p.onPts Ω y)
    obtain ⟨x,hx⟩ := ((h.out Ω).2.1 (y - y')).mp (by rw [map_sub, hy', sub_self])
    have := h.pair x _ _ hy' hb
    rw [eq_sub_iff_add_eq.mp hx] at this
    exact ⟨_,_,this⟩
  · intro x z
    obtain ⟨y,hy,hb⟩ := h.lift z
    exact ⟨_,h.pair x _ _ hy hb⟩

end GeometricExact


lemma FpqcExact.geometric [H.LocallyFiniteType] (h : FpqcExact i p) :
    GeometricExact i p :=
  have := h.surjective
  have := p.lft
  ⟨fun _ _ _ _ ↦ ⟨h.injective _,h.exact _,Sch.surjective_app_ac p.space _⟩⟩

lemma FpqcExact.dim [G.FiniteType] [J.FiniteType] (h : FpqcExact i p) :
    H.dim = G.dim + J.dim :=
  have := h.finite_extension
  h.geometric.dim

lemma dim_ker_add (u : G ⟶ H) [G.FiniteType] [H.FiniteType] [Surjective u.scheme.left] :
    (ker u).dim + H.dim = G.dim := by
  have := ker_ft u
  have := u.lft
  have e : GeometricExact (kerι u) u :=
    ⟨fun _ _ _ _ ↦ ⟨Subtype.val_injective, fun x ↦
      ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩, fun ⟨y,hy⟩ ↦ hy ▸ y.property⟩,
      Sch.surjective_app_ac u.space _⟩⟩
  exact e.dim.symm


lemma dim_zero_iff (G : GS K) [G.FiniteType] : G.dim = 0 ↔ G.FiniteFree :=
  G.space.dim_zero_iff.trans (G.finiteFree_iff_finite).symm

lemma bc_dim (G : GS K) [G.FiniteType] {L : Type} [Field L] (a : K →+* L) :
    (G.bc a).dim = G.dim :=
  G.space.bc_dim a


lemma tdim_eq (G : GS K) [G.FiniteType] : topologicalKrullDim G.scheme.left = G.dim :=
  have := G.field_nonempty
  G.space.tdim_eq

lemma NatHom.dim_le_lqf [G.FiniteType] [H.FiniteType] (u : G ⟶ H)
    [LocallyQuasiFinite u.scheme.left] : G.dim ≤ H.dim := by
  have := Dimension.le_lqf u.scheme.left
  rw [G.tdim_eq,H.tdim_eq] at this
  exact_mod_cast this

lemma component_dim (G : GS K) [G.FiniteType] : G.component.obj.dim = G.dim := by
  let a := algebraMap K (AlgebraicClosure K)
  rw [← G.component.obj.bc_dim a, ← G.bc_dim a]
  let u := G.component.ι.bc a
  have : IsOpenImmersion u.scheme.left := prop_bc (@IsOpenImmersion) G.component.ι inferInstance a
  refine (u.dim_le_lqf).antisymm ?_
  suffices topologicalKrullDim (G.bc a).scheme.left ≤
      topologicalKrullDim (G.component.obj.bc a).scheme.left by
    rw [tdim_eq,tdim_eq] at this
    exact_mod_cast this
  have := (G.component.obj.bc a).field_nonempty
  exact Dimension.le_of_cov (fun x ↦ by
    obtain ⟨_,hy⟩ := (G.bc a).exists_translate_range u.scheme.left x
    exact ⟨_,_, inferInstance, hy, le_rfl⟩)


lemma ReducedComponent.dim [G.FiniteType] {i : H ⟶ G} (h : ReducedComponent i) :
    H.dim = G.dim := by
  have := h.closed
  have := h.finiteType
  refine i.dim_le_lqf.antisymm ?_
  have := h.geomConnected
  obtain ⟨q,hq⟩ := G.component_ump.2 i
  have eq : q ≫ G.component.ι = i := hq
  have : Surjective q.scheme.left := ⟨fun x ↦ by
    obtain ⟨y,hy⟩ := (h.range.trans G.component_ι_range.symm).ge (Set.mem_range_self x)
    rw [← eq, scheme_comp, Over.comp_left] at hy
    exact ⟨_,G.component.ι.scheme.left.isOpenEmbedding.injective hy⟩⟩
  rw [← component_dim]
  have := H.field_nonempty
  have := G.component.obj.field_nonempty
  exact Sch.dim_le_surjective q.space


lemma ImageFactor.dim {X : GS K} {u : G ⟶ H} {q : G ⟶ X} {i : X ⟶ H}
    (h : ImageFactor u q i) [G.FiniteType] [H.LocallyFiniteType] :
    G.dim = (ker u).dim + X.dim :=
  have := h.finiteType
  have := ker_ft u
  h.fpqcExact.dim

namespace NatHom

variable [G.FiniteType] [H.FiniteType] (u : G ⟶ H)

lemma dim_le_ker [G.IsSmooth] : G.dim ≤ (ker u).dim + H.dim := by
  obtain ⟨X,q,i,h⟩ := exists_image u
  have := h.closed
  have := h.finiteType
  rw [h.dim]
  exact Nat.add_le_add_left i.dim_le_lqf _

lemma surjective_iff_dim [G.IsSmooth] [H.GeomConnected] [H.IsSmooth] :
    Surjective u.scheme.left ↔ (ker u).dim + H.dim ≤ G.dim := by
  refine ⟨fun _ ↦ (dim_ker_add u).le, fun hd ↦ ?_⟩
  obtain ⟨X,q,i,h⟩ := exists_image u
  have := h.closed
  have := h.finiteType
  have := h.surjective
  rw [← h.fac, scheme_comp, Over.comp_left]
  have : IsDominant i.scheme.left := by
    have := H.integral_of_smooth_conn
    by_contra hn
    have e := Dimension.lt_of_not_dom i.scheme.left hn H.tdim_eq.le
    rw [X.tdim_eq] at e
    have : X.dim < H.dim := by exact_mod_cast e
    rw [h.dim] at hd
    omega
  have := (flat_surj_dom i).2
  infer_instance


lemma surjective_one [G.GeomConnected] [G.IsSmooth] [H.GeomConnected] [H.IsSmooth]
    (hd : H.dim ≤ 1) (hu : u ≠ 0) : Surjective u.scheme.left := by
  obtain ⟨X,q,i,h⟩ := exists_image u
  have := h.finiteType
  have := h.geomConnected
  have := h.isSmooth
  rw [u.surjective_iff_dim,h.dim]
  by_contra! hn
  have hz := finiteFree_iff_isZero.mp ((X.dim_zero_iff).mp (by omega))
  exact hu (by rw [← h.fac, hz.eq_of_src i 0, comp_zero])


variable [G.IsSmooth] [H.IsSmooth]

lemma finiteIsogeny_iff_surj :
    u.IsFiniteIsogeny ↔ Surjective u.scheme.left ∧ G.dim ≤ H.dim := by
  refine ⟨fun h ↦ ⟨h.surjective,have := h.finite; u.dim_le_lqf⟩, fun ⟨hs,hd⟩ ↦ ?_⟩
  have := ker_ft u
  have : (ker u).FiniteFree := (dim_zero_iff _).mp (by have := dim_ker_add u; omega)
  exact .of_dom (finite_of_ker u (Sch.FiniteFree.isFinite _)) inferInstance

lemma finiteIsogeny_iff_ker [H.GeomConnected] :
    u.IsFiniteIsogeny ↔ (ker u).FiniteFree ∧ H.dim ≤ G.dim := by
  rw [u.finiteIsogeny_iff_surj, u.surjective_iff_dim]
  have := ker_ft u
  rw [← dim_zero_iff]
  have := u.dim_le_ker
  omega

end NatHom


end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
