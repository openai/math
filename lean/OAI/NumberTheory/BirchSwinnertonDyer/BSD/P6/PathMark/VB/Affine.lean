module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber

/-! # Kernels & affine splitting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function
namespace BSD.P6.PathMark

namespace VB
open CategoryTheory Limits
variable {X Y Z : QP ℚ} {E F G : VB X}


/-! ### Exactness comparison -/

variable {i : E ⟶ F} {p : F ⟶ G}

theorem short_fabric : Fabric.Short i.fabric p.fabric ↔ Short i p := by
  constructor
  · intro h
    have hx := h.point E.ribbon F.ribbon G.ribbon
    exact ⟨fun _ => (hx _).inj, fun _ => (hx _).surj, fun _ => (hx _).exact⟩
  · intro h
    exact Fabric.short_of_point E.ribbon F.ribbon G.ribbon
      (fun _ => ⟨h.inj _, h.surj _, h.exact _⟩)

theorem short_mapRibbon {E F G : Fabric X} (a : E.Ribbon) (b : F.Ribbon) (c : G.Ribbon)
    (i : E ⟶ F) (p : F ⟶ G) :
    Short (mapRibbon a b i) (mapRibbon b c p) ↔ Fabric.Short i p :=
  short_fabric.symm.trans <| Fabric.clean_short
    (Fabric.clean_iso (fabricRibbon a).hom)
    (Fabric.clean_iso (fabricRibbon b).hom)
    (Fabric.clean_iso (fabricRibbon c).hom) rfl rfl

theorem thick_fabric : Fabric.Thick p.fabric ↔ Surj p :=
  ⟨fun h => h.surj G.ribbon, Fabric.thick_of_surj (f := p.fabric) F.ribbon G.ribbon⟩

/-- Existence via polish. -/
theorem Surj.exists_short (h : Surj p) : ∃ (K : VB X) (j : K ⟶ F), Short j p := by
  let L := Fabric.ker p.fabric
  let j := Fabric.inc p.fabric
  have s : Fabric.Short j p.fabric := (thick_fabric.mpr h).short
  have b : L.polish.Ribbon := (s.pack F.ribbon.pack G.ribbon.pack).ribbon
  let K := ofRibbon b
  let u : K.fabric ⟶ L := (fabricRibbon b).hom ≫ L.glean
  have hu : Fabric.Clean u := (Fabric.clean_iso _).comp L.clean_glean
  exact ⟨K, Hom.ofFabric (u ≫ j),
    short_fabric.mp ((Fabric.clean_short (f' := j) (g' := p.fabric) (f := u ≫ j) (g := p.fabric)
      hu Fabric.clean_id Fabric.clean_id rfl rfl).mpr s)⟩

/-! ### Explicit kernel -/

abbrev KerFiber (p : F ⟶ G) (x : X.space.All) := LinearMap.ker (p.atPt x)

@[instance_reducible]
def kerRule (p : F ⟶ G) : Rule X (fun x => KerFiber p x) where
  Valid v x := F.Valid (fun y => (v y).val) x
  event h := F.fabric.event h
  cong h e := F.fabric.cong h (e.mono fun _ hy => congrArg _ hy)
  zero _ := F.fabric.zero _
  add a b := F.fabric.add a b
  smul a b := F.fabric.smul a b

theorem ribbon_ker (h : Surj p) : (kerRule p).fabric.Ribbon := by
  obtain ⟨K,j,s⟩ := h.exists_short
  have sf := short_fabric.mpr s
  let f (x) : K.fiber x →ₗ[ℂ] KerFiber p x :=
    (j.atPt x).codRestrict _ fun v => (s.exact x _).mpr ⟨v,rfl⟩
  let e (x) : K.fiber x ≃ₗ[ℂ] KerFiber p x :=
    LinearEquiv.ofBijective (f x)
      ⟨fun _ _ h => s.inj x (congrArg Subtype.val h),
        fun v => ((s.exact x _).mp v.prop).imp (fun _ h => Subtype.ext h)⟩
  intro x
  obtain ⟨I,_,t,ht⟩ := K.ribbon x
  refine ⟨I, inferInstance, fun i y => f y (t i y), ?_⟩
  filter_upwards [ht] with y hy
  refine Fabric.ribbonBasis ⟨fun i => j.valid' (hy.valid i), ?_⟩ (hy.basis.map (e y)) ?_
  · intro v hv
    obtain ⟨w,hw,ew⟩ := sf.lift hv (.of_forall fun z => (v z).prop)
    obtain ⟨a,ha,ea⟩ := hy.spans hw
    refine ⟨a,ha,?_⟩
    filter_upwards [ea,ew] with z ez wz
    change ∑ i, a i z • f z (t i z) = _
    simp_rw [← map_smul, ← map_sum,ez]
    exact Subtype.ext wz
  · intro i
    rw [Module.Basis.map_apply,hy.basis_apply]
    rfl

namespace Surj
variable (h : Surj p)

/-- Explicit kernel; works for surjections. -/
@[instance_reducible]
def ker : VB X where
  fiber x := KerFiber p x
  addFiber x := (KerFiber p x).addCommGroup
  modFiber x := (KerFiber p x).module
  rule u := kerRule (p.pull u)
  ribbon_rule u := ribbon_ker (h.pull u)
  change_rule u v := by exact fun ha => F.change_rule u v ha

def inc : h.ker ⟶ F :=
  ⟨fun _ => Submodule.subtype _, fun ha => ha⟩

theorem short : Short h.inc p :=
  ⟨fun _ _ _ => Subtype.ext, h, fun _ _ =>
    ⟨fun hw => ⟨⟨_,hw⟩,rfl⟩, by rintro ⟨v,rfl⟩; exact v.prop⟩⟩

def lift (i : E ⟶ F) (hi : i ≫ p = 0) : E ⟶ h.ker :=
  ⟨fun _ => (i.atPt _).codRestrict _
    (fun v => congrArg (fun f => Hom.atPt f _ v) hi), fun ha => i.valid' ha⟩

theorem lift_inc (i : E ⟶ F) (hi) : h.lift i hi ≫ h.inc = i := rfl

theorem pull_ker (u : Y ⟶ X) : h.ker.pull u = (h.pull u).ker := rfl

theorem Rank_ker {r s} (a : F.Rank (r+s)) (b : G.Rank s) : h.ker.Rank r := by
  intro x
  have k := h.short.rank x
  rw [a,b] at k
  omega

end Surj

def prodComm (E F : VB X) : E.prod F ≅ F.prod E where
  hom := prodLift (snd E F) (fst E F)
  inv := prodLift (snd F E) (fst F E)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-! ### Affine case -/

section
open AlgebraicGeometry
variable [IsAffine X.space.scheme.left]

theorem chart_all (X : QP ℚ) [IsAffine X.space.scheme.left] :
    ∃ c : X.space.AffChart, ∀ x, x ∈ c.region := by
  obtain ⟨c,hc⟩ := Sch.exists_affChart_opens (X := X.space) _ (isAffineOpen_top _)
  exact ⟨c, fun x => by rw [c.mem_region', hc]; trivial⟩

theorem Surj.section_exists (h : Surj p) : ∃ s, s ≫ p = 𝟙 _ := by
  obtain ⟨c,hc⟩ := chart_all X
  have k := (thick_fabric.mpr h).sect F.ribbon.pack.co.quasi c
  have := G.ribbon.pack.projective c
  obtain ⟨r,hr⟩ := Module.projective_lifting_property _ LinearMap.id k
  obtain ⟨t,ht⟩ := (G.ribbon.sect_map hc).2 r
  let s := Hom.ofFabric t
  refine ⟨s,(toFabric X).map_injective ((G.ribbon.sect_map hc).1 ?_)⟩
  change p.fabric.sect c ∘ₗ t.sect c = LinearMap.id
  change t.sect c = r at ht
  rw [ht]
  exact hr

theorem Short.split (h : Short i p) :
    ∃ f g, i ≫ f = 𝟙 _ ∧ g ≫ p = 𝟙 _ ∧ g ≫ f = 0 ∧
      (f ≫ i) + (p ≫ g) = 𝟙 _ := by
  obtain ⟨s,hs⟩ := h.surj.section_exists
  obtain ⟨f,hf,hg,e⟩ := h.retract s hs
  exact ⟨f,s,hf,hs,hg,e⟩

/-- Presentation by a trivial bundle. -/
theorem free_cover (E : VB X) : ∃ (n : ℕ) (p : free X (Fin n) ⟶ E), Surj p := by
  obtain ⟨c,hc⟩ := chart_all X
  have := E.ribbon.pack.co.finite c
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := c.S) (M := E.fabric.Sect c)
  let w (i : Fin n) : E.Sect := sectionOf (s i).val (fun _ => (s i).valid (hc _))
  refine ⟨n, write w, fun x => LinearMap.range_eq_top.mp
    (E.ribbon.sect_span (hc x) _ (fun t => ?_))⟩
  apply Submodule.span_induction (p := fun u _ => u.val x ∈ LinearMap.range ((write w).atPt x))
    _ _ _ _ (hs.ge (show t ∈ (⊤ : Submodule c.S _) from trivial))
  · rintro _ ⟨i,rfl⟩
    refine ⟨(gen X i).value x, ?_⟩
    rw [← comp_value, gen_write]
    exact value_sectionOf ..
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ => Submodule.add_mem _
  · exact fun a _ _ => Submodule.smul_mem _ (c.value a x)

theorem exists_complement (E : VB X) :
    ∃ F n, Nonempty (E.prod F ≅ free X (Fin n)) := by
  obtain ⟨n,q,h⟩ := E.free_cover
  obtain ⟨s,hs⟩ := h.section_exists
  have := h.short.isIso_prodDesc s hs
  exact ⟨_,n,⟨prodComm E _ ≪≫ asIso (prodDesc h.inc s)⟩⟩

end

/-! ### Rank and local triviality -/

theorem rank_locallyConstant (E : VB X) : IsLocallyConstant E.rank := by
  intro s
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨I,_,_,h⟩ := E.ribbon x
  have ex : E.rank x = Fintype.card I := Module.finrank_eq_card_basis h.self_of_nhds.basis
  change ∀ᶠ y in 𝓝 x, E.rank y ∈ s
  filter_upwards [h] with y hy
  have ey : E.rank y = _ := Module.finrank_eq_card_basis hy.basis
  rwa [ey,←ex]

theorem exists_rank (E : VB X) [PreconnectedSpace X.space.scheme.left] :
    ∃ r, E.Rank r := by
  have : PreconnectedSpace X.space.All := ⟨by
    let : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)
    rw [← All.inducing_support.isPreconnected_image, Set.image_univ,
      All.surjective_support.range_eq]
    exact isPreconnected_univ⟩
  cases isEmpty_or_nonempty X.space.All
  · exact ⟨0,fun x => isEmptyElim x⟩
  obtain ⟨x⟩ := ‹Nonempty X.space.All›
  exact ⟨E.rank x, fun y => E.rank_locallyConstant.apply_eq_of_preconnectedSpace y x⟩

variable {I : Type} [Finite I]

theorem iso_write (w : I → E.Sect)
    (h : ∀ x, ∃ b : Module.Basis I ℂ (E.fiber x), ∀ i, b i = (w i).value x) :
    IsIso (write w) := by
  cases nonempty_fintype I
  apply isIso_of_bijective
  intro x
  obtain ⟨b,hb⟩ := h x
  have e : ⇑((write w).atPt x) = (b.equivFun.symm : (I → ℂ) → _) := by
    funext v
    rw [write_atPt,b.equivFun_symm_apply]
    simp_rw [hb]
  rw [e]
  exact b.equivFun.symm.bijective

/-- Local trivialization on a Zariski neighborhood. -/
theorem local_free (E : VB X) (x : X.space.All) {n : ℕ} (hx : E.rank x = n) :
    ∃ c : X.space.AffChart, x ∈ c.region ∧
      Nonempty (E.pull (X.chartι c) ≅ free _ (Fin n)) := by
  obtain ⟨I,_,t,ht⟩ := E.ribbon x
  have ex : E.rank x = Fintype.card I := Module.finrank_eq_card_basis ht.self_of_nhds.basis
  let e := Fintype.equivFinOfCardEq (ex.symm.trans hx)
  obtain ⟨c,hc,h⟩ := AffChart.exists_region ht
  let u := X.chartι c
  have hy (y : (X.chart c).space.All) := h (u.hom.allApp y) (c.contains_app y.pt)
  let w (i : Fin n) : (E.pull u).Sect := sectionOf (E.rebase u (t (e.symm i)))
    (fun y => E.valid_rebase u ((hy y).valid _))
  have : IsIso (write w) := by
    refine iso_write w fun y => ⟨(hy y).basis.reindex e, fun i => ?_⟩
    erw [(hy y).basis.reindex_apply e i, (hy y).basis_apply]
    exact (one_smul ℂ _).symm
  exact ⟨c,hc,⟨(asIso (write w)).symm⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
