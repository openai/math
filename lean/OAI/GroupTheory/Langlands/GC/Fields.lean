module

public import OAI.NumberTheory.Langlands.ClosureHom.Res
public import OAI.GroupTheory.Langlands.GC.Cover
public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finite Galois layers
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter

variable {K L : Type} [Field K] [Field L]

/-- A finite Galois layer (explicit embedding and closure choices). -/
structure Layer (K L : Type) [Field K] [Field L] where
  r : ClosureHom K L
  fin : r.base.Finite
  gal : r.base.IsGalois

namespace Layer

variable (f : Layer K L)

abbrev base := f.r.base
abbrev Δ := f.base.Gal
abbrev q := f.r.res f.fin f.gal
abbrev emb := f.r.emb f.fin

instance : Finite f.Δ := f.fin.gal

theorem card : Nat.card f.Δ = f.base.degree :=
  f.gal.card_gal f.fin

theorem emb_q (g x) : f.emb (f.q g x) = g (f.emb x) := f.r.emb_res _ _ _ _

theorem emb_base (x) : f.emb (f.base x) = algebraMap K _ x := f.r.emb_base _ _

/-- Open normal subgroup corresponding to the layer. -/
abbrev kernel : OpenNormalSubgroup (AbsGal K) :=
  ⟨f.r.openRange f.fin, show f.r.range.Normal by rw [← f.r.ker_res f.fin f.gal]; infer_instance⟩

theorem mem {g} : g ∈ f.kernel ↔ f.q g = 1 := by
  change g ∈ f.r.range ↔ g ∈ f.q.ker
  rw [f.r.ker_res]

theorem nhds : (f.kernel : Set (AbsGal K)) ∈ 𝓝 1 :=
  (f.r.isOpen_range f.fin).mem_nhds f.r.range.one_mem

theorem locally_constant (g : AbsGal K) : ∀ᶠ g' in 𝓝 g, f.q g' = f.q g := by
  have ht : Tendsto (fun x ↦ g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id').tendsto g
  exact (ht.eventually f.nhds).mono fun _ h ↦ by
    have := f.mem.mp h
    rw [map_mul,map_inv,inv_mul_eq_one] at this
    exact this.symm

variable [CharZero K]

include f in
theorem charZero : CharZero L :=
  letI := f.base.toAlgebra
  charZero_of_injective_algebraMap (algebraMap K L).injective

theorem surj : Function.Surjective f.q := f.r.surjective_res _ _

abbrev cover : Cover (AbsGal K) f.Δ where
  q := f.q
  surj := f.surj
  smooth := by simpa only [map_one] using f.locally_constant 1

theorem fixed {x : AlgClosure K} (hx : ∀ g ∈ f.kernel, g x = x) :
    ∃ y : L, f.emb y = x := by
  have := f.charZero
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := L) (f.r.bar x)).mpr (fun g ↦ by rw [← f.r.bar_galMap, hx (f.r.galMap g) ⟨g,rfl⟩])
  exact ⟨y, f.r.bar.injective ((f.r.bar_emb _ y).trans hy)⟩

end Layer

variable [CharZero K]


theorem exists_subfield (U : OpenSubgroup (AbsGal K)) :
    ∃ (E : IntermediateField K (AlgClosure K)) (r : ClosureHom K E),
      FiniteDimensional K E ∧ r.base = algebraMap K E ∧ r.range = U := by
  obtain ⟨L,_,f,h,hr⟩ := ClosureHom.exists_range U
  let E := f.image h
  let r := ClosureHom.ofEmb (algebraMap K E) E.val.toRingHom E.val.commutes
  have k : r.base.Finite := (RingHom.finite_algebraMap (A := K) (B := E)).mpr inferInstance
  refine ⟨E,r,inferInstance,rfl,?_⟩
  rw [← hr,← f.fixingSubgroup_image h]
  ext g
  rw [r.mem_range_iff k, show r.emb k = E.val.toRingHom from ClosureHom.ofEmb_emb ..,
    IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx ↦ h ⟨x,hx⟩,fun h x ↦ h _ x.prop⟩

/-- If an extension realizes the subgroup, package a Galois layer. -/
abbrev Layer.ofRange (U : OpenNormalSubgroup (AbsGal K)) (r : ClosureHom K L)
    (fin : r.base.Finite) (hr : r.range = U.toSubgroup) :
    Layer K L :=
  ⟨r,fin,(r.normal_range_iff fin).mp (by rw [hr]; infer_instance)⟩

theorem Layer.exists (U : OpenNormalSubgroup (AbsGal K)) :
    ∃ (L : Type) (_ : Field L) (f : Layer K L), f.kernel = U := by
  obtain ⟨L,_,r,fin,hr⟩ := ClosureHom.exists_range U.toOpenSubgroup
  exact ⟨L,_,ofRange U r fin hr, SetLike.ext (fun x ↦ show x ∈ r.range ↔ x ∈ U by rw [hr]; rfl)⟩

theorem exists_small {S : Set (AbsGal K)} (h : S ∈ 𝓝 1) :
    ∃ U : OpenNormalSubgroup (AbsGal K), (U : Set (AbsGal K)) ⊆ S := by
  obtain ⟨E,_,_,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp h
  exact ⟨⟨⟨_,E.fixingSubgroup_isOpen⟩,(InfiniteGalois.normal_iff_isGalois _).mpr ⟨⟩⟩,h⟩

end OAI.GroupTheory.Langlands.GC

namespace OAI.GroupTheory.Langlands.GC

open Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem tube [CompactSpace X] {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z]
    {f : X × Y → Z} (h : Continuous f) (y : Y) :
    ∀ᶠ z in 𝓝 y, ∀ x, f (x,z) = f (x,y) := by
  have ho : IsOpen {p : X × Y | f p = f (p.1,y)} :=
    (isOpen_discrete {z : Z × Z | z.1 = z.2}).preimage
      (h.prodMk (h.comp (continuous_fst.prodMk continuous_const)))
  obtain ⟨u,v,_,vopen,xu,yv,h⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := y)) ho (by rintro ⟨_,_⟩ ⟨_,rfl⟩; rfl)
  exact (show ∀ᶠ z in 𝓝 y, z ∈ v from vopen.mem_nhds (yv rfl)).mono
    fun z hz x ↦ h (a := (x,z)) ⟨xu trivial,hz⟩

variable {G : Type} [Group G] [TopologicalSpace G]

theorem GMod.uniform_fixed [CompactSpace X] {A : GMod G} [DiscreteTopology A]
    {f : X → A} (h : Continuous f) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x, A.ρ g (f x) = f x :=
  (tube (f := fun p : X × G ↦ A.ρ p.2 (f p.1))
    (A.continuous_act_comp continuous_snd (h.comp continuous_fst)) 1).mono
      fun _ h x ↦ (h x).trans (A.act_one _)

variable [CompactSpace G] [IsTopologicalGroup G] [DiscreteTopology X]

theorem uniform_translate {f : G → X} (h : Continuous f) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x, f (x*g) = f x := by
  simpa only [mul_one] using tube (f := fun p : G × G ↦ f (p.1*p.2))
    (h.comp continuous_mul) 1

theorem uniform_translate₂ {f : G → G → X} (h : Continuous (Function.uncurry f)) :
    ∀ᶠ g in 𝓝 (1 : G), (∀ x y, f (x*g) y = f x y) ∧ (∀ x y, f x (y*g) = f x y) := by
  have u := uniform_translate h
  have a : Tendsto (fun x : G ↦ (x,1)) (𝓝 1) (𝓝 (1 : G × G)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have b : Tendsto (fun x : G ↦ (1,x)) (𝓝 1) (𝓝 (1 : G × G)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  refine ((a.eventually u).and (b.eventually u)).mono fun g h ↦ ⟨fun x y ↦ ?_,fun x y ↦ ?_⟩
  · have e : f (x*g) (y*1) = _ := h.1 (x,y)
    rwa [mul_one] at e
  · have e : f (x*1) (y*g) = _ := h.2 (x,y)
    rwa [mul_one] at e

end OAI.GroupTheory.Langlands.GC
