module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom

/-!
# More criteria for ample line bundles

On proper schemes, if a (possibly infinite) family of sections generates
and separates, then the bundle is very ample. This descends along free
faithfully flat extensions, e.g. field extensions. Also, for ample
bundles the basic opens are affine.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {f : R →+* S} {ι : Type*}

namespace RingNet
variable {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
variable (a : J → Ideal S) (ha : Monotone a)

open Ideal.Quotient

@[instance_reducible]
def ideals : RingNet J (S ⧸ iSup a) where
  obj i := S ⧸ a i
  map h := factor (ha h)
  ι i := factor (le_iSup a i)
  map_refl i := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := mk_surjective x
    exact factor_mk ..
  map_trans _ _ := factor_comp ..
  ι_map _ := factor_comp ..
  surj x := by
    obtain ⟨x,rfl⟩ := mk_surjective x
    exact ⟨Classical.ofNonempty,Ideal.Quotient.mk _ x,factor_mk ..⟩
  inj {i x y} := by
    obtain ⟨x,rfl⟩ := mk_surjective x
    obtain ⟨y,rfl⟩ := mk_surjective y
    rw [factor_mk, factor_mk, Ideal.Quotient.eq, Submodule.mem_iSup_of_directed _ ha.directed_le]
    rintro ⟨j,hj⟩
    obtain ⟨k,hik,hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k,hik, Ideal.Quotient.eq.mpr (ha hjk hj)⟩

include ha

theorem pt_eq_of_iSup [LocallyOfFiniteType X.scheme.hom] (x y : X.pt f)
    (e : X.map (Ideal.Quotient.mk (iSup a)) rfl x = X.map (Ideal.Quotient.mk _) rfl y) :
    ∃ i, X.map (Ideal.Quotient.mk (a i)) rfl x = X.map (Ideal.Quotient.mk _) rfl y := by
  let b : (ideals a ha).Base ((Ideal.Quotient.mk _).comp f) :=
    { of := fun i => (Ideal.Quotient.mk _).comp f
      map_of := fun _ => rfl
      ι_of := fun _ => rfl }
  obtain ⟨i⟩ := ‹Nonempty J›
  obtain ⟨j,_,e'⟩ := b.exists_pt_eq (X := X) (i := i)
    (x := X.map (Ideal.Quotient.mk (a i)) rfl x)
    (y := X.map (Ideal.Quotient.mk (a i)) rfl y)
    (by rw [X.map_map, X.map_map]; exact e)
  rw [X.map_map, X.map_map] at e'
  exact ⟨j,e'⟩

end RingNet

namespace LineBundle
variable {L : LineBundle X} {s : ι → L.Section}

private theorem separates_finite_pair [LocallyOfFiniteType X.scheme.hom]
    (h : Separates s) (u v : L.Total f) :
    ∃ t : Finset ι, ∀ {T : Type} [CommRing T] {g : R →+* T} (k : S →+* T) (hk : k.comp f = g),
      (∀ i ∈ t, (L.mapTotal k hk u).coord (s i) = (L.mapTotal k hk v).coord (s i)) →
      X.map k hk u.point = X.map k hk v.point := by
  classical
  let d (i : ι) := u.coord (s i) - v.coord (s i)
  let J := Set.range d
  let a (t : Finset J) := Ideal.span (Subtype.val '' (t : Set J))
  have ha : Monotone a := fun _ _ e => Ideal.span_mono (Set.image_mono e)
  let p := Ideal.Quotient.mk (iSup a)
  have e : X.map p rfl u.point = X.map p rfl v.point := by
    apply h.point (L.mapTotal p rfl u) (L.mapTotal p rfl v)
    intro i
    rw [mapTotal_coord, mapTotal_coord]
    let j : J := ⟨d i,i,rfl⟩
    exact Ideal.Quotient.eq.mpr (show d i ∈ _ from le_iSup a {j}
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_singleton_self j))))
  obtain ⟨t,ht⟩ := RingNet.pt_eq_of_iSup a ha _ _ e
  choose r hr using fun j : J => (show ∃ i, d i = j from j.property)
  refine ⟨t.image r, fun k hk he => ?_⟩
  simp only [mapTotal_coord] at he
  have le : a t ≤ RingHom.ker k := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [← hr j]
    change k (_ - _) = 0
    rw [map_sub, he _ (Finset.mem_image_of_mem _ hj), sub_self]
  have he' := congrArg (X.map (Ideal.Quotient.lift (a t) k le) hk) ht
  rw [X.map_map, X.map_map] at he'
  exact he'

theorem Section.contains_basicOpen (s : L.Section) (x : X.pt f) :
    s.basicOpen.contains x ↔ s.SpansAt x := Iff.rfl

theorem generated_iff_cover :
    Generated s ↔ ∀ p : X.scheme.left, ∃ i, p ∈ (s i).basicOpen.opens := by
  constructor
  · intro h p
    obtain ⟨K,_,_,x,rfl⟩ := Sch.exists_support_field p
    obtain ⟨i,hi⟩ := h.exists_spansAt x
    exact ⟨i,((s i).basicOpen.contains_local x).mp hi⟩
  · intro h
    refine Generated.of_field s fun x => ?_
    obtain ⟨i,hi⟩ := h (X.support x)
    exact ⟨i,((s i).mem_basicOpen_field x).mp (((s i).basicOpen.contains_local x).mpr hi)⟩

theorem Generated.exists_finite [QuasiCompact X.scheme.hom] (h : Generated s) :
    ∃ t : Finset ι, Generated (fun i : t => s i) := by
  have := (quasiCompact_iff_compactSpace X.scheme.hom).mp inferInstance
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ((s i).basicOpen.opens : Set X.scheme.left))
    (fun _ => TopologicalSpace.Opens.isOpen _)
    (fun p _ => Set.mem_iUnion.mpr (generated_iff_cover.mp h p))
  refine ⟨t, generated_iff_cover.mpr fun p => ?_⟩
  obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact ⟨⟨i,hi⟩,e⟩

theorem Separates.exists_finite [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]
    (h : Separates s) :
    ∃ t : Finset ι, Separates (fun i : t => s i) := by
  have hqc : QuasiCompact L.frames.scheme.hom := by
    rw [← Over.w L.framesProj.scheme]
    infer_instance
  let P := L.frames.prod L.frames
  have : QuasiCompact P.scheme.hom := by
    have := Sch.prodFst_prop (X := L.frames) _ hqc
    rw [← Over.w (Sch.prodFst L.frames L.frames).scheme]
    infer_instance
  obtain ⟨J,_,c,hc⟩ := P.exists_finite_atlas
  choose a ha using fun j => separates_finite_pair h (c j).pt.1 (c j).pt.2
  obtain ⟨b,hb⟩ := Generated.exists_finite h.generated
  classical
  let := Fintype.ofFinite J
  refine ⟨b ∪ Finset.univ.biUnion a, Generated.of_subset hb _ (fun i => ⟨⟨i,
    Finset.mem_union_left _ i.property⟩,rfl⟩), ?_⟩
  intro S _ _ f u v e
  obtain ⟨j,hj⟩ := hc.exists_contains (show P.pt f from (u,v))
  obtain ⟨k,hk,hk'⟩ := (c j).exists_lift hj
  have ⟨hu,hv⟩ := Prod.mk.inj hk'
  change L.mapTotal _ _ _ = _ at hu hv
  subst u v
  exact ha j k hk fun i hi => e ⟨i, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)⟩

theorem Separates.veryAmple [IsProper X.scheme.hom] (h : Separates s) : L.IsVeryAmpleClosed := by
  obtain ⟨_,a⟩ := h.exists_finite
  exact a.isVeryAmpleClosed

theorem isVeryAmpleClosed_iff [IsProper X.scheme.hom] :
    L.IsVeryAmpleClosed ↔ Separates (L := L) id :=
  ⟨fun h => h.separates, fun h => h.veryAmple⟩

section bc

variable [QuasiCompact X.scheme.hom] [Algebra R S]

theorem Coeff.finite_qc (b : Module.Basis ι R S) (s : (L.bc (algebraMap R S)).Section) :
    (Function.support (Coeff.coeff b s)).Finite := by
  obtain ⟨J,_,c,hc⟩ := X.exists_finite_atlas
  refine (Set.finite_iUnion (fun j => (Coeff.atPoint b s (c j).pt).support.finite_toSet)).subset ?_
  intro i hi
  by_contra hz
  apply hi
  refine Section.ext_local fun x => ?_
  obtain ⟨j,hj⟩ := hc.exists_contains x
  rw [← (Coeff.coeff b s i).naturality _ _ ((c j).map_lift hj)]
  have e : (Coeff.coeff b s i).app (c j).pt = 0 :=
    not_not.mp fun h => hz (Set.mem_iUnion.mpr ⟨j, Finsupp.mem_support_iff.mpr h⟩)
  simp [e]

variable (L S) [Module.Free R S]

open TensorProduct in
theorem bcLinear_surjective_qc : Function.Surjective (L.bcLinear S) := by
  intro s
  let b := Module.Free.chooseBasis R S
  let t := (Coeff.finite_qc b s).toFinset
  exact ⟨∑ j ∈ t, b j ⊗ₜ[R] Coeff.coeff b s j, by
    simpa only [map_sum, bcLinear_tmul] using
      (Coeff.reconstruct b s t (by simp [t])).symm⟩

theorem span_bc_qc : Submodule.span S (Set.range (L.bcSection (algebraMap R S))) = ⊤ := by
  rw [eq_top_iff]
  rintro s -
  obtain ⟨x,rfl⟩ := L.bcLinear_surjective_qc S s
  induction x with
  | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | tmul _ t =>
    rw [bcLinear_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

end bc

theorem IsVeryAmpleClosed.of_bc_free [Algebra R S] [Module.Free R S]
    (hf : (algebraMap R S).FaithfullyFlat)
    (h : (L.bc (algebraMap R S)).IsVeryAmpleClosed) : L.IsVeryAmpleClosed := by
  have := Sch.descend_hom (@IsProper) hf h.isProper
  apply isVeryAmpleClosed_iff.mpr
  exact Separates.of_bc hf (h.separates.of_span (L.bcSection _) fun _ => by
    rw [span_bc_qc]; trivial)

theorem IsAmpleClosed.of_bc_free [Algebra R S] [Module.Free R S]
    (hf : (algebraMap R S).FaithfullyFlat)
    (h : (L.bc (algebraMap R S)).IsAmpleClosed) : L.IsAmpleClosed := by
  obtain ⟨n,hn,a⟩ := h
  exact ⟨n,hn,IsVeryAmpleClosed.of_bc_free hf a⟩

section
variable {K K' : Type} [Field K] [Field K'] {X : Sch K} {L : LineBundle X}

theorem IsVeryAmpleClosed.of_bc (f : K →+* K') (h : (L.bc f).IsVeryAmpleClosed) :
    L.IsVeryAmpleClosed := by
  let := f.toAlgebra
  exact of_bc_free (ff_field (algebraMap K K')) h

theorem IsAmpleClosed.of_bc (f : K →+* K') (h : (L.bc f).IsAmpleClosed) :
    L.IsAmpleClosed := by
  let := f.toAlgebra
  exact of_bc_free (ff_field (algebraMap K K')) h

end

theorem openPS {ι : Type} (i : ι) :
    (PS.coord R i).basicOpen.opens = (PS.aff R i).opens :=
  Sch.OpenSub.opens_eq _ _ fun x => (PS.aff_contains R i x).symm

theorem Generated.isAffineOpen {ι : Type} {s : ι → L.Section}
    (h : Generated s) [IsAffineHom h.toPS.scheme.left]
    (i : ι) : IsAffineOpen (s i).basicOpen.opens := by
  have e : (s i).basicOpen = (PS.coord R i).basicOpen.pull h.toPS :=
    Sch.OpenSub.ext fun x => (h.inChart_iff x i).symm
  rw [e, Sch.OpenSub.opens_pull, openPS]
  exact (PS.aff R i).isAffineOpen.preimage _

theorem IsVeryAmpleClosed.isAffineOpen (h : L.IsVeryAmpleClosed)
    (s : L.Section) : IsAffineOpen s.basicOpen.opens := by
  have := h.isProper
  obtain ⟨n,t,a⟩ := h.exists_separates
  let t' : Option (Fin n) → L.Section := (Option.elim · s t)
  have b := a.of_subset t' fun i => ⟨some i,rfl⟩
  have := b.closed
  exact Generated.isAffineOpen b.generated none

theorem Section.basicOpen_pow_pos (s : L.Section) (n : ℕ) (hn : 0 < n) :
    (s.pow n).basicOpen = s.basicOpen := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((s.pow n).mul s).basicOpen = _
    rw [Section.basicOpen_mul]
    by_cases hz : n = 0
    · subst n
      have ht : (s.pow 0).basicOpen = ⊤ :=
        top_unique (Sch.OpenSub.le_of_field fun _ => (Section.mem_basicOpen_one _ _).mpr isUnit_one)
      rw [ht, top_inf_eq]
    · rw [ih (by omega), inf_idem]

theorem IsAmpleClosed.isAffineOpen (h : L.IsAmpleClosed) (s : L.Section) :
    IsAffineOpen s.basicOpen.opens := by
  obtain ⟨n,hn,a⟩ := h
  rw [← s.basicOpen_pow_pos n hn]
  exact a.isAffineOpen _

end LineBundle

theorem Sch.OpenSub.isAffineOpen_opens (P : X.OpenSub) :
    IsAffineOpen P.opens ↔ IsAffine P.obj.scheme.left := by
  rw [← P.opensRange_ι, IsAffineOpen]
  let e := P.ι.scheme.left.isoOpensRange
  constructor
  · intro _; exact isAffine_of_isAffineHom e.hom
  · intro _; exact isAffine_of_isAffineHom e.inv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
