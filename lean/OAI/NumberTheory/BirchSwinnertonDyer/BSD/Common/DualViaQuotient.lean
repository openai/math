module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PicDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

/-!
## The dual as a quotient

Start with the cross-effect Q of a very ample line bundle on A. Divide
out its kernel on the right to get B and a biextension P of A and B.

* This division works for *any* Q and gives P faithful.
* The ample diagonal ensures the quotient is an isogeny.
* Completeness follows via a cohomological theorem of translation.
-/

variable {R S : Type} [CommRing R] [CommRing S]
variable {K E : Type} [Field K] [Field E]
variable {A B C : AV K}

namespace Sch

lemma ClosedCondition.exists_subgroup {G : GS R} {P : G.space.PtPred}
    (h : ClosedCondition P) (hn : P (0 : G.pts R))
    (hs : ∀ {S : Type} [CommRing S] {f : R →+* S} {x y : G.pt f}, P x → P y → P (x-y)) :
    ∃ (T : GS R) (i : T ⟶ G), IsClosedImmersion i.scheme.left ∧
      ∀ {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f), x ∈ Set.range (i.app f) ↔ P x := by
  obtain ⟨X,i,ci,r⟩ : ∃ (X : Sch R) (i : X ⟶ G.space), IsClosedImmersion i.scheme.left ∧
      ∀ {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f), x ∈ Set.range (i.app f) ↔ P x :=
    ⟨_,h.ι,inferInstance,h.range_app⟩
  have : Mono i := (mono_scheme_iff i).mp inferInstance
  obtain ⟨T,j,e⟩ := GS.of_subgroup i ((r _).mpr hn).nonempty
    (fun _ x y => (r _).mpr (hs ((r _).mp ⟨x,rfl⟩) ((r _).mp ⟨y,rfl⟩)))
  cases e
  exact ⟨T,j,ci,r⟩
end Sch

namespace Biext

variable (Q : Biext A.toGS C.toGS)

lemma exists_kernel_quotient :
    ∃ (B : AV K) (u : C.Hom B), GS.FpqcEpi u ∧
      ∀ {S : Type} [CommRing S] {f : K →+* S} (x y : C.pt f),
        u.app f x = u.app f y ↔ Q.clPt f x = Q.clPt f y := by
  have h : Sch.ClosedCondition (X := C.space) (fun y => Q.clPt _ y = 0) :=
    A.seeSaw.closed Q.normalized
  obtain ⟨T,i,ci,r⟩ := h.exists_subgroup (map_zero _)
    (fun hx hy => by rw [map_sub,hx,hy,sub_self])
  obtain ⟨G,u,hg,e⟩ := GS.exists_quotient_av i
  refine ⟨⟨G,hg⟩,u,e.fpqcEpi,?_⟩
  intro S _ f x y
  rw [← sub_eq_zero,← map_sub,e.exact,r,map_sub,sub_eq_zero]

open Sch in
theorem exists_faithful :
    ∃ (B : AV K) (P : Biext A.toGS B.toGS) (u : C.Hom B),
      P.Faithful ∧ GS.FpqcEpi u ∧ P.IsAdjoint Q (𝟙 _) u := by
  obtain ⟨B,u,hu,k⟩ := Q.exists_kernel_quotient
  obtain ⟨p,np,e⟩ := Q.normalized.descend (A.seeSaw.scalars.bc _) hu
    (fun y z => (k y z).mp)
  have rz : A.RightZero B.toGS p := by
    have w : C.originConst.right A.space ≫ cross (𝟙 _) u.space =
        B.originConst.right A.space := by
      ext S _ f y
      exact Prod.ext rfl (map_zero (u.app f))
    rw [GS.RightZero,← w,← pullCls_pullCls,e]
    exact Q.biPrimitive.rightZero
  obtain ⟨P,rfl⟩ := (exists_iff p).mpr (A.biPrimitive_of_axes B np rz)
  have adj : P.IsAdjoint Q (𝟙 _) u := by
    apply isAdjoint_iff.mpr
    exact e.trans (id_pullCls _).symm
  refine ⟨B,P,u,⟨?_⟩,hu,adj⟩
  intro S _ f x y eq
  obtain ⟨T,_,i,hi,x',y',hx,hy⟩ := Sch.FpqcEpi.pair (u := u.space) hu x y
  apply B.map_injective_ff hi (g := i.comp f) rfl
  refine hx.symm.trans (((k x' y').mpr ?_).trans hy)
  rw [← adj.clPt_id,← adj.clPt_id]
  change u.app _ x' = B.map i rfl x at hx
  change u.app _ y' = B.map i rfl y at hy
  rw [hx,hy,← bc_clPt,← bc_clPt,eq]

open GS Var

lemma finite_of_ample (P : Biext A.toGS B.toGS) {u : A.Hom B}
    (h : (P.diagonal u).IsAmpleClosed) : IsFinite u.scheme.left := by
  apply finite_of_ker
  exact P.finite_of_diagonal h (ofMor (kerι u).space)
    (isClosedImmersion_kerι u)
    (GS.Var.ext fun _ y => y.property)

variable {P : Biext A.toGS B.toGS} {Q : Biext A.toGS A.toGS} {u : A.Hom B}

lemma IsAdjoint.diagonal (adj : P.IsAdjoint Q (𝟙 _) u) :
    (P.diagonal u).cl = (Q.diagonal (𝟙 _)).cl :=
  adj.pair_eq (gen _) (gen _)

/-- If Q has ample diagonal the quotient is a finite isogeny. -/
lemma IsAdjoint.finiteIsogeny (adj : P.IsAdjoint Q (𝟙 _) u)
    (hu : FpqcEpi u) (h : (Q.diagonal (𝟙 _)).IsAmpleClosed) :
    u.IsFiniteIsogeny := by
  have : Surjective u.scheme.left := (FpqcExact.ker hu).surjective
  exact .of_dom (P.finite_of_ample (h.of_cl_eq adj.diagonal.symm)) inferInstance

end Biext

namespace AV
open GS Var

/-- Finiteness of [n], directly from projectivity. -/
lemma times_finite (A : AV K) (n : ℕ) (hn : 0 < n) :
    NatHom.IsFiniteIsogeny (n • 𝟙 A.toGS) := by
  obtain ⟨Q,h⟩ := A.exists_biext_ample_saw A.seeSaw
  refine .of_finite (Q.finite_of_ample ((h.pow n hn).of_cl_eq ?_)) le_rfl
  rw [LineBundle.cl_pow,Q.diagonal_id]
  change _ = pairCls (gen _) (n • gen _) Q.line.cl
  simpa using (Q.biPrimitive.right.nsmul_pull (gen _) (gen _) n).symm

end AV

namespace Sch

lemma ClosedCondition.exists_ac [IsAlgClosed K]
    {X : Sch K} [LocallyOfFiniteType X.scheme.hom] {P : X.PtPred} (h : ClosedCondition P)
    {i : K →+* E} {x : X.pt i} (hx : P x) :
    ∃ y : X.pt (.id K), P y := by
  have : Nonempty h.locus.scheme.left :=
    ⟨h.locus.support (f:=i) ⟨x,hx⟩⟩
  have : LocallyOfFiniteType h.locus.scheme.hom := by
    rw [← Over.w h.ι.scheme]
    infer_instance
  obtain ⟨s,hs⟩ := exists_section_ac h.locus.scheme.hom
  obtain ⟨y,_⟩ := exists_probe_of_over (f := .id K) s (by rw [hs,spMap_id])
  exact ⟨_,y.2⟩

end Sch

namespace LineBundle

lemma Total.coord_one_of_ne {X : Sch K} {L : LineBundle X} (a : L.Total (.id K))
    {s : L.Section} (h : a.coord s ≠ 0) :
    ∃ t, a.coord t = 1 :=
  ⟨(a.coord s)⁻¹ • s,by rw [Total.coord_smul,RingHom.id_apply,inv_mul_cancel₀ h]⟩

open GS.Var in
lemma subsingleton_primitive {L : LineBundle A.space}
    (hp : A.Primitive L.cl) (hn : L.cl ≠ 0) : Subsingleton L.Section := by
  by_contra! g
  obtain ⟨s,hs⟩ := exists_ne (0 : L.Section)
  let u := (-(gen A.toGS)).mor
  have h : (L.pull u).cl = L⁻¹.cl := by
    rw [cl_inv]
    exact (hp.neg_pull (gen _)).trans (by simp)
  obtain ⟨e⟩ := LineBundle.cl_eq.mp h
  have ht : e.sections (s.pull u) ≠ 0 := by
    rw [Ne,EmbeddingLike.map_eq_zero_iff]
    intro k
    apply hs
    ext R _ f x
    have su : Function.Surjective (u.app f) := neg_surjective (G := A.pt f)
    obtain ⟨y,rfl⟩ := su x
    exact congrArg (fun t => t.app y) k
  let a : L.Total (.id K) := ⟨(0 : A.pts K),Classical.ofNonempty⟩
  have := A.integral_space
  obtain ⟨h₁,h₂⟩ := a.coords_ne_zero A.seeSaw.scalars hs ht
  exact hn ((a.trivial_iff A.seeSaw.scalars).mpr
    ⟨a.coord_one_of_ne h₁,a.dual.coord_one_of_ne h₂⟩)

end LineBundle

namespace AV
open GS Biext

def Cross (L : LineBundle A.space) (Q : Biext A.toGS A.toGS) : Prop :=
  Q.line.cl = A.crossCls L.cl

lemma exists_cross (L : LineBundle A.space) : ∃ Q, Cross L Q :=
  (Biext.exists_iff _).mpr (A.cubical _).biPrimitive

namespace Cross

variable {L : LineBundle A.space} {Q : Biext A.toGS A.toGS}
variable (h : Cross L Q)
include h

lemma bc (i : K →+* E) : Cross (A := A.bc i) (L.bc i) (Q.bc i) :=
  (congrArg ((A.space.prod A.space).bcCls i) h).trans (bc_cross _ _)

lemma diagonal : (Q.diagonal (𝟙 _)).cl = (L * L.pull (-𝟙 A.toGS).space).cl := by
  rw [Biext.diagonal_id,h,(A.cubical L.cl).diagonal_cross]
  rfl

lemma pointClass (y : A.pts K) :
    Q.pointClass y = (A.translate y).pullCls L.cl - L.cl := by
  rw [pointClass_def,h]
  exact at_cross_local _

lemma symmetric : Q.IsAdjoint Q.flip (𝟙 _) (𝟙 _) := by
  have e : Q.line.cl = Q.flip.line.cl := by
    change Q.line.cl = swapCls _ _ Q.line.cl
    rw [h,swap_cross]
  apply isAdjoint_iff.mpr
  rw [e]
  rfl

end Cross

open Sch

lemma pointClass_of_extension [IsAlgClosed K] (Q : Biext A.toGS B.toGS)
    {p : A.space.Pics} (i : K →+* E) (y : B.pt i)
    (hy : Q.clPt i y = A.space.bcCls i p) : ∃ y₀, Q.pointClass y₀ = p := by
  have hn : Normalized A.originConst ((Sch.prodFst A.space B.space).pullCls p) := by
    rw [Normalized,pullCls_pullCls]
    exact zero_pullCls_local (G := A.toGS)
  obtain ⟨y₀,h⟩ := ClosedCondition.exists_ac
    (X := B.space) (i := i)
    (P := fun y => A.space.sliceCls y Q.line.cl = A.space.sliceCls y ((Sch.prodFst _ _).pullCls p))
    (A.seeSaw.closed_eq Q.normalized hn)
    (x := (y : B.space.pt i)) (by rw [sliceCls_fst]; exact hy)
  rw [sliceCls_fst] at h
  exact ⟨y₀,h.trans (id_bcCls _)⟩

open Var

lemma exists_const_trivial {G : GS K} (y : G.Var (Sch.trivial K)) : ∃ z, y = const z :=
  ⟨y.app (.id K) .unit, Var.ext fun f _ => y.naturality (f:=.id K) (g:=f) f rfl .unit⟩

namespace Cross
variable {L : LineBundle A.space} {Q : Biext A.toGS A.toGS}
variable (h : Cross L Q)
include h

/-- The class arising in CT. -/
lemma twist (n : ℕ) (p : A.space.Pics) (z : A.pts K) :
    p + -(n • L.cl) + (gen A.toGS - const z).pullCls (n • L.cl)
      = p + Q.pointClass (n • (-z)) := by
  rw [map_nsmul,map_nsmul,h.pointClass,smul_sub, sub_eq_add_neg (gen _), ← map_neg]
  change p + _ + n • (A.translate (-z)).pullCls L.cl = _
  abel

open LineBundle in
theorem surj [IsAlgClosed K] (very : L.IsVeryAmpleClosed) {p : A.space.Pics}
    (hp : A.Primitive p) : ∃ y, Q.pointClass y = p := by
  induction p using Pics.induction with
  | _ M =>
  by_contra e
  have := A.integral_space
  refine CT.translate A M L very ((veryAmple_affineCover very).eventually_nontrivial
    (Classical.ofNonempty) M).exists ?_
  intro n _ F _ i G y
  obtain ⟨z,rfl⟩ := exists_const_trivial y
  intro π N
  let x : A.pt i := n • (-z)
  have eq : N.cl = A.space.bcCls i M.cl + Q.clPt i x := by
    simp only [N, cl_mul,cl_pull,cl_bc,cl_inv,cl_pow,map_add,map_neg,map_nsmul]
    rw [← map_nsmul (NatHom.pullCls _)]
    exact (h.bc i).twist n _ z
  have hn : G.Primitive N.cl := by
    rw [eq]
    exact Primitive.add (hp.bc i) (Q.primitive_clPt x)
  refine ⟨hn,subsingleton_primitive (A := A.bc i) hn ?_⟩
  rw [eq]
  intro g
  exact e (pointClass_of_extension Q i (-x) (by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left g).symm))

end Cross

/-- Existence of a complete pairing with A. The additional symmetric
isogeny to the dual will be used to prove biduality. -/
theorem exists_complete (A : AV K) :
    ∃ (B : AV K) (P : Biext A.toGS B.toGS) (u : A.Hom B),
      P.Complete ∧ u.IsFiniteIsogeny ∧ P.IsAdjoint P.flip u u := by
  obtain ⟨L,hL⟩ := A.exists_veryAmple
  obtain ⟨Q,hQ⟩ := exists_cross L
  obtain ⟨B,P,u,hP,hu,adj⟩ := Q.exists_faithful
  refine ⟨B,P,u,⟨hP,?_⟩,adj.finiteIsogeny hu
    (AV.ample_cross_diagonal hL.isAmpleClosed (A.cubical _) hQ),?_⟩
  · intro F _ _ i p hp
    obtain ⟨x,e⟩ := (hQ.bc i).surj (hL.bc i) hp
    exact ⟨u.app i x,(adj.clPt_id x).trans e⟩
  · exact adj.trans (hQ.symmetric.trans adj.flip)

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
