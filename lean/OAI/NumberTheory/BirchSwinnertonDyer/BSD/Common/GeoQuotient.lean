module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientAC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Field

/-!
# Quotients of algebraic groups

Over an arbitrary field, a smooth finite type group has a quotient by
any closed subgroup, again smooth of finite type. After base change
to an algebraic closure this was done by gluing affine classifiers.
To return to the original field we use three basic results:

* spreading out from the algebraic closure to a finite extension;
* existence of the Weil restriction of a finite type group
  for a finite extension;
* existence of the image of a map of algebraic groups, giving
  the desired quotient by image factorization of the map to that
  Weil restriction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma Sch.FpqcEpi.of_bc_ff {X Y : Sch R} {q : X ⟶ Y} {f : R →+* T}
    (hf : f.FaithfullyFlat) (h : Sch.FpqcEpi (q.bc f)) :
    Sch.FpqcEpi q := by
  intro S _ a y
  obtain ⟨U,_,i,g,hi,e⟩ := ff_square hf a
  obtain ⟨W,_,j,hj,x,hx⟩ := h (Y.map i e y : (Y.bc f).pt g)
  change q.app ((j.comp g).comp f) x = Y.map j rfl (Y.map i e y) at hx
  have w : (j.comp i).comp a = (j.comp g).comp f := by
    rw [RingHom.comp_assoc,e]; rfl
  rw [Sch.map_map] at hx
  refine ⟨_,_,_,ff_comp hi hj, ?_⟩

  have aux {d} (e : (j.comp i).comp a = d) (z : X.pt d)
      (hz : q.app d z = Y.map _ e y) :
      ∃ x, q.app ((j.comp i).comp a) x = Y.map (j.comp i) rfl y := by
    subst d; exact ⟨z,hz⟩
  exact aux w x hx

namespace GS

variable {K L : Type} [Field K] [Field L]

lemma FpqcExact.of_bc_ff {X Y Z : GS R} {i : X ⟶ Y} {q : Y ⟶ Z} {f : R →+* T}
    (hf : f.FaithfullyFlat) (h : FpqcExact (i.bc f) (q.bc f)) :
    FpqcExact i q := by
  have epi : FpqcEpi q := by
    intro S _ a y
    exact Sch.FpqcEpi.of_bc_ff (q := q.space) hf h.fpqcEpi y
  have e : i ≫ q = 0 := bc_injective_ff hf h.comp
  let v := kerLift i e
  have eq : v.bc f = h.kerIso.hom := by
    apply (cancel_mono (kerι (q.bc f))).mp
    rw [h.kerIso_hom_ι]
    rfl
  have : IsIso (v.bc f) := by rw [eq]; infer_instance
  have := isIso_of_bc_ff hf v
  exact (FpqcExact.ker epi).of_iso (asIso v).symm (.refl _) (.refl _)
    (by simp [v]) (by simp)

variable {G H Q : GS K} {i : H ⟶ G}

lemma FpqcExact.of_bc {p : G ⟶ Q} {f : K →+* L}
    (h : FpqcExact (i.bc f) (p.bc f)) : FpqcExact i p :=
  .of_bc_ff (ff_field _) h

section
variable [Algebra K L]

set_option backward.isDefEq.respectTransparency false in
lemma FpqcExact.spread [Algebra.IsAlgebraic K L] [G.FiniteType]
    {Q : GS L} [Q.FiniteType] {p : G.bc (algebraMap K L) ⟶ Q}
    (h : FpqcExact (i.bc (algebraMap K L)) p) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ (Z : GS F) (q : G.bc (algebraMap K F) ⟶ Z),
      Z.FiniteType ∧ FpqcExact (i.bc (algebraMap K F)) q := by
  obtain ⟨F,_,A,_,⟨e⟩⟩ := Q.descend_finite K
  obtain ⟨F',_,w,q,hq⟩ := GS.exists_hom_finite
    (X := G.bc (algebraMap K F)) (Y := A) (p ≫ e.inv)
  refine ⟨F',inferInstance,_,q,inferInstance,
    FpqcExact.of_bc (f := algebraMap F' L) ?_⟩
  rw [hq]
  exact h.of_iso (.refl _) (.refl _) e.symm (by simp; rfl) (by simp)

lemma FpqcExact.resLift_exact [IsClosedImmersion i.scheme.left]
    {Z : GS L} [HasRes K Z] {q : G.bc (algebraMap K L) ⟶ Z}
    (h : FpqcExact (i.bc (algebraMap K L)) q) (a : K →+* S) :
    Function.Exact (i.app a) ((resLift q).app a) := by
  have comp : i ≫ resLift q = 0 := by
    apply res_hom_ext
    change i.bc _ ≫ (resLift q).bc _ ≫ _ = (0 : _ ⟶ _) ≫ _
    rw [resLift_resEval, h.comp, zero_comp]
  intro x
  constructor
  · intro hx
    obtain ⟨T,_,j,g,hj,e⟩ := ff_square (ff_field (algebraMap K L)) a
    apply Sch.range_of_injective i.space x j e hj.injective
    apply (h.exact g _).mp
    exact (resPt_resLift q j e.symm x).symm.trans (by rw [hx, map_zero])
  · rintro ⟨y,rfl⟩
    rw [← GS.comp_app, comp]
    rfl

lemma FpqcExact.descend [Algebra.IsAlgebraic K L] [G.FiniteType] [G.IsSmooth]
    [IsClosedImmersion i.scheme.left] {Z : GS L} [Z.LocallyFiniteType]
    {q : G.bc (algebraMap K L) ⟶ Z}
    (h : FpqcExact (i.bc (algebraMap K L)) q) :
    ∃ (Q : GS K) (p : G ⟶ Q), Q.IsSmooth ∧ Q.FiniteType ∧ FpqcExact i p := by
  have := h.finiteType
  obtain ⟨F,_,A,w,_,hw⟩ := h.spread
  have := hasRes_field K A
  have := res_field_finiteType K A
  obtain ⟨Q,p,j,hf⟩ := exists_image (resLift w)
  refine ⟨Q,p,hf.isSmooth,hf.finiteType,
    (mono_iff_app i).mp ((mono_scheme_iff i).mp inferInstance),?_,hf.fpqcEpi⟩
  intro S _ a x
  rw [← ((mono_iff_app _).mp hf.mono a).eq_iff, map_zero, ← GS.comp_app, hf.fac]
  exact hw.resLift_exact a x

end

/-- Quotient of a smooth finite type group by any closed subgroup. -/
lemma exists_quotient (i : H ⟶ G) [IsClosedImmersion i.scheme.left] [G.IsSmooth] [G.FiniteType] :
    ∃ (Q : GS K) (p : G ⟶ Q), Q.IsSmooth ∧ Q.FiniteType ∧ FpqcExact i p := by
  let f := algebraMap K (AlgebraicClosure K)
  have : IsClosedImmersion (i.bc f).scheme.left := prop_bc (@IsClosedImmersion) i inferInstance f
  obtain ⟨Z,q,_,h⟩ := exists_quotient_ac (i.bc f)
  exact h.descend

lemma exists_quotient_av (i : H ⟶ G) [IsClosedImmersion i.scheme.left] [G.IsAV] :
    ∃ (Q : GS K) (p : G ⟶ Q), Q.IsAV ∧ FpqcExact i p := by
  obtain ⟨Q,p,_,_,h⟩ := exists_quotient i
  exact ⟨Q,p,h.isAV,h⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
