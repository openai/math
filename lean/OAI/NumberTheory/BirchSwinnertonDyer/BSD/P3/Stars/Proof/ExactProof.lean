module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Abelian.CommSq
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.KernelSES
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Vase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace

/-!
# Exactness on formal faces: proofs
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Proof

variable [Abelian C]

section Pullback

variable {I : Type} [SmallCategory I] {P L R M : I} (l : P ⟶ L) (r : P ⟶ R)
  (a : L ⟶ M) (c : R ⟶ M) (X : I ⥤ C)

private abbrev PB :=
  IsPullback (X.map l) (X.map r) (X.map a) (X.map c)

private abbrev diff :=
  biprod.desc (X.map a) (-X.map c)

variable {X} {Y Z : I ⥤ C}

variable {l r a c}

private def pbIso (h : PB l r a c X) :
    kernel (diff a c X) ≅ X.obj P :=
  (kernelIsKernel (diff a c X)).conePointUniqueUpToIso
    (IsPullback.isLimitKernelFork h)

@[reassoc]
private lemma pbIso_lift (h : PB l r a c X) :
    (pbIso h).hom ≫ biprod.lift (X.map l) (X.map r) = kernel.ι (diff a c X) :=
  (kernelIsKernel (diff a c X)).conePointUniqueUpToIso_hom_comp
    (IsPullback.isLimitKernelFork h) .zero

private lemma diff_nat (a : L ⟶ M) (c : R ⟶ M) (f : X ⟶ Y) :
    diff a c X ≫ f.app M =
      biprod.map (f.app L) (f.app R) ≫ diff a c Y := by
  ext <;> simp [diff]

private lemma pbIso_nat (hx : PB l r a c X) (hy : PB l r a c Y) (f : X ⟶ Y) :
    (pbIso hx).hom ≫ f.app P =
      kernel.map _ _ _ _ (diff_nat a c f) ≫ (pbIso hy).hom := by
  have : Mono (biprod.lift (Y.map l) (Y.map r)) :=
    IsPullback.mono_shortComplex'_f hy
  have k : f.app P ≫ biprod.lift (Y.map l) (Y.map r) =
      biprod.lift (X.map l) (X.map r) ≫ biprod.map (f.app L) (f.app R) := by ext <;> simp
  rw [← cancel_mono (biprod.lift (Y.map l) (Y.map r)), Category.assoc, k, pbIso_lift_assoc,
    Category.assoc, pbIso_lift, kernel.map, kernel.lift_ι]


private lemma pull (hx : PB l r a c X) (hy : PB l r a c Y) (hz : PB l r a c Z)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hl : IsSES (f.app L) (g.app L)) (hr : IsSES (f.app R) (g.app R))
    (hm : IsSES (f.app M) (g.app M)) (epi : Epi (X.map a)) :
    IsSES (f.app P) (g.app P) := by
  have e : Epi (diff a c X) := epi_of_epi_fac (biprod.inl_desc _ _)
  exact ((hl.biprod_map hr).kernel_map hm (diff_nat a c f) (diff_nat a c g) e).of_iso
    _ _ _ (pbIso_nat hx hy f) (pbIso_nat hy hz g)

end Pullback

variable {s : Finset ι}

private abbrev At (s : Finset ι) (A : Subtype p) := A.val.face = s

private abbrev SES {X Y Z : Subtype p ⥤ C} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Finset ι) :=
  ∀ A, At s A → IsSES (f.app A) (g.app A)

lemma wide_on_face {ℓ : ℝ} (h : Span b p q ℓ) {X Y Z : Subtype q ⥤ C}
    (x : Subdivision X) (y : Subdivision Y) (z : Subdivision Z) (epi : EpicShrink X)
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (short : ∀ A, A.val.face = s → IsSES (f.app (widen h.incl A)) (g.app (widen h.incl A))) :
    ∀ A, A.val.face = s → IsSES (f.app A) (g.app A) := by
  refine Span.induction h _ short ?_
  intro c k hl hr hm a
  exact pull (I := Subtype q) (P := ⟨_,k.parent⟩) (L := ⟨_,k.left⟩)
    (R := ⟨_,k.right⟩) (M := ⟨_,k.meet⟩) (l := homOfLE c.toLeft) (r := homOfLE c.toRight)
    (a := homOfLE c.leftMeet) (c := homOfLE c.rightMeet)
    (x.pullback c k) (y.pullback c k) (z.pullback c k)
    f g (hl a) (hr a) (hm a) (epi _ rfl rfl)

section

variable {ℓ : ℝ} (h : Span b p q ℓ)
  {X Y Z : Subtype p ⥤ C} (E : Extension X h.incl)
  (H : Extension Y h.incl) (K : Extension Z h.incl)

omit [Abelian C] in
private lemma widened (f : E.wide ⟶ H.wide) (A : Subtype p) :
    E.iso.inv.app A ≫ f.app (widen h.incl A) = (E.descend H f).app A ≫ H.iso.inv.app A :=
  congrArg (fun t => t.app A) (show E.iso.inv ≫ (restrict h.incl).map f =
    E.descend H f ≫ H.iso.inv by simp [Extension.descend])

private lemma widen_ses (epi : EpicShrink E.wide)
    (f : E.wide ⟶ H.wide) (g : H.wide ⟶ K.wide)
    (short : SES (E.descend H f) (H.descend K g) s) :
    SES f g s :=
  wide_on_face h E.subdiv H.subdiv K.subdiv epi fun A a =>
    (short A a).of_iso (E.iso.app A).symm (H.iso.app A).symm (K.iso.app A).symm
      (widened h E H f A) (widened h H K g A)


/-- MV for a pointwise short exact sequence of restricted stars with
the first term satisfying epicity on the extension. The sequence
then holds as well on the extension. -/
lemma widen_exact (epi : EpicShrink E.wide)
    (f : E.wide ⟶ H.wide) (g : H.wide ⟶ K.wide)
    (short : ∀ A, IsSES ((E.descend H f).app A) ((H.descend K g).app A))
    (A) : IsSES (f.app A) (g.app A) :=
  widen_ses h E H K epi f g (fun B _ => short B) A rfl

variable {P Q R : C}

omit [Abelian C] in
private lemma wide_section {x : Section X (At s) P} (hx : x.Represents) :
    ∃ x' : Section E.wide (At s) P, x'.Represents ∧
      ∀ A a, x'.proj (widen h.incl A) a = x.proj A a ≫ E.iso.inv.app A := by
  have n := h.narrow E.subdiv (At s) (fun _ _ a t => t.face.symm.trans a)
  obtain ⟨x',e⟩ := (n _).surjective (x.map E.iso.inv)
  refine ⟨x',?_,fun A a => Section.ext_iff_proj.mp e A a⟩
  rw [← x'.narrow_represents h.incl le_rfl n]
  exact (congrArg Section.Represents e).mpr (hx.transport E.iso.symm)

omit [Abelian C] in
private lemma wide_comm (f : E.wide ⟶ H.wide)
    (x : Section X (At s) P) (y : Section Y (At s) Q) (m : P ⟶ Q)
    (cm : ∀ A a, m ≫ y.proj A a = x.proj A a ≫ (E.descend H f).app A)
    {x' : Section E.wide (At s) P} {y' : Section H.wide (At s) Q}
    (ex : ∀ A a, x'.proj (widen h.incl A) a = x.proj A a ≫ E.iso.inv.app A)
    (ey : ∀ A a, y'.proj (widen h.incl A) a = y.proj A a ≫ H.iso.inv.app A) :
    ∀ A a, m ≫ y'.proj A a = x'.proj A a ≫ f.app A := by
  suffices y'.pre m = x'.map f from Section.ext_iff_proj.mp this
  refine (h.narrow H.subdiv (At s) (fun _ _ a t => t.face.symm.trans a) P).injective
    (Section.ext_iff_proj.mpr fun A a => ?_)
  change m ≫ y'.proj (widen h.incl A) a = x'.proj (widen h.incl A) a ≫ _
  erw [ex, ey, ← Category.assoc, cm, Category.assoc, ← widened h E H,
    ← Category.assoc]

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

private lemma exact_limits {I : Type} [SmallCategory I] (hi : I → IsCofiltered I) :
    HasExactLimitsOfShape I C := by
  rcases isEmpty_or_nonempty I with e | i
  · have : (lim (J := I) (C := C)).PreservesEpimorphisms := by
      constructor
      intro X Y f _
      have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr (fun i => isEmptyElim i)
      infer_instance
    exact hasExactLimitsOfShape_of_preservesEpi C I
  · have := hi i.some
    infer_instance

private lemma sections (epi : EpicShrink E.wide) (sy : Subdivision Y) (sz : Subdivision Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (short : SES f g s)
    (hc : OnFace q s → IsCofiltered (OnFace q s))
    {x : Section X (At s) P} {y : Section Y (At s) Q} {z : Section Z (At s) R}
    (hx : x.Represents) (hy : y.Represents) (hz : z.Represents)
    (i : P ⟶ Q) (j : Q ⟶ R)
    (ci : ∀ A a, i ≫ y.proj A a = x.proj A a ≫ f.app A)
    (cj : ∀ A a, j ≫ z.proj A a = y.proj A a ≫ g.app A) :
    IsSES i j := by
  obtain ⟨D⟩ := h.extension sy
  obtain ⟨L⟩ := h.extension sz
  obtain ⟨f',rfl⟩ := (E.descend_bijective D (h.morphismUP D.subdiv)).surjective f
  obtain ⟨g',rfl⟩ := (D.descend_bijective L (h.morphismUP L.subdiv)).surjective g
  obtain ⟨x',hx',ex⟩ := wide_section h E hx
  obtain ⟨y',hy',ey⟩ := wide_section h D hy
  obtain ⟨z',hz',ez⟩ := wide_section h L hz
  let inc : OnFace q s ⥤ Subtype q :=
    (show Monotone (fun A : OnFace q s => A.val) from fun _ _ h => h).functor
  have : HasExactLimitsOfShape (Subtype (At (p := q) s)) C := exact_limits hc
  exact IsSES.of_isLimit hx'.isLimit hy'.isLimit hz'.isLimit
    (Functor.whiskerLeft inc f') (Functor.whiskerLeft inc g')
    (fun A => widen_ses h E D L epi f' g' short A.val A.property)
    (fun A => wide_comm h E D f' x y i ci ex ey A.val A.property)
    (fun A => wide_comm h D L g' y z j cj ey ez A.val A.property)

end

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

theorem isSES_face {X Y Z : Subtype p ⥤ C}
    (F : FaceLimit X) (H : FaceLimit Y) (K : FaceLimit Z)
    (hX : Regular X b) (hY : Subdivision Y) (hZ : Subdivision Z)
    (s : Finset ι) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ A, A.val.face = s → IsSES (f.app A) (g.app A)) :
    IsSES ((F.map H f).app s) ((H.map K g).app s) := by
  obtain ⟨ℓ,t⟩ := hX.domain
  obtain ⟨E,epi⟩ := hX.exists_epic
  refine sections t.span E epi hY hZ f g (s:=s) h ?_
    (F.complete.here s) (H.complete.here s) (K.complete.here s) _ _
    (fun A a => F.map_app_proj H f s A a.ge) (fun A a => H.map_app_proj K g s A a.ge)
  rintro ⟨A,rfl⟩
  exact OnFace.cofiltered A.property.1 A.val.nonempty

private lemma fixed_cofiltered {i}
    (a : OnFace (Fixed b.Valid i) s) : IsCofiltered (OnFace (Fixed b.Valid i) s) := by
  have : IsCodirectedOrder (OnFace (Fixed b.Valid i) s) := by
    constructor
    rintro ⟨A,rfl⟩ ⟨B,e⟩
    obtain ⟨r,x,y⟩ := (A.2.1.eventually_bounded.and B.2.1.eventually_bounded).exists
    obtain ⟨U,k⟩ := OnRoot.exists_dominant (i := i) A.2.1.1 (by simpa only [A.2.2] using A.val.root_mem) r r
    exact ⟨⟨⟨_,U.1.2,U.2.2⟩,U.2.1⟩,k _ le_rfl x,k _ e.ge y⟩
  have : Nonempty _ := ⟨a⟩
  infer_instance

theorem lift_fixed [LinearOrder ι] {i} {X Y Z : Subtype (Fixed p i) ⥤ C}
    {K : C} (z : Section Z (fun A => A.val.face = s) K)
    (hp : Domain b p) (hx : Subdivision X) (hy : Subdivision Y) (hz : Subdivision Z)
    (ac : AcyclicShrink X)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ A, A.val.face = s → IsSES (f.app A) (g.app A)) :
    ∃ (T : C) (e : T ⟶ K) (y : Section Y (fun A => A.val.face = s) T),
      Epi e ∧ ∀ A a, y.proj A a ≫ g.app A = e ≫ z.proj A a := by
  obtain ⟨ℓ,t⟩ := hp
  have d := t.span.fixed i
  obtain ⟨E⟩ := d.extension hx
  let U := Vase.chosen X (At s)
  let V := Vase.chosen Y (At s)
  let W := Vase.chosen Z (At s)
  let j := W.rep.lift (V.leg.map g)

  have kj (A) (a) : j ≫ W.leg.proj A a = V.leg.proj A a ≫ g.app A :=
    W.rep.lift_proj _ _ _
  have : Epi j := (sections d E (d.shrink ac E).2 hy hz f g h fixed_cofiltered
    U.rep V.rep W.rep (V.rep.lift (U.leg.map f)) j (V.rep.lift_proj _) kj).epi
  obtain ⟨T,e,epi,y,eq⟩ := surjective_up_to_refinements_of_epi j (W.rep.lift z)
  refine ⟨T,e,V.leg.pre y,epi,fun A a => ?_⟩
  change (y ≫ V.leg.proj A a) ≫ _ = _
  rw [Category.assoc, ← kj, ← Category.assoc, ← eq, Category.assoc, W.rep.lift_proj]

lemma epi_cone {I : Type} [SmallCategory I] [IsCofiltered I] {X : I ⥤ C}
    {c : Cone X} (hc : IsLimit c) (i) (h : ∀ j (f : j ⟶ i), Epi (X.map f)) :
    Epi (c.π.app i) := by
  let Y := (Functor.const (Over i)).obj (X.obj i)
  let Z := Over.forget i ⋙ X
  let k : Z ⟶ Y :=
    { app := fun a => X.map a.hom
      naturality := fun a b f => by
        change X.map f.left ≫ X.map _ = _ ≫ 𝟙 _
        rw [← X.map_comp, Over.w, Category.comp_id] }
  have : ∀ a, Epi (k.app a) := fun a => h _ _
  have : Epi k := NatTrans.epi_of_epi_app k
  let a := Over.mk (𝟙 i)
  have : Epi (limit.π Y a) := by
    let t : Cone Y := ⟨X.obj i,𝟙 _⟩
    exact @epi_of_epi_fac _ _ (Y.obj a) _ (Y.obj a) (limit.lift Y t) _ (𝟙 _) inferInstance
      (limit.lift_π t a)
  have : Epi (limMap k) := lim.map_epi k
  let m := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  suffices m.lift (limit.cone Z) ≫ c.π.app i = limMap k ≫ limit.π Y a by
    exact @epi_of_epi_fac _ _ (limit Z) _ (Y.obj a) _ (c.π.app i)
      (limMap k ≫ limit.π Y a) inferInstance this
  erw [limMap_π, show k.app a = 𝟙 _ from X.map_id i, Category.comp_id]
  exact m.fac _ a

private lemma epi_long {X : Subtype b.Valid ⥤ C} (F : FaceLimit X)
    (hx : Subdivision X) (epi : EpicShrink X) (A) (a : A.val.face = s) :
    Epi (F.proj A a.ge) := by
  subst s
  have := OnRoot.cofiltered A.property.1 A.val.root_mem
  exact epi_cone (F.fixed (.long b) hx _ _ A.val.root_mem).isLimit ⟨A,rfl,rfl⟩
    (fun B f => epi (homOfLE (leOfHom f)) B.2.1 B.2.2)

theorem epi_proj {X : Subtype p ⥤ C} (F : FaceLimit X)
    (hX : Regular X b) (s A) (e : A.val.face = s) :
    Epi (F.proj A e.ge) := by
  obtain ⟨E,epi⟩ := hX.exists_epic
  have := epi_long (F.wide hX.domain E) E.subdiv epi (widen hX.domain.valid A) e
  rw [← F.wide_proj_hom hX.domain E]
  exact @epi_comp _ _ _ _ _ _ this _ (inferInstance : Epi (E.iso.hom.app A))

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
