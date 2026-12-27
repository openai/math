module
import Mathlib.CategoryTheory.Sites.EpiMono
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Values
public import Mathlib.Algebra.Category.Grp.EnoughInjectives

/-! # The book of big-site sheaves -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

namespace Large

open AlgebraicGeometry
open BSDSpec.Abelian.Etale
open BSD.Comparator.Abelian.Etale

variable {X : Land}

/-- Restricting a big-site sheaf to tests. -/
def sheet (X : Land) (A : Sh) : Sheet X where
  sec T := A.obj.obj (.op T.Y.scm)
  res _ _ g _ := res g.scm
  res_id T s := by rw [Land.id_scm]; exact res_id s
  res_comp _ _ _ g _ h _ s := by rw [Land.comp_scm]; exact res_comp ..

variable {A B : Sh}

def path (X : Land) (i : A ⟶ B) : Path .id (sheet X A) (sheet X B) :=
  ⟨fun _ ↦ send i, fun _ _ _ _ s ↦ send_res _ _ s⟩

def shift (a : Slide X) (A : Sh) : Path a (sheet X A) (sheet X A) :=
  ⟨fun _ ↦ .id _, fun _ _ _ _ _ ↦ rfl⟩

theorem sep : (sheet X A).Sep := by
  intro T s h
  refine local_ext (A := A) fun x ↦ ?_
  obtain ⟨y,rfl⟩ := T.Y.top_surjective x
  obtain ⟨Z,g,e,p,m⟩ := h y
  exact ⟨_,g.scm,m.trans (map_zero (res _)).symm, e, (e.ft.mem_range _).mp p⟩

theorem refine_sieve (y : X.Pt) {S : Sieve X.scm} (h : S ∈ J _) :
    ∃ (Z : Land) (g : Z ⟶ X), Et g ∧ y ∈ Set.range g ∧ S g.scm := by
  obtain ⟨W,f,hf,e,x,hx⟩ := (cover_iff _).mp h y.top
  obtain ⟨i,t,ht⟩ := W.affineCover.exists_eq x
  let k := W.affineCover.f i ≫ f
  let g : X.over k ⟶ X := Land.arrow k
  have m : g.scm = k := Land.arrow_scm (X := X.over k) k
  have eg : Et g := by unfold Et; rw [m]; infer_instance
  refine ⟨_,g,eg,?_⟩
  rw [eg.ft.mem_range,m]
  exact ⟨⟨t, (Scheme.Hom.comp_apply (W.affineCover.f i) f t).trans
      ((congrArg (fun z => f z) ht).trans hx)⟩,
    S.downward_closed hf _⟩

theorem loc (p : A ⟶ B) [Epi p] : (path X p).Local := by
  have : Presheaf.IsLocallySurjective J p.hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ p).mpr inferInstance
  intro T s y
  obtain ⟨Z,g,e,h,k⟩ := refine_sieve y (Presheaf.imageSieve_mem J p.hom (U := .op _) s)
  exact ⟨_,g,e,h,k⟩

-- As in Etale.Values.
abbrev lifted (D : Ab.{0}) : Ab.{1} := AddCommGrpCat.uliftFunctor.obj D

abbrev raw (D : Ab.{0}) : Scheme.{0}ᵒᵖ ⥤ Ab.{1} :=
  (Functor.const _).obj (lifted D)

def isConstant (X : Land) (D : Ab.{0}) :
    Constant (lifted D) (sheet X (constant.obj D)) where
  val := ⟨fun T ↦ ((toSheafify J (raw D)).app (.op T.Y.scm)).hom,
    fun _ _ g _ x ↦ ConcreteCategory.congr_hom
      ((toSheafify J (raw D)).naturality g.scm.op) x⟩
  inj T y := by
    intro x z h
    obtain ⟨_,_,_,_,e⟩ := refine_sieve y (Presheaf.equalizerSieve_mem J
      (toSheafify J (raw D)) (X := .op T.Y.scm) x z h)
    exact e
  loc T s y := by
    obtain ⟨Z,g,e,h,k⟩ := refine_sieve y
      (Presheaf.imageSieve_mem J (toSheafify J (raw D)) (U := .op T.Y.scm) s)
    exact ⟨_,g,e,h,k⟩

def probing (T : Scheme.{0}) : Probe where
  R Y := T ⟶ Y.scm
  map f y := y ≫ f.scm
  map_id y := by rw [Land.id_scm, Category.comp_id]
  map_comp f g y := by rw [Land.comp_scm, Category.assoc]
  cone {X Y Z f g y z} ef eg e := by
    obtain ⟨W,a,b,h⟩ := ef.ft.pb g
    obtain ⟨w,p,q⟩ := h.scm.exists_lift y z e
    exact ⟨_,a,b,w,eg.bc h.flip,ef.bc h,h.w,p,q⟩
  eqz {X Y Z f a b z} ef e h := by
    obtain ⟨D,u,v,d⟩ := ef.ft.pb f
    obtain ⟨i,iu,iv⟩ := d.exists_lift (𝟙 _) (𝟙 _) rfl
    obtain ⟨j,ju,jv⟩ := d.exists_lift a b e
    have ei : Et i := Et.of_comp (by rw [iu]; exact Et.id _) (ef.bc d.flip)
    obtain ⟨W,k,c,p⟩ := ei.ft.pb j
    have : (z ≫ a.scm) ≫ i.scm = z ≫ j.scm := by
      apply d.scm.hom_ext
      · rw [Category.assoc, Category.assoc z j.scm, ← Land.comp_scm,
          ← Land.comp_scm, iu, ju, Land.id_scm, Category.comp_id]
      · rw [Category.assoc, Category.assoc z j.scm, ← Land.comp_scm,
          ← Land.comp_scm, iv, jv, Land.id_scm, Category.comp_id, h]
    obtain ⟨w,-,q⟩ := p.scm.exists_lift _ _ this
    exact ⟨_,c,w,ei.bc p, by
      rw [← ju, ← jv, ← Category.assoc, ← Category.assoc, ← p.w,
        Category.assoc, Category.assoc, iu, iv], q⟩

section Injectives

variable (A : Sh)

/- Embed in coinduced presheaf, as in Etale.Resolution,
here using injective groups as coefficients. -/

abbrev env (Y : Scheme.{0}) := Injective.under (A.obj.obj (.op Y))

def embed (Y : Scheme.{0}) : Sec A Y →+ env A Y := (Injective.ι (A.obj.obj _)).hom

def coords : Scheme.{0}ᵒᵖ ⥤ Ab.{1} where
  obj Y := .of ((T : Scheme.{0}) → (T ⟶ Y.unop) → env A T)
  map f := AddCommGrpCat.ofHom (.mk' (fun a T t ↦ a T (t ≫ f.unop)) (fun _ _ ↦ rfl))
  map_id _ := by
    ext a T t
    exact congrArg (a T) (Category.comp_id t)
  map_comp f g := by
    ext a T t
    exact congrArg (a T) (Category.assoc t g.unop f.unop).symm

def unit : A.obj ⟶ coords A where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.pi fun T ↦ AddMonoidHom.pi fun t ↦
    (embed A T).comp (res t))
  naturality _ _ f := by
    ext s
    funext T t
    exact congrArg _ (res_comp t f.unop s).symm

instance : Mono (unit A) := by
  have : ∀ Y, Mono ((unit A).app Y) := by
    intro Y
    refine (AddCommGrpCat.mono_iff_injective _).mpr fun s t h ↦ ?_
    have e : res (𝟙 Y.unop) s = res (𝟙 _) t :=
      ((AddCommGrpCat.mono_iff_injective (Injective.ι _)).mp inferInstance)
        (congrFun (congrFun h _) (𝟙 _))
    rwa [res_id, res_id] at e
  exact NatTrans.mono_of_mono_app _

/-- Extend at a single coordinate. -/
theorem one {F G : Sheet X} {a} (u : Path .id F G) (v : Path a F (sheet X A))
    (k : v.Kills u) (Y : Scheme.{0}) :
    ∃ s : (T : Test X) → (Y ⟶ T.Y.scm) → G.sec (T.post a) →+ env A Y,
      (∀ T z t, s T z (u.app (T.post a) t) = embed A Y (res z (v.app T t))) ∧
      ∀ (T : Test X) {Z : Land} (g : Z ⟶ T.Y) (e : Et g) (z : Y ⟶ Z.scm) t,
        s (T.pre g e) z (G.res (T.post a) g e t) = s T (z ≫ g.scm) t := by
  let V (x : Y ⟶ X.scm) : (probing Y).Voice x a F (env A Y) :=
    ⟨fun U ↦ (embed A Y).comp ((res U.y).comp (v.app U.T)), by
      intro U Z g e z p t
      apply congrArg (embed A Y)
      exact (congrArg (res z) (v.natural U.T g e t)).trans
        ((res_comp z g.scm _).symm.trans (congrArg (fun r ↦ res r _) p))⟩
  choose w hw using fun x ↦ Probe.extend u (V x) (by
    intro U t h
    change embed _ _ (res _ (v.app U.T t)) = 0
    erw [k U.T t h, map_zero, map_zero])
  let s (T : Test X) (z : Y ⟶ T.Y.scm) := (w _).app ⟨T,z,rfl⟩
  refine ⟨s, fun T z t ↦ hw _ ⟨T,z,rfl⟩ t, ?_⟩
  have hh (x) (U : (probing Y).N x) : s U.T U.y = (w x).app U := by
    rcases U with ⟨_,_,rfl⟩
    rfl
  intro T Z g e z t
  let U : (probing Y).N _ := ⟨T,z ≫ g.scm,rfl⟩
  exact (DFunLike.congr_fun (hh _ (U.pre g e z rfl)) _).trans
    ((w _).compat U g e z rfl t)

/-- Big-site injectives have the required injectivity on tests. -/
theorem soft [Injective A] : (sheet X A).Soft := by
  intro F G a u v k
  have : Injective A.obj :=
    (sheafificationAdjunction J Ab.{1}).map_injective A inferInstance
  let r := Injective.factorThru (𝟙 A.obj) (unit A)
  have rr : unit A ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
  choose s ext nat using one A u v k
  let t (T : Test X) : G.sec (T.post a) →+ (coords A).obj (.op T.Y.scm) :=
    AddMonoidHom.pi fun Y ↦ AddMonoidHom.pi (s Y T)
  refine ⟨⟨fun T ↦ (r.app _).hom.comp (t T), ?_⟩, ?_⟩
  · intro T Z g e x
    have h : t (T.pre g e) (G.res (T.post a) g e x) =
        (coords A).map g.scm.op (t T x) := funext fun Y ↦ funext fun z ↦ nat Y T g e z x
    exact (congrArg _ h).trans (ConcreteCategory.congr_hom (r.naturality g.scm.op) (t T x))
  · intro T x
    exact (congrArg _ (show t T _ = (unit A).app _ (v.app T x) from
      funext fun Y ↦ funext fun z ↦ ext ..)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app rr _) _)

end Injectives

/-! ## Cohomology

Dimension shifting as in Etale.Resolution.
-/

open CategoryTheory.Abelian

variable (A)

opaque package : Σ I : Sh, { f : A ⟶ I // Mono f ∧ Injective I } :=
  ⟨_,Injective.ι A,inferInstance,inferInstance⟩

def I := (package A).1

def inc : A ⟶ I A := (package A).2.1

instance : Mono (inc A) := (package A).2.2.1

instance : Injective (I A) := (package A).2.2.2

abbrev quot := cokernel (inc A)

abbrev π : I A ⟶ quot A := cokernel.π (inc A)

abbrev seq := ShortComplex.cokernelSequence (inc A)

lemma ses : (seq A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono (inc A))

lemma pair : Pair (path X (inc A)) (path X (π A)) where
  mono T := (AddCommGrpCat.mono_iff_injective ((atX T.Y.scm).map (inc A))).mp inferInstance
  exact T s := by
    constructor
    · exact (ShortComplex.ab_exact_iff _).mp
        ((ses A).exact.map_of_mono_of_preservesKernel (atX T.Y.scm)
          (ses A).mono_f inferInstance) s
    · rintro ⟨t,rfl⟩
      change send (π A) (send (inc A) t) = 0
      rw [← send_comp, π, cokernel.condition]
      rfl
  epi := loc _
  soft := soft _

abbrev H (X : Land) (A : Sh) (n : ℕ) := Ext.{1} (free.obj X.scm) A n

def δ (n) : H X (quot A) n →+ H X A (n+1) :=
  (ses A).extClass.postcomp _ rfl

lemma onto (n) : Function.Surjective (δ (X := X) A n) :=
  fun y ↦ Ext.covariant_sequence_exact₁ _ (ses A) y
    ((Ext.subsingleton_of_injective.{1} _ (I A) n).elim _ _) rfl

lemma inj (n) : Function.Injective (δ (X := X) A (n+1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h ↦ ?_
  obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₃ _ (ses A) x rfl h
  have : y = 0 := (Ext.subsingleton_of_injective.{1} _ (I A) n).allEq _ _
  rw [this, Ext.zero_comp]

lemma exact (x : H X (quot A) 0) :
    δ A 0 x = 0 ↔ asExt.symm x ∈ Set.range (send (π A)) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ _ (ses A) x rfl h
    obtain ⟨t,rfl⟩ := asExt.surjective a
    exact ⟨t,asExt.eq_symm_apply.mpr ((asExt_send (π A) t).trans ha)⟩
  · rintro ⟨t,ht⟩
    obtain rfl := asExt.eq_symm_apply.mp ht
    change (asExt (send (π A) t)).comp (ses A).extClass rfl = 0
    rw [asExt_send,Ext.comp_assoc _ _ _ _ rfl rfl]
    erw [(ses A).comp_extClass, Ext.comp_zero]

def book (X : Land) : Book X where
  Obj := Sh
  S := sheet X
  sep _ := sep
  I := I
  J := quot
  i _ := path _ (inc _)
  p _ := path _ (π _)
  pair := pair
  H A n := .of (H X A n)
  gl _ := asExt.symm
  δ := δ
  acyc _ _ := Ext.subsingleton_of_injective.{1} _ (I _) _
  onto := onto
  exact := exact
  inj := inj

def page (X : Land) (A : Sh) : Page X := ⟨book X,A⟩

def slide (a : Slide X) : Path a (page X A).S (page X A).S :=
  shift a A

def lift (a : Slide X) : Lift (slide A a) where
  mid := shift a (I A)
  last := shift a (quot A)
  left _ _ := rfl
  right _ _ := rfl

def cpage (X : Land) (D : Ab.{0}) : Constant (lifted D) (page X (constant.obj D)).S :=
  isConstant X D

theorem pres (D : Ab.{0}) (a : Slide X) : (cpage X D).Pres (cpage X D) (slide _ a) :=
  fun _ _ ↦ rfl

theorem transfer_eq (a : Slide X) (n) (x : H X A n) :
    transfer n (slide A a) x = (Ext.mk₀ (free.map a.f.scm)).comp x (zero_add n) := by
  induction n generalizing A with
  | zero =>
    have h := asExt_res a.f.scm (asExt.symm x)
    rw [asExt.apply_symm_apply] at h
    exact h
  | succ n ih =>
    obtain ⟨y,rfl⟩ := onto A n x
    refine (transfer_δ n (lift A a) y).trans ?_
    refine (congrArg (δ A n) (ih _ y)).trans ?_
    exact Ext.comp_assoc _ _ _ _ rfl (by rw [zero_add])

end Large

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
