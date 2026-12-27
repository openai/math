module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Unwire
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# The Hom complex for diagrams

`C P X n` is the group of degree n cochains, i.e. graded maps of degree n,
natural for diagram arrows. Differential `C.d`.
Allow target diagrams with large terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

abbrev Big (J : Type u) [Category.{0} J] (R : Type) [CommRing R] :=
  J ⥤ CochainComplex (ModuleCat.{v} R) ℤ

variable
  {P Q : Chain J R} {X Y : Big.{u,v} J R}
  {i j n m : ℤ} {a b c : J}

/-! Elementwise notation. -/

abbrev T (X : Big J R) (i : ℤ) (a : J) : Type _ := (X.obj a).X i

abbrev δ (X : Big J R) (i j : ℤ) : T X i a →ₗ[R] T X j a :=
  ((X.obj a).d i j).hom

abbrev arr (X : Big J R) (i : ℤ) (e : a ⟶ b) : T X i a →ₗ[R] T X i b :=
  ((X.map e).f i).hom

abbrev ap (f : X ⟶ Y) (i : ℤ) : T X i a →ₗ[R] T Y i a :=
  ((f.app a).f i).hom

lemma δδ (j k : ℤ) (x : T X i a) : δ X j k (δ X i j x) = 0 :=
  CochainComplex.d_d_apply _ _ _ _ _

lemma δ_shape (h : i+1 ≠ j) (x : T X i a) : δ X i j x = 0 :=
  ConcreteCategory.congr_hom ((X.obj a).shape i j h) x

lemma δ_arr (e : a ⟶ b) (j : ℤ) (x : T X i a) :
    δ X i j (arr X i e x) = arr X j e (δ X i j x) :=
  CochainComplex.d_f_apply (X.map e) i j x

lemma δ_ap (f : X ⟶ Y) (j : ℤ) (x : T X i a) :
    δ Y i j (ap f i x) = ap f j (δ X i j x) :=
  CochainComplex.d_f_apply (f.app a) i j x

lemma ap_arr (f : X ⟶ Y) (e : a ⟶ b) (x : T X i a) :
    ap f i (arr X i e x) = arr Y i e (ap f i x) :=
  ConcreteCategory.congr_hom (congrArg (fun g => g.f i) (f.naturality e)) x

lemma arr_id (x : T X i a) : arr X i (𝟙 a) x = x :=
  ConcreteCategory.congr_hom (congrArg (fun g => g.f i) (X.map_id _)) x

lemma arr_comp (e : a ⟶ b) (e' : b ⟶ c) (x : T X i a) :
    arr X i (e ≫ e') x = arr X i e' (arr X i e x) :=
  ConcreteCategory.congr_hom (congrArg (fun g => g.f i) (X.map_comp e e')) x

lemma ap_id (x : T X i a) : ap (𝟙 X) i x = x := rfl

lemma ap_comp {Z : Big.{u,v} J R} (f : X ⟶ Y) (g : Y ⟶ Z) (x : T X i a) :
    ap (f ≫ g) i x = ap g i (ap f i x) := rfl

lemma ap_ext {f g : X ⟶ Y} (h : ∀ i a (x : T X i a), ap f i x = ap g i x) : f = g := by
  ext a i x
  exact h i a x

def mkHom (v : ∀ i a, T X i a →ₗ[R] T Y i a)
    (nat : ∀ i {a b} (e : a ⟶ b) x, v i b (arr X i e x) = arr Y i e (v i a x))
    (comm : ∀ i j, i+1=j → ∀ a x, δ Y i j (v i a x) = v j a (δ X i j x)) :
    X ⟶ Y where
  app a :=
    { f := fun i => ModuleCat.ofHom (v i a)
      comm' := by intro i j h; ext x; exact comm i j h a x }
  naturality _ _ e := by ext i x; exact nat i e x

/-- Sign in the Hom complex. -/
def sign (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

lemma sign_zero : sign 0 = 1 := rfl
lemma sign_succ (h : n+1=m) : sign m = -sign n := by unfold sign; split_ifs <;> omega

/-! Cochains. -/

def cochains (P : Chain J R) (X : Big J R) (n : ℤ) :
    Submodule R (∀ i j, PLift (i+n=j) → ∀ a, T P i a →ₗ[R] T X j a) where
  carrier := {v | ∀ i j h {a b} (e : a ⟶ b) x,
    v i j h b (arr P i e x) = arr X j e (v i j h a x)}
  zero_mem' := by intro i j h a b e x; exact (map_zero _).symm
  add_mem' := by
    intro v w hv hw i j h a b e x
    simp only [Pi.add_apply, LinearMap.add_apply]
    rw [hv, hw, map_add]
  smul_mem' := by
    intro r v hv i j h a b e x
    simp only [Pi.smul_apply, LinearMap.smul_apply]
    rw [hv, map_smul]

def C (P : Chain J R) (X : Big J R) (n : ℤ) : Type _ :=
  cochains P X n

namespace C

instance : AddCommGroup (C P X n) :=
  inferInstanceAs (AddCommGroup (cochains P X n))

instance : Module R (C P X n) :=
  inferInstanceAs (Module R (cochains P X n))

def v (f : C P X n) (i j : ℤ) (h : i+n=j) : T P i a →ₗ[R] T X j a :=
  f.1 i j ⟨h⟩ a

lemma nat (f : C P X n) (i j : ℤ) (h : i+n=j) (e : a ⟶ b) (x : T P i a) :
    f.v i j h (arr P i e x) = arr X j e (f.v i j h x) :=
  f.2 i j ⟨h⟩ e x

def mk (v : ∀ i j, i+n=j → ∀ a, T P i a →ₗ[R] T X j a)
    (nat : ∀ i j h {a b} (e : a ⟶ b) x, v i j h b (arr P i e x) = arr X j e (v i j h a x)) :
    C P X n :=
  ⟨fun i j h => v i j h.down, fun i j h => nat i j h.down⟩

@[ext (iff := false)] lemma ext {f g : C P X n}
    (h : ∀ i j hj a (x : T P i a), f.v i j hj x = g.v i j hj x) : f = g := by
  apply Subtype.ext
  funext i j hij a
  exact LinearMap.ext (h i j hij.down a)

section
variable (f g : C P X n) (h : i+n=j) (x : T P i a)

@[simp] lemma zero_v : (0 : C P X n).v i j h x = 0 := rfl
@[simp] lemma add_v : (f + g).v i j h x = f.v i j h x + g.v i j h x := rfl
@[simp] lemma sub_v : (f - g).v i j h x = f.v i j h x - g.v i j h x := rfl
@[simp] lemma smul_v (r : R) : (r • f).v i j h x = r • f.v i j h x := rfl
@[simp] lemma neg_v : (-f).v i j h x = -f.v i j h x := rfl

end

def dAux (r : n+1=m) (f : C P X n) : C P X m :=
  mk (fun i j hj a =>
    (δ X (i+n) j).comp (f.v i _ rfl) -
      sign n • (f.v (i+1) j (by omega)).comp (δ P i _)) (by
    intro i j hj a b e x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [nat, δ_arr, δ_arr, nat, map_sub, map_zsmul])

lemma dAux_v (f : C P X n) (x : T P i a) {k l : ℤ}
    (r : n+1=m) (hj : i+m=j) (hk : i+n=k) (hl : i+1=l) :
    (dAux r f).v i j hj x =
      δ X k j (f.v i k hk x) - sign n • f.v l j (by omega) (δ P i l x) := by
  subst k l; rfl

def d (m : ℤ) : C P X n →ₗ[R] C P X m :=
  if r : n+1=m then
    { toFun := dAux r
      map_smul' := by
        intro c f; ext
        simp only [smul_v, dAux_v _ _ _ _ rfl rfl, map_smul, RingHom.id_apply, smul_sub]
        rw [smul_comm c]
      map_add' := by
        intro f g; ext
        simp only [add_v, dAux_v _ _ _ _ rfl rfl, map_add, smul_add]
        abel }
  else 0

lemma d_v' {k l : ℤ} (r : n+1=m) (hk : i+n=k) (hl : i+1=l)
    (f : C P X n) (hj : i+m=j) (x : T P i a) :
    (d m f).v i j hj x =
      δ X k j (f.v i k hk x) - sign n • f.v l j (by omega) (δ P i l x) := by
  rw [d, _root_.dite_eq_left r]; exact dAux_v f x r hj hk hl

lemma d_v (r : n+1=m) (f : C P X n) (hj : i+m=j) (x : T P i a) :
    (d m f).v i j hj x =
      δ X _ j (f.v i _ rfl x) - sign n • f.v (i+1) j (by omega) (δ P i _ x) :=
  d_v' r rfl rfl f hj x

lemma d_shape (h : n+1≠m) (f : C P X n) : d m f = 0 := by rw [d, _root_.dite_eq_right h]; rfl

lemma dd (m l : ℤ) (f : C P X n) : d l (d m f) = 0 := by
  by_cases r : n+1=m; swap; · rw [d_shape r, map_zero]
  by_cases s : m+1=l; swap; · rw [d_shape s]
  ext i j hj a x
  rw [zero_v, d_v s, d_v r, d_v' r (k := i+m) (by omega) rfl,
    map_sub, δδ, map_zsmul, δδ, map_zero, smul_zero, sub_zero, sign_succ r, neg_smul]
  abel

/-- Precomposition. -/
def pre (u : Q ⟶ P) : C P X n →ₗ[R] C Q X n where
  toFun f := mk (fun i j hj _ => (f.v i j hj).comp (ap u i)) (by
    intros; simp only [LinearMap.comp_apply, ap_arr, nat])
  map_smul' _ _ := by ext; rfl
  map_add' _ _ := by ext; rfl

lemma pre_v (u : Q ⟶ P) (f : C P X n) (hj : i+n=j) (x : T Q i a) :
    (pre u f).v i j hj x = f.v i j hj (ap u i x) := rfl

lemma d_pre (m : ℤ) (u : Q ⟶ P) (f : C P X n) : d m (pre u f) = pre u (d m f) := by
  by_cases r : n+1=m; swap; · rw [d_shape r, d_shape r, map_zero]
  ext; rw [d_v r, pre_v, pre_v, pre_v, d_v r, δ_ap]

def postAux (u : X ⟶ Y) (f : C P X n) : C P Y n :=
  mk (fun i j hj _ => (ap u j).comp (f.v i j hj)) (by
    intros; simp only [LinearMap.comp_apply, nat, ap_arr])

/-- Postcomposition. -/
def post (u : X ⟶ Y) : C P X n →ₗ[R] C P Y n where
  toFun := postAux u
  map_smul' r f := by ext i j h a x; exact map_smul (ap u j) r (f.v i j h x)
  map_add' f g := by ext i j h a x; exact map_add (ap u j) (f.v i j h x) (g.v i j h x)

lemma post_v (u : X ⟶ Y) (f : C P X n) (hj : i+n=j) (x : T P i a) :
    (post u f).v i j hj x = ap u j (f.v i j hj x) := rfl

lemma d_post (m : ℤ) (u : X ⟶ Y) (f : C P X n) : d m (post u f) = post u (d m f) := by
  by_cases r : n+1=m; swap; · rw [d_shape r, d_shape r, map_zero]
  ext; rw [d_v r, post_v, post_v, post_v, d_v r, δ_ap, map_sub, map_zsmul]

end C

/-- Hom complex. -/
def maps (P : Chain J R) (X : Big J R) : CochainComplex (ModuleCat R) ℤ where
  X n := ModuleCat.of R (C P X n)
  d _ m := ModuleCat.ofHom (C.d m)
  shape _ _ h := by ext f : 2; exact C.d_shape h f
  d_comp_d' _ m l _ _ := by ext f : 2; exact C.dd m l f

def mapsPre (u : Q ⟶ P) (X : Big J R) : maps P X ⟶ maps Q X where
  f _ := ModuleCat.ofHom (C.pre u)
  comm' _ m _ := by ext f : 2; exact C.d_pre m u f

def mapsPost (P : Chain J R) (u : X ⟶ Y) : maps P X ⟶ maps P Y where
  f _ := ModuleCat.ofHom (C.post u)
  comm' _ m _ := by ext f : 2; exact C.d_post m u f

/-! Chain maps and degree-zero classes. -/

variable {U V : Chain J R}

def coc (f : P ⟶ U) : C P U 0 :=
  C.mk (fun i j h => by rw [add_zero] at h; subst j; exact fun _ => ap f i) (by
    intro i j h; have hj : i = j := by simpa using h
    subst hj
    intro a b e x
    exact ap_arr f e x)

lemma coc_v (f : P ⟶ U) (x : T P i a) : (coc f).v i i (add_zero i) x = ap f i x := rfl

lemma coc_d (f : P ⟶ U) : C.d 1 (coc f) = 0 := by
  ext i j h a x
  rw [C.zero_v, C.d_v' (zero_add 1) (add_zero i) h, sign_zero, one_smul, coc_v, coc_v, δ_ap,
    sub_self]

lemma exists_coc (g : C P U 0) (hg : C.d 1 g = 0) : ∃ f, coc f = g := by
  refine ⟨mkHom (fun i _ => g.v i i (add_zero i)) (fun _ => g.nat _ _ _) ?_, ?_⟩
  · intro i j h a x
    have := congrArg (fun z => z.v i j h x) hg
    rwa [C.zero_v, C.d_v' (zero_add 1) (add_zero i) h, sign_zero, one_smul,
      sub_eq_zero] at this
  · ext i j h
    have hj : i = j := by simpa using h
    subst hj; rfl

lemma pre_coc (p : Q ⟶ P) (f : P ⟶ U) : C.pre p (coc f) = coc (p ≫ f) := by
  ext i j h
  have hj : i = j := by simpa using h
  subst hj; rfl

lemma post_coc (q : U ⟶ V) (f : P ⟶ U) : C.post q (coc f) = coc (f ≫ q) := by
  ext i j h
  have hj : i = j := by simpa using h
  subst hj; rfl

abbrev H (P U : Chain J R) : Type u := (maps P U).homology 0

def cl (f : P ⟶ U) : H P U := (maps P U).cls 0 (coc f) (coc_d f)

lemma cl_eq (f g : P ⟶ U) :
    cl f = cl g ↔ ∃ t : C P U (-1), C.d 0 t = coc f - coc g :=
  (maps P U).cls_eq_iff' 0 (coc_d f) (coc_d g) (-1) (by decide)

lemma exists_cl (w : H P U) : ∃ f, cl f = w := by
  obtain ⟨g, hg, rfl⟩ := (maps P U).exists_cls 0 w
  obtain ⟨f, hf⟩ := exists_coc g hg
  exact ⟨f, (maps P U).cls_congr 0 hf⟩

def pre (p : Q ⟶ P) : H P U → H Q U :=
  homologyMap (mapsPre p U) 0

def post (q : U ⟶ V) : H P U → H P V :=
  homologyMap (mapsPost P q) 0

lemma pre_cl (p : Q ⟶ P) (f : P ⟶ U) : pre p (cl f) = cl (p ≫ f) := by
  rw [pre, cl, cl, CochainComplex.homologyMap_cls]
  exact (maps Q U).cls_congr 0 (pre_coc p f)

lemma post_cl (q : U ⟶ V) (f : P ⟶ U) : post q (cl f) = cl (f ≫ q) := by
  rw [post, cl, cl, CochainComplex.homologyMap_cls]
  exact (maps P V).cls_congr 0 (post_coc q f)

lemma pre_post (p : Q ⟶ P) (q : U ⟶ V) (w : H P U) :
    pre p (post q w) = post q (pre p w) := by
  obtain ⟨f, rfl⟩ := exists_cl w
  rw [post_cl, pre_cl, pre_cl, post_cl, Category.assoc]

lemma homology_eq {f g : P ⟶ U} (h : cl f = cl g) (a : J) (i : ℤ) :
    homologyMap (f.app a) i = homologyMap (g.app a) i := by
  ext w
  obtain ⟨x, hx, rfl⟩ := (P.obj a).exists_cls i w
  change δ P i (i+1) x = 0 at hx
  rw [CochainComplex.homologyMap_cls, CochainComplex.homologyMap_cls,
    (U.obj a).cls_eq_iff]
  obtain ⟨t, ht⟩ := (cl_eq _ _).1 h
  refine ⟨t.v i (i-1) (by omega) x, ?_⟩
  have := congrArg (fun w => w.v i i (add_zero i) x) ht
  rw [C.d_v' (by decide) (k := i-1) (by omega) rfl, hx, map_zero, smul_zero,
    sub_zero, C.sub_v, coc_v, coc_v] at this
  exact this

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
