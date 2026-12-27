module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback

/-!
# Scheme tangent vectors

`X.Tangent x` at an `A`-point `x` is the fiber of `X(A[ε]) → X(A)`.
More generally `X.Split x M` is its variant with coefficients in a module
`M`: liftings to the split square-zero extension. As in `TrivSqZeroExt`,
specify a right module structure too (coinciding with left, via
`IsCentralScalar`).
Both notions are relative to the base `R` and definitionally compatible
with base change. This file establishes the module structure and functoriality.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : R →+* B} {k : R →+* C}
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
  {P : Type} [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P]
  {Q : Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]
  {T : Type} [AddCommGroup T] [Module C T] [Module Cᵐᵒᵖ T] [IsCentralScalar C T]

namespace SplitSq

abbrev proj (A M : Type) [CommRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    TrivSqZeroExt A M →+* A :=
  (TrivSqZeroExt.fstHom A A M).toRingHom


lemma sq_proj {x y : TrivSqZeroExt A M}
    (hx : proj A M x = 0) (hy : proj A M y = 0) : x * y = 0 := by
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  ext <;> simp [hx, hy]

variable (A M) in
lemma nilSurj_proj : NilSurj (proj A M) where
  surj x := ⟨⟨x,0⟩,rfl⟩
  nil hx := ⟨2, (pow_two _).trans (sq_proj hx hx)⟩

abbrev incl (A M : Type) [CommRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    A →+* TrivSqZeroExt A M :=
  algebraMap _ _

lemma incl_apply (x : A) : incl A M x = ⟨x,0⟩ := rfl

def map {i : A →+* B} (L : M →ₛₗ[i] Q) :
    TrivSqZeroExt A M →+* TrivSqZeroExt B Q where
  toFun x := ⟨i x.fst, L x.snd⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [op_smul_eq_smul]

variable {i : A →+* B}

@[simp] lemma fst_map (L : M →ₛₗ[i] Q) (x) : (map L x).fst = i x.fst := rfl

@[simp] lemma snd_map (L : M →ₛₗ[i] Q) (x) : (map L x).snd = L x.snd := rfl

lemma map_comp_incl (L : M →ₛₗ[i] Q) :
    (map L).comp (incl A M) = (incl B Q).comp i := by
  ext <;> simp [incl_apply]

lemma map_comp (h : i.comp f = g) (L : M →ₛₗ[i] Q) :
    (map L).comp ((incl A M).comp f) = (incl B Q).comp g := by
  rw [← RingHom.comp_assoc, map_comp_incl, RingHom.comp_assoc, h]

variable (A M N) in
lemma setPullback :
    SetPullback (map (LinearMap.fst A M N)) (map (LinearMap.snd A M N))
      (proj A M) (proj A N) where
  comm _ := rfl
  ext h k := by
    have h₁ := congrArg TrivSqZeroExt.fst h
    have h₂ := congrArg TrivSqZeroExt.snd h
    have h₃ := congrArg TrivSqZeroExt.snd k
    exact TrivSqZeroExt.ext h₁ (Prod.ext h₂ h₃)
  lift a b h := ⟨⟨a.fst,(a.snd,b.snd)⟩,rfl,TrivSqZeroExt.ext h rfl⟩

end SplitSq

open SplitSq (proj incl)

namespace Sch

variable {X Y Z : Sch R}

/-- Tangent vectors with coefficients: points over the split square-zero extension. -/
def Split (X : Sch R) (x : X.pt f) (M : Type) [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] : Type :=
  {v : X.pt ((incl A M).comp f) // X.map (g := f) (proj A M) rfl v = x}

/-- Tangent module. -/
abbrev Tangent (X : Sch R) (x : X.pt f) :=
  X.Split x A

variable {x : X.pt f} {y : X.pt g} {z : X.pt k}

namespace Split

abbrev val (v : X.Split x M) : X.pt ((incl A M).comp f) := Subtype.val v

@[ext]
lemma ext {u v : X.Split x M} (h : u.val = v.val) : u = v := Subtype.ext h

lemma reduce (v : X.Split x M) : X.map (g := f) (proj A M) rfl v.val = x :=
  v.property

instance : Zero (X.Split x M) :=
  ⟨⟨X.map (incl A M) rfl x, by rw [map_map]; exact X.map_id _⟩⟩

lemma zero_val : (0 : X.Split x M).val = X.map (incl A M) rfl x := rfl

/-- Map tangent vectors along a ring and coefficient module map.
For the bundled semilinear version see `mapLinear`. -/
def map (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y) (L : M →ₛₗ[i] Q)
    (v : X.Split x M) : X.Split y Q :=
  ⟨X.map _ (SplitSq.map_comp hi L) v.val, by
    have e := (congrArg (X.map i hi) v.reduce).trans h
    rw [map_map] at e ⊢
    exact e⟩

variable (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y)

lemma map_val (L : M →ₛₗ[i] Q) (v : X.Split x M) :
    (map i hi h L v).val = X.map _ (SplitSq.map_comp hi L) v.val := rfl

lemma map_map_eq {i : A →+* B} {j : B →+* C} {r : A →+* C}
    {hi : i.comp f = g} {hj : j.comp g = k} {hr : r.comp f = k}
    {ei : X.map i hi x = y} {ej : X.map j hj y = z} {er : X.map r hr x = z}
    {L : M →ₛₗ[i] Q} {L' : Q →ₛₗ[j] T} {L'' : M →ₛₗ[r] T}
    (he : j.comp i = r) (hL : ∀ m, L' (L m) = L'' m) (v : X.Split x M) :
    map j hj ej L' (map i hi ei L v) = map r hr er L'' v := by
  ext
  rw [map_val, map_val, map_val, X.map_map]
  apply X.map_congr
  ext
  · exact RingHom.congr_fun he _
  · exact hL _

@[simp]
lemma map_zero_coeff (v : X.Split x M) :
    map i hi h (0 : M →ₛₗ[i] Q) v = 0 := by
  ext
  rw [map_val, zero_val]
  have e := (congrArg (X.map i hi) v.reduce).trans h
  rw [← e, X.map_map, X.map_map]
  apply X.map_congr
  ext <;> rfl

/-- Mapping the coefficient module. -/
def post (L : M →ₗ[A] N) (v : X.Split x M) : X.Split x N :=
  map (.id A) rfl (X.map_id _) L v

lemma post_val (L : M →ₗ[A] N) (v : X.Split x M) :
    (post L v).val = X.map _ (SplitSq.map_comp (g := f) (f := f) rfl L) v.val := rfl

@[simp]
lemma post_zero_coeff (v : X.Split x M) : post (0 : M →ₗ[A] N) v = 0 :=
  map_zero_coeff _ _ _ _

@[simp]
lemma post_id (v : X.Split x M) : post LinearMap.id v = v :=
  ext (X.map_id v.val)

lemma post_post (L' : N →ₗ[A] P) (L : M →ₗ[A] N) (v : X.Split x M) :
    post L' (post L v) = post (L'.comp L) v :=
  map_map_eq rfl (fun _ => rfl) _

lemma exists_pair (u : X.Split x M) (v : X.Split x N) :
    ∃ w : X.Split x (M × N), post (LinearMap.fst A M N) w = u ∧
      post (LinearMap.snd A M N) w = v := by
  have sq := Sch.setPullback (X := X) (SplitSq.setPullback A M N) (SplitSq.nilSurj_proj A N)
    (c := f) (SplitSq.map_comp (f := f) (g := f) rfl _) (SplitSq.map_comp (g := f) rfl _) rfl rfl
  obtain ⟨w,h₁,h₂⟩ := sq.lift u.val v.val (u.reduce.trans v.reduce.symm)
  refine ⟨⟨w,?_⟩, ext h₁, ext h₂⟩
  have e := u.reduce
  rw [← h₁, X.map_map] at e
  exact e

lemma pair_ext {u v : X.Split x (M × N)}
    (h₁ : post (LinearMap.fst A M N) u = post (LinearMap.fst A M N) v)
    (h₂ : post (LinearMap.snd A M N) u = post (LinearMap.snd A M N) v) :
    u = v := by
  have sq := Sch.setPullback (X := X) (SplitSq.setPullback A M N) (SplitSq.nilSurj_proj A N)
    (c := f) (SplitSq.map_comp (f := f) (g := f) rfl _) (SplitSq.map_comp (g := f) rfl _) rfl rfl
  have k₁ := congrArg val h₁
  have k₂ := congrArg val h₂
  exact ext (sq.ext k₁ k₂)

instance : Add (X.Split x M) :=
  ⟨fun u v => post (LinearMap.fst A M M + LinearMap.snd A M M) (exists_pair u v).choose⟩

lemma post_sum (w : X.Split x (M × M)) :
    post (LinearMap.fst A M M + LinearMap.snd A M M) w =
      post (LinearMap.fst A M M) w + post (LinearMap.snd A M M) w :=
  congrArg _ ((exists_pair (post (LinearMap.fst A M M) w)
    (post (LinearMap.snd A M M) w)).choose_spec.elim fun h₁ h₂ => pair_ext h₁.symm h₂.symm)

lemma post_map {Q' : Type} [AddCommGroup Q'] [Module B Q'] [Module Bᵐᵒᵖ Q']
    [IsCentralScalar B Q'] (L' : Q →ₗ[B] Q') (L : M →ₛₗ[i] Q) (v : X.Split x M) :
    post L' (map i hi h L v) = map i hi h (L'.comp L) v :=
  map_map_eq rfl (fun _ => rfl) _

lemma map_post (L' : N →ₛₗ[i] Q) (L : M →ₗ[A] N) (v : X.Split x M) :
    map i hi h L' (post L v) = map i hi h (L'.comp L) v :=
  map_map_eq rfl (fun _ => rfl) _

lemma map_add_coeff (L L' : M →ₛₗ[i] Q) (v : X.Split x M) :
    map i hi h (L + L') v = map i hi h L v + map i hi h L' v := by
  let K : M →ₛₗ[i] Q × Q :=
    { toFun := fun a => (L a, L' a)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have e := post_sum (map i hi h K v)
  rw [post_map, post_map, post_map] at e
  exact e

lemma post_add_coeff (L L' : M →ₗ[A] N) (v : X.Split x M) :
    post (L + L') v = post L v + post L' v :=
  map_add_coeff _ _ _ _ _ _

@[simp]
lemma map_add_vec (L : M →ₛₗ[i] Q) (u v : X.Split x M) :
    map i hi h L (u + v) = map i hi h L u + map i hi h L v := by
  obtain ⟨w,rfl,rfl⟩ := exists_pair u v
  rw [← post_add_coeff, map_post, LinearMap.comp_add, map_add_coeff, map_post, map_post]

@[simp]
lemma post_add (L : M →ₗ[A] N) (u v : X.Split x M) :
    post L (u + v) = post L u + post L v :=
  map_add_vec _ _ _ _ _ _

/-- Rescale infinitesimals. -/
def scale (a : A) (v : X.Split x M) : X.Split x M :=
  post (a • LinearMap.id) v

lemma scale_one (v : X.Split x M) : scale 1 v = v := by
  rw [scale, one_smul, post_id]

lemma scale_zero (v : X.Split x M) : scale 0 v = 0 := by
  rw [scale, zero_smul, post_zero_coeff]

lemma scale_add (a b : A) (v : X.Split x M) :
    scale (a+b) v = scale a v + scale b v := by
  rw [scale, add_smul, post_add_coeff]; rfl

lemma scale_mul (a b : A) (v : X.Split x M) :
    scale (a*b) v = scale a (scale b v) := by
  rw [scale, scale, scale, post_post]
  congr 1
  ext
  simp [mul_smul]

instance : AddCommGroup (X.Split x M) where
  nsmul n := scale n
  nsmul_zero v := by change scale _ _ = _; rw [Nat.cast_zero, scale_zero]
  nsmul_succ n v := by
    change scale (n.succ : A) v = scale _ _ + v; rw [Nat.cast_succ, scale_add, scale_one]
  neg := scale (-1)
  zsmul n := scale n
  zsmul_zero' v := by change scale _ _ = _; rw [Int.cast_zero, scale_zero]
  zsmul_succ' n v := by
    change scale _ _ = scale _ _ + v
    rw [Int.cast_natCast, Nat.cast_succ, scale_add, scale_one, Int.cast_natCast]
  zsmul_neg' n v := by
    change scale _ _ = scale (-1) (scale _ _)
    rw [← scale_mul, show Int.negSucc n = -(n.succ : ℤ) from rfl, Int.cast_neg, neg_one_mul]
  neg_add_cancel v := by
    simpa only [scale_one, neg_add_cancel, scale_zero] using (scale_add (-1) 1 v).symm
  zero_add v := by simpa only [scale_zero, scale_one, zero_add] using (scale_add 0 1 v).symm
  add_zero v := by simpa only [scale_zero, scale_one, add_zero] using (scale_add 1 0 v).symm
  add_comm u v := by
    obtain ⟨w,rfl,rfl⟩ := exists_pair u v
    rw [← post_add_coeff, ← post_add_coeff, add_comm]
  add_assoc u v w := by
    obtain ⟨a,rfl,rfl⟩ := exists_pair u v
    obtain ⟨b,rfl,rfl⟩ := exists_pair a w
    rw [post_post, post_post, ← post_add_coeff, ← post_add_coeff,
      ← post_add_coeff, ← post_add_coeff, add_assoc]

@[simp] lemma map_zero_vec (L : M →ₛₗ[i] Q) : map i hi h L 0 = 0 :=
  (add_left_cancel ((map_add_vec i hi h L 0 0).symm.trans (by rw [add_zero, add_zero])))

@[simp] lemma post_zero (L : M →ₗ[A] N) : post (x := x) L 0 = 0 :=
  map_zero_vec _ _ _ _

section

variable {D E : Type*} [CommSemiring D] [CommSemiring E] [Algebra D A] [Algebra E A]

instance : SMul D (X.Split x M) := ⟨fun a => scale (algebraMap D A a)⟩

lemma smul_eq_scale (a : D) (v : X.Split x M) :
    a • v = scale (algebraMap D A a) v := rfl

instance : Module D (X.Split x M) where
  one_smul v := by rw [smul_eq_scale, map_one, scale_one]
  zero_smul v := by rw [smul_eq_scale, map_zero, scale_zero]
  mul_smul a b v := by simp only [smul_eq_scale, map_mul, scale_mul]
  add_smul a b v := by simp only [smul_eq_scale, map_add, scale_add]
  smul_zero _ := post_zero _
  smul_add _ _ _ := post_add _ _ _

instance [SMul D E] [IsScalarTower D E A] : IsScalarTower D E (X.Split x M) where
  smul_assoc a b v := by
    have h := smul_assoc a b (1 : A)
    rw [Algebra.smul_def, Algebra.smul_def a, Algebra.smul_def b, mul_one, mul_one] at h
    simp only [smul_eq_scale, h, scale_mul]

instance : SMulCommClass D E (X.Split x M) where
  smul_comm a b v := by simp only [smul_eq_scale, ← scale_mul, mul_comm]

end

lemma smul_eq_post (a : A) (v : X.Split x M) :
    a • v = post (a • LinearMap.id) v := rfl

@[simp]
lemma map_smul_vec (L : M →ₛₗ[i] Q) (a : A) (v : X.Split x M) :
    map i hi h L (a • v) = i a • map i hi h L v := by
  rw [smul_eq_post, smul_eq_post, map_post, post_map]
  congr 1
  ext
  simp

@[simp]
lemma post_smul (L : M →ₗ[A] N) (a : A) (v : X.Split x M) :
    post L (a • v) = a • post L v :=
  map_smul_vec _ _ _ _ _ _

lemma post_smul_coeff (a : A) (L : M →ₗ[A] N) (v : X.Split x M) :
    post (a • L) v = a • post L v := by
  rw [smul_eq_post, post_post]
  rfl

/-- `map` as a semilinear map. -/
def mapLinear (L : M →ₛₗ[i] Q) :
    X.Split x M →ₛₗ[i] X.Split y Q where
  toFun := map i hi h L
  map_add' := map_add_vec _ _ _ _
  map_smul' := map_smul_vec _ _ _ _

@[simp]
lemma mapLinear_apply (L : M →ₛₗ[i] Q) (v) :
    mapLinear i hi h L v = map i hi h L v := rfl

/-- `post` as an A-linear operation on linear maps. -/
def postLinear (X : Sch R) (x : X.pt f) :
    (M →ₗ[A] N) →ₗ[A] (X.Split x M →ₗ[A] X.Split x N) where
  toFun := mapLinear _ _ (X.map_id _)
  map_add' _ _ := LinearMap.ext (post_add_coeff _ _)
  map_smul' _ _ := LinearMap.ext (post_smul_coeff _ _)

@[simp]
lemma postLinear_apply (L : M →ₗ[A] N) (v : X.Split x M) :
    postLinear X x L v = post L v := rfl

/-- If the coefficient module doesn't change, neither does this variant
of the tangent module, even if the ring of scalars changes. -/
lemma bijective_map (L : M →ₛₗ[i] Q) (hL : Function.Bijective L) :
    Function.Bijective (map i hi h L) := by
  have sq₀ : SetPullback (proj A M) (SplitSq.map L) i (proj B Q) := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro _ _ h₁ h₂
      have e := congrArg TrivSqZeroExt.snd h₂
      exact TrivSqZeroExt.ext h₁ (hL.1 e)
    · intro a b e
      obtain ⟨m,hm⟩ := hL.2 b.snd
      exact ⟨⟨a,m⟩,rfl,TrivSqZeroExt.ext e hm⟩
  have sq := Sch.setPullback (X := X) sq₀ (SplitSq.nilSurj_proj B Q)
    (a := f) rfl (SplitSq.map_comp hi L) hi rfl
  constructor
  · intro v w e
    have k := congrArg val e
    exact ext (sq.ext (v.reduce.trans w.reduce.symm) k)
  · intro v
    obtain ⟨w,h₁,h₂⟩ := sq.lift x v.val (h.trans v.reduce.symm)
    exact ⟨⟨w,h₁⟩,ext h₂⟩

end Split

/-- Functoriality in coefficient ring. -/
def tangentMap (X : Sch R) {x : X.pt f} {y : X.pt g}
    (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y) :
    X.Tangent x →ₛₗ[i] X.Tangent y :=
  Split.mapLinear i hi h i.toSemilinearMap

lemma tangentMap_val (i : A →+* B) (hi : i.comp f = g) (h : X.map i hi x = y) (v) :
    (X.tangentMap i hi h v).val =
      X.map (DualNum.map i) (SplitSq.map_comp hi i.toSemilinearMap) v.val := rfl

lemma tangentMap_id (v : X.Tangent x) :
    X.tangentMap (.id A) rfl (X.map_id _) v = v :=
  Split.post_id v

lemma tangentMap_tangentMap_eq {i : A →+* B} {j : B →+* C} {r : A →+* C}
    {hi : i.comp f = g} {hj : j.comp g = k} {hr : r.comp f = k}
    {ei : X.map i hi x = y} {ej : X.map j hj y = z} {er : X.map r hr x = z}
    (he : j.comp i = r) (v : X.Tangent x) :
    X.tangentMap j hj ej (X.tangentMap i hi ei v) = X.tangentMap r hr er v :=
  Split.map_map_eq (hi := hi) (hj := hj) (hr := hr) (ei := ei) (ej := ej) (er := er)
    he (RingHom.congr_fun he) _

namespace NatHom

variable (u : X ⟶ Y) {x' : Y.pt f} (hx : u.app f x = x')
    {y' : Y.pt g} (hy : u.app g y = y')

def splitFn (v : X.Split x M) : Y.Split x' M :=
  ⟨u.app _ v.val, by rw [← u.naturality, v.reduce, hx]⟩

lemma splitFn_post (L : M →ₗ[A] N) (v : X.Split x M) :
    u.splitFn hx (Split.post L v) = Split.post L (u.splitFn hx v) :=
  Split.ext (u.naturality _ (SplitSq.map_comp (f := f) (g := f) rfl L) _)

/-- Tangent map with coefficients at given pair of points. -/
def splitTo (hx : u.app f x = x') (M : Type) [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    X.Split x M →ₗ[A] Y.Split x' M where
  toFun := u.splitFn hx
  map_add' v w := by
    obtain ⟨a,rfl,rfl⟩ := Split.exists_pair v w
    rw [← Split.post_add_coeff, splitFn_post, splitFn_post, splitFn_post, Split.post_add_coeff]
  map_smul' a v := u.splitFn_post hx _ _

/-- Tangent map with coefficients. -/
abbrev split (x : X.pt f) (M : Type) [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    X.Split x M →ₗ[A] Y.Split (u.app _ x) M :=
  u.splitTo rfl M

/-- Tangent map at given pair of points. -/
abbrev tangentTo (hx : u.app f x = x') : X.Tangent x →ₗ[A] Y.Tangent x' :=
  u.splitTo hx A

/-- Tangent map. -/
abbrev tangent (x : X.pt f) : X.Tangent x →ₗ[A] Y.Tangent (u.app _ x) :=
  u.split x A

lemma splitTo_val (v) : (u.splitTo hx M v).val = u.app _ v.val := rfl

lemma split_val (x : X.pt f) (v) : (u.split x M v).val = u.app _ v.val := rfl

lemma tangentTo_val (v) : (u.tangentTo hx v).val = u.app _ v.val := rfl

lemma tangent_val (x : X.pt f) (v) : (u.tangent x v).val = u.app _ v.val := rfl

lemma splitTo_post (L : M →ₗ[A] N) (v : X.Split x M) :
    u.splitTo hx N (Split.post L v) = Split.post L (u.splitTo hx M v) :=
  u.splitFn_post hx L v

lemma splitTo_map (i : A →+* B) (hi : i.comp f = g)
    (h : X.map i hi x = y) (h' : Y.map i hi x' = y') (L : M →ₛₗ[i] Q)
    (v : X.Split x M) :
    u.splitTo hy Q (Split.map i hi h L v) =
      Split.map i hi h' L (u.splitTo hx M v) :=
  Split.ext (u.naturality _ (SplitSq.map_comp hi L) _)

lemma tangentTo_map (i : A →+* B) (hi : i.comp f = g)
    (h : X.map i hi x = y) (h' : Y.map i hi x' = y') (v : X.Tangent x) :
    u.tangentTo hy (X.tangentMap i hi h v) = Y.tangentMap i hi h' (u.tangentTo hx v) :=
  u.splitTo_map hx hy i hi h h' _ _

variable (M) in
lemma split_comp (w : Y ⟶ Z) (x : X.pt f) :
    (u ≫ w).split x M = (w.split (u.app f x) M).comp (u.split x M) :=
  rfl

lemma tangent_comp (w : Y ⟶ Z) (x : X.pt f) :
    (u ≫ w).tangent x = (w.tangent (u.app f x)).comp (u.tangent x) :=
  rfl

end NatHom

section

variable {a : R →+* B} {b : B →+* A}

lemma tangent_bc (u : X ⟶ Y) (x : (X.bc a).pt b) :
    (u.bc a).tangent x = u.tangent (f := b.comp a) x := rfl

variable (M) in
lemma split_bc (u : X ⟶ Y) (x : (X.bc a).pt b) :
    (u.bc a).split x M = u.split (f := b.comp a) x M := rfl

end

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
