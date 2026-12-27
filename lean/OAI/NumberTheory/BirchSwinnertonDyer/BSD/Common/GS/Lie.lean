module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual

/-!
# Lie algebra of a commutative group scheme

Defined by dual numbers. Functorial for morphisms and base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (G : GS R)

lemma map_apply_congr {f : R →+* S} {g : R →+* T} {i j : S →+* T}
    {hi : i.comp f = g} {hj : j.comp f = g} (x : G.pt f) (h : i = j) :
    G.map i hi x = G.map j hj x := by
  cases h; rfl

/-- The Lie algebra via dual numbers. -/
@[ext]
structure Lie where
  val : G.pts (DualNumber R)
  reduce_eq_zero : G.map (g := RingHom.id R) (DualNum.proj R) rfl val = 0

abbrev LieOver (S : Type) [CommRing S] [Algebra R S] : Type :=
  (G.bc (algebraMap R S)).Lie

namespace Lie

lemma val_injective : Function.Injective (@val _ _ G) := fun _ _ h => Lie.ext h

instance : Zero G.Lie := ⟨⟨0, map_zero _⟩⟩

instance : Add G.Lie := ⟨fun x y => ⟨x.val + y.val, by rw [map_add, x.reduce_eq_zero, y.reduce_eq_zero, zero_add]⟩⟩

instance : Neg G.Lie := ⟨fun x => ⟨-x.val, by rw [map_neg, x.reduce_eq_zero, neg_zero]⟩⟩

instance : Sub G.Lie := ⟨fun x y => ⟨x.val - y.val, by rw [map_sub, x.reduce_eq_zero, y.reduce_eq_zero, sub_zero]⟩⟩

variable {G}

@[simp] lemma zero_val : (0 : G.Lie).val = 0 := rfl
@[simp] lemma add_val (x y : G.Lie) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : G.Lie) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : G.Lie) : (x - y).val = x.val - y.val := rfl

@[instance_reducible]
def scale (a : R) (x : G.Lie) : G.Lie where
  val := G.map _ (DualNum.scale_comp_algebraMap a) x.val
  reduce_eq_zero := by
    rw [map_map]
    exact x.reduce_eq_zero

lemma scale_zero_scalar (x : G.Lie) : scale 0 x = 0 := by
  ext
  have e : G.map (f := RingHom.id R) (algebraMap R (DualNumber R))
      (g := algebraMap R _) rfl 0 = 0 := map_zero _
  rw [← x.reduce_eq_zero (G := G)] at e
  rw [map_map] at e
  exact (G.map_apply_congr _ DualNum.scale_zero).trans e

lemma scale_one (x : G.Lie) : scale 1 x = x := by
  ext
  exact (G.map_apply_congr _ DualNum.scale_one).trans (G.map_id x.val)

lemma scale_mul (a b : R) (x : G.Lie) : scale (a * b) x = scale a (scale b x) := by
  ext
  simp only [scale, map_map]
  exact G.map_apply_congr _ (DualNum.scale_mul a b)

variable (G)

lemma pair_ext (p q : G.pts (TrivSqZeroExt R (R × R)))
    (h₁ : let f := TrivSqZeroExt.map (LinearMap.fst R R R)
      G.map f.toRingHom f.comp_algebraMap p = G.map f.toRingHom f.comp_algebraMap q)
    (h₂ : let f := TrivSqZeroExt.map (LinearMap.snd R R R)
      G.map f.toRingHom f.comp_algebraMap p = G.map f.toRingHom f.comp_algebraMap q) :
    p = q := by
  let m := G.model
  have h (f : TrivSqZeroExt R (R × R) →ₐ[R] DualNumber R)
      (eq : G.map f.toRingHom f.comp_algebraMap p = G.map f.toRingHom f.comp_algebraMap q) :
      spMap f.toRingHom ≫ (m.equiv _ p).left = spMap f.toRingHom ≫ (m.equiv _ q).left := by
    have e := (m.naturality _ f.comp_algebraMap p).symm.trans
      ((congrArg (m.equiv _) eq).trans (m.naturality _ f.comp_algebraMap q))
    exact congrArg (fun x => x.left) e
  apply (m.equiv _).injective
  ext1
  exact Arch.pair_ext _ _ (h _ h₁) (h _ h₂)

variable {G}

lemma scale_add_scalar (a b : R) (x : G.Lie) :
    scale (a + b) x = scale a x + scale b x := by
  let q (m : R × R) :=
    TrivSqZeroExt.map (LinearMap.toSpanSingleton R (R × R) m)
  let p (m : R × R) : G.pts (TrivSqZeroExt R (R × R)) :=
    G.map (q m).toRingHom (q m).comp_algebraMap x.val
  have read (ℓ : (R × R) →ₗ[R] R) (m : R × R) :
      G.map (TrivSqZeroExt.map ℓ).toRingHom (TrivSqZeroExt.map ℓ).comp_algebraMap (p m)
        = (scale (ℓ m) x).val := by
    unfold p
    rw [map_map]
    apply map_apply_congr
    apply RingHom.ext; intro z
    apply TrivSqZeroExt.ext
    · simp [q]
    · simp [q, mul_comm]
  have eq : p (a,b) = p (a,0) + p (0,b) := by
    apply pair_ext
    · dsimp only
      rw [map_add, read, read, read]
      simp [scale_zero_scalar]
    · dsimp only
      rw [map_add, read, read, read]
      simp [scale_zero_scalar]
  let ℓ := LinearMap.fst R R R + LinearMap.snd R R R
  have e := read ℓ (a,b)
  rw [eq, map_add, read, read] at e
  ext
  simpa [ℓ] using e.symm

/-- We define even the natural and integer scalar actions via rescaling,
to avoid a module diamond over ℤ. -/
instance smul {A : Type*} [CommSemiring A] [Algebra A R] : SMul A G.Lie :=
  ⟨fun a => scale (algebraMap A R a)⟩

lemma nat_scale (n : ℕ) (x : G.Lie) : (scale (n : R) x).val = n • x.val := by
  induction n with
  | zero => simp [scale_zero_scalar]
  | succ n ih => rw [Nat.cast_succ, scale_add_scalar, scale_one, add_val, ih, succ_nsmul]

lemma int_scale (n : ℤ) (x : G.Lie) : (scale (n : R) x).val = n • x.val := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp [nat_scale]
  · rw [neg_smul, natCast_zsmul, ← nat_scale]
    rw [eq_neg_iff_add_eq_zero, ← add_val, ← scale_add_scalar]
    simp [scale_zero_scalar]

instance : AddCommGroup G.Lie :=
  Function.Injective.addCommGroup _ (val_injective G) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => nat_scale _ _) (fun _ _ => int_scale _ _)

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A R] [Algebra B R]

lemma smul_eq_scale (a : A) (x : G.Lie) : a • x = scale (algebraMap A R a) x := rfl

lemma smul_val (a : R) (x : G.Lie) :
    (a • x).val = G.map (DualNum.scale a) (DualNum.scale_comp_algebraMap a) x.val := rfl

instance : Module A G.Lie where
  one_smul x := by rw [smul_eq_scale, map_one, scale_one]
  zero_smul x := by rw [smul_eq_scale, map_zero, scale_zero_scalar]
  mul_smul a b x := by simp only [smul_eq_scale, map_mul, scale_mul]
  add_smul a b x := by simp only [smul_eq_scale, map_add, scale_add_scalar]
  smul_zero a := by ext; exact map_zero (G.map _ _)
  smul_add a x y := by ext; exact map_add (G.map _ _) _ _

instance [SMul A B] [IsScalarTower A B R] : IsScalarTower A B G.Lie where
  smul_assoc a b x := by
    have h := smul_assoc a b (1 : R)
    rw [Algebra.smul_def, Algebra.smul_def a, Algebra.smul_def b, mul_one, mul_one] at h
    simp only [smul_eq_scale, h, scale_mul]

instance : SMulCommClass A B G.Lie where
  smul_comm a b x := by simp only [smul_eq_scale, ← scale_mul, mul_comm]

@[simps]
def valHom (G : GS R) : G.Lie →+ G.pts (DualNumber R) :=
  ⟨⟨val, rfl⟩, fun _ _ => rfl⟩

end Lie

variable {G} {H I : GS R}

/-- Functoriality on Lie algebras. -/
def NatHom.lie (u : G ⟶ H) : G.Lie →ₗ[R] H.Lie where
  toFun x :=
    { val := u.app _ x.val
      reduce_eq_zero := by rw [← u.naturality, x.reduce_eq_zero, map_zero] }
  map_add' x y := by ext; exact map_add (u.app _) _ _
  map_smul' a x := by
    ext
    exact u.naturality (DualNum.scale a) (DualNum.scale_comp_algebraMap a) x.val

@[simp]
lemma lie_val (u : G ⟶ H) (x : G.Lie) : (u.lie x).val = u.app _ x.val := rfl

@[simp]
lemma id_lie (G : GS R) : (𝟙 G : G ⟶ G).lie = LinearMap.id := rfl

@[simp]
lemma comp_lie (u : G ⟶ H) (v : H ⟶ I) : (u ≫ v).lie = v.lie.comp u.lie := rfl

@[simp]
lemma zero_lie : (0 : G ⟶ H).lie = 0 := rfl

@[simp]
lemma add_lie (u v : G ⟶ H) : (u + v).lie = u.lie + v.lie := rfl

def lieAddHom (G H : GS R) : (G ⟶ H) →+ (G.Lie →ₗ[R] H.Lie) :=
  ⟨⟨NatHom.lie, rfl⟩, add_lie⟩

def lieEquiv (e : G ≅ H) : G.Lie ≃ₗ[R] H.Lie where
  __ := e.hom.lie
  invFun := e.inv.lie
  left_inv x := by
    change (e.hom ≫ e.inv).lie x = x
    simp
  right_inv x := by
    change (e.inv ≫ e.hom).lie x = x
    simp

variable (G) {f : R →+* S} {g : R →+* T}

lemma lieMap_triangle (i : S →+* T) (h : i.comp f = g) :
    (DualNum.map i).comp ((algebraMap S (DualNumber S)).comp f) =
    (algebraMap T (DualNumber T)).comp g := by
  rw [← RingHom.comp_assoc, DualNum.map_comp_algebraMap, RingHom.comp_assoc, h]

/-- Changing the coefficient ring on Lie algebras. -/
def lieMap (i : S →+* T) (h : i.comp f = g) :
    (G.bc f).Lie →ₛₗ[i] (G.bc g).Lie where
  toFun x :=
    { val := G.map _ (lieMap_triangle i h) x.val
      reduce_eq_zero := by
        change G.map (g := g) (DualNum.proj T) _ _ = 0
        have q := congrArg (G.map i h) x.reduce_eq_zero
        change G.map _ _ (G.map _ _ _) = _ at q
        rw [map_map, map_zero] at q
        rw [map_map]
        exact q }
  map_add' _ _ := by ext; exact map_add (G.map _ _) _ _
  map_smul' a x := by
    ext
    change G.map _ _ (G.map _ _ _) = G.map _ _ (G.map _ _ _)
    rw [map_map, map_map]
    exact G.map_apply_congr _ (DualNum.map_comp_scale i a)

lemma lieMap_val (i : S →+* T) (h : i.comp f = g) (x : (G.bc f).Lie) :
    (G.lieMap i h x).val = G.map _ (lieMap_triangle i h) x.val := rfl

@[simp]
lemma lieMap_id (x : (G.bc f).Lie) : G.lieMap (g := f) (.id S) rfl x = x := by
  ext
  exact G.map_id x.val

lemma lieMap_lieMap {U : Type} [CommRing U] {k : R →+* U} (i : S →+* T)
    (hi : i.comp f = g) (j : T →+* U) (hj : j.comp g = k) (x : (G.bc f).Lie) :
    G.lieMap j hj (G.lieMap i hi x) =
      G.lieMap (j.comp i) (ringHom_triangle hi hj) x := by
  ext
  exact G.map_map _ (lieMap_triangle i hi) _ (lieMap_triangle j hj) x.val

lemma NatHom.lieMap_naturality {G : GS R} (u : G ⟶ H) (i : S →+* T)
    (h : i.comp f = g) (x : (G.bc f).Lie) :
    (u.bc g).lie (G.lieMap i h x) = H.lieMap i h ((u.bc f).lie x) := by
  ext
  exact u.naturality _ (lieMap_triangle i h) _

/-- Base change on Lie algebras. -/
@[instance_reducible]
def lieBaseChange (f : R →+* S) : G.Lie →ₛₗ[f] (G.bc f).Lie :=
  G.lieMap (f := .id R) f rfl

lemma NatHom.lie_baseChange {G : GS R} (u : G ⟶ H) (f : R →+* S) (x : G.Lie) :
    (u.bc f).lie (G.lieBaseChange f x) = H.lieBaseChange f (u.lie x) :=
  u.lieMap_naturality (f := .id R) f rfl x

lemma lieMap_lieBaseChange (i : S →+* T) (hi : i.comp f = g) (x : G.Lie) :
    G.lieMap i hi (G.lieBaseChange f x) = G.lieBaseChange g x := by
  subst g
  exact G.lieMap_lieMap (f := .id R) (g := f) f rfl i rfl x

/-- Base change on Lie algebras as a linear map. -/
@[instance_reducible]
def lieExtend (S : Type) [CommRing S] [Algebra R S] : G.Lie →ₗ[R] G.LieOver S where
  toFun x := G.lieBaseChange (algebraMap R S) x
  map_add' := map_add _
  map_smul' a x := (G.lieBaseChange (algebraMap R S)).map_smulₛₗ a x

lemma NatHom.lie_extend {G : GS R} (u : G ⟶ H) (S : Type) [CommRing S]
    [Algebra R S] (x : G.Lie) :
    (u.bc (algebraMap R S)).lie (G.lieExtend S x) = H.lieExtend S (u.lie x) :=
  u.lie_baseChange _ x

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
