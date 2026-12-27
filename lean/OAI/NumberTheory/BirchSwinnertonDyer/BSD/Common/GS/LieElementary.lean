module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# Lie algebra of the multiplicative and additive groups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T}

namespace Gm

lemma lie_fst (x : (Gm R).Lie) : x.val.toMul.val.fst = 1 :=
  congrArg (fun y => y.toMul.val) x.reduce_eq_zero

/-- The logarithmic differential at the identity identifies the Lie algebra
of the multiplicative group with the scalars. -/
def dlog (R : Type) [CommRing R] : (Gm R).Lie ≃ₗ[R] R where
  toFun x := x.val.toMul.val.snd
  map_add' x y := by
    change (x.val.toMul.val * y.val.toMul.val).snd = _
    simp [lie_fst, add_comm]
  map_smul' r x := rfl
  invFun y :=
    { val := Additive.ofMul
        { val := ⟨1, y⟩
          inv := ⟨1, -y⟩
          val_inv := by ext <;> simp
          inv_val := by ext <;> simp }
      reduce_eq_zero := by
        apply Additive.toMul.injective
        exact Units.ext rfl }
  left_inv x := by
    ext1
    apply Additive.toMul.injective
    exact Units.ext (TrivSqZeroExt.ext (lie_fst x).symm rfl)
  right_inv _ := rfl

lemma dlog_apply (x : (Gm R).Lie) : dlog R x = x.val.toMul.val.snd := rfl

lemma dlog_symm_val (r : R) :
    ((dlog R).symm r).val.toMul.val = ⟨1, r⟩ := rfl

@[simp] lemma dlog_lieMap (i : S →+* T) (h : i.comp f = g)
    (x : ((Gm R).bc f).Lie) :
    dlog T ((Gm R).lieMap i h x) = i (dlog S x) := rfl

@[simp] lemma dlog_lieBaseChange (f : R →+* S) (x : (Gm R).Lie) :
    dlog S ((Gm R).lieBaseChange f x) = f (dlog R x) := rfl

variable [Algebra R S] [Algebra R T]

@[simp] lemma dlog_lieExtend (x : (Gm R).Lie) :
    dlog S ((Gm R).lieExtend S x) = algebraMap R S (dlog R x) := rfl

@[simp] lemma dlog_lieMapOver (i : S →ₐ[R] T) (x : (Gm R).LieOver S) :
    dlog T ((Gm R).lieMapOver i x) = i (dlog S x) := rfl

@[simp] lemma dlog_lieExtendOver [Algebra S T] [IsScalarTower R S T]
    (x : (Gm R).LieOver S) :
    dlog T ((Gm R).lieExtendOver S T x) = algebraMap S T (dlog S x) := rfl

lemma dlog_gal (σ : S ≃ₐ[R] S) (x : (Gm R).LieOver S) :
    dlog S (σ • x) = σ (dlog S x) := rfl

end Gm

namespace Ga

lemma lie_fst (x : (Ga R).Lie) : (x.val : DualNumber R).fst = 0 :=
  x.reduce_eq_zero

/-- Standard differential on the additive group. -/
def d (R : Type) [CommRing R] : (Ga R).Lie ≃ₗ[R] R where
  toFun x := (x.val : DualNumber R).snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨0, y⟩, rfl⟩
  left_inv x := Lie.ext (TrivSqZeroExt.ext (lie_fst x).symm rfl)
  right_inv _ := rfl

lemma d_apply (x : (Ga R).Lie) : d R x = (x.val : DualNumber R).snd := rfl

lemma d_symm_val (r : R) : ((d R).symm r).val = ⟨0, r⟩ := rfl

@[simp] lemma d_lieMap (i : S →+* T) (h : i.comp f = g)
    (x : ((Ga R).bc f).Lie) :
    d T ((Ga R).lieMap i h x) = i (d S x) := rfl

@[simp] lemma d_lieBaseChange (f : R →+* S) (x : (Ga R).Lie) :
    d S ((Ga R).lieBaseChange f x) = f (d R x) := rfl

variable [Algebra R S] [Algebra R T]

@[simp] lemma d_lieExtend (x : (Ga R).Lie) :
    d S ((Ga R).lieExtend S x) = algebraMap R S (d R x) := rfl

@[simp] lemma d_lieMapOver (i : S →ₐ[R] T) (x : (Ga R).LieOver S) :
    d T ((Ga R).lieMapOver i x) = i (d S x) := rfl

@[simp] lemma d_lieExtendOver [Algebra S T] [IsScalarTower R S T]
    (x : (Ga R).LieOver S) :
    d T ((Ga R).lieExtendOver S T x) = algebraMap S T (d S x) := rfl

lemma d_gal (σ : S ≃ₐ[R] S) (x : (Ga R).LieOver S) :
    d S (σ • x) = σ (d S x) := rfl

end Ga

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
