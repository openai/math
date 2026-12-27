module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory Log

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}


def coarse (R : Type*) [Ring R] : Plot R where
  Tame _ _ := True
  bit _ := trivial
  sub _ _ := trivial
  mul _ _ := trivial
  reindex _ _ _ := trivial
  sum _ _ _ := trivial
  prod _ _ _ := trivial

abbrev power (W : Wire C) (I : Type) [Finite I] := (W.rect I).obj (ref I)

abbrev coeff [Finite I] (u : I → Label W) := (mix u).obj (ref I)

/-- The operator preserves every subwire tensor. -/
def Keeps [Finite I] (x : End (power W I)) : Prop :=
  ∀ u : I → Label W, ∃ y : End (coeff u),
    mixInc u (ref I) ≫ x.coeHom = y.coeHom ≫ mixInc u (ref I)

variable {D : Type*} [Category* D] [Abelian D] [Length D]
  {B : Box A Pole.H ⥤ D}

abbrev lab (B : Box A Pole.H ⥤ D) :=
  SensorSystem.action (Length.std D).ofReal (RingHom.id (End (B.obj Box.base)))

/-- A finite window in the test, including all spectator axes. -/
structure View (W : Wire C) (f : ℝ) (B : Box A Pole.H ⥤ D) [Finite I] (k : I ↪ A) where
  F : C ⥤ D
  lim : PreservesFiniteLimits F
  colim : PreservesFiniteColimits F
  len_eq (X) : len (F.obj X) = (f ^ Nat.card I)⁻¹ * len X
  iso : (W.rect I).toFunctor ⋙ F ≅ Box.net B k

attribute [instance] View.lim View.colim

attribute [-simp] End.one_def End.mul_def

namespace View

variable [Finite I] {k : I ↪ A} (V : View W f B k)

instance : V.F.Additive := V.F.additive_of_preserves_binary_products

def here : V.F.obj (power W I) ≅ B.obj Box.base :=
  V.iso.app (ref I) ≪≫ B.mapIso (eqToIso (Box.window_base k))

/-- The embedded endomorphism. -/
def emb : End (power W I) →+* End (B.obj Box.base) where
  toFun x := End.coeEnd (V.here.inv ≫ V.F.map x.coeHom ≫ V.here.hom)
  map_one' := by apply End.coeHom_injective; simp
  map_mul' := by intros; apply End.coeHom_injective; simp
  map_zero' := by apply End.coeHom_injective; simp
  map_add' := by intros; apply End.coeHom_injective; simp [Preadditive.comp_add, Preadditive.add_comp]

lemma emb_map (x) :
    (V.emb x).coeHom = V.here.inv ≫ V.F.map x.coeHom ≫ V.here.hom := rfl

end View

variable [SymmetricCategory C]

def join [Finite I] [Finite J] [Finite K] (e : (I ⊕ J) ≃ K)
    (x : End (power W I)) (y : End (power W J)) : End (power W K) :=
  let b := tensorPi.byTwo e (fun _ => W.obj Pole.H)
  End.coeEnd (b.hom ≫ (x.coeHom ⊗ₘ y.coeHom) ≫ b.inv)

/-- Rank test on arbitrary axes with the indicated finite support rings. -/
structure Proofbench (W : Wire C) (f : ℝ) (B : Box A Pole.H ⥤ D) where
  view {I : Type} [Finite I] (k : I ↪ A) : View W f B k
  inj {I : Type} [Finite I] (k : I ↪ A) : Function.Injective (view k).emb
  compat {I J K : Type} [Finite I] [Finite J] [Finite K]
    (e : (I ⊕ J) ≃ K) (k) (x y) :
    (view k).emb (join e x y) =
      (view ((lhs e).trans k)).emb x * (view ((rhs e).trans k)).emb y
  M : Support A (End (B.obj Box.base))
  mem {I : Type} [Finite I] (k : I ↪ A) (a) :
    a ∈ M (Set.range k) ↔ ∃ x, Keeps x ∧ (view k).emb x = a
  sound : ∃ r, (lab B).Sound (coarse _) M r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
