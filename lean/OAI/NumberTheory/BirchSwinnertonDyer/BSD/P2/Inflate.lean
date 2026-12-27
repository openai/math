module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs

/-!
# Passive extension and external sum of twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat
section Generic

variable {I J K P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]

namespace Twist

variable (r : P)

/-- Passive extension as a twist map. -/
@[instance_reducible]
def inflateMap (e : I ↪ J) : TMap (Twist I P S) (Twist J P S) where
  toFun := inflate r e
  lin := extendHom e
  add := inflate_add r e

/-- External sum as a two-input twist map. -/
@[instance_reducible]
def joinMap (e : I ↪ K) (f : J ↪ K) :
    TMap₂ (Twist I P S) (Twist J P S) (Twist K P S) where
  toFun D E := (D.inflate r e).boxplus r (E.inflate r f)
  lin₁ := extendHom e
  lin₂ := extendHom f
  add₁ _ _ _ := by rw [inflate_add, extendHom_apply]; unfold boxplus; abel
  add₂ _ _ _ := by rw [inflate_add, extendHom_apply]; unfold boxplus; abel

@[simp] theorem inflateMap_apply (e : I ↪ J) (D : Twist I P S) :
    inflateMap r e D = D.inflate r e := rfl

@[simp] theorem inflateMap_lin (e : I ↪ J) :
    (inflateMap (S := S) r e).lin = extendHom e := rfl

variable (e : I ↪ K) (f : J ↪ K)

@[simp] theorem joinMap_apply (D : Twist I P S) (E : Twist J P S) :
    joinMap r e f D E = (D.inflate r e).boxplus r (E.inflate r f) := rfl

@[simp] theorem joinMap_lin₁ :
    (joinMap (S := S) r e f).lin₁ = extendHom e := rfl

@[simp] theorem joinMap_lin₂ :
    (joinMap (S := S) r e f).lin₂ = extendHom f := rfl

theorem joinMap_flip :
    (joinMap (S := S) r e f).flip = joinMap r f e :=
  TMap₂.ext (fun _ _ => boxplus_comm ..)

theorem joinMap_left_base :
    (joinMap (S := S) r e f).left (base r) = inflateMap r f :=
  TMap.ext (fun _ => by simp)

theorem joinMap_right_base :
    (joinMap (S := S) r e f).right (base r) = inflateMap r e :=
  TMap.ext (fun _ => by simp)

theorem inflateMap_trans (g : K ↪ J) :
    (inflateMap (S := S) r e).trans (inflateMap r g) = inflateMap r (e.trans g) :=
  TMap.ext (fun _ => inflate_inflate ..)

theorem inflateMap_refl :
    inflateMap (S := S) r (.refl I) = .id (Twist I P S) :=
  TMap.ext (fun _ => inflate_refl ..)

variable {W : Type} [AddCommGroup W] [PartialOrder W] [Mass P W]

variable {r e f} in
theorem Wide.joinMap [Mass S W] [Apart S] [Nulls S]
    [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} {E : Twist J P S} (h : D.Wide) (k : E.Wide)
    (hr : 0 ≤ mass r) (hd : Disjoint (Set.range e) (Set.range f)) :
    (joinMap r e f D E).Wide :=
  Wide.boxplus_inflate e f h k hr hd

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Apart P]
variable (A : Atlas P)

theorem inflateMap_ray (i : I) (b : Bool) (x : Cut W) :
    (inflateMap r e).cut ((A.rays I S).rayCut i b x) = (A.rays K S).rayCut (e i) b x :=
  Subtype.ext (extend_unary e i (A.ray b x))

theorem inflateMap_rays : (inflateMap r e).Rays (A.rays I S) (A.rays K S) :=
  fun i x y => ⟨e i, x, y, inflateMap_ray .., inflateMap_ray ..⟩

theorem joinMap_left_rays (D : Twist I P S) :
    ((joinMap r e f).left D).Rays (A.rays J S) (A.rays K S) :=
  inflateMap_rays r f A

theorem joinMap_right_rays (E : Twist J P S) :
    ((joinMap r e f).right E).Rays (A.rays I S) (A.rays K S) :=
  inflateMap_rays r e A

end Twist

end Generic

namespace AxBlock.Sub

variable {I J K A : Type} {P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {B : AxBlock A I} {C : AxBlock A J} {T : AxBlock A K} {e : I ↪ K} {f : J ↪ K}

theorem inflate (h : B.Sub e T) (r : P) (D : Twist I P S) :
    (D.inflate r e).inflate r T.k = D.inflate r B.k := by
  rw [Twist.inflate_inflate, show e.trans T.k = B.k from Function.Embedding.ext h.eq]

theorem inflate_joinMap (h : B.Sub e T) (k : C.Sub f T) (r : P)
    (D : Twist I P S) (E : Twist J P S) :
    (Twist.joinMap r e f D E).inflate r T.k =
      (D.inflate r B.k).boxplus r (E.inflate r C.k) := by
  rw [Twist.joinMap_apply, Twist.inflate_boxplus, h.inflate, k.inflate]

end AxBlock.Sub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
