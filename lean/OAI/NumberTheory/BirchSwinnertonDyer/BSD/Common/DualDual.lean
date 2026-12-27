module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TrivialGrid

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f : R →+* S} {g : R →+* T} {k : R →+* U} {G H G' H' : GS R}

namespace Biext

open FrameGrid.Triv

def trivial (G H : GS R) : Biext G H where
  obj f := FrameGrid.trivial _ (G.pt f) (H.pt f)
  map i h e := ⟨G.map i h e.x, H.map i h e.y, Units.map i.toMonoidHom e.z⟩
  fst_map _ _ _ := rfl
  snd_map _ _ _ := rfl
  map_h i h _ _ _ := E.ext ((G.map i h).map_add ..) rfl (map_mul ..)
  map_v i h _ _ _ := E.ext rfl ((H.map i h).map_add ..) (map_mul ..)
  line := 1
  frame {S} _ _ :=
    let u := LineMod.Frame.oneEquiv S
    { toFun := fun e => ⟨(e.x,e.y), u e.z⟩
      invFun := fun x => ⟨x.point.1,x.point.2,u.symm x.frame⟩
      left_inv := fun _ => E.ext rfl rfl (u.symm_apply_apply _)
      right_inv := fun x => congrArg (LineBundle.TotalRaw.mk x.point) (u.apply_symm_apply _) }
  point_frame _ := rfl
  frame_smul r e := congrArg (LineBundle.TotalRaw.mk _) (mul_smul r e.z LineMod.Frame.o)
  frame_map i h e := by
    refine congrArg (LineBundle.TotalRaw.mk _) (LineMod.Frame.ext ?_)
    change (LineMod.Frame.oneEquiv _ (Units.map _ e.z)).val =
      i (LineMod.Frame.oneEquiv _ e.z).val
    simp

end Biext

variable {K L L' : Type} [Field K] [Field L] [Field L']
variable {A B C : AV K}

namespace Biext

/-- The biextension universal property, after arbitrary extension of the
base field, testing against other abelian varieties.

Explicitly if P is the universal pairing, then every biextension Q of C and D
and every map f : A → C induce a unique classifying map g : D → B such that
P(x,gy) ≃ Q(fx,y). The f here is simply convenience to also allow testing
against a biextension pulled back in the first argument.

Testing only against abelian varieties suffices to characterize the dual
and the Poincaré biextension: this restricted universal property still
gives uniqueness up to isomorphism, and the classical dual with its Poincaré
bundle has this property. -/
def Universal (P : Biext A.toGS B.toGS) : Prop :=
  ∀ {L : Type} [Field L] (i : K →+* L) {C D : AV L}
    (Q : Biext C.toGS D.toGS) (f : (A.bc i).Hom C),
    ∃! g : D.Hom (B.bc i), (P.bc i).IsAdjoint Q f g

/-- The biduality property. -/
def IsDuality (P : Biext A.toGS B.toGS) : Prop :=
  P.Universal ∧ P.flip.Universal

end Biext

namespace AV

open Classical in
def chosenDual (A : AV K) : Σ B : AV K, Biext A.toGS B.toGS :=
  if h : ∃ P : Σ B : AV K, Biext A.toGS B.toGS, P.2.IsDuality then
    h.choose
  else ⟨A, Biext.trivial _ _⟩

/-- The dual abelian variety via universal biextensions. -/
def dual (A : AV K) : AV K := (chosenDual A).1

/-- The Poincaré bundle with its biextension structure. -/
def poincare (A : AV K) : Biext A.toGS A.dual.toGS := (chosenDual A).2

open Classical in
def dualHom (u : A.Hom B) : B.dual.Hom A.dual :=
  if h : ∃ v, A.poincare.IsAdjoint B.poincare u v then h.choose else 0

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
