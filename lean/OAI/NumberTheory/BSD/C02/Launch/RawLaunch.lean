module

public import OAI.NumberTheory.BSD.C02.Launch.Base
public import OAI.NumberTheory.BSD.C02.Mosaic.Seed
public import OAI.NumberTheory.BSD.C03.Realize.Raw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G Realize Mosaic Shape ShaFiniteness.AddSeed

/-- Generic array realization. -/
structure ArrayLaunch {V : Type} {ν : V → ℝ} (S : Stage ν) {G : ShaFiniteness.Stage} [G.Tensor]
    (M : (seed S.F).Model G) [M.Monoidal] where
  post (I : Slots) (a : Atom S.F) : Pixel S (S.F.copy I ▣ a.reg) (M.obj (array I a))
  vol_array (I : Slots) (a : Atom S.F) :
    (M.obj (array I a)).vol = (Fintype.card I : ℝ) * a.wt

  perm (I J : Slots) (a : Atom S.F) (e : I ≃ J) (z) :
    post J a (objAct (S.F.perm I J e ⊠ᵍ S.F.id a.reg) z) =
      (M.map (send e (fun _ => .refl a))).map (post I a z)
  ctrl (I : Slots) (a b : Atom S.F) (g : I → Atom.Move a b) (z) :
    post I b (objAct (S.F.ctrl I (fun i => (g i).g)) z) =
      (M.map (send (x := array I a) (y := array I b) (fun i => i) g)).map (post I a z)
  mix (I : Slots) (a : Atom S.F) (g : I.GLQ) (z) :
    post I a (objMix I g z) = (M.map (rational a (Win.mat I g))).map (post I a z)
  block (I J : Slots) (a : Atom S.F) (z) :
    post (I.prod J) a (objAct (Win.fuse I J a.reg) (objStack I z)) =
      Finset.univ.sup fun i : I => (M.map (send (x := array J a) (y := array (I.prod J) a)
        (fun j => (i, j)) (fun _ => .refl a))).map (post J a (z i))
  cylR (I J : Slots) (a b : Atom S.F) (z) :
    post (I.prod J) (a.mul b) (objAct (S.F.shuffle _ _ _ _ ≫ᵍ S.F.fuse I J ⊠ᵍ S.F.id _)
      (HeckeWeil.G.cylR z (S.F.copy J ▣ b.reg))) =
      (M.tensIso (array I a) (array J b)).symm.hom.map (post I a z ⊗ₛ ⊤)
  cylL (I J : Slots) (a b : Atom S.F) (z) :
    post (I.prod J) (a.mul b) (objAct (S.F.shuffle _ _ _ _ ≫ᵍ S.F.fuse I J ⊠ᵍ S.F.id _)
      (HeckeWeil.G.cylL (S.F.copy I ▣ a.reg) z)) =
      (M.tensIso (array I a) (array J b)).symm.hom.map (⊤ ⊗ₛ post J b z)

/-- A measurement-preserving realization by a raw object; compare `Launch.Badge`. -/
structure Postcard {V : Type} {ν : V → ℝ} {S : Stage ν} (Λ : ℝ) (R : Raw ν)
    {a : S.F} {x : R.P.Obj} (cut : Pixel S a (R.F.obj x)) : Prop where
  h_cut (z) : R.h x (cut z) = ↑(Λ * (R.F.obj x).vol) * S.h (ind z)
  local_inf (v : V) {t : ℝ} (ht : 0 ≤ t) (z w) :
    len ((R.con x).spec v (cut z) (Λ * t) ⊓ (R.con x).spec v (cut w) (Λ * t)) =
      Λ * (R.F.obj x).vol * len (S.R v (dil t (ind z)) ⊓ S.R v (dil t (ind w)))

/-- Raw data using shapes as the seed. -/
structure Shaped {V : Type} (ν : V → ℝ) (F : Frame) where
  G : ShaFiniteness.Stage
  [full : G.Full]
  [bounded : G.Bounded]
  [tensor : G.Tensor]
  [vol : G.TensorVol]
  [flat : G.TensorFlat]

  model : (seed F).Model G
  [monoidal : model.Monoidal]

  con (x : Shape F) : Console ν (model.obj x).Cut
  h (x : Shape F) : (model.obj x).Cut → WithTop ℝ
  latProd {x y : Shape F} {v} : (con x).Lat v → (con y).Lat v → (con (x.sum y)).Lat v
  latTens {x y : Shape F} {v} : (con x).Lat v → (con y).Lat v → (con (x.box y)).Lat v

variable {V : Type} {ν : V → ℝ} {F : Frame}

namespace Shaped

attribute [instance] full bounded tensor vol flat monoidal

abbrev raw (R : Shaped ν F) : Raw ν where
  G := R.G
  P := seed F
  F := R.model
  con := R.con
  h := R.h
  latProd := R.latProd
  latTens := R.latTens

end Shaped

/-- Raw realization on array shapes. -/
structure RawLaunch (S : Stage ν) (Λ : ℝ) (R : Shaped ν S.F) extends ArrayLaunch S R.model where
  card (I : Slots) (a : Atom S.F) :
    Postcard Λ R.raw (post I a)

  /-- Every cut is assembled from array cuts, using direct sums
  and height-preserving isomorphisms. -/
  coverage (p : ∀ x : Shape S.F, (R.model.obj x).Cut → Prop)
      (arr : ∀ I a z, p _ (post I a z))
      (iso : ∀ (x y : (seed S.F).Obj) (e : x ≅ₚ y) (X),
        R.h y ((R.model.map e.hom).map X) = R.h x X → p x X → p y ((R.model.map e.hom).map X))
      (prod : ∀ x y X Y, p x X → p y Y → p (x.sum y) (R.raw.prodCut X Y)) :
    ∀ x X, p x X

end OAI.NumberTheory.BSD.C02
