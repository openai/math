module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

/-!
# Converting between presentations of group schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD.Common

variable {R : Type} [CommRing R] {K : Type} [Field K]

@[instance_reducible]
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.spec (G : GS R) : Points R := ⟨G.pt, G.map⟩

namespace Points

open CategoryTheory

@[instance_reducible]
def modelEquiv (X : Points R) :
    X.Model ≃ SchemeModel (@X.pt) (fun i h => X.map i h) where
  toFun m := ⟨m.obj, m.equiv, fun i h x => by ext1; exact m.naturality i h x⟩
  invFun m := ⟨m.obj, m.equiv, fun i h x => congrArg (fun f => f.left) (m.naturality i h x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
def gs (X : Points R) (h : Nonempty X.Model) : GS R :=
  ⟨X.pt, X.map, h.map X.modelEquiv⟩

@[instance_reducible]
def homEquiv (X Y : GS R) : X.spec.Hom Y.spec ≃ (X ⟶ Y) where
  toFun f := ⟨f.app, f.naturality⟩
  invFun f := ⟨f.app, f.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace IsAV
variable {A : Points K}

lemma model (h : A.IsAV) : Nonempty A.Model := ⟨h.choose⟩

@[instance_reducible]
def av (h : A.IsAV) : AV K :=
  ⟨A.gs h.model, ⟨by
    obtain ⟨m, hp, hs, hi⟩ := id h
    exact ⟨modelEquiv A m, hs, hp, hi⟩⟩⟩

end IsAV

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.spec_isAV (A : AV K) : A.spec.IsAV := by
  obtain ⟨m, hs, hp, hi⟩ := A.isAV.exists_model
  exact ⟨A.spec.modelEquiv.symm m, hp, hs, hi⟩

lemma IsAV.bc {A : Points K} (h : A.IsAV) {L : Type} [Field L] (f : K →+* L) :
    (A.bc f).IsAV :=
  (h.av.bc f).spec_isAV

end Points

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
