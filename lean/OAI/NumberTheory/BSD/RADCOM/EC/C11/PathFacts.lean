module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Tensor

/-!
# Probe section bundles: existence, projections and multiplication
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

class PathFacts : Prop where
  hasRel_path {I : Type} [Fintype I] {L : Line M} {q}
      (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ) :
      HasRel (family (path a w) L) q.toNat
  hasRel_surf {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) :
      HasRel (family (𝟙 surf) L) B.det.toNat

  pathRows_left {I : Type} [Fintype I] {L : Line M} {q}
      (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ)
      {S : Finset Γ} (hS : q < S.card) :
      Mat.SplitMono (pathRows a w L q S)
  pathRows_right {I : Type} [Fintype I] {L : Line M} {q}
      (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ)
      {S : Finset Γ} [DecidableEq (↥S)] (hS : (S.card : ℤ) < q) :
      Mat.SplitEpi (pathRows a w L q S)
  surfRows_left {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
      {S : Finset Tor2} {S₁ S₂ : Finset Γ}
      (h₁ : B 0 0 < S₁.card) (h₂ : B 1 1 < S₂.card)
      (hS : ∀ x ∈ S₁, ∀ y ∈ S₂, ![x,y] ∈ S) :
      Mat.SplitMono (surfRows L B S)

  pathRow_mul {I : Type} [Fintype I] {L L' : Line M} {q q'}
      (h : IsTwist L q) (hq : 0 < q) (h' : IsTwist L' q') (hq' : 0 < q')
      (a : I → Γ) (w : I → ℤ)
      {u} (hu : u ∈ code (L'-L)) :
      ∃ f ∈ (pathVB a w L q).hom (pathVB a w L' q'),
        ∀ x, pathRow a w L' q' x * f = u x • pathRow a w L q x

  pathRow_zero {I : Type} [Fintype I] {L : Line M} {q}
      (h : IsTwist L q) (hq : 0 < q) (a : I → Γ)
      {u} (hu : u ∈ code L) :
      ∃ f ∈ (torLine a).bundle.hom (pathVB a 0 L q),
        ∀ x, pathRow a 0 L q x * f = u x • (1 : Matrix Unit Unit (mp I).Fn)

  pathRow_reindex {I J : Type} [Fintype I] [Fintype J] {L : Line M} {q}
      (h : IsTwist L q) (hq : 0 < q)
      (e : I ≃ J) (a : J → Γ) (w : J → ℤ) :
      ∃ f ∈ ((pathVB (a ∘ e) (w ∘ e) L q).pull (rename e)).hom (pathVB a w L q),
        IsUnit f ∧ ∀ x, pathRow a w L q x * f =
          (pathRow (a ∘ e) (w ∘ e) L q x).map (rename e).comap

  pathRow_blocks {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {L₁ L₂ : Line M} {q₁ q₂} (h₁ : IsTwist L₁ q₁) (h₂ : IsTwist L₂ q₂)
      (hq : 2 ≤ q₁) (hlt : q₁ < q₂)
      (e : I ⊕ J ≃ K) (a : K → Γ) (w : K → ℤ) :
      let l := e ∘ Sum.inl
      let r := e ∘ Sum.inr
      ∃ f ∈ (((pathVB (a ∘ l) (w ∘ l) L₁ q₁).pull (rename l)).tensor
              ((pathVB (a ∘ r) (w ∘ r) L₂ q₂).pull (rename r))).hom
              (pathVB a w (L₁+L₂) (q₁+q₂)),
        Mat.SplitEpi f
        ∧ ∀ x, pathRow a w (L₁+L₂) (q₁+q₂) x * f =
          (Matrix.kronecker
            ((pathRow (a ∘ l) (w ∘ l) L₁ q₁ x).map (rename l).comap)
            ((pathRow (a ∘ r) (w ∘ r) L₂ q₂ x).map (rename r).comap)).submatrix
            (fun _ => ((),())) id

  surfRow_path {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
      (a : Tor2) (w : BVec) (hw : IsCoprime (w 0) (w 1)) :
      ∃ f ∈ (surfVB L B).hom (pathVB a w (L.pull (path a w)) (qval B w)),
        (BinPos (B - outer (perp w)) → Mat.SplitEpi f) ∧
        ∀ x, pathRow a w (L.pull (path a w)) (qval B w) x * f =
          surfRow L B (pathT a w x)

namespace PathFacts
variable [PathFacts]

lemma pathRow_mem [Fintype I] {L : Line M} {q}
    (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ) (x : Γ) :
    pathRow a w L q x ∈ (pathVB a w L q).hom (torLine (pathT a w x)).bundle :=
  pathRow_mem_of_hasRel _ _ h (hasRel_path h hq a w) x

lemma surfRow_mem {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) (x : Tor2) :
    surfRow L B x ∈ (surfVB L B).hom (torLine x).bundle :=
  surfRow_mem_of_hasRel h (hasRel_surf h hp) x

end PathFacts
end OAI.NumberTheory.BSD.RADCOM.C11EC
