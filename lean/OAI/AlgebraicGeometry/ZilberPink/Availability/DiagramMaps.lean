module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonDiagram
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Maps of snapshots. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

namespace ComparisonFamily
variable {R : Diagram}
variable {i j k l : Type} [DecidableEq i] [Fintype i]
  [DecidableEq j] [Fintype j]
  [DecidableEq k] [Fintype k]
  [DecidableEq l] [Fintype l]

section uniq
variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j}
variable {f : Matrix j i R.K} {b : R.Pick → Matrix j i ℚ} {d : Matrix j i R.D}

lemma Realizes.betti (h : X.Realizes Y f b d) (p) :
    (b p).map (Rat.castHom R.C) = X.betti Y f p := by
  unfold ComparisonFamily.betti
  rw [← h.P, Matrix.mul_assoc]
  simp

lemma Realizes.goodMap (h : X.Realizes Y f b d) : X.GoodMap Y f := ⟨_, _, h⟩

lemma GoodMap.realizes (h : X.GoodMap Y f) : ∃ d, X.Realizes Y f (X.rat Y f) d :=
  Classical.epsilon_spec h

lemma GoodMap.betti (h : X.GoodMap Y f) (p) :
    (X.rat Y f p).map (Rat.castHom R.C) = X.betti Y f p := by
  obtain ⟨d, h⟩ := h.realizes
  exact h.betti p

lemma Realizes.rat (h : X.Realizes Y f b d) : b = X.rat Y f := by
  funext p
  apply Matrix.map_injective (Rat.castHom R.C).injective
  exact (h.betti p).trans (h.goodMap.betti p).symm

open Function (Injective Surjective)

lemma minj_betti (X : ComparisonFamily R i) (Y : ComparisonFamily R j) (f) (p) :
    Injective (X.betti Y f p).mulVec ↔ Injective f.mulVec := by
  rw [betti, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _),
    injective_mulVec_map_iff]

lemma GoodMap.minj (h : X.GoodMap Y f) (p) :
    Injective (X.rat Y f p).mulVec ↔ Injective f.mulVec := by
  rw [← injective_mulVec_map_iff _ (Rat.castHom R.C), h.betti, minj_betti]

lemma msurj_betti (X : ComparisonFamily R i) (Y : ComparisonFamily R j) (f) (p) :
    Surjective (X.betti Y f p).mulVec ↔ Surjective f.mulVec := by
  rw [betti, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _),
    surjective_mulVec_map_iff]

lemma GoodMap.msurj (h : X.GoodMap Y f) (p) :
    Surjective (X.rat Y f p).mulVec ↔ Surjective f.mulVec := by
  rw [← surjective_mulVec_map_iff _ (Rat.castHom R.C), h.betti, msurj_betti]

end uniq

lemma realizes_id (X : ComparisonFamily R i) : X.Realizes X 1 (fun _ => 1) 1 := by
  constructor <;> simp

lemma goodMap_id (X : ComparisonFamily R i) : X.GoodMap X 1 := (realizes_id X).goodMap

lemma realizes_zero (X : ComparisonFamily R i) (Y : ComparisonFamily R j) : X.Realizes Y 0 (fun _ => 0) 0 := by
  constructor <;> simp

lemma goodMap_zero (X : ComparisonFamily R i) (Y : ComparisonFamily R j) : X.GoodMap Y 0 := (realizes_zero X Y).goodMap

lemma map_kron {a b c d K T : Type} [CommRing K] [CommRing T]
    (f : K →+* T) (x : Matrix a b K) (y : Matrix c d K) :
    (x ⊗ₖ y).map f = x.map f ⊗ₖ y.map f := by ext; simp

variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {Z : ComparisonFamily R k} {W : ComparisonFamily R l}

private lemma mapMinus {a b K T : Type} [CommRing K] [CommRing T]
    (f : K →+* T) (x y : Matrix a b K) : (x - y).map f = x.map f - y.map f := by ext; simp

lemma Realizes.sub {f : Matrix j i R.K} {g : Matrix j i R.K} {b d b' d'}
    (hf : X.Realizes Y f b d) (hg : X.Realizes Y g b' d') :
    X.Realizes Y (f - g)
      (fun p => (b p - b' p)) (d - d') where
  P p := by simp only [mapMinus, Matrix.sub_mul,Matrix.mul_sub,hf.P p,hg.P p]
  H p := by simp only [mapMinus, Matrix.sub_mul,Matrix.mul_sub,hf.H p,hg.H p]
  spin p τ := by simp only [mapMinus, Matrix.sub_mul,Matrix.mul_sub,hf.spin p τ,hg.spin p τ]
  move p n := by simp only [mapMinus, Matrix.sub_mul,Matrix.mul_sub,hf.move p n,hg.move p n]

lemma GoodMap.sub {f : Matrix j i R.K} {g : Matrix j i R.K}
    (hf : X.GoodMap Y f) (hg : X.GoodMap Y g) :
    X.GoodMap Y (f - g) := by
  obtain ⟨b,d,hf⟩ := hf
  obtain ⟨b',d',hg⟩ := hg
  exact (hf.sub hg).goodMap

lemma Realizes.comp {f : Matrix k j R.K} {g : Matrix j i R.K} {b d b' d'}
    (hf : Y.Realizes Z f b d) (hg : X.Realizes Y g b' d') :
    X.Realizes Z (f * g)
      (fun p => (b p * b' p)) (d * d') where
  P p := by simp only [Matrix.map_mul]; exact msq_comp (hf.P p) (hg.P p)
  H p := by simp only [Matrix.map_mul]; exact msq_comp (hf.H p) (hg.H p)
  spin p τ := by simp only [Matrix.map_mul]; exact msq_comp (hf.spin p τ) (hg.spin p τ)
  move p n := by simp only [Matrix.map_mul]; exact msq_comp (hf.move p n) (hg.move p n)

lemma GoodMap.comp {f : Matrix k j R.K} {g : Matrix j i R.K}
    (hf : Y.GoodMap Z f) (hg : X.GoodMap Y g) :
    X.GoodMap Z (f * g) := by
  obtain ⟨b,d,hf⟩ := hf
  obtain ⟨b',d',hg⟩ := hg
  exact (hf.comp hg).goodMap

lemma Realizes.tensor {f : Matrix j i R.K} {g : Matrix l k R.K} {b d b' d'}
    (hf : X.Realizes Y f b d) (hg : Z.Realizes W g b' d') :
    (X.tensor Z).Realizes (Y.tensor W) (f ⊗ₖ g)
      (fun p => (b p ⊗ₖ b' p)) (d ⊗ₖ d') where
  P p := by simp only [map_kron]; exact msq_tens (hf.P p) (hg.P p)
  H p := by simp only [map_kron]; exact msq_tens (hf.H p) (hg.H p)
  spin p τ := by simp only [map_kron]; exact msq_tens (hf.spin p τ) (hg.spin p τ)
  move p n := by simp only [map_kron]; exact msq_tens (hf.move p n) (hg.move p n)

lemma GoodMap.tensor {f : Matrix j i R.K} {g : Matrix l k R.K}
    (hf : X.GoodMap Y f) (hg : Z.GoodMap W g) :
    (X.tensor Z).GoodMap (Y.tensor W) (f ⊗ₖ g) := by
  obtain ⟨b,d,hf⟩ := hf
  obtain ⟨b',d',hg⟩ := hg
  exact (hf.tensor hg).goodMap

lemma Realizes.sum {f : Matrix j i R.K} {g : Matrix l k R.K} {b d b' d'}
    (hf : X.Realizes Y f b d) (hg : Z.Realizes W g b' d') :
    (X.sum Z).Realizes (Y.sum W) (fromBlocks (f) 0 0 (g))
      (fun p => (fromBlocks (b p) 0 0 (b' p))) (fromBlocks (d) 0 0 (d')) where
  P p := by
    simp only [fromBlocks_map, Matrix.map_zero, map_zero]
    exact msq_sum (hf.P p) (hg.P p)
  H p := by
    simp only [fromBlocks_map, Matrix.map_zero, map_zero]
    exact msq_sum (hf.H p) (hg.H p)
  spin p τ := by
    simp only [fromBlocks_map, Matrix.map_zero, map_zero]
    exact msq_sum (hf.spin p τ) (hg.spin p τ)
  move p n := by
    simp only [fromBlocks_map, Matrix.map_zero, map_zero]
    exact msq_sum (hf.move p n) (hg.move p n)

lemma GoodMap.sum {f : Matrix j i R.K} {g : Matrix l k R.K}
    (hf : X.GoodMap Y f) (hg : Z.GoodMap W g) :
    (X.sum Z).GoodMap (Y.sum W) (fromBlocks (f) 0 0 (g)) := by
  obtain ⟨b,d,hf⟩ := hf
  obtain ⟨b',d',hg⟩ := hg
  exact (hf.sum hg).goodMap

lemma Realizes.dual {f : Matrix j i R.K} {b d} (hf : X.Realizes Y f b d) :
    Y.dual.Realizes X.dual fᵀ (fun p => (b p)ᵀ) dᵀ where
  P p := msq_dual (hf.P p)
  H p := msq_dual (hf.H p)
  spin p τ := msq_dual (hf.spin p τ)
  move p n := msq_dual (hf.move p n)

lemma GoodMap.dual {f : Matrix j i R.K} (hf : X.GoodMap Y f) : Y.dual.GoodMap X.dual fᵀ :=
  hf.elim fun _ h => h.elim fun _ g => g.dual.goodMap

lemma still_unit (R : Diagram) : (unit R).Still := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma Still.sum (h : X.Still) (k : Y.Still) : (X.sum Y).Still where
  spin p τ := by
    simp only [ComparisonFamily.sum, h.spin, k.spin]
    exact map_one glSum
  move p m n := by simp only [ComparisonFamily.sum, h.move p m n, k.move p m n]

lemma Still.tensor (h : X.Still) (k : Y.Still) : (X.tensor Y).Still where
  spin p τ := by
    simp only [ComparisonFamily.tensor, h.spin, k.spin]
    exact map_one glTens
  move p m n := by simp only [ComparisonFamily.tensor, h.move p m n, k.move p m n]

lemma Still.dual (h : X.Still) : X.dual.Still where
  spin p τ := by
    simp only [ComparisonFamily.dual, h.spin]
    exact map_one glDual
  move p m n := by simp only [ComparisonFamily.dual, h.move p m n]

end ComparisonFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
