module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.RationalGauge
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorGrading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramMaps

/-!
# Bounded snapshots

Hodge gradings, comparison matrices, spin and relative move.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

section
variable {K : Type} [Field K] [Readout V K]
variable {D : GL i K} {E : GL j K}
variable {u : V → Prop} [Alcove u]

lemma Both.of_sq {f g : Matrix j i K} (e : f * D.val = E.val * g)
    (hf : Inherit u 1 1 f) (hg : Inherit u 1 1 g)
    (h : Both u E) : Both u D := by
  obtain ⟨a,ah,as⟩ := hf.2
  obtain ⟨b,bh,bs⟩ := hg.2
  constructor
  · rw [← Matrix.one_mul D.val, ← ah, Matrix.mul_assoc, e]
    exact (ComparisonGauge.unit.mp as).mul (h.val.mul (ComparisonGauge.unit.mp hg.1))
  · rw [← Matrix.one_mul D⁻¹.val, ← bh, Matrix.mul_assoc, msq_inv e]
    exact (ComparisonGauge.unit.mp bs).mul (h.back.mul (ComparisonGauge.unit.mp hf.1))

end

namespace ComparisonFamily

variable {R : Diagram} [Readout V R.C] [Readout V R.D]
variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j}

def across (X : ComparisonFamily R i) (p : R.Pick) (n : R.Turn) (q : R.Pick) (k : R.Turn) :
    GL i R.D :=
  X.move p n * (X.move q k)⁻¹

structure Sound (X : ComparisonFamily R i) (soft poly small : V → Prop) : Prop where
  casts : ∃ m, ∀ p, Casts (X.H p) m
  H (p) : Both poly (X.H p)
  P (p) : Both soft (X.P p)
  spin (p) (τ : R.C) : Holds poly τ → Both poly (X.spin p τ)
  across (p n q k) : Both small (X.across p n q k)

lemma GoodMap.across {f} (h : X.GoodMap Y f) (p n q k) :
    (X.rat Y f p).map (Rat.castHom R.D) * (X.across p n q k).val =
      (Y.across p n q k).val * (X.rat Y f q).map (Rat.castHom R.D) := by
  obtain ⟨_,h⟩ := h.realizes
  unfold ComparisonFamily.across
  rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, h.move, Matrix.mul_assoc,
    msq_inv (h.move q k), Matrix.mul_assoc]

variable {u v w : V → Prop}

lemma across_sum (X : ComparisonFamily R i) (Y : ComparisonFamily R j) (p n q k) :
    (X.sum Y).across p n q k = glSum (X.across p n q k,Y.across p n q k) := by
  simp only [across,sum, ← map_inv, ← _root_.map_mul]
  rfl

namespace Sound

lemma dual (hx : X.Sound u v w) : X.dual.Sound u v w where
  casts := hx.casts.imp fun _ h p => (h p).dual
  H p := (hx.H p).dual
  P p := (hx.P p).dual
  spin p τ h := (hx.spin p τ h).dual
  across p n q k := by
    simp only [ComparisonFamily.across,ComparisonFamily.dual, ← map_inv, ← _root_.map_mul]
    exact (hx.across p n q k).dual

variable [Alcove u] [Alcove v] [Alcove w]

lemma unit : (ComparisonFamily.unit R).Sound u v w where
  casts := ⟨_,fun _ => Casts.one⟩
  H _ := Both.one
  P _ := Both.one
  spin _ _ _ := Both.one
  across _ _ _ _ := (Both.one (p := w)).mul (Both.one (p := w)).inv

lemma sum (hx : X.Sound u v w) (hy : Y.Sound u v w) :
    (X.sum Y).Sound u v w where
  casts := by
    obtain ⟨_,h⟩ := hx.casts
    obtain ⟨_,g⟩ := hy.casts
    exact ⟨_,fun p => (h p).sum (g p)⟩
  H p := (hx.H p).sum (hy.H p)
  P p := (hx.P p).sum (hy.P p)
  spin p τ h := (hx.spin p τ h).sum (hy.spin p τ h)
  across p n q k := by
    rw [across_sum]
    exact (hx.across p n q k).sum (hy.across p n q k)

lemma tensor (hx : X.Sound u v w) (hy : Y.Sound u v w) :
    (X.tensor Y).Sound u v w where
  casts := by
    obtain ⟨_,h⟩ := hx.casts
    obtain ⟨_,g⟩ := hy.casts
    exact ⟨_,fun p => (h p).tensor (g p)⟩
  H p := (hx.H p).tens (hy.H p)
  P p := (hx.P p).tens (hy.P p)
  spin p τ h := (hx.spin p τ h).tens (hy.spin p τ h)
  across p n q k := by
    simp only [ComparisonFamily.across,ComparisonFamily.tensor, ← map_inv, ← _root_.map_mul]
    exact (hx.across p n q k).tens (hy.across p n q k)

variable [OnRat u R.C] [OnRat v R.C] [OnRat w R.D]
variable (hs : ∀ p x, Holds u (R.σ p x))
include hs

lemma of_inj (hy : Y.Sound u v w) {f} (h : X.GoodMap Y f) (hi : Injective f.mulVec) :
    X.Sound u v w := by
  obtain ⟨_,g⟩ := h.realizes
  have i p := (h.minj p).mpr hi
  constructor
  · exact hy.casts.imp fun _ c p => (c p).of_inj (g.H p)
      ((injective_mulVec_map_iff ..).mpr (i p))
  · exact fun p => (hy.H p).of_sq (g.H p)
      (inherit_rat_unit (i p)) (inherit_rat_unit (i p))
  · intro p
    refine (hy.P p).of_sq (g.P p) (inherit_rat_unit (i p)) ?_
    obtain ⟨r,a⟩ := minj_iff_leftInverse.mp hi
    refine ⟨ComparisonGauge.unit.mpr fun _ _ => hs p _, r.map (R.σ p), ?_,
      ComparisonGauge.unit.mpr fun _ _ => hs p _⟩
    rw [← Matrix.map_mul,a]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact fun p τ c => (hy.spin p τ c).of_sq (g.spin p τ)
      (inherit_rat_unit (i p)) (inherit_rat_unit (i p))
  · exact fun p n q k => (hy.across p n q k).of_sq (h.across p n q k)
      (inherit_rat_unit (i p)) (inherit_rat_unit (i q))

lemma of_surj (hx : X.Sound u v w) {f} (h : X.GoodMap Y f) (hi : Surjective f.mulVec) :
    Y.Sound u v w :=
  (hx.dual.of_inj hs h.dual (minj_transpose.mpr hi)).dual

end Sound
end ComparisonFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
