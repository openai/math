module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test
public import OAI.NumberTheory.Langlands.GField.Toll

/-!
# Trial

A BKF-aligned test ring, with quantitative bounds at a height `H`.
Also two predicates on a nonunital representation of the test ring:

* `Pass`: acts on exactly a pair of sectors, interoperates with Lamps.
* `Reads`: in one finite color, reads masks correctly according to the labels.

Actual representations will be on endomorphisms of a slot, of a cap or of
some derivative thereof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open BKF TopologicalSpace

structure Trial (p : ℕ) [Fact p.Prime] (H : ℝ) where
  A : Type
  [ring : CommRing A]
  T : Test p A
  sound : T.Sound
  clean {j : ℤ} : H < (p:ℝ)^j → T.Clean j
  ratio {a : TiltO p} : a ≠ 0 → H < tv a → T.RatioBound (T.x (WittVector.teichmuller p a))
  mask {S : Finset (Clopens (Gp p))} (F : GField) :
    (∀ U ∈ S, ∃ s, ico p F s = U) →
    ∀ ⦃a : TiltO p⦄, a ≠ 0 → 4*H * F.toll ⟨p, Fact.out⟩ < tv a →
      T.MaskBound S (T.x (WittVector.teichmuller p a))

namespace Trial

attribute [instance] ring

variable {p : ℕ} [Fact p.Prime] {H : ℝ} (Q : Trial p H)
  {R : Type*} [Ring R]

structure Pass (I J : Gap p) (i : ℤ)
    (u v : Light p →+* R) (act : Q.A →ₙ+* R) : Prop where
  uv a b : Commute (u a) (v b)
  left a b : Commute (act a) (u b)
  right a b : Commute (act a) (v b)
  one : act 1 = u I.zone.ind * v J.zone.ind
  x a : act (Q.T.x a) = u (Light.const a) * act 1
  y a : act (Q.T.y a) = v (Light.const (phi p i a)) * act 1

/-- Mask congruences descend in the indicated color and badge sectors. -/
def Reads (n : ℕ) (F : GField) (σ : F.G)
    (u v : Light p →+* R) (act : Q.A →ₙ+* R) : Prop :=
  ∀ (r s : F.G) (U : Clopens (Gp p)), (∀ g, label p F r s g = σ → g ∈ U) →
    ∀ a : Q.A, (p : Q.T.S)^n ∣ Q.T.mask U * Q.T.loc a →
      act a * (u (badge p F r).ind * v (badge p F s).ind) = 0

variable {Q} {I J : Gap p} {i : ℤ} {u v : Light p →+* R} {act : Q.A →ₙ+* R}
  {n : ℕ} {F : GField} {σ : F.G}
  {S : Type*} [Ring S]

lemma Pass.map (h : Q.Pass I J i u v act) (f : R →+* S) :
    Q.Pass I J i (f.comp u) (f.comp v) (f.toNonUnitalRingHom.comp act) where
  uv a b := (h.uv a b).map f
  left a b := (h.left a b).map f
  right a b := (h.right a b).map f
  one := (congrArg f h.one).trans (map_mul ..)
  x a := (congrArg f (h.x a)).trans (map_mul ..)
  y a := (congrArg f (h.y a)).trans (map_mul ..)

lemma Reads.map (h : Q.Reads n F σ u v act) (f : R →+* S) :
    Q.Reads n F σ (f.comp u) (f.comp v) (f.toNonUnitalRingHom.comp act) := by
  intro r s U hU a ha
  change f (act a) * (f _ * f _) = _
  rw [← map_mul, ← map_mul, h r s U hU a ha, map_zero]

lemma Pass.mul_x (h : Q.Pass I J i u v act) (a) (b) :
    act (Q.T.x a * b) = u (Light.const a) * act b := by
  rw [map_mul,h.x,mul_assoc,← map_mul,one_mul]

lemma Pass.mul_y (h : Q.Pass I J i u v act) (a) (b) :
    act (Q.T.y a * b) = v (Light.const (phi p i a)) * act b := by
  rw [map_mul,h.y,mul_assoc,← map_mul,one_mul]

lemma Reads.eq (h : Q.Reads n F σ u v act)
    (r s : F.G) (U : Clopens (Gp p)) (hU : ∀ g, label p F r s g = σ → g ∈ U)
    {a b : Q.A} (hab : (p : Q.T.S)^n ∣ Q.T.mask U * (Q.T.loc a - Q.T.loc b)) :
    act a * (u (badge p F r).ind * v (badge p F s).ind) =
    act b * (u (badge p F r).ind * v (badge p F s).ind) := by
  rw [← map_sub] at hab
  rw [← sub_eq_zero, ← sub_mul, ← map_sub]
  exact h r s U hU _ hab

end Trial
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
