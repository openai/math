module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Reversal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Gust

/-!
# Frobenius entry test on the terminal peg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {L : GField} {d' : Paint K}
variable {l h b : ℝ} {S : Finset (Place ℚ)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
variable {f : Matrix I I (F.Op F {seam x y e} d)}

variable {C : Set (Paint K)} {q : FinPlace ℚ} {P : AbsGal ℚ → Prop}
variable {e' : Seam K} {g : Matrix I I (F.Op F {seam y x e'.flip} d')}

lemma Wave.flip {γ} (h : Wave F x y L C e γ) : Wave F y x L C e.flip γ⁻¹ := by
  rw [Wave,map_inv]
  exact flipHue _ _ _ _ h

lemma Wave.turn {γ} (h : Wave F y x L C e.flip γ) : Wave F x y L C e γ⁻¹ := by
  simpa only [Seam.flip_flip] using h.flip

lemma low_chip {A : Matrix I I ℤ_[p]} {i k} {z : ℤ} (he : A i k = z) (m : ℕ) :
    chip m A i k = z := by
  change PadicInt.toZModPow _ _ = _
  rw [he,map_intCast]

lemma Cycler.strike (h : Cycler F) (hr : Sound ρ S)
    (hq : Clean q (hr.banner m) P) (hc : Clips (p^m) F) (hn : Nailed F C y q)
    (hxy : x ≠ y) (he : Neat e) (he' : Neat e')
    (hf : Tinted m ρ f) (hg : Tinted m ρ g)
    (cf : F.Covers {seam x y e} C) (cg : F.Covers {seam y x e'.flip} C)
    (j : ℕ) (off : Offset e e' (j * logPrime q.p))
    (i k : I) {z : ℤ} (hit : ∀ v, P v → ρ (v^j) i k = z) :
    ∑ t, ((g i t).restrict cg).comp ((f t k).restrict cf) =
      z • (Op.id F C).pay (add_nonneg (hf i k).nn (hg i k).nn) := by
  apply h.two hq hn hxy.symm he.flip ((ofRevCover F x y e).trans cf) he'.flip cg j off.flip
  intro D c v hv γ w w'
  have hdot := hg.dot hf hr le_rfl he'.flip he cg cf c w' w.turn rfl rfl i k
  rw [mul_inv_cancel_right, low_chip (hit v hv)] at hdot
  rw [zres, Op.restrict_pay, Op.restrict_id]
  exact hdot.realizes hc rfl
