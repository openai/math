module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strike

/-!
# Trace and recurrence for tinted motions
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
variable {J : Type} [Fintype J]

lemma Cycler.trace (h : Cycler F) (hr : Sound ρ S)
    (hq : Clean q (hr.banner m) P) (hc : Clips (p^m) F) (hn : Nailed F C x q)
    (hxy : x ≠ y) {e' : Seam K} (he : Neat e) (he' : Neat e')
    {g : Matrix I I (F.Op F {seam y x e'.flip} d')}
    (hf : Tinted m ρ f) (hg : Tinted m ρ g)
    (cf : F.Covers {seam x y e} C) (cg : F.Covers {seam y x e'.flip} C)
    (j : ℕ) (off : Offset e e' (j * logPrime q.p)) (nn : 0 ≤ d+d')
    (i k : J → I) {z : ℤ}
    (hit : ∀ v, P v → ∀ γ, ∑ l, ρ (γ⁻¹ * (v^j * γ)) (i l) (k l) = z) :
    ∑ l, ∑ t, ((g (i l) t).restrict cg).comp ((f t (k l)).restrict cf) =
      z • (Op.id F C).pay nn := by
  apply h.two hq hn hxy he' ((revCover F x y e').trans cg) he cf j off
  intro D c v hv γ w w'
  rw [Op.restrict_sum,zres,Op.restrict_pay,Op.restrict_id]
  have H := Cash.sum nn Finset.univ fun l _ =>
    hg.dot hf hr le_rfl he'.flip he cg cf c w.flip w' rfl rfl (i l) (k l)
  apply H.realizes hc
  change (z : ZMod (p^m)) = ∑ l, PadicInt.toZModPow m (ρ (γ⁻¹ * (v^j * γ)) (i l) (k l))
  rw [← map_sum, hit v hv, map_intCast]


lemma Cycler.recur (h : Cycler F) (hr : Sound ρ S)
    (hq : Clean q (hr.banner m) P) (hc : Clips (p^m) F) (hn : Nailed F C x q)
    (hxy : x ≠ y) {e' : J → Seam K} (he : Neat e) (he' : ∀ l, Neat (e' l))
    {g : (l : J) → Matrix I I (F.Op F {seam x y (e' l)} d)}
    (hf : Tinted m ρ f) (hg : ∀ l, Tinted m ρ (g l))
    (cf : F.Covers {seam x y e} C) (cg : ∀ l, F.Covers {seam x y (e' l)} C)
    (j : J → ℕ) (off : ∀ l, Offset (e' l) e (j l * logPrime q.p))
    (a : ℤ) (b : J → ℤ) (i k : I)
    (hit : ∀ v, P v → ∀ γ,
      a * (ρ γ i k) = ∑ l, (b l : ℤ_[p]) * ρ (v^j l * γ) i k) :
    a • (f i k).restrict cf = ∑ l, b l • (g l i k).restrict (cg l) := by
  apply h.detect hq hn hxy he cf j he' cg off
  intro D c v hv γ w w'
  simp only [zres,Op.restrict_sum,Op.restrict_restrict]
  apply ((hf.eval hr le_rfl he _ w rfl i k).zsmul a).unique _ hc
  have heq := congrArg (PadicInt.toZModPow m) (hit v hv γ)
  simp only [map_mul,map_sum,map_intCast] at heq
  change Cash _ ((a : ZMod (p^m)) * PadicInt.toZModPow m (ρ γ i k))
  rw [heq]
  exact Cash.sum (hf i k).nn _ fun l _ =>
    ((hg l).eval hr le_rfl (he' l) _ (w' l) rfl i k).zsmul (b l)
