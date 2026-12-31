module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Movement criterion for finite coefficient operators

On smaller seams with constant prescribed value, the restriction is the
corresponding scalar paying the fee. This is our workhorse for the P side of
coefficient comparison. Used at fixed exponent, then transferred.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}

lemma edgeCover (F : Fabric R (Paint K)) (x y : ℕ) {e' : Seam K} (hn : 0 ≤ e') (hle : e' ≤ e) :
    F.Covers {seam x y e} {seam x y e'} := by
  have hg := F.guard_mem (Set.mem_singleton _) (seam_nonneg (i := x) (j := y) hn)
  exact Fabric.Covers.singleton ⟨seam_nonneg (hn.trans hle), fun d =>
    (hg.le d).trans (F.den_mono _ (by gcongr; exact seam_mono x y hle))⟩

/-- On pure pieces, scalar operator agrees with given function. -/
structure Mark (m : ℕ) (r : AbsGal ℚ → ℤ_[p]) (f : F.Op F {seam x y e} d) : Prop where
  nn : 0 ≤ d
  paint {e' : Seam K} (hn : 0 ≤ e') (hle : e' ≤ e) (k : ℤ)
      (h : ∀ z, e' z ≠ 0 → PadicInt.toZModPow m (r (TimeGroup.gal K z)) = k) :
    f.restrict (edgeCover F x y hn hle) = k • (Fabric.Op.id F {seam x y e'}).pay nn

/-- On pure pieces, matrix operator agrees with given representation. -/
def Tinted {I : Type} (m : ℕ) (ρ : AbsGal ℚ → Matrix I I ℤ_[p])
    (f : Matrix I I (F.Op F {seam x y e} d)) : Prop :=
  ∀ i j, Mark m (fun σ => ρ σ i j) (f i j)

