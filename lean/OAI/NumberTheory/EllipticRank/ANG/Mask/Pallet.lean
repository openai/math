module

public import OAI.NumberTheory.EllipticRank.Gate.Tag.Room
public import OAI.NumberTheory.EllipticRank.Gate.Measure

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Sec (t : Theater) := Sector (Axis t.d)

structure Pallet (A : t.Item) (Z : Sec t) (r : Shard) (w trim : ℝ) where
  Ω : Type
  desk : Desk t.P Ω
  x : Ω → r.label → t.Lane → ℤ
  costume (i) : Costume t.frame Z A.sku w trim desk (fun u => x u i)
  hue (i) (j) : Hue t.frame (Kit.st desk) Z (fun u => (x u i j : t.R))
  inj : Function.Injective (fun u i j => (x u i j : t.R))

def slack (t : Theater) := (t.N : ℝ)⁻¹ / 4
def room (t : Theater) := (t.N : ℝ)^10 / 4
def cut (t : Theater) := t.s^5 / 4

def InStock (A : t.Item) (Z : Sec t) : Prop :=
  ∃ (r : Shard) (P : Pallet A Z r (room t) (cut t)),
    P.desk.ht ≤ A.h * t.n * (t.base * (Nat.card r.label * Z.mass)) ∧
    (A.e - slack t) * (t.base * (Nat.card r.label * Z.mass)) ≤ P.desk.e

theorem base_ge (t : Theater) : 1 ≤ t.base := by
  gpay t [Nat.card_pos (α := t.D), t.ratio_ge,t.ratio_le] unfold [Theater.base]

lemma recover {w} (h : w ≤ room t) {z : t.Lane → ℤ} (s : A.sku.Short w z) (a) :
    (z a : t.R).valMinAbs = z a :=
  A.unpack a ((s a).trans (Real.exp_le_exp.mpr (by
    gcongr
    apply h.trans
    unfold room
    linarith only [show (0:ℝ) ≤ t.N ^ 10 by positivity])))

lemma recover_inj {I Ω : Type} {w} (h : w ≤ room t) {x : Ω → I → t.Lane → ℤ}
    (s : ∀ i u, A.sku.Short w (x u i)) (j : Function.Injective x) :
    Function.Injective (fun u i a => (x u i a : t.R)) := by
  intro u v e
  apply j
  funext i a
  rw [←recover h (s i u), ←recover h (s i v), show (x u i a : t.R) = (x v i a : t.R)
    from congrFun (congrFun e i) a]

lemma lanes (t : Theater) : (Nat.card t.Lane : ℝ) ≤ t.s⁻¹^2 := by
  rw [Nat.card_sum, Nat.cast_add, ← two_mul]
  gpay t [t.card]

lemma width (t : Theater) : t.k * Real.log 2 ≤ t.s⁻¹ := by
  rw [t.klog]
  gpay t [show t.width ≤ (t.I.G : ℝ) from t.width_le]

end Mask
end OAI.NumberTheory.EllipticRank.ANG
