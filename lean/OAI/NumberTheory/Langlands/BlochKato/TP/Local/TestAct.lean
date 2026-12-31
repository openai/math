module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocalLit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

/-!
# Aligned test actions on windows

Interface for the LOCAL Kummer comparison. The property `Tried` gives a
single BKF test acting on **all** the slots over a seam within a pair of
aligned gaps; compatible with Lit, restrictions, verticals, masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}

variable (p W) in
structure Venue where
  x : ℕ
  y : ℕ
  e : Seam K
  lx : ∀ n, Lit p (W.F n) (timer p (tack K x))
  ly : ∀ n, Lit p (W.F n) (timer p (tack K y))

namespace Venue

variable (V : Venue p W)

abbrev cut : Paint K := seam V.x V.y V.e
abbrev tx := timer p (tack K V.x)
abbrev ty := timer p (tack K V.y)

structure Over (n : ℕ) (s : Set (Paint K)) (d : Paint K) : Prop where
  guard : (W.F n).Guard s V.cut
  left : (W.F n).Seen V.tx s d
  right : (W.F n).Seen V.ty s d

abbrev Tagged (n : ℕ) (s : Set (Paint K)) (F : GField) (σ : F.G) : Prop :=
  (W.F n).Guard s (seam V.x V.y (V.e.piece F σ))

end Venue

structure TestAct (V : Venue p W) (b : ℝ) (I J : Gap p) (i : ℤ)
    extends Trial p (b / I.slow) where
  act : ∀ {n s d}, V.Over n s d → A →ₙ+* DC.End ((W.F n).slot s d)
  pass {n s d} (h : V.Over n s d) :
    toTrial.Pass I J i ((V.lx n).act h.left) ((V.ly n).act h.right) (act h)
  reads {n s d} (h : V.Over n s d) {F : GField} {σ : F.G} :
    V.Tagged n s F σ →
    toTrial.Reads n F σ ((V.lx n).act h.left) ((V.ly n).act h.right) (act h)
  natural {n s d r c} (h : V.Over n s d) (g : V.Over n r c)
    (le : d ≤ c) (k : (W.F n).To s d r c)
    (a : A) (z : (W.F n).slot s d) :
    k.map.f ((act h a).f z) = (act g a).f (k.map.f z)
  down {m n s d} (h : V.Over n s d) (g : V.Over m s d)
    (le : m ≤ n) (a : A) (z : (W.F n).slot s d) :
    ((W.slot s d).down le).f ((act h a).f z) = (act g a).f (((W.slot s d).down le).f z)

def Venue.Testable (V : Venue p W) (l h b : ℝ) : Prop :=
  ∀ (I J : Gap p) (i : ℤ), Aligned l h I J i → Nonempty (TestAct V b I J i)

variable (p W) in
def Tried (ls : ∀ x n, Lit p (W.F n) (timer p (tack K x))) : Prop :=
  ∀ (x y : ℕ), x ≠ y → ∀ ⦃e : Seam K⦄ ⦃l h b : ℝ⦄, e.Sash l h b → 0 < b →
    Venue.Testable (p:=p) (W:=W) ⟨x,y,e,ls x,ls y⟩ l h b

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
