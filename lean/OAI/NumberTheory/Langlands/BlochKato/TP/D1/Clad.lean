module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Loss
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Day
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pierce
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Drop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost

/-!
# Clad warps

Validity data needed for routine slot bounds: merits, propagation and finiteness. Also some Tower notation.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

structure Clad (p : ℕ) (q : Floor K) (c : ℕ → ℝ) (W : Warp E.R (Paint K)) : Prop where
  flat : W.Flat p
  woven (m) : Woven q c (W.F m)
  weft (m) : (W.F m).Weft
  polished (m) : (W.F m).Polished

/-- A flat finite-entropy tower. -/
structure Clear (p : ℕ) (X : Tower E.R) : Prop where
  flat : X.Flat p
  finite : E.length (X.X 1) ≠ ⊤

abbrev Cells (W : Warp E.R (Paint K)) (J d j) := (W.slot J d).H j

variable {p : ℕ} {q : Floor K} {c : ℕ → ℝ} {W : Warp E.R (Paint K)}
    {J : Set (Paint K)} {a d e : Paint K} {j : ℤ}

lemma Clad.finite (w : Clad p q c W) (k : Forest (shortRoad K) J) (d j m) :
    E.length (((W.F m).slot J d).H j) ≠ ⊤ :=
  ((w.polished m).slot k.finite ((w.woven m).reg k) d).finite j

lemma Clad.clear (w : Clad p q c W) (k : Forest (shortRoad K) J)
    (h : ((W.F 1).slot J d).Pure j) : Clear p (Cells W J d j) where
  flat := (w.flat.slot k.finite (fun m => (w.woven m).reg k) d).H_flat _
    (h _ (by omega)) (h _ (by omega))
  finite := w.finite k _ _ _

def throat (r : ∀ m, Pierce (W.F m) J a d e) :
    Cells W (insert a J) d 0 ⟶t Cells W J e 1 where
  f m := (r m).δ
  down_f {m n} h x := by
    have t := (r n).op (r m) (W.downOp h J) (add_zero _).le (add_zero _).le x
    rw [Fabric.Op.cut,W.restrict_downOp] at t
    exact t.symm

variable {X Y : Tower E.R}

abbrev Gallery (T : Zoom E) (p : ℕ) (X : Tower E.R) := Double T (fun i => X.X (height p i))

abbrev showpiece (T : Zoom E) (p : ℕ) (f : X ⟶t Y) : Gallery T p X →ₗ[T.target.R] Gallery T p Y :=
  twice T (fun i => f.f (height p i))

-- Spell out module assumptions to stabilize point action elaboration chains.
abbrev mlen (E : Point) (V : Type) [AddCommGroup V] [Module E.R V] := E.length V
abbrev Earth (E : Point) (V : Type) [AddCommGroup V] [Module E.R V] := E.Stone V

namespace Clear
variable (T : Zoom E)

lemma stone (h : Clear p X) : Earth T.target (Gallery T p X) :=
  loss_stone T h.flat h.finite

variable [Fact p.Prime]

lemma length (h : Clear p X) : mlen T.target (Gallery T p X) ≠ ⊤ :=
  loss_fin T h.flat h.finite

lemma ker (hx : Clear p X) (hy : Clear p Y) (f : X ⟶t Y) :
    T.target.length (showpiece T p f).ker ≤ 4 * E.length (f.f 1).ker :=
  loss_ker T f hx.flat hy.flat

lemma coker (hx : Clear p X) (hy : Clear p Y) (f : X ⟶t Y) :
    miss T.target (showpiece T p f) ≤ 4 * miss E (f.f 1) :=
  loss_miss T f hx.flat hy.flat hx.finite

end Clear

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
