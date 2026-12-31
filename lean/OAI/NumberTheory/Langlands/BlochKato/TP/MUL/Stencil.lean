module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Select
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Writes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric

/-!
# Stencil

The integer, raw precursor of a mask. We formulate the signature for how it acts
on generating taps, in terms of agreement of representative rows.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens

open scoped ENNReal

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

structure Stencil (F : Fabric R (HD I K)) where
  ink (p : Duo I K) : Zrows p.cells →+* F.Op F p.cuts 0

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

/-- Finite cell matching. In a rectangle corner this just reads a congruence
in the corresponding cell-pair quotient. Here `W` may be the signed system
giving rise to a `Raw`. -/
def like {V : Type} [AddCommGroup V] [Module R V]
    (W : Paint K → Submodule R V)
    (x y : ℕ) (a b : Light.Lace K) (z : a.I → b.I → ℤ)
    (d : Paint K) (X Y : V) : Prop :=
  ∀ i j, Y - z i j • X ∈
    W (d - mark x (Pole.anchor (a.cell i))) ⊔ W (d - mark y (Pole.anchor (b.cell j)))

def cellwise (U : Raw P b T) (p : Duo I K) (z : Zrows p.cells)
    (t : HD I K) (X Y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    like (U.X _) p.x p.y (p.a.lace p.u _ i) (p.b.lace p.u _ i)
      (fun j k => z _ ⟨i,j,k⟩) (t.rep _ i) (T.rep X ω i) (T.rep Y ω i)

/-- A raw stencil implements cellwise integer multipliers at wide-null taps. -/
def Stencil.Paints {U : Raw P b T} (S : Stencil (U.F I)) : Prop :=
  ∀ (p : Duo I K) (z : Zrows p.cells) {m} (j : Dot m) {d t}, d + (hyperScore I K).bill j = t →
    (P.hbar I b).High t → (P.hbar I b).High (t-p.A) → (P.hbar I b).High (t-p.B) →
    ∀ {X Y}, X ∈ U.w t → Y ∈ U.w t → cellwise U p z t X Y →
      (S.ink p z).Writes d d (tap _ _ j X) (tap _ _ j Y)

/-- The stencil gives rise to the mask by scaling. -/
def Stencil.Shows {a : Dust F} (S : Stencil F) (m : Mask a.X) : Prop :=
  ∀ p : Duo I K, ∃ (g : a.Good p.cuts) (w : Dust.Select g (S.ink p)),
    m.map p = w.act

/-- Bottom mask signature used by the lower arch-label construction. -/
def Mask.Bottom {U : Raw P b T} {a : Dust (U.F I)} (m : Mask a.X) : Prop :=
  ∃ S : Stencil (U.F I), S.Paints ∧ S.Shows m

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
