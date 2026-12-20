module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.KD
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.RackAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) [W.Here] (P : GoodSet)

abbrev RRack := Rack (fun F : W.C.RF => F.IsRF P)

/-- A balanced cut: saturated, edge-stable, neutral on tape,
and ranks proportional with the same factor at all vertices. -/
structure Balanced (F : W.C.RF) (U : SlotV → W.C.Cut) : Prop extends F.IsCut U where
  saturated (i) : W.Saturated (F.obj i) (U i)
  neutral (w) : W.Neutral ((F.T w).sub (U (.tape w)))
  rank : ∃ z, ∀ i, W.r ((F.obj i).sub (U i)) = z * i.scale

/-- A rack for restriction families, with multiplier as length. -/
structure RPack where
  rack : W.RRack P
  [length : rack.cat.Length]
  [ranked : rack.cat.Ranked]
  [complete : rack.cat.Complete]
  rho (X : rack.cat.Ob) : (rack.table X).ρ = X.rk

/-- Exactness and rigidity in the given system. -/
class RRegular : Prop extends W.KD P where
  sd {F G : W.C.RF} : F.IsRF P → G.IsRF P → ∀ i,
    W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ
  balanced {F : W.C.RF} {U} : F.IsRF P → W.Balanced F U → (F.sub U).IsRF P
  right {F : W.C.RF} {A} : F.IsRF P → W.Neutral A → (F.right A).IsRF P
  pack : Nonempty (W.RPack P)

class RTheory : Prop where
  regular (W : Coh) [W.Here] (P : GoodSet) [W.KD P] : W.RRegular P

variable [W.RRegular P]

def rpack : W.RPack P := Classical.choice RRegular.pack

def rack : W.RRack P := (W.rpack P).rack

/-- The restriction category. -/
abbrev R : Sheet := (W.rack P).cat

instance : (W.R P).Length := (W.rpack P).length
instance : (W.R P).Ranked := (W.rpack P).ranked
instance : (W.R P).Complete := (W.rpack P).complete

/-- Vertex functor (strict, exact). -/
abbrev vertex (i : SlotV) : (W.R P).Map W.C := (W.rack P).pt i

/-- Generic evaluation (strict, exact). -/
abbrev gv (i : SlotV) : (W.R P).Map W.G :=
  W.η.comp (W.vertex P i)

variable {P}

/-- Underlying restriction family. -/
abbrev rf (X : (W.R P).Ob) : W.C.RF := (W.rack P).table X

theorem isRF (X : (W.R P).Ob) : (W.rf X).IsRF P := (W.rack P).property X

theorem rho_rf (X : (W.R P).Ob) : (W.rf X).ρ = X.rk :=
  (W.rpack P).rho X

theorem bundle_vertex (i : SlotV) (X : (W.R P).Ob) :
    W.Bundle ((W.vertex P i).ob X) := (W.isRF X).bundle i

theorem neutral_tape (w : ℝ) (X : (W.R P).Ob) :
    W.Neutral ((W.rf X).T w) := (W.isRF X).tape.neutral w

theorem r_vertex (i : SlotV) (X : (W.R P).Ob) :
    W.r ((W.vertex P i).ob X) = X.rk * i.scale := by
  rw [← W.rho_rf]
  exact (W.isRF X).rank i

theorem rk_gv (i : SlotV) (X : (W.R P).Ob) :
    ((W.gv P i).ob X).rk = X.rk * i.scale :=
  W.r_vertex i X

theorem d_vertex (i : SlotV) (X Y : (W.R P).Ob) :
    W.d ((W.vertex P i).ob X) * Y.rk = W.d ((W.vertex P i).ob Y) * X.rk := by
  rw [← W.rho_rf, ← W.rho_rf (X := X)]
  exact RRegular.sd (W.isRF X) (W.isRF Y) i

theorem balanced_slice {X : (W.R P).Ob} {U} (hu : U ≤ X.full) :
    W.Balanced (W.rf X) ((W.rack P).slice U) := by
  have hs := (W.rack P).isCut hu
  have hsub := (W.rack P).sub_property hu
  have hquot := (W.rack P).quot_property hu
  exact
    { toIsCut := hs
      saturated := fun i => ⟨hs.le i, hquot.bundle i⟩
      neutral := hsub.tape.neutral
      rank := ⟨_, hsub.rank⟩ }

theorem balanced_iff (X : (W.R P).Ob) (U) :
    W.Balanced (W.rf X) U ↔ ∃ T, T ≤ X.full ∧ (W.rack P).slice T = U := by
  constructor
  · intro h
    exact (W.rack P).exists_cut h.toIsCut (RRegular.balanced (W.isRF X) h)
  · rintro ⟨_, hu, rfl⟩
    exact W.balanced_slice hu

end OAI.NumberTheory.BSD.RADCOM.Coh
