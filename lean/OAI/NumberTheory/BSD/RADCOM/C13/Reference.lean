module
public import OAI.NumberTheory.BSD.RADCOM.Mix.QInc
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Output

/-!
# Horizontal references for translation
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} {V D : Coh} {a : ℕ} {P : GoodSet} {G : QGroup}
    (M : Mix T D a)

/-- Pure auxiliary frames have rank 1 and incidence Gram. -/
structure Calibrated (Y : Tests T D.C) : Prop where
  gram {b : Frame a} : b.mark = ∅ → (M.pen b).gram Y D.d 0 = b.qinc.cov
  neutral {b : Frame a} : b.mark = ∅ → D.Neutral (M.obj b 0)
  rank {b : Frame a} : b.mark = ∅ → ∀ {u}, u ∈ (M.pen b).dom → D.r (M.obj b u) = 1

variable [V.Here] [D.Here] [D.C.Linear KB] (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop)

/-- Renewal and mixing in one direction. -/
structure Renewal (j : Fin a) (x : ℕ) (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {b : Frame a} (hm : b.mark = ∅) {l : Lane a}
    (hl : l ∈ b.slots) (he : l.1 = j) (k : Fin 4) (hne : x ≠ μ l k) :
    o.Mixes old x (μ l k) ((M.pen b).slice {μ l k} 0) (fun z => ‖z.s + qb k‖ ^ 2)

/-- Existence of mixing renewal in each direction. -/
def Aligned : Prop :=
  ∀ (j : Fin a) ⦃x : ℕ⦄, color x = .E → ∃ o, M.Renewal i old new j x o

end OAI.NumberTheory.BSD.RADCOM.Mix
