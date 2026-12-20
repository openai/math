module
public import OAI.NumberTheory.BSD.RADCOM.C12.Spectrum
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Output
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Spectrum

open scoped Quaternion

variable {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
variable {P : GoodSet} {G : QGroup}

structure Pairing (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) (j : Fin a) (x : ℕ)
    (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {H v y} (k : Fin 4) :
    S.Shows H v → H.supp = {y} → v y = Pi.single j (qb k) → x ≠ y →
      o.Mixes old x y H (fun z => ‖z.s + qb k‖ ^ 2)

structure Aligned (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop where
  axis (j : Fin a) {x} : color x = .E → ∃ o, S.Pairing i old new j x o

end OAI.NumberTheory.BSD.RADCOM.C12.Spectrum
