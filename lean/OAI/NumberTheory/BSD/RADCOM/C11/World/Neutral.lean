module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-! # Neutrality consequences of a final realization -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Realize.Final
open Sheet Diag C11

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Strict] [T.Strict] [D.Metric] [D.TensorCompat] [D.Strict]
  {G : QGroup} {F : W.Strong T} {L : Joint U T D}
  {P : Type} [Zero P] {r : Realize G F L P} {X : D.G.Ob}
  {w : Words X P} {t : P → Z G → P}
  (h : r.Final w t)
  {I : Type} [Fintype I]

include h

omit [D.Strict] in
theorem neutral_word (m : I → WaveMode G ι P) : D.Neutral (r.wordObj m) := by
  unfold wordObj Finset.ten
  induction (Finset.univ (α := I)).toList with
  | nil => exact D.neutral_one
  | cons i _ ih => exact (h.neutral (m i)).mul ih

theorem neutral_amp (m : I → WaveMode G ι P) (A : (X.word I).Col) :
    D.Neutral (r.ampObj A m) := by
  unfold ampObj Coh.Neutral
  have hf := h.valid.form_word m
  rw [(hf.amp A).bundle.semi_iff, hf.slope_amp]
  induction Nat.card A.I with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, SLaw.lower_add_iff, SLaw.upper_add_iff]
    exact ⟨⟨ih.1, (h.neutral_word m).lower⟩, ⟨ih.2, (h.neutral_word m).upper⟩⟩

theorem nonpos : w.Nonpos := by
  intro J _ _ _ p A x hx
  let m : J → WaveMode G ι P := fun j => .H (p j)
  exact (h.agrees.eq A m hx).le.trans ((h.neutral_amp m A).le (h.agrees.reg A m hx))

end OAI.NumberTheory.BSD.RADCOM.Realize.Final
