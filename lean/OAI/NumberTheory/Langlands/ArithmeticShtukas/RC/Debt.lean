module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Flame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Render
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Debt of a gate

The descended gate approximates actual specialization, on the
ash object represented by the flame cokernel.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}

@[expose] def Corner.code (c : Corner R m) (g : Mor (m U) (m V)) :
    Mor (R.η (c.coh U)) (R.η (c.coh V)) :=
  (c.bund U).iso.hom ≫ₐ c.gen g ≫ₐ (c.bund V).iso.inv

theorem Corner.Roof.code (r : c.Roof g) :
    R.η.map r.den ≫ₐ c.code g = R.η.map r.num := by
  have h := r.roof
  unfold Bundle.Roof Bundle.mapIn at h
  rw [Corner.code, ← Mor.seq_assoc, ← Mor.seq_assoc, h, Mor.seq_assoc,
    IsoA.hom_inv, Mor.seq_aid]

namespace Flame.Fueled

variable [Abel M] [Measured M] [Abel N] [Measured N]
    {k : Kit c g} {ψ : AF k.p.J R.N} {f : Flame k ψ} {δ : ℝ}
    (h : f.Fueled δ)

abbrev ash : Ash R := ⟨f.Z,h.fresh⟩

def gate : Mor (pad h.ash (c.coh U)) (pad h.ash (c.coh V)) :=
  h.exchange.pass.choose


theorem pass : f.comb.Pass ((ashInc R).map h.gate) :=
  h.exchange.pass.choose_spec

theorem debt (s : (Map.id R).Spec) (sc : c.wire.Scales 1) :
    (len _).rk (Ash.read s h.ash (c.code g) - h.gate) ≤ δ * f.d := by
  let w : Mor (pad h.ash k.roof.P) (pad h.ash (c.coh V)) :=
    (padMap h.ash).map k.roof.num - (padMap h.ash).map k.roof.den ≫ₐ h.gate
  have cost : (len N V - δ) * f.d ≤ R.deg (co ((ashInc R).map w)) := by
    have e := h.growth
    rw [R.deg_iso h.pass.co] at e
    exact e
  have lv : len _ (pad h.ash (c.coh V)) = len N V * f.d := by
    rw [Ash.pad_len s]
    congr 1
    exact (n_rank (c.wire V)).trans (sc.len_eq V)
  rw [ash_co,lv] at cost
  have epi := (Ash.pad_iso s h.ash k.roof.isIso).epic
  rw [← (len _).rk_epic_seq epi, Mor.seq_sub, Ash.read_roof _ _ k.roof.code]
  change (len _).rk w ≤ _
  linarith only [cost]

end Flame.Fueled
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
