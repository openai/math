module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineLawGround
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Value gains on first variations

Normalization, algebra and interpolation for cleanliness. Also a
comparison principle: a jet tracking a small line to quadratic order
has low-order residuals essentially given by the line variation.

Internal core shared by Feedback (production of cleanliness) and
CleanAPI (consequences).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Price
open ER Filter Topology
open ER.Inp hiding p q r

variable [Epoch]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : Inp ℝ → E} {h h' : ℋ TenF} {y r : ℝ}

/-! ## Cleanliness as a test on the line -/

/-- A value gain for line variations. -/
@[expose] def Gain (φ : Inp ℝ → E) (y : ℝ) (h : ℋ TenF) : Prop :=
  w20.Bd (y + -0.20*b) (dStar φ (line h))

/-- Clean, not necessarily normalized. -/
structure Washed (y : ℝ) (h : ℋ TenF) : Prop where
  band : w20.Band root 0.05 y h
  F : Gain localF y h
  C : Gain localC y h
  Ein : Gain localEin y h

lemma gain_zero_iff {g : ℋ (X 4 → E)}
    (he : Ev (dStar φ (line h) = g)) :
    Gain φ 0 h ↔ w20.Bd (-0.20*b) g := by
  rw [Gain, zero_add]
  exact ⟨fun a => a.congr he, fun a => a.congr (he.mono fun e => e.symm)⟩

variable [Lab]

lemma washed_zero_iff : Washed 0 h ↔ Clean h := by
  let s : ℋ Frozen := varFreeze h (scaleCoeff h)
  have f := gain_zero_iff (h := h) (dStar_F s h)
  have c := gain_zero_iff (h := h) (dStar_C s h)
  have e := gain_zero_iff (h := h) (dStar_Ein s h)
  exact ⟨fun w => ⟨w.band, f.mp w.F, c.mp w.C, e.mp w.Ein⟩,
    fun w => ⟨w.band, f.mpr w.acc, c.mpr w.gauge, e.mpr w.ein⟩⟩

lemma Gain.zero : Gain φ y 0 := by
  intro x _
  apply Gauge.Dom.zero.congr
  evt [line_zero] with he
  rw [dStar, he, Pi.zero_apply, map_zero]

lemma Gain.add [Ladder] (w : Washed y h) (w' : Washed y h')
    (hh : Gain φ y h) (hh' : Gain φ y h') : Gain φ y (h+h') := by
  intro x hx
  apply ((hh x hx).add (hh' x hx)).congr
  evt [line_add (w.band 2) (w'.band 2) hx] with he
  unfold dStar
  rw [he.self_of_nhds, Pi.add_apply, map_add]

lemma Gain.smul (hh : Gain φ y h) {t : ℋ ℝ} (ht : K.Bd r t) :
    Gain φ (r+y) (t • h) := by
  rw [Gain, add_assoc]
  refine View.bd_of.mpr fun x hx => ?_
  apply (ht.smul (View.Bd.of_val hh x hx)).congr
  evt [line_smul t h] with he
  unfold dStar
  rw [he, Pi.smul_apply, map_smul]

lemma Gain.echo (hh : Gain φ y h) (i : ℋ ℤ) :
    Gain φ y (shift (mark i) h) := by
  intro x hx
  apply (hh _ (workEcho i hx)).congr
  evt [JetEst.echo i] with e
  change fderiv ℝ φ (shift (mark i) jetStar x) (shift (mark i) (line h) x) = _
  rw [e.star, e.line]
  rfl

lemma Washed.zero : Washed y 0 := ⟨.zero, .zero, .zero, .zero⟩

lemma Washed.add [Ladder] (w : Washed y h) (w' : Washed y h') : Washed y (h+h') :=
  ⟨w.band.add w'.band, Gain.add w w' w.F w'.F, Gain.add w w' w.C w'.C,
    Gain.add w w' w.Ein w'.Ein⟩

lemma Washed.smul (w : Washed y h) {t : ℋ ℝ} (ht : K.Bd r t) : Washed (r+y) (t • h) :=
  ⟨w.band.const_smul ht, w.F.smul ht, w.C.smul ht, w.Ein.smul ht⟩

lemma Washed.echo (w : Washed y h) (i : ℋ ℤ) : Washed y (shift (mark i) h) :=
  ⟨echoBand i w.band, w.F.echo i, w.C.echo i, w.Ein.echo i⟩

omit [Lab] [Epoch] in
lemma boost {d : View K (X 4)} {n : ℕ} (hh : d.Band n r y h) (hr : r ≤ 0.05) :
    d.Band (n+2) r (y+0.1) h :=
  (hh.trade _).grow (by rw [Nat.add_sub_cancel_left]; price only [hr])

/-- Also the linear f-slot already has the gain. -/
lemma Washed.linReply_band (w : Washed y h) : allV.Band 0 0 (y - 0.20*b) (linReply h) := by
  rw [sub_eq_add_neg, ← neg_mul]
  apply tap_band
  exact View.Bd.congr w.C (Lab.good.mono fun g =>
    funext fun x => (dSend_eq (g x) h (linReply h)).symm)

variable [Ladder]

lemma lineBand (hh : w20.Band root r y h) (hr : r ≤ 0.05) :
    w20.Band root r (y+1) (line h) :=
  (line_band (boost hh hr)).grow (by price only)

/-- Interpolate the gain through low derivatives on the line. -/
lemma Gain.low (hg : Gain φ y h) (w : Washed y h) (he : Rated φ) :
    w20.Low (root/8) (y - 0.15*b) (dStar φ (line h)) := by
  have hb := dStar_band he.grad (lineBand w.band le_rfl) le_rfl (by price only)
  have reg : w20.Reg (0.25 * β) := Lab.reg20.mono (by price only)
  exact (reg.interpolate hg (hb.low.grow (by price only))
    (Nat.div_le_self ..)).grow (by rw [max_eq_left (by price only)]; price only)

/-- Compare any residual at a jet tracking the line with the line variation. -/
lemma compare_line {j : ℋ (X 4 → Inp ℝ)}
    (hh : w20.Band root 0.05 (-1.69*b) h)
    (ht : w20.Band (root/8) 0.05 (-3*b) (j - jetStar - line h))
    (he : Rated φ) (hs : w55.Low (root/8) (-80*theta) (fun x => φ (jetStar x))) :
    w20.Low (root/8) (-2*b) (fun x => φ (j x) - dStar φ (line h) x) := by
  have hn := Nat.div_le_self root 8
  have hd : w20.Band (root/8) 0.05 (-1.5*b) (j - jetStar) :=
    ((ht.grow (by price only)).add
      ((lineBand hh le_rfl).mono hn le_rfl (by price only))).congr (Ev.all (sub_add_cancel ..))
  have q := he.expr.quad (Lab.star20.mono hn (by price only)) hd (by price only)
  have d := dStar_band he.grad ht hn (by price only)
  apply (((q.low.grow (by price only)).add (d.low.grow (by price only))).add
    ((hs.restrict Lab.nest).grow (by price only))).congr
  evt []
  funext x
  simp only [dStar, Pi.sub_apply, map_sub]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst
